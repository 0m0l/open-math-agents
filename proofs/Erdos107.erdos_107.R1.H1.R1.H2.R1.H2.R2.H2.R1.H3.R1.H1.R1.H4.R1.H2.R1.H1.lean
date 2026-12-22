import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def lit0 : Array Nat := #[0x25003c4,0x25019c4,0x23a01389,0x142444,0x464d89,0x119089,0x125704,0x81ed444,0x2100bc4,0x7e784,0x822e544,0x2093684,0x129684,0x129804,0x1055817c4,0x14a372,0x736372,0x735672,0x1d2472,0x88ed472,0x223bdb2,0x16d4d8d,0x1139f4013,0x4c5891,0x1d9b14d,0x850da4d,0x857d851,0x22df9951,0x706558,0x8b8e558,0x10c180fd8,0x218b698,0x22f3698,0x45ff3202f,0x1189b403b,0x10e7816da,0xf93204f,0x521d19,0x1355919,0x13121d,0x1d1c19,0x575419,0x832de19,0x1e1c55,0x42501d,0x83ed455,0x507a55,0x840de55,0x7b421d,0x9081edc,0x1a9510,0x10d510,0x1ad790,0x11109c,0x70790,0x446b5c,0x2143810,0x1f9810,0x23e789c,0x215f094,0x145094,0x516e54,0xde822d4,0x706742,0x908e742,0x218b802,0x1fd802,0x864e842,0x90ee842,0x219f89e,0x32029c2,0x244789e,0x122582bc2,0x91be29d,0x21c78a0,0x72414e093,0x248f8a0,0x1f22a1,0x1e2952,0x527459,0x7a5d59,0x20fbd92,0x24bbd92,0x1261833d2,0x1269837d2,0x127583bd2,0x1215da5,0x1a9db4,0x24ff5da5,0x24fbdb4,0x1285835f4,0x8a832f6,0x1f01d60e7,0x260beb8,0x4c1f520f7,0x1309841f8,0x130d843f8,0x1319847f8,0x132b840fa,0x132f858fa,0x1f024611f,0x2727ad21,0x2727b921,0x37a13b21,0x185b5b1,0x6164b1,0x4fef6a147,0x4fef92147,0xf96a14f,0x283bbdb9,0x868c2de163,0xa49c30617f,0x2933c5c1,0x149fc817f,0xa53c35618f,0x14afc8187,0x14bfc818f,0x1f24c5,0xa65e4c5,0xa9bc3961af,0x55af921bf,0xab5c3a61bf,0x73584a,0x4d584a,0x4d744a,0x223318a,0x13918a,0x6898a]
def lit1 : Array Nat := #[0x1a194a,0x10158a,0x6a58a,0x16d2561,0x1092561,0x1139cc1e3,0x8e4c40e1e3,0x114b87cc6,0xf887cc6,0x436625,0x131f86,0x111f86,0x1c1625,0x8f5ca46,0x8f5c556217,0x115b886c6,0x8afcb46,0x8f9cb46,0x171fa6,0x145fa6,0x517856,0x11ff880e6,0x907cb66,0x1171881fe,0x8bdca56,0x90dca56,0x8bfcb56,0x911cb56,0x14969d1,0x24c701d1,0x49f6ca233,0x13101d5,0x2f2263d5,0x179ddd5,0x1710165,0x1150165,0x22bc2247,0x4ac624f01,0x5f44b6247,0x4c1627769,0x181d96d,0x303b227f,0x454e2836d,0x4c3628769,0x4c4628f69,0x5c44f6277,0x9a2c50e27b,0x185dd31,0x1857531,0x464fba2af,0x50762cfe1,0x285f7571,0x8c3c5b62cf,0x8c1c5d62e7,0xa49c6062ef,0x527eea2e7,0x52feea2f7,0x524e4c,0x52794c,0x527948,0x2387a0c,0x504035,0x24bfa0c,0x92fd04c,0x92fd040,0x1eda8c,0x7a4e35,0x24c7a8c,0x931fa4e,0x8e5cf4c,0x933cf4c,0x11cf8d6cc,0x1f1a08,0x434039,0x24ffa08,0x93fc340,0x111a88,0x1c0e39,0x2507c08,0x2507c0e,0x940c46a,0x8f1cf48,0x1f50539,0x943cf48,0x943fd48,0x250ff505,0x128b8f2c8,0x947fe48,0x947fe6c,0x12938f6c8,0xbc8f8c8,0x5e47c6377,0x145a80,0x115a80,0x8a8fcc0,0x8a8fcce,0x8fec168,0x94fcf40,0x129f8fec0,0x12a7902c0,0x12a7902ec,0x12ab904c0,0x241fb80,0x255fb80,0x12af906c0,0xbe8d8ce,0x5f7f4e,0x5f7f6c,0x12bf90ece,0x2447b8e,0x2587b8e,0x12c3910ce,0x4b3e36305,0x4b3e45b05,0x4b5e46b05,0x12438daec,0x248fbac,0x25e7bac,0x12f3922ec,0x12fbdc36f,0x1f14109,0x260f0d09,0x4c1e1a387,0x607009,0x6070ed,0x261311e9,0x478e39309,0x4c36397e5]
def lit2 : Array Nat := #[0x6ee36,0x171576,0x98dec76,0xda8eaf6,0x1ed536,0x13238faf6,0x3e37238f,0xb49a387,0x9c9a387,0x9d82397,0x179a4d,0x18080e383,0x13579438f,0x1c0736397,0x1fd1d4d,0x4e0faa3af,0x62a9a5,0x18ae52,0x16b8a5,0x11b8a5,0x46c151,0x20a40755,0x32108d2,0x141eb8,0x9dbd552,0x199ada9,0x210f4d2,0x109752,0x425d59,0x516c52,0x517252,0x40512,0x48b5a9,0x40292,0x100ab5,0x48a14,0x19ab78,0x4f3e45351,0x198778,0x661d55,0x425451,0x109d151,0x9f5d4ad,0x27efb159,0x923d459,0x9fdd459,0xa00c93e3d3,0x1407a83df,0x140d8fbd4,0x161ab9,0x284fc5bd,0xd041bbd,0x674abd,0x501dc1,0xa03a403,0x917f15a,0x43715a,0x1237906da,0xa23f45a,0xa490afa,0xa4bd77a,0xa4df27a,0x246f2ba,0x1112ba,0x447468,0x123dd042b,0xd09442f,0x115c961,0x22a48361,0x22a483cd,0x464a61,0xa5ee85d,0x467568,0x530e44b61,0x929cacd,0x1d0acd,0x3a128e8,0xa6bc95644f,0x55afaa487,0xab7c926487,0xac1c93648f,0x48594c,0x1a994c,0x1ab64c,0xee930cc,0xc4930cc,0x62494c,0x1b9b4c,0x1b9c4c,0xf694acc,0x132393ccc,0x566d69,0x4e6d69,0x13bc69,0x17966d,0x607965,0xc0f24d3,0x266be565,0x4abe4eb69,0x7e4ad64c7,0x9a9caf64c7,0x1c0b264cf,0x9c7cc064f7,0x25372521,0x622521,0x6275dd,0x567121,0x11bc21,0x635671,0x10579d9,0x191e5d9,0x2563e125,0x9052f25,0x103edd,0x668571,0x4f4e59be1,0x2125abe1,0x9fdca5651f,0x161675,0x587d75,0x161f7c,0x284b8175,0xcefc537,0x141e7c,0x14217c,0xa10a543,0x12cf952d6,0x86952d6]
def lit3 : Array Nat := #[0xa1ef97c,0x1443968d6,0x144796ad6,0x29256b7d,0x447e7d,0xa53cae656f,0x22a57b81,0x467e81,0x2325e381,0x3a7c57f,0x1d0be657f,0x14d5963fe,0x53ce5cb85,0xa7acbae593,0xa7ecb4e59b,0xa96cb8e5bb,0xab5cbc65df,0xab7cbd65df,0x1f112a,0x6212a,0x4eb2a,0x17ae01,0x46b2a,0x18d3ac,0x181c01,0x415c01,0x1052d01,0x1052de9,0x32266f01,0x2743f501,0x13a799eea,0x268bb84,0x141b84,0x504c44,0x2693704,0x199704,0x3918bc4,0x391a7c4,0x135198dc4,0x8063b89,0x403589,0x241abc4,0x1fd72c,0x6672c,0x66c2c,0x19b0e9,0x13d198bec,0x849b4ee,0x9c98cdc,0x4fb66f7e9,0x4fee703ed,0xa04ce2e633,0x160e29,0x583129,0x160c5e,0x28432d29,0x2843f929,0x4d3666f29,0x19d35f1,0x7080e,0x140b5e,0x50c1e,0x50c20,0x8699ace,0x869b0ce,0x143d9b1de,0x9b2fd5e,0x513e6e32d,0xa28fd60,0xa28ce60,0x29269331,0x1113531,0x1a135f9,0xe86a6a7,0x29db39fd,0xa7ecd9e6c3,0x4df6726e3,0x54b6726e3,0x16063d,0x16243d,0x72953d,0x284fca2,0xa12c23d,0x201d2e2,0x19d222,0xa16c03d,0x142d8074b,0xa079f8d,0xa079f05,0x9e9e446,0x436446,0x287b958d,0x869e8c6,0x14439eac6,0x849d2c6,0x14479ecc6,0xa27cf86737,0x513e7c395,0xa29cf96747,0x9f7cea6737,0x4ffe75395,0x526664,0x1499a4,0x292fca4,0x14979e8c2,0x149b9dee4,0x52667af41,0x109224,0x9ecc041,0x111224,0x889ecc0,0x14a7e476f,0x14a79f0c2,0x9f4c099,0xd09076f,0xd09f4c0,0x13f79dec2,0x8a9dec2,0x8a9fac2,0x119202,0x297b032,0x8c9fcc0,0x14c79e4c2,0x14c7a00c2,0xa03c845,0x1d0845,0x3a202c0,0x502e78b45]
def lit4 : Array Nat := #[0xa67cf1677f,0x537ea2787,0xa73d066797,0x1f5e22,0x10de22,0x437c62,0x9f2d176,0x447b62,0x331f3f6,0x2227cb45,0x8a9f4e2,0x454fa67b7,0xa7bd262,0x271f7f6,0x9fad178,0xa5da7a7,0xc69edf8,0x333f27a7,0x28174945,0x54a682f49,0x33a7cff1,0x1214df5,0x34a7ff4d,0x54fe803f5,0x36282f4d,0x110fe67ef,0x1110167f7,0xadf27ef,0x560ea27f7,0x560ea2807,0x566ea280f,0x4a505681f,0x1715d55,0x587afd,0x1461f484b,0xc885355,0xc0f484b,0xbc85b55,0x212b284b,0x5e0159,0x531e8e355,0x14cba16fa,0x532e8eb59,0xb4a18fa,0x537e91359,0x165f06,0x29d3f06,0x14e9a27c6,0x28a3f86,0x66f86,0x33229c6,0x27225c6,0x2722dc6,0xa30fe5d,0xa7efe5d,0x53f68c75d,0x64407c,0x3220288f,0x28d76bc,0x1996bc,0xcaa35da,0xa89d1d688f,0x686be,0x23289761,0x1196961,0x465a5a,0x54668ff61,0x47512e88b,0x47520e88b,0x8ea41da,0xa90d21e88b,0xa94db5a,0x51868a765,0x33a8a765,0x24ad28a3,0x362da8b3,0x88028c7,0x1111d68cf,0x1591a68c7,0xd88d701,0x36ada8d3,0x5676da8f3,0x2624adc,0x5f5d5c,0x445d5c,0x14afa4edc,0xa59de5c,0xa7bde5c,0xa7bc15c,0x528171,0xbc93b71,0x1910971,0x533ef2937,0xd0f2937,0xd112937,0xa95d386947,0x35254cc,0x1aa04c,0x2f256cc,0xd0a56cc,0x68424c,0xa61c14c,0x48414c,0x153fa62cc,0x54057d,0x54897d,0x553e9a37d,0xaabd36696f,0xaafd386967,0x110264,0x22264e4,0x22264de,0xa67e164,0x15a164,0x15a264,0xad12987,0xd89af09,0x157fa6cde,0x1583a6ede,0x6e535e993,0x4a53869af,0x19d4a6,0x31a2a9d3,0x1a18d15,0x664e0d,0x484e0d,0x54fea1b0d,0x550ea2315]
def lit5 : Array Nat := #[0x1a0e11,0x150e11,0x125a0e,0x112352,0x22288d2,0x88a2391,0x1a2552,0x15a552,0x55b7329fb,0x158652,0x36aa5795,0xacdd496a27,0x5676a5719,0x22298ea,0x112a6a,0x44a9a1,0x15296a,0x15896a,0xab6d49d,0xab6d4a5,0xd842a63,0xd95aa63,0x36aabfa5,0x562eac321,0x6e54a9,0x1b9ada9,0x1b9ad25,0xacfec54,0x5676abf25,0x129b1ad,0x159bac0c4,0x2536aaf7,0x6f5636b17,0x6f5686b3f,0x6f5696b3f,0x37ab5b29,0x2333400,0x233b400,0x2343400,0x234b400,0x2353400,0x235b400,0x2363400,0x2373400,0x8e0cc40,0x8e2cc40,0x764c40,0x774c40,0x13dc80,0x74c80,0x141c80,0x1e1c80,0x23d3c80,0x120187cc0,0x794d40,0x90acd40,0x7a4d40,0x910cd40,0x1229880c0,0x125d88ac8,0x126988ac8,0x93ef248,0x942f248,0x944f248,0x12a188ec8,0x12a588ec8,0x12b1890c8,0x12c9892c8,0x982f34a,0x988f34a,0x990f34a,0x998f44a,0x99af44a,0x99cf44a,0x134589eca,0x135d8a0ca,0x13758a2ca,0x13998a4d8,0x9d8ce58,0x9dace58,0x9dcce58,0x9e0ce58,0x3b0a8d8,0xf68a8d8,0xfe8b0ee,0x230b2ee,0x59756e,0xa28f56e,0xa2cf56e,0x2ea2e32d,0x20a2eb2d,0x30a2f32d,0x53562fb2d,0xcc303c1,0x9c303c1,0x23a30bc1,0x1b0646043,0x13318e0e0,0x13458e2e0,0x9aef660,0x9b0f660,0x9baf760,0x9bcf760,0x9cccf42,0x9cecf42,0x9d0cf42,0x2763d02,0x276bd02,0x2773d02,0x2783d02,0x1d9042,0x1e1042,0x525042,0x7c7842,0x537842,0xfc8f4c2,0x140d8f8c2,0x3fa3f3c5,0x8c3fbc5,0x5166403c5,0x5d7970,0xa4ef970,0x607a70,0x617a70,0x14d5910f0,0x1988a608b,0x4748d608b,0x1b0916093]
def lit6 : Array Nat := #[0xac8c94609b,0x4c090,0x105090,0x199090,0x267b090,0x149510,0x4e290,0x676150,0x9bce150,0x686250,0x9c2e250,0x1389938d0,0x788d19,0x273b8d19,0x583519,0x10d3519,0x5a3919,0x55646a,0x11376a,0x188f6a,0x6a786a,0xa34f86a,0xa3cf96a,0x1481956ea,0x52b7d20cb,0xbde20d3,0x161f5c1,0x55165c3c1,0x165f9c1,0x1e1064,0x58da4,0x14dda4,0x168064,0x695164,0x9f6d164,0x140d98ee4,0x1415990e4,0x4495c5,0x1e8cc5,0x188cc5,0xbc1210b,0x6e4da610b,0x594de6113,0x5b4e2611b,0x110e5612b,0x88b0133,0x2e3413b,0xae88163,0x1790f6163,0xb2c416b,0x2dad21bb,0x42c80,0x54c80,0x4ac80,0x185c80,0x189c80,0x24e3c80,0x24ebc80,0x634940,0x4d4940,0x4e4940,0x944c940,0x946c940,0x191f00,0x1ddf00,0x13df00,0x1e1f00,0x1e5f00,0x255bf00,0x958ca40,0x7a4a40,0x95cca40,0x95eca40,0x960ca40,0xf68d4c0,0xf88d4c0,0x7d7440,0x970f440,0x7e7440,0x12f18d8c0,0x141808,0x101808,0x145808,0x2633808,0x130b48,0x414b48,0xa48e2c8,0x4ed08,0x109d08,0x26cbd08,0xce8e6c8,0xd08e8c8,0x138d8eac8,0x1e0c46,0x9cecc46,0x9d0cc46,0x58586,0x276b586,0x10d586,0x277b586,0x14d586,0x5af86,0x151f86,0x27abf86,0x9f0df46,0x695f46,0x9f6df46,0x557566,0xa10f566,0x112066,0x567666,0x1eb666,0x18b666,0xd4902e6,0x1481906e6,0x22242371,0x527642371,0x533643b71,0x36a44371,0x1708a6203,0x6e48d6203,0x5848e620b,0x4c0ac,0x1050ac,0x14952c,0x4e2ac,0x1092ac,0x67616c]
def lit7 : Array Nat := #[0x68626c,0x1e236e,0x160d6e,0x434d6e,0x168e6e,0x544e6e,0x9eace6e,0xd2944ee,0x556470,0xa10e470,0x113770,0x564f70,0x1e8f70,0x188f70,0xa3cf970,0x222563c9,0x295be9c9,0x5306573c9,0x115ed75,0x5ced75,0x5ef175,0x37a5b375,0x2c3ea253,0x2cbf2253,0x1e1052,0x9ced052,0x9d0d052,0x58d92,0x10dd92,0x168052,0x544052,0x9eac052,0x9f0d152,0x695152,0x1415990d2,0x112568,0x159328,0x7a328,0x62328,0x6a4168,0xa3ce668,0xa3ee668,0x6b7f68,0x2229227b,0x454e79,0x170e79,0x574e79,0x5e0979,0x584dc628b,0x55173a28b,0x8872b1d,0x1eb81d,0x18b81d,0x520674b1d,0x35a7531d,0x149db029b,0x36a9a29b,0x171acd,0x5e51cd,0x37a7bbcd,0xac8d0162b3,0xa5ed0962c3,0x454421,0x170421,0x574421,0xbc87b21,0x37a89321,0x1545f42d3,0xb2c42d3,0x2dad231b,0x58da0,0x10dda0,0x14dda0,0x168060,0x13f598ae0,0x44952d,0x564c2d,0x1adfd2d,0x6c4d3638b,0x1153b4,0x5c3b4,0x178274,0xdc9b4f4,0x2d3423a3,0x2aa72331,0x8872b31,0x111616,0x2943616,0x14a99dad6,0x6c4356,0x6d5356,0x1156be,0x5c6be,0x17947e,0x2c27c37d,0x5a4fd63d3,0x5b50263db,0x36284bd5,0x170481,0x574481,0x37a89381,0x2dad2483,0xaa994c2,0x112542,0x159302,0x7a302,0x62302,0x6a4142,0xa34c142,0xa3ee642,0x148599ec2,0x6b7f42,0x445254,0x14a99a4d4,0x14b19a4d4,0x14b59a4d4,0xd89a6d4,0x14c19a6d4,0x14cd9a8d4,0xda9aad4,0x11538a,0x5c38a,0x15d38a,0x29f338a,0x17824a,0x15159b2ca,0x15199b2ca,0xdc9b4ca]
def lit8 : Array Nat := #[0x4c4db64cb,0x9cf24d3,0x1f8de64d3,0x886fbb9,0x90703b9,0x9870bb9,0xc4e04fb,0x21384fb,0x526702503,0x654f06503,0x162c01,0x1bac01,0x486c01,0x5e1501,0x25a7b301,0x2627bb01,0x3a50533,0xf09a533,0x580a2,0x6e0a2,0x1210a2,0x1590a2,0x5e5a2,0x1295a2,0x1e8662,0x4b7862,0x4c7962,0x13b26d,0x601d6d,0x2c28ab6d,0x7e8d6d,0x445171,0x48e971,0x4c9171,0x3f28db71,0x246c573,0x98aa573,0x2730593,0x223c59b,0x904a59b,0xa1325a3,0x110ebd,0x485dbd,0x133cbd,0xa13a5c3,0x23405c3,0x23085db,0x189c24,0x42724,0x1c9164,0x475164,0x635164,0x545f64,0xf69d0e4,0x14819d2e4,0x148d9d4e4,0xa4ce052,0xa4ee052,0xa50e052,0xa54e152,0xa56e152,0xa58e152,0xa5ae152,0x1d0452,0x1d8452,0x554452,0x1e3452,0xca9e0d2,0x58b26,0x6eb26,0x121b26,0x159b26,0x178566,0x4a4566,0x1eb566,0x969ece6,0x989eee6,0x4e4905,0x7c4905,0x60d905,0x2c27d305,0xfc7db05,0x3ea7e305,0x887ebc5,0x907f3c5,0x987fbc5,0x141016633,0x119026633,0x29438909,0x1d2809,0x1da809,0x556809,0x784d09,0x32a85b09,0x5809a,0x6e09a,0x12109a,0x15909a,0x5e59a,0x12559a,0x12959a,0x1e865a,0x4b785a,0x4c795a,0x13b20d,0x1f320d,0x601d0d,0x2c28ab0d,0x7e8d0d,0x3ea8bb0d,0x445141,0x48e941,0x4c9141,0x2b139141,0x3f28db41,0xa08ebc9,0x46edc9,0x56968fbc9,0x226869b,0x246c69b,0xa1e26a3,0x23706a3,0x111ecd,0x4825cd,0x4c29cd,0xa1326cb,0x23746cb,0x110e79]
def lit9 : Array Nat := #[0x485d79,0x133c79,0xa13a6eb,0x23406eb,0x23086fb,0x74a30,0x76a30,0x155a30,0x1e1370,0xcaa16f0,0x5809c,0x6e09c,0x12109c,0x15909c,0x5e59c,0x1e865c,0x4b785c,0x4c795c,0x601d45,0x7e8d45,0x44517d,0x48e97d,0x4c917d,0x8dda743,0x113411,0x123611,0x4c5511,0x50f1d1,0x11b8d1,0x4e62c,0x111e15,0x482515,0x4c2915,0x5099d5,0x11bad5,0x110e49,0x485d49,0x133c49,0x509dd9,0x11a0d9,0x25a93b89,0xc0953dd,0x2c295bdd,0xfc963dd,0x44d28,0x48da8,0x50f14d,0x11b84d,0x4e602,0x15d602,0x7c602,0x2a73602,0x60b82,0x2a93b82,0x2a9bb82,0xb0a78c2,0x1555a78c2,0x1f8842,0x7d5642,0x44796,0x120956,0xabec956,0x130a56,0xfca84d6,0x509919,0x11ba19,0x5696a3319,0x443b2,0x121772,0x4cf32,0x509d1d,0x11a01d,0x118451,0x4611e,0x4610e,0x2b4310e,0x704f4d40,0x5d4f4d40,0x98bcf4d40,0x98fcf4d40,0x993cf4d40,0x272765280,0x273f65280,0x274f65280,0x275f65280,0x277769280,0x278769280,0x278f69280,0x279769280,0x4f6e3c7280,0x4f8e3cf280,0x4fae3cf280,0x4fee3d7280,0x500e3d7280,0x501e3df280,0x504e3e7280,0x506e3ef280,0x284fb1a80,0x285fb1a80,0x286fb1a80,0x511e3ffa80,0x519e40fa80,0x51ce40fa80,0x51de417a80,0x522e41fa80,0x14a790bce40,0x14bf90dce40,0x14c790dce40,0x14cb90fce40,0x14df911ce40,0x2a0722f881c0,0x156b921ff40,0x1583923ff40,0x2b37253887c0,0x706d6954,0x5d6d6954,0x993ed6954,0x27bf28788dd4,0x285f29b88fd4,0x14bf95dea54,0x14c795dea54,0x14cb95fea54,0x2a072cf893d4,0x2a272d3893d4,0x2b072f3897d4,0x2727c1ada1,0x278775ada1,0x279775ada1]
def lit10 : Array Nat := #[0x567d44de017,0x121275d5,0x760975d5,0x88522afd5,0xca982e7d9,0x22642f7d9,0x27102f7d9,0x404065e057,0x426e53c,0x9e5ee53c,0x70b58bc,0x48b9abc,0x64b9abc,0xb857fabc,0xec587abc,0x33167e77c,0x27179e87c,0x56512be,0x12122be,0x19122be,0x5c552be,0x76092be,0x11525b3e,0x110a437e,0x13a4437e,0x28648f9fe,0x486b435,0x17337435,0x1d977435,0x19b07935,0x78617935,0x13919e40f35,0x178c7d39,0x454c7d39,0x1816a939,0x1132ad39,0x1388ad39,0x805a44f39,0x7a1090e097,0x101b492e097,0x404095e0a7,0x4146463d,0x4244463d,0x9e5c4463d,0xa01fe463d,0x141398fc63d,0x488d853d,0x9095c0bf,0xc895c0bf,0xb4adda0cf,0x2021e20ef,0x4040e3e127,0x121a0571,0x191a0571,0x5ccd0571,0x765d0571,0x19b01d71,0x178c2141,0x654c2141,0x18165141,0x44c9241,0x4e21241,0x805a78f41,0x3d0852147,0x202192157,0x8993415f,0x9c43415f,0x404120e177,0x6078c45,0x16978c45,0x4c594c45,0xaa3d94c45,0x89a292f45,0x274c92f45,0x4452fac187,0xf426418f,0x404135e19f,0x404154e1b7,0x202cfd5be1bf,0x40415ee1c7,0x170d4e9a1e7,0xa23c74058,0x14579cdc058,0x5651298,0x1212298,0x1912298,0x5c55298,0x7609298,0x11525b18,0x6659b18,0x2a0f59b18,0xf07afb18,0x18317858,0x110a4358,0x13a44358,0x486b449,0x646b449,0x17337449,0x1d977449,0x19b07949,0x78617949,0x5e31f68,0x11531f68,0x19531f68,0x605aa68,0x1695aa68,0x1547a55ea68,0x44cab68,0x4e22b68,0xf4e10fe8,0x1994db911e8,0x2016913e8,0x3d08487dd,0x6655fe48fdd,0x80da497dd,0x404095e227,0x84888c22f,0xc895c237,0x2021e2267,0xa33ce7e3226f,0xf0c382277,0x16530d1e27f,0x178c2175,0x44c9275,0x4e21275,0x2021922bf,0x404120e2df,0x1134525e2e7]
def lit11 : Array Nat := #[0x4452fac2ef,0x404135e2ff,0x40415ee327,0x10519182,0x11d19182,0x273f19182,0x274f19182,0x275f19182,0x5211182,0x15511182,0x10911182,0x279711182,0x159f5182,0x27b7f5182,0x1c5bd182,0x27cfbd182,0x27d7bd182,0x191f9182,0x2807f9182,0x501e637182,0x504e63f182,0x16bf6042,0x577f6042,0x1c306042,0x144f999e042,0x1453999e042,0x2b1a5e142,0x12236142,0x19236142,0x2e1a9e142,0x8a9afec42,0x331b1ec42,0x3c1b3ec42,0x15179b3ec42,0x60373935c2,0x4e383937c2,0xa1bc17954,0x1c077954,0xa23c77954,0x5651b94,0x1212b94,0x1912b94,0x5c55b94,0x29a755b94,0x7609b94,0x17897a54,0x19967a54,0x3c1ebfa54,0x2214947d4,0x2748947d4,0x486a262,0x646a262,0x17336262,0x1d976262,0x96a19e262,0x66c2d62,0x2a0fc2d62,0x1e186d62,0x131453951e2,0x44463953e2,0x4e467953e2,0xbc6159ea,0x22a6159ea,0x605bb6a,0x1695bb6a,0x44cae6a,0x4e22e6a,0x2016963ea,0x303c5979d,0x262ca5979d,0x89a259f9d,0x3d085dfa1,0x6655fe5e7a1,0x80da5efa1,0x202cfcbfe36f,0x2021e2377,0x32242237f,0xc18b7a37f,0x765dfda5,0x19b0c1a5,0x7861c1a5,0x11118e66fa5,0xca9868f4d,0x4c52ae6974d,0x11328d4d,0x13888d4d,0x3d386a74d,0x6078d7e397,0x4c594d7e397,0x101b4e1e3a7,0x4040e3e3af,0x121a0501,0x191a0501,0x19b01d01,0x78611d01,0x18113e73701,0x4c514e73701,0x11118e73f01,0x5e3084a,0x1153084a,0x1953084a,0x1517a4dc84a,0x605944a,0x1695944a,0x113248a,0x138848a,0x7a7154a,0xcca6dc24a,0x20169e3ca,0x607896c,0x1697896c,0x4c59496c,0xaadc5496c,0x4e9966c,0xf5c1ebec,0x88a5fc5e1,0x10157e7dfe1,0x1e84290d,0x569eae7290d,0x332aff910d,0x80da7ff0d,0x202cfd02e3df,0x2021923e7,0x11326b4,0x13886b4,0x2016a19f4,0x11347079,0x101b51ae40f]
def lit12 : Array Nat := #[0x200d0241f,0x484c222,0x7b4c222,0x1e34222,0x7c74222,0x556e9e7222,0x109e722,0x7c1d722,0x42627762,0x10237862,0x216ca242f,0x101652ce42f,0x212160437,0x80bbca437,0x20150a43f,0x200caa447,0x401947e46f,0x200dea47f,0x80574487,0x200c4a48f,0x19a4684,0x5f64684,0xa1be4684,0x11949684,0x1d179684,0x1d579684,0x1c814044,0xa63c14044,0x14cb9dfc044,0xf49e1c044,0x13134544,0xa7bd34544,0x8e9e9c544,0x15279edc544,0x783e7989c4,0x216498bc4,0x7c3fb98bc4,0x236698fc4,0x40417991c4,0x1ca6b0e,0xa63e6b0e,0x532e857b0e,0x1e97db0e,0x4746514e,0xa87c6514e,0xc4a21d14e,0x3c6a999ce,0x216c99bce,0x13087539,0x1d087539,0xa79c87539,0x3e6469f39,0x90986bfb9,0x3c686bfb9,0x4018e3e4ef,0x1e97d92a,0x4746526a,0xc4a21d26a,0x1e355e6a,0x216c9cfea,0x4c22e3d,0x10b0053d,0x1f32053d,0x484c4d41,0x7b4c4d41,0x1e344d41,0x213c7a741,0x10164fbe517,0x200d9a52f,0x42c26bd,0x109e19c1,0x10b6d1c5,0x80b28b7c5,0x40291ee557,0x200d0255f,0x12130871,0x78d0871,0x4279c71,0x408de171,0x216ca256f,0x212160577,0x20150a57f,0x200caa587,0x805745df,0x200c4a5e7,0x200d9a63f,0x1f329ac,0x200d0267f,0x4279c75,0x216ca2697,0x200caa6af,0x200c4a707,0x10b09a4,0x1f329a4,0x109e1949,0x811a89749,0x10b6d179,0x200d0274f,0x484c22e,0x7b4c22e,0x1e3422e,0x109e72e,0x7c1d72e,0x4262776e,0x1023786e,0x216ca276f,0x101652ce76f,0x1090b005,0xfcabff205,0x405de505,0x20150a77f,0x200caa787,0x200dea7d7,0xfcacbc2c9,0x402bac9,0x200c4a7f7,0x4242c26,0x10177966,0x20150a857,0x1006557d,0x402bad9,0x200c4a8cf,0x10b6308,0x7c21308,0x563ea77308,0x4af1d08,0x202ca7bc8,0x424279c]
def lit13 : Array Nat := #[0xad1fa79c,0xfcabfc75c,0x202ea83dc,0x2014a2fdd,0x401947e93f,0x80baa6f51,0x2015e2957,0x200dea95f,0x100aeb0,0x4018972,0x100ae9e,0x100aeb6,0x8032c9c2,0x59b6e73,0x6016b6b,0x2b6f11,0x5cee1eb31,0xb37ed68,0x5cee33b35,0x2cdf118,0x601e208be0,0x59c6e7b,0x6026b73,0x3fa023,0x3fa07b,0x3fa12b,0x21a1f331,0x43447600b,0x9488fe0,0x9489de8,0x43452601b,0x4a452e01f,0x21a34335,0x43470606b,0x21a3b311,0x129398,0x4349f60bb,0x4a6a69,0x4a5a6d,0xb08e1eb56,0x2c2708be0,0x2c3508de0,0x1616ad68,0x585a118,0x59d6e83,0x6036b7b,0x191a5,0x19165,0x322133,0x32215b,0x5d0e1fb31,0x3f091e0,0x3f09fe8,0x5d0e34b35,0x5d0e3bb11,0x1f8e58,0x7e3d69,0x7ebda9,0x7e016d,0x3f580ff,0x3f4812f,0x2a0e3eb56,0x2a0efec56,0x541fb87dd6,0x2a1e88de0,0x2a5e88fe0,0x15006d68,0xa9609de8,0x5401118,0x152c398,0x5492a69,0x5491a6d,0x59e6e8b,0x6046b83,0x570e17b,0xa420331,0x28081d6,0x14849600b,0x28093e0,0x280a1e8,0x14854601b,0x14054e01f,0x14059e027,0xa42e3a5,0xa435335,0x14872606b,0xa43c311,0x14078e077,0x1407fe07f,0xa442365,0x142e58,0x148a160bb,0x504169,0x50c1a9,0x148ac60cb,0x50156d,0xa08a0ff,0x148d16103,0x148ec6133,0x968e5eb56,0x968f1ec56,0x12d1ff87dd6,0x4b70468e067,0x12d15118,0x12d45398,0x59f6e93,0x6056b8b,0x571e183,0xcc883d6,0xcc895e0,0xcc8a3e8,0x33a35b35,0x33a3cb11,0x33a42b65,0x199c5a9,0x674e6612b,0x18178f3ec56,0x605e627118,0x5a06e9b,0x6066b93,0x32a043,0x32a093,0x32a143,0x32a18b,0x34221331,0x3422f3a5,0x3423d311,0x34243365]
def lit14 : Array Nat := #[0xba7c8b608b,0x125412d,0x24b8a10f,0x24a6e7f5,0x495285,0x24ab216f,0x230e9ce4e,0x46a540e,0x8c40fc8e,0x8c51f82e,0x1191636e,0x23228d5fc,0x11af5601,0x8c66fad01,0x4651e30,0x464ba31,0x11929e76f35,0x8da279f81,0x46d15d89,0x5a16ea3,0x6076b9b,0xd004b,0xd009b,0xd00e3,0xd011b,0xd014b,0xd0193,0xd01bb,0x5a1e6eff5,0xba9cef6133,0xb898dd601,0xb89ebc470,0x5c53be79f81,0x2e29df5d89,0x5a26eab,0x6086ba3,0xb8053,0x5ced,0xb80eb,0xb8153,0xb8173,0xb819b,0xb81b3,0xb81c3,0xbabc5f602b,0xbabc6e6063,0x787070,0x786681,0xf0b41bf,0x200ebce4e,0x803e740e,0x8041fc8e,0x4022387fce,0x40237881ce,0x40247885ce,0x40253887ce,0x804ef12e,0x8052f82e,0x8055f8ae,0x402c3891ee,0x2019ff479,0x809227f79,0x100dae28779,0x409053e01f,0x802b32027,0x1035460e037,0x402978cffc,0x402c38d3fc,0x402d78d5fc,0x402e78d7fc,0x1012471e06f,0x8120effe,0x409a87e,0x403eb8f3fe,0x201fde97e,0x404078f7fe,0x802a3f7e5,0x4019a9e5,0x2030437e9,0x80c243fe9,0x20289c8ce08f,0x406890e097,0x10305601,0x4049b101,0x81924ff7d,0x20485077d,0x1026b57d,0x802a5372d,0x4019b92d,0x40cd412d,0x2030577f1,0x80c257ff1,0x40c9db0,0x1024e30,0x4098470,0x4060d3e107,0x40154d31,0x10067a31,0x10115e73731,0x1012be76f35,0x10185135,0x80c277f35,0x4068fde147,0x203084ff9,0x80c2857f9,0x10075285,0x40d55d89,0x40692ee18f,0x40694be1af,0x5a36eb3,0x5d6e4abed,0x5a3e89785,0xb47d3de1a7,0x5a46ebb,0x6096bab,0x2baffd,0x175f8d0de,0x5d7e3b305,0xb49eb44,0x2d27d8a,0xc13f6584,0x5a56ec3,0x60a6bb3,0x1d909,0x1d991,0x3b22c3,0x17638d2de,0x5d8e3bb05]
def lit15 : Array Nat := #[0x4a6c44,0x9494de2,0x129e0a,0x94995f4,0x1294d0d,0x5d78584,0xba995eb44,0xbaa693fe0,0x1754dd8a,0x5a66ecb,0x60b6bbb,0x577e2e3,0x360d4de,0x1b07261e3,0xd439739,0xd83c305,0xd842309,0x35133c4,0x1b0a16233,0x1aad60,0x1aae62,0x1b0ac6243,0x1a844a,0x35197f4,0x1aba0d,0xd876391,0x60bfd0edd0,0x305f11584,0x5a76ed3,0x60c6bc3,0x578e2eb,0x176b8d6de,0xbb5c8a6203,0x169f935c4,0x169f989ca,0x306739b8edd0,0x5a86edb,0x60d6bcb,0x3ba213,0x3ba2ab,0x3ba2f3,0x2a0d8de,0xa83d305,0xa840bfd,0xa843309,0x1508b6203,0x26137c4,0x131062,0x150ae6243,0x4c458d,0x130b7e257,0x132f4a,0x2619bf4,0x150d86283,0x998a287,0x130dce28f,0xa877391,0x4c5595,0x9884f99,0x13129d,0x4c593d,0x1513a6303,0x12156850,0x484aa72,0x48bd584,0x241a7ec44,0x2462933c4,0x484ae62,0x242c951e2,0x9073fd8a,0x4851e0a,0x1215444a,0x483e3989ca,0x909197f4,0x484ba0d,0x5a96ee3,0x60e6bd3,0x57ae21b,0xb68dade,0x2da3db05,0x2da43b09,0x5b4906213,0xb2949e0,0x2ca85799,0x2ca8879d,0x2ca8a73d,0x60ee747d8a,0x5aa6eeb,0x60f6bdb,0x242223,0x2422bb,0x2422db,0x2422fb,0x242323,0x17778dcde,0x5dde44309,0xb499ff4,0x169c90d,0x5a6695,0xb4b431f,0x849238f39,0x8520efd0,0x429a850,0x423eb8f3d0,0x211fde950,0x210a8fdf2,0x10866a72,0x2166903f2,0x426086e1ff,0x108748be207,0x426890e217,0x42c1584,0x852141e0,0x429ad60,0x10b35062,0x4260aee247,0x421d458d,0x10a4e0a,0x10867a0d,0x2130a229f,0x421d5595,0x1087529d,0x84a67593d,0x10950e8a73d,0x85aaba2e7,0x1094cfa2307,0x42694be317,0x6106be3]
def lit16 : Array Nat := #[0x57ce32b,0x261e3f61d,0x261efdc1d,0x261f7fa1d,0x130ffe3d71d,0x26235c81e1f7,0x1312ce42f79,0x13130e43779,0x13133e43f79,0x1313df3a207,0x26283c8be207,0x4c44bfc23f,0x1313de72287,0x1313dea22e7,0x6116beb,0x57de343,0x308f01982,0x5ab6ef3,0x6126bf3,0x57ee34b,0xafdee,0xafdfc,0xb57ec48,0xbbdcc2637b,0x612e617982,0x184b995e842,0x184b9c9c052,0x5ac6efb,0x6136bfb,0xafff8,0x57fe423,0x464b42,0x464c4e,0x119f88,0x464152,0x46424a,0x5dfe68b81,0x177f9d8ee,0x177fa0efc,0x17505982,0x5d426842,0x5d4f6b4e,0x5d4f4052,0x5ad6f03,0x6146c03,0x580e42b,0xb5bea42,0xb5bcd48,0xb5bce62,0x17839daee,0x17839e6f8,0x5e0e8738d,0x614e627982,0xc29d04c4e,0x5ae6f0b,0x6156c0b,0x2da363,0x2da3a3,0x16d29,0x16d99,0x2b137c2,0x2b153c8,0x2b167ec,0xac5bf21,0x178c5637b,0x178cd6383,0x15ae4a,0xbc69b81,0x15b062,0x56c925,0x178e763b3,0x2f1dcee,0x2f1e8f8,0x15b75c,0xbc7c385,0x15b97a,0x2f212fc,0xbc87b8d,0x158370,0x561191,0x1793a6453,0x8862f982,0x112e6842,0x221a7e942,0x11304b42,0x11326a42,0x22213ec48,0x440df88,0x11044d48,0x221cfc052,0x11374152,0x2272989d2,0x1103424a,0x11046d4a,0x22253ef74,0x11174e62,0x11034f54,0x11047354,0x1117505c,0x445d5195,0x5af6f13,0x6166c13,0x582e3db,0x582e43b,0x582e483,0x2c139c2,0x2c155c8,0x2c169ec,0xb05c721,0x160bbe367,0xc06a381,0x163162,0x180df63a3,0x163454,0x301deee,0x301eaf8,0x16115c,0x2c1f3fa,0xc07eb29,0x30214fc,0xb085789,0x161270,0x18118640b,0xc097399,0x1813b6453,0x1813f645b,0x8c637982,0x231a9e942]
def lit17 : Array Nat := #[0x11b14b42,0x231bbea42,0x11b46b4e,0x11914c4e,0x463e7945ce,0x4649f88,0x11bb4d48,0x11914152,0x1192424a,0x11bb6d4a,0x23255ef74,0x11bb7354,0x11bf505c,0x8ca5f1191,0x46fd5195,0x5b06f1b,0x6176c1b,0xc8373,0xc83e3,0xc841b,0xc8443,0xc846b,0xc847b,0xc848b,0xc84a3,0x2d13bc2,0x2d157c8,0x2d19fca,0x2d1b5e2,0x168e0e3a7,0x16b554,0x341e0ee,0x16b676,0x16b85c,0xd07d385,0xd07f329,0x34216fc,0x169370,0x1a119640b,0x1a12b642b,0xd097b99,0xb42a477,0x2d64487,0x8063f982,0x201abe942,0x201b5cb42,0x10356b4e,0x206c941ce,0x10384c4e,0x403eb945ce,0x403fb947ce,0x40407949ce,0x103a6c48,0x404df88,0x103c4d48,0x207a953c8,0x81f256f7d,0x80aa5777d,0x80b257f7d,0x2030965ec,0x2032967ec,0x2034969ec,0x802a5bf21,0x40c8bbe367,0x10354052,0x206c985d2,0x10384152,0x2074995ca,0x1013424a,0x103c6d4a,0x103d6e4a,0x4047799dca,0x103e6f74,0x202a9a7f4,0x202c9a9f4,0x10184e62,0x10197062,0x101a7162,0x4015c925,0x10150e6ef25,0x20749c9d4,0x10134f54,0x103c7354,0x207a9cfd4,0x2023bf454,0x207c9dbf6,0x202a9ddf6,0x202c9dff6,0x1018505c,0x1019775c,0x101a515c,0x1005797a,0x40c8fde3d7,0x80aa84f89,0x80b285789,0x10194370,0x101a5270,0x40c918e40f,0x40615195,0x40c92ee437,0x40155d9d,0x80a87fd9d,0x40c93fe45f,0x5b16f23,0x6186c23,0x2e23eb,0x2e244b,0x2e2493,0x2e24ab,0x2816dec,0xa05d721,0x28191d2,0x281a1ca,0x281b7e2,0xa06f725,0x140e1e3a7,0x1a8e363ab,0x281d5d4,0x351eef8,0x281efdc,0xd47db85,0x281f7fa,0xd47fb29,0x1a90263db,0x1a90363e3,0xd48938d,0x28225f0,0xa08b791]
def lit18 : Array Nat := #[0x1391a640b,0x1d5bdf9,0x1391e6413,0x13920641b,0x1392c642b,0x139306433,0x13933643b,0x139356443,0x1393d6453,0xeaac457,0x13941645b,0x139456463,0x13947646b,0x7554de477,0x1395b6483,0x1395e648b,0x20191c67d,0x100d6e4c77d,0x806f7117d,0x100f1e50741,0x102a5a41,0x102d7641,0x807ff8d41,0x10005c81,0x100b6681,0x40bd9581,0x80ba577dd,0x806257fdd,0x405b8e1,0x1020a1e1,0x2000bc387,0x80ba69fe5,0x80626a7e5,0x101615e9,0x102019e9,0x40011ded,0x402d21ed,0x80ba777f1,0x806277ff1,0x10165185,0x10202585,0x40395585,0x801b723d7,0x100c50ae3f7,0x4082cf5,0x100e7ef5,0x400d59f9,0x101609fd,0x4039c1fd,0x2029bd29e42f,0x100352ee437,0x5b26f2b,0x6196c2b,0x585e563,0x2d97a86,0x2d9778c,0x5e5e76345,0x5e5e83b91,0xc33c75346,0x5b36f33,0x61a6c33,0x2c3799,0x2d9fe86,0x2d9ff0c,0x5e6e79b89,0x5e6e87349,0xc35c85346,0x5b46f3b,0x61b6c3b,0x39a51b,0x1cd9d,0x39a59b,0x3719bcc,0x188d364c3,0x188d864cb,0x1b8664,0xdc6e711,0xc477345,0xc47a389,0x188f86513,0x1bab76,0xc484b91,0xc487b49,0x6eb1c,0x1b8a66,0x3724be8,0x1893a6593,0x16295346,0x5825a86,0x58ade86,0x58427995cc,0x162c78c,0x5829f0c,0x58b0754,0x160a4854,0x16184268,0x5b56f43,0x61c6c43,0x3a2523,0x3a257b,0x3a25db,0x2918dc6,0x2919dcc,0x120d464c3,0x120d964cb,0x291b3e4,0x120dd64d3,0xa46ef11,0x120df64db,0x148dfe4df,0x120e864fb,0x9077b45,0x907ab89,0x14ac76,0x120fd651b,0x9085391,0x9088349,0x52f9c,0x148166,0x12118654b,0x525995,0x121266563,0x9095399,0x909739d,0x1213b6593,0x148d78,0x1213f659b,0x1214b65bb]
def lit19 : Array Nat := #[0x7455a86,0x74b1e86,0x1d3e78c,0x7405f0c,0x1d014854,0x1d0d545a,0x1d0d4268,0x5b66f4b,0x61d6c4b,0x2e252b,0x2e255b,0x2e2583,0x2e25e3,0x5e9e78345,0xb6dd978,0x5b6f925c7,0x211d3d346,0x423c3985c6,0x847b7a86,0x847d7e86,0x423fb98bc6,0x8488f78c,0x10994564,0x10b14664,0x21349b3e4,0x84da6e711,0x108f4dfe4df,0x21223c754,0x21233e954,0x1099545a,0x10b1495a,0x109a555a,0x109b6b76,0x423db98d,0x42c5b1c,0x4269f9c,0x109b4a66,0x10b24166,0x423d5995,0x10994268,0x109a7068,0x109b5878,0x10b24d78,0x847a9ffa1,0x108f54be5bf,0x5b76f53,0x61e6c53,0x2ea58b,0x2ea5eb,0x2ea5fb,0x2ea603,0x28191c6,0x281a1cc,0xa06f711,0x140e2e4e7,0x128e364eb,0x281d5d4,0x142a5a,0x128fb6513,0x142d76,0x129026523,0x12903652b,0x9489349,0x14005c,0x140b66,0x1291a654b,0x1291e6553,0x12920655b,0x9496399,0x949839d,0x12933657b,0x129356583,0x505b8,0x1420a1,0x1294565a3,0x1294765ab,0x14151e5c7,0x44a9a86,0x44b5e86,0x440178c,0x442df0c,0x11174d3e4c7,0x4458564,0x4480664,0x11004754,0x110b4854,0x112f6954,0x110c4efe507,0x445945a,0x448095a,0x440db98d,0x1120b1c,0x4439f9c,0x222a3c166,0x4458268,0x110e7068,0x110352ee577,0x110354be5bf,0x5b86f5b,0x16e39f9f6,0xbd7d4a65b3,0x5b96f63,0x61f6c5b,0x58be62b,0x764ee6613,0x764f4661b,0x5e496a,0x765096653,0x179b1e,0x5e4a7c,0x1796115,0x61fec21268f,0x5ba6f6b,0x1c8ef6613,0x1c8f5661b,0x1c156a,0x1c2c7a,0x1c8fd662b,0x1c910665b,0x70f9e,0x1c017c,0xe0b266f,0x1c92e669b,0x1c93b66bb,0x703515,0x1c93f66c3,0xe09ff19,0x5bb6f73]
def lit20 : Array Nat := #[0x6206c63,0x3ca63b,0x3ca6ab,0x3ca703,0x5eef52613,0xbddcfa6623,0x5eef6262b,0x30223fe,0xc08af89,0xc08cf8d,0x180768,0x183239,0x602191,0xc04a6e7,0x180895,0x505d0985,0x5015b985,0x14327be,0x1408437e,0x14345589,0x1408118d,0x280ea468f,0x5022c35,0x14094668,0x1434928,0x5023039,0x5bc6f7b,0x6216c6b,0x58de643,0x58de71b,0x110eae60f,0x158f16613,0x110f7e61f,0x158fb6623,0x158ff662b,0x159026633,0x15903663b,0x11147e,0x44bd89,0x44c18d,0x898a677,0xad9267b,0xad9a69b,0x446135,0x1593366a3,0x89a26a7,0xacca6ab,0x44ba8,0x446939,0x446d91,0xadb26d3,0x88e26e7,0x226c6ef,0x110a95,0x98a8b460f,0x131697be,0x26372468f,0x1312ac35,0x4c76928,0x5bd6f83,0xbe1d3866b3,0x3e2a1739,0x1f1d591,0x7c552e6ef,0x6226c73,0x58ee64b,0xf498f0985,0x1eb85d35,0xf4522a6a7,0x3d29fc668,0x1e8a4895,0x3d04ea71f,0x5be6f8b,0x6236c7b,0x58fe7eb,0x7d435a,0x7d5562,0x5f1e97341,0x1f591c,0xbe3d3f67a3,0x311f912a1,0x5bf6f93,0x6246c83,0x2f274b,0x179a9,0x179b1,0x179b5,0x2f974d99,0x2a223da,0x2a22be2,0xbe5d19673b,0xa88ef9d,0x2f975941,0x5415a5,0x15075c,0x153205,0x5421ad,0x542545,0x2a687cf,0x150849,0x4c5d093d,0x4c15b93d,0x133279a,0x1308435a,0x2612a27e2,0x4cd1562,0x13081101,0x130752a1,0x1308b2a,0x1309465c,0x133491c,0x4c23005,0x1308dd45,0x5c06f9b,0x6256c8b,0x3d278b,0x3d2813,0x3d281b,0x8c86399,0x13945a,0x13af62,0x4ec101,0x1191e6743,0x4ec59d,0x8d9274b,0x1192c676b,0x46cd41,0x13986a]
def lit21 : Array Nat := #[0x11933677b,0x4ed1a5,0x4665a9,0x1193d679b,0x4eb9c,0x1194167a3,0x4e6905,0x1194567ab,0x4e6dad,0x8db27b3,0x4e7145,0x276c7cf,0x1195b67eb,0x138a49,0x8caf3b1,0x8cb23b5,0x5861093d,0x58d1b93d,0x586979a,0x2c38a27e2,0x160a1101,0x58b92a1,0x160ab2a,0x582b005,0x160add45,0x5c16fa3,0xfca2fe2,0x3f28df01,0x3f28ff9d,0xbe9d4a67bb,0xbe9d6167fb,0x5c26fab,0x6266c93,0x2fa75b,0x2fa793,0x2fa803,0x2fa823,0x5f5e86b99,0x5f5e98b41,0x170bf07f7,0x5f5eb33b5,0x170b8482f,0x80a1f79a,0x20708cf01,0x400923e757,0x80aefb2a,0x40e176a,0x202c5d86a,0x402915a5,0x400938e78f,0x2029fc65c,0x202adc75c,0x80ac7b9c,0x40e3205,0x80b4fd5ad,0x202d7d48e7b7,0x40094ae7bf,0x2005c27df,0x100a4849,0x202d1ca49,0x400961e7ff,0x400967e817,0x2004ea81f,0x5c36fb3,0x6276c9b,0x2c9f4d,0x5f6eb284b,0x2e1f210d,0xc4fc8c1e,0x5c46fbb,0x6286ca3,0x2ca7c9,0x2fbf654d,0xbefd3d6873,0x1fd6d0d,0x5f7fb288b,0x7f7655,0x7f4a11,0x31472ac09,0xc51cac1e,0x5c56fc3,0xbf1d466883,0xbf1d4a6893,0xbf1d4e689b,0x2e2fe1bd,0x5c5eea907,0x5c66fcb,0x6296cab,0x3da86b,0x3da8e3,0x3da913,0x19931684b,0xcc9bb4d,0x1994f689b,0x1995368a3,0x1995668ab,0x1996068cb,0x1996668eb,0x171b8491f,0x1f38c9e,0x3e04a5751,0x1f0a4811,0x3e04b0fc1,0x3e04b3fc5,0x3e04ea907,0x62a6cb3,0x2cb759,0xc55f4912,0x5c76fd3,0x62b6cbb,0x2cbfcd,0x2cbf65,0x2e3fb92,0x5c7eda937,0x171fec957,0xbf5d5b6973,0x5faeaf359,0xbf5d646993,0x605c4652,0x6076912,0x30256092f,0xc095ba94f,0x5c86fdb,0x96a7dd2,0x25baa937,0x4b54ee94f,0x4b552e957,0x25bc2967]
def lit22 : Array Nat := #[0x38aae34d,0x715616983,0x715656993,0x71567699b,0x5c96fe3,0x62c6cc3,0x598e98b,0x598e9bb,0x598e9cb,0xb93d59e96f,0xbf9d68699b,0x3f29ffce1,0xfca9f2de1,0xfcab719e1,0x1f959e9f7e1,0x3f2bbd3fe92f,0x3f2c5d41e92f,0x7e59ba89ea,0x7e5a3a8bea,0x7e5a7a8dea,0xfc6aa5769,0x3f2c7d4ee94f,0x3f2d3d52e957,0xfc6bd2967,0x1f8d561e987,0xfc6b8299f,0x1f8d56ae9af,0x5ca6feb,0x5caea8f2d,0x2fefbde5,0x5cb6ff3,0x2ff7ede5,0xbfdd666a23,0x5cbe6aa57,0x5cc6ffb,0xbffd5f6a63,0x5ccf82a8f,0x5cd7003,0x62d6ccb,0x599ea7b,0x599eab3,0xa0abae4,0x283daa63,0x505626a6b,0x505666a83,0xb9bd69ea97,0x2e6f35e9,0x62de6b82a8f,0xc5bcd56aeaa7,0x62e6cd3,0x2cd7ed,0x62ee6b82adf,0x283f,0x2923,0x2847,0x2877,0x24b3,0x2ad3,0x294b,0x21df,0x2b53,0x2b63,0x292b,0x2b5b,0x2b27,0x20640f3484,0x8cfea8dbd80a1e8c3dd,0x80542d4a02551ad1eb0c1f,0x9c5a0a80f913d,0x31101ba0c1d815,0x3137bd3d3a7ed4568c3dd,0x1d0e15,0x467fd2758507,0x8d3c196aa7,0x80f14442d4a01a2143d2,0x80135b524ff0d69a5b1c9,0x40a025e1a1fb,0x8012a10ab524ff0d604,0x102889c787542156a780d,0x1204698b9c0e6289fd9,0x90234c6ca30dc0e628a7,0x2005936d29cc32a5a7c7c93d,0x4e90c645a,0x100e453e63b332b7dd6e,0x203830590cd2b89c0a80fc93d,0x8cd3660a57,0x8c759848a9ada,0x230984cc1f,0x8c33660af7,0x119b4eb0b2784899bda,0x101c188d82c847138158,0xb0427,0x91a34fb1376017c,0x102278a1880834c17a0c1d2,0x202ce0c4a70909d3817c3d,0x4018e05f14d6b0fb245a,0x2820a217612d,0xa082f96a32c085ea61,0x18965b56306e,0x624a50442ea83,0x312cba5ab1728832d,0x11907c9ad58c2e,0x80311b32e8520be5930bdc658,0x203c311b32e85277964c2f719,0x40f088eaa7,0x4089e188d9974293bcb26,0x80b44e3c50c46c4a708850d3c,0x5f6a45e9260dd,0x168f58a917a995d49,0x200494a4290f0d2db62d4c92c872b,0x10025e286508850887812c52,0x8110daa4041bc0ca4fce953d,0x182a93a49a15d,0x1016092865214221e1a5b696c4eb1a,0x18245daba79ed49,0x100aad218269174e6ae9e6e,0x1016294217ebc1348ba7354ca2dfa79,0x4058a508781110e2818bfe09a401,0x80e0ca11b05c0e5c4713ac9b0,0x8c7612b424cb3d,0x15bf462344c7676024a997da,0x118ec263d,0x1016fd188d131d9c20e3e550,0x11b45270a545,0x405bf462344c771a724c43c4,0x463b0e9b1a,0x2b4ca5f,0xeac1575421f7]
def lit23 : Array Nat := #[0x234cfd719b0e70,0x803669d3115c16c19b985,0x31235a9d368883b0670b939,0xbc17f,0x15908facccc860f3,0x56602e42a8c07f,0x2010132e4c64ce98dc69b4d,0xc1549ba88345,0x402024841c3988182ee,0x8040490838731021,0x8012f10a1412426c387310,0x40204e32,0x10025e20650a0921365d33821,0x102889c7881942821d484d804c,0x40a2271e20650a0875213601,0x4009788194282484db040c,0x4089e20650a092136c10,0x102889c7881942821d484d8c,0x40a2271e20650a08752136,0x100248555024847540c01,0x4009215465024844d7540c,0x200490aa3281242063d35d50,0x102889c7881942821d484,0x40a2271e20650a08752,0x80265055225dc458,0x102808e13230ec62a790c5a,0x20101204c7314d632676e,0x80404220447012d31c599358,0x405a820238440c0115,0x1016a1c20608e1107133601,0x1016a0608e13233015,0x1016a1c20608e11071336,0x1016a0818238440c15,0x1006384b3366750501,0x1016a1c8120628238441c4c,0x80b50e409031411c2240d0,0x40d5e9160610da1,0x2712940f95a,0x1016a2271e20650a1d384e0463494c15,0x101650a384e047a2517fc09250301,0x405824650a08e696da5b1e3ab2021c1a,0x1016a2271e20650a08744e234c,0x40f55be627204818a08744,0x101689c78818a08ed103005a,0x405a271e2062823b440c01,0x405a271e2062823b440c,0x101689c78818a08ed10,0x103d56f989c812062821d,0x2004bc40ca141182266cf5fb289d2,0x80b511390240ca141047c37e43fa8c843bcb8c4bc4,0x4089e20628208f90fef4c87a0c1d2,0x103d56f989c81206282,0x4c06c6f,0x8040892aa6ccb01a4ff,0x100220448a,0x1002204490,0x40088112,0x8011020d466851e67540c,0x40088106a33428f33a9f1d0,0x4008810650a,0x40088106510,0x406d3b56f6c79818390de91495a,0x1002204194,0x200440807f,0x801080771dda40d0,0x1002204,0x5648d12f18,0x804689111fc,0x100220648c,0x40088192,0x4008818c29298,0x100220630a4a,0x1008d063ac29196247c,0x100220630a58,0x4008818c29,0x1008cb8,0x1002206,0x40088,0x202889935049514f1711,0x10021326a02d90a01,0x10021326a0612d90a,0x203026504955d3af1711,0xc4b0cad18dcf17d94d,0x4008441a824a8c6e9d01,0x4008419048c,0x400841b268896578c2fee6415,0x80108364d3e912caf185f9aeee64,0x1002106412,0x80108137c8e2d98a,0x4008419032415,0x40084190324,0x100210640c,0x1002106426,0x40084190,0x101813811832,0x1014441b8112548c,0x4051951a6494f8e9af15,0x4051106e044952,0x10026d394538ce985a,0x807276392aad83a799976e,0x200831c9d8e6516f2555b641d3c88de6,0x4008418c,0x1002106,0x4051132496a09d92a11,0x100211048c,0x40084412,0x4008440c,0x1002110,0x2004218e07b8a,0x1598d6903be08b5afa6757421c5c61f761,0x100211232e,0x4008448c,0x200523ef88f2c786de7a115,0x80178fbe23cb1e1f4de7a1,0xac92910f96e,0x1002112,0x4008432e15,0xaca8880771125a0cb3ab8a,0x4008432e,0x100210c,0x40084,0xc4a8a094dca63,0x10539fc0a677d,0x2004340a67,0x2b20be25ed2,0x100218c,0x80126bee,0x40086]
def lit24 : Array Nat := #[0x2abfb177fc562ecc61355,0x103842,0x55600d,0x557f1184e6fd,0x3d2537893560e7f7,0x40e1,0x200470ad426d00c90a105f69,0x4008ea3813601,0x4008ea38136,0x809973a8a8461417cfcd3263f,0x4008ea3855,0x4008ea38,0x3d263b8579efcffe826c7d1,0x4008ec1,0x100e736,0x8011c783,0x4008e,0x6c088625fee7a7,0x6c0a2a884f444989,0xbe85021a29fb094499cfca,0x2005a1880c8d0a125378d,0xf88ca48d0aa2f,0x2004507d2031019d11a154569fb09,0x408b83064847ee2c7106429a12d4,0x2005c0aec783,0x360515541edcf524489,0xf88830eef4,0x2004fd7a9a110665320dd,0x1002aa63d10671320fd,0x24a150b298810a03418d,0x100249a11994c81084ba5cc84509,0x200553f5ea663d1066571320,0x1002aa6118467132074,0x205498ccd762309c9eb5acfba8a433,0x4740,0x20bb25,0x430617f,0x43861bf,0x222be5,0x52e5,0x14ba,0x88cec,0x192c,0xb41f7,0xb423f,0x1b8c,0x89afa,0x459e2c3,0x647d,0x1f97d,0x3f233f,0x23ff2d,0x915fc,0x48ae403,0x242b31,0x243331,0x248b91,0x93ffe,0x4e7e,0x13935,0x250795,0x10195,0x202503,0x261f99,0x4c3e50b,0x4c7e52b,0x94ff0,0x6770,0x6748,0x951c8,0x965c8,0x4b2e543,0x256b9d,0x4ae656f,0x4bc65df,0x5072,0x6972,0x694a,0x999f2,0x9a5f2,0x999ca,0x9afca,0x4d7e663,0x2693a5,0x10905,0x10d05,0x6c54,0x362733,0x276b0d,0x760d,0x740d,0x27a3ad,0xe876f,0x27c3ad,0x4fe67ef,0x36a7f7,0x505681f,0x50f684f,0x5106857,0x289b45,0x5645,0xac89f,0x5146887,0xb0887,0xb08a7,0xb8897,0xb88b7,0x51968c7,0x51d68cf,0x52ae933,0x53be933,0x295fb9,0x2967bd,0x68bd,0x38a973,0x42b9,0x2a074d,0x392953,0x8495b,0x15d4d,0x54de963,0x54fe98b,0x29a977,0x5442,0x1c151,0x29c3c1,0x2a03c5,0x111c5]
def lit25 : Array Nat := #[0x222a07,0x2a63c9,0x5ec9,0x5e5d,0xaa3de,0x735e,0x7346,0x115cd,0x566eb03,0x5616af7,0x5636b17,0x5686b3f,0x5696b3f,0x1480,0x1680,0x4a40,0x7d40,0x8dcc0,0x12dd9,0x7cd9,0x7069,0x4869,0x940fb,0x1f92,0x6552,0x6652,0x934d2,0x936d2,0x938d2,0x93ad2,0x4d64,0x940e4,0x942e4,0x944e4,0x946e4,0x1c1a,0x121a,0x950da,0x952da,0x954da,0x956da,0x958ee,0x95aee,0x95cee,0x95eee,0x960ee,0x2593ed,0x259bed,0x25bb29,0x25c329,0x25d329,0x25e3f5,0x12d6d,0x12d6d,0x7c6d,0x7075,0x7075,0x4875,0x94273,0xa8293,0x36a2b3,0x5679,0x5879,0x5c79,0x94383,0x10581,0x5481,0x163c,0x173c,0x1cbe,0x12be,0x10535,0x5435,0x1588,0x1608,0x1708,0x5648,0x2225a3,0xbc5c3,0x20a60b,0xa860b,0x36a633,0x6f72,0x158a,0x160a,0x170a,0x564a,0x51d6673,0x2a26a3,0xbc6eb,0x1594,0x1614,0x1714,0x5654,0x2227ab,0xbc7cb,0x2a3bb9,0x8c953,0x554695b,0x22a963,0x2a2853,0x1116,0xa98d6,0x5856,0xa9cd6,0x1198,0xaa4d8,0xaa6d8,0x55469e3,0x455c,0x2acb59,0x222883,0xbc8a3,0xea90bcc,0x3ab22217,0x474e7a,0x47407a,0x8e993fa,0x465e057,0x188fde3d7,0x555031,0xa79d031,0xa0ba42f,0xa09778d,0x412eb3791,0x495e0a7,0x24a72739,0x496601]
def lit26 : Array Nat := #[0x143b4c,0x28201e8,0x28209f2,0x20cf1d79,0x3020ef,0x122a52,0x15aa42,0x2147aa0,0xf4157,0x21057f4,0x2aa177,0x48da2,0x12221d,0x160862,0x162265,0x12a2,0x464a62,0xb4187,0x10ab60,0xfc19f,0x1784b1,0xd81c7,0x6d6415,0x6d426a,0x87fc231,0x495e227,0x1c0c45,0x302267,0x2b0429f,0xf42bf,0x4ab9,0xfc2ff,0xd8327,0x100346,0x100446,0x101046,0x103946,0x201d7c6,0x4058c,0x10114c,0x103b4c,0x10124e,0x103d4e,0x10215c,0x10225c,0x103e5c,0x101368,0x20201e8,0x8080f35,0x20209f2,0x119fd451f,0x11a3f854f,0x105226,0x414066,0x417679,0x4142d5,0x20b3a58f,0x11ab9459f,0x4b607d,0x12d69d9,0x96dc5ef,0x11b7885ff,0x302377,0x857a69f,0x3c23af,0x8edd07c,0x48912,0x101912,0x15d912,0x1da415,0x64151d,0x560a4,0xc93a78f,0x705a85,0x125fdc1,0x10982a,0x14d0969,0xdc7ff09,0x140b883df,0xf43e7,0x10b174,0x38b3a867,0x943ff51,0xe4dc8d7,0x2aa41f,0x48536,0x12141d,0x160854,0x161465,0x1294,0x464a54,0x645461,0xb442f,0x108c60,0x4c666e,0x88b243f,0xfc447,0x547e46f,0x178471,0xd848f,0x118374,0x8c1a85f,0x8c1a86f,0x544446,0x63463d,0xa29c63d,0x195316,0x298f316,0xa65cce9,0x988a9bf,0x123c4e,0x577c4e,0x46524e,0x9ca4ff5,0x485c89,0x1aa8,0x4a684d,0x1eb2,0x505e647,0x125ff866f,0x483975,0x583975,0x1013975,0x3c24ef,0x93fd07c,0x1212cd,0x1582cd,0x943ca49]
def lit27 : Array Nat := #[0x24bfa517,0xf452f,0x2114df4,0x9453f51,0x745a8d,0x3a24a8b7,0x110aae8f7,0x2aa55f,0x48da6,0x121626,0x12a6,0x646661,0x5a79,0x1802d5,0x88b257f,0xfc587,0x17847d,0x6cd9,0x1eb2,0x4a39,0x5add,0xd8707,0x10d0b4,0x444a51,0x222c2897,0x4f5a8d,0x155e5,0x48d92,0x12121d,0x148858,0x1292,0x521929,0x645261,0x5a15,0x24a2a967,0x56802,0x655669,0x15ae99,0x7a4459,0x7e45,0x2aa7f9,0xacbea,0x5ea84,0x6c4d,0x42834,0x1d266e,0x88b2857,0xfc85f,0x5e13c,0xd88cf,0x1688,0x123629,0x12163ea77,0x161944,0x1255d,0x180a,0x2f2d1ca,0x16919,0xdca0f,0x149ba8bc4,0x547e93f,0xdca6f,0xa55d944,0x554e95f,0x4211e,0x6c95,0x5e10a,0x5a11e,0xb37d0,0x1007c03f0,0x28405c6,0x28407cc,0x28409ce,0x2840bdc,0x2840de8,0xa103f35,0x2c40fe2,0x2d17b1,0x142872,0x406862,0x42a1ad,0x5d7e343,0x380d04f,0x5d8e34b,0x3819057,0x5d9e353,0x38417ce,0x5dae35b,0x5dbe363,0x3841be8,0x5dce36b,0x5dde373,0x5aae31f,0x2217a571,0x1c2972,0x101a5b9,0x20423c6,0x20425cc,0x5dfe3f3,0x20427ce,0x20429dc,0x2042be8,0x37b0afdd,0x810b735,0x2c290b7,0x2d8771,0x40e32,0x4b787d,0x1e2a09,0x1c9e3c,0x101538,0x10b831,0x257045f,0xaec31d4,0xb65ce,0x5e5e533,0xc33c611,0xb67dc,0x5e6e53b,0xc35c63d,0xb69e6,0x5b4641,0x5b524e,0x5c856d,0x121b66,0x2daf35,0x18739c7af,0xc39dc89]
def lit28 : Array Nat := #[0x1873f4567,0x9d3cf70,0x443de1,0x27b027b7,0x4f4c4e7d7,0x4f4c5e7f7,0x4f4dfe4df,0x4f4fde51f,0x27bd254f,0x4f53ce567,0x27b1a59f,0x4f54be5bf,0x5b7e647,0x61ee7bf81,0xc3dcfbe627,0x187bbc567,0x4561fe68f,0x5bbe6ff,0x266ff9e9,0x53cff268f,0x2dbf269f,0x31bf26c7,0x1887bc68f,0xacde22e6ff,0x622e71f,0x13b3f511f,0x5bfe7ef,0xc873fe9,0x64256d,0x64a58d,0x1914be7c7,0x5f3e80b,0x17a25e767,0x5c2e82f,0x13abf891f,0x13c7f89c7,0x13dbf8a47,0x9effced,0x155ff87df,0x1f0fdeb37,0x1f161e7ff,0x2817f16,0xf881f,0xc6c4fce,0x5f7e9eb,0x5c5e907,0x5c6e91f,0x3da897fd,0x3fab37e9,0x7f561e8d7,0xadfa8f7,0x3fa907,0x1ea2aea87,0xb8fde,0x3ea993,0x2aa2aa6f,0xaaf4a8f,0x554a8d,0xaaa97ca,0x5c8e9f7,0x5c8ea77,0x22a32a7f,0xf432a9f,0x53ce32ab7,0x53eeacf19,0x2331aaef,0x46541eb17,0x78ed19,0x54ee32b1f,0x557e96719,0x530eb0f19,0x562919,0x2329af,0x2e5fed,0x5cdeabf,0x18b7aa3d6,0x62deaa7,0x252d177,0x24010974d0d1d,0x726b4a7c4706de7,0x4803d774c7ef9ae4c2c25dacf5a437,0x120055f53b1b498cf7515853598fdf35c98525ad,0x11afb064292e287de65c,0x810a65358a,0x235f03d58852532987dd6,0x12006bd5831fbf0a4a0871d,0x121a3b1a2b0612d10079e65c,0xd4d10079d25336dab3351f9,0x2454bdc2d3bac12d10079d6,0x4801a7ac,0x9002a8ecf858a8d4c,0x120055787863b3e162a,0x120069e60d4c1d,0x486bc6b4a6c7260fe383,0x9072d684b01423e2a35a6c799,0x4801a7894d4c80a11f151ad,0x9072d16917e15eb0bb111fc1fdc52,0x4801a2580a11f15199,0x4801a7983531c,0x10b74777d400a7eb,0x9152f70eeb04ad302cd67,0x120069e60d4c,0x483969e3fbc27c547769db,0x29e703bbc427,0x4801a798,0x120069e,0x120068554,0x4801a15,0x4801a,0x240040f1d,0x142a61494d,0x120060c49c,0x14139aa6015814a,0x48018312,0x4801831c,0x48018d0c,0x9006866711,0x108e641e1b089b,0x100860c,0x1200612,0x5059649b34e,0x48018,0x1200,0x121439,0x12147925,0x48314,0x4831239,0x48312]
def lit29 : Array Nat := #[0x120c1d,0x120c,0x1214,0x4839,0x48,0x409285243c1b821bd2d46187efe,0x2048204920d0dc10deac83dca,0x406992842490f06e086f56,0x101a6410249841a19e21,0x1004092b90686d2c81c2b21198e,0x2034c820495c2a834369640e1592e88933e6,0x685abd80f9d5c48e6200f,0x403241024ae61068679c,0x103aa8461b90b205814a,0x401024ae406d2c8166d119b04e,0x81208125720369640b02ab6c466,0x3208125720369640b0280adb11,0x403141024ae61069e,0x40eaa1186e4200558a,0x80628230dcc209eb,0x403141024ae610,0x206cc23444323057594d,0x40112d985a18ab2221505c890de6,0x4010249a18a89b2221,0x1ea00fd9c277,0x3d0495d04cb3a2b03bd0fdda943ce,0x8065412572a8ce448c38264d,0x100ca824ae1d5519c28462826,0x40eaa0921dd328204e,0x401abec54459f0135,0x8065420495cc0e935da19c,0x10040926860521,0x100ca8249e4547555680a,0x6a765a0b5513908ca1efba27df59c1,0x56f997648769bb,0x353b3432c0b0188ed544eb33211943df7ed10f5b29d1f4,0x403141024ae61a,0x403171d1f8ab5c9888b666f3ab87ac6,0x2019204357609afaa62e302785be8a20fe713ba966dc,0x4e4ca82791599813c1bc0564799d1ca,0x4c5c7e513829d1cde66e72a1accc8b61eb1b4,0x100c504092b98,0x2018a0d5e19ea5f,0x100441c8976437,0x3c4d4b339ab0f357d,0x40695040926104ac9ee1019a,0x3e0d638809fdc9779baa8cba5,0x101a5410249841d0acb8406,0x3e18b892ef3755196ecfa5,0x4069504092610742b2e10,0x4031410249c,0x81504920821d60598a,0xad82a27813fcca6a43bbd7d,0x1390902680f3d192ecceecbaa6a3c3,0x40e941024984158150,0x100c504092,0x1024a1a1750f0e212d18456743b9,0x8023f19f86d92334aa40c9ff8a00f,0x1024a1a1c5d43c0d3ae2d1a44456a2f,0x40290d958848e533,0x1024102a1c5d40eb8b4691,0x2ba33f0d3accd27fe0723e5a5,0x1024102a1c5d40eb8b46,0x405100d3899ef9f,0x434e8d,0x20488787168c08721b9,0x10100d41451cb821e470,0x1004a323907560,0x1024102a3271750386,0x405040a8c9c5d40e,0x144780934cc5c446e73b51,0x1447e4a01a81b01585a35c9a662e223737d8e9c6,0x111f934cf6e623a3b37d,0x1014102a3271750,0xb84292893,0x20505314ad930a7e74c4a668670d,0x20094388b14ad984d3a6c731,0x80a05b14eb160b33b0c785,0x2004514c47431ce4673bc50d,0x202816c514bac4760a2b33aba7,0x20282054388aeb14ad9828cd4aa0b9d,0x5e6c51994164436d4c3befda,0x80a08150e22bac52a89718b66,0x202816c62370a29758924ec1460419e2479d65,0x4050206388ff6311b851488add62493b051819d,0x405040a8704568aeb14aa25c62d,0x128e8d,0x320543cc47225cfee62e3037b9,0x100c50409c,0x1014a1649190f3e,0x80b06994ca,0x8012c8a81a6c3702dc5,0x2054b24a072365,0x1014102a1605190,0x6a9287959246b9,0x2004b02d9b24ffc0e4d583c37c67eb2f9765,0x8062816cf26235ac1d26bec93ff038a,0xf0b4cfa43b19,0x1a9e16b117670e94779b1e6c185,0x1002e1605b117670395b72b0df65,0x6a425b14e46537,0x1e3156661f7c17ded,0x4031410218e,0x100c504086,0x1eaa49c199614d,0x192879493181bab6cfde3d3b9,0x40314102,0x4409ca97950,0x40e8409d3218ab9613a47966,0x103aa8409d3218af984e91e5,0x20096147294e06d76f98be6,0x40e941025cd3218af8e,0x203d100acdaec33b4d,0xf0300e6943e659b5d8676fa9872d,0x102410274c8a7818af807966,0x102a102727be014d,0x2050e4f711142bf224c060762d,0x40a12a3953f4cb818a1511f80605b76,0x40e941025cd32e06285447e,0xc489ad9ce88321,0x400989c0e51795df6,0x801312f4581ca2f4d,0x9c849f1c744d702736a61f6,0x400929897a218f8f8589ca2f,0x40a898ef5895dcbde69f,0x102a26384b85312f443147c7c2c4e,0x102a263c4bd10ae01e3b1014d,0x2004c49423816bc05b76]
def lit30 : Array Nat := #[0x100479850b46,0x5068d8f9ea5f,0x80f31229af9f0b84a,0x282502f577d,0xa79d8a1e76421de9490e7f108647a6333,0x203cc50a3cec33e7c2,0x5058a361af665c7cb8a,0x2c26a1e43bcd6e0568d86f57650d,0x282c268d7b328790ef39fa8dc0ad1b0deae5af65,0x4011e614,0x10043981dc991586,0x159dcf2a99f,0x1018ea1605a4d735b7e437,0x6019752885dbf2aba433,0x10185ba19758529a4d73485dbeee795,0x203142c13d045bb509f3de4a,0x72422df9e74f1,0x203142c13d045bb7d427cf79,0x101058a1609e822dda4,0x181a4eb7484b08466,0x2030b74330aedf356981cda92195,0x100441616e8219113e3fc8a3,0x203cc50b4684f9f3f7aa0ca,0x4011e602,0x282c507a3e9d8a,0xc0b46c4accec622d90e8f3b9188da287bcbd5f0add5,0x60a168ddd892d9277285311b450f79,0xc0f50b4684eec4f8eda135cb64,0xc142d1a13131433fc76d26,0x181e6285a34277627c76,0x424f466678535,0x1004798,0x802bc110e76c112a6,0x100e4115e08873b621037550844a,0x100e3bda08af0ca6a4439d8ac420ff037837a8727df21542,0x28addf71f204fd2d11702945b0a7ab11,0x80f1bed0f187a482be2d399ac2f4,0x101e356efb8a1e409d87a466b45c22ee12a42d,0x51505bbe879027e9688b814a11,0x407b8359d6efb8a1e409d87a466b45c22ee12b0742d,0x27af4c9bed0f0ac13d1ac2f41c3a23fd7e,0x40785466b45c22e2b074,0x203c2a335a2e1b9c8b8a,0x4011e188,0x27ae2dcfb10f21dfe3426bd5c97e482,0xa0a1e43bda4d7ab92dc0a6c311,0x1004786,0x4e414227f03761093f7c68f4c87e202,0x10047ae,0x4011e,0x211da288db480f3,0x241d167c14464d529fc54fed6aa,0x10042026149901d,0x1004202614990,0x20184459c64d9bb595e4e73b9d,0x40308098193629bb79595e4e73b,0x80610130326a94e29a16b7b78e535,0x401080981a6,0x1004202606,0x90112e9167e8b64,0x40108098,0x1308085463aca1192b993ed01d,0x8061010a8df1d65095cd0,0x48e9096577,0x10d3884a31,0x100c202151be3ac37395cd0,0x9e98759a30aa8eccaa1,0x27a6041bf1cb360e1f4373a82d8557d4a,0x4010808690e,0x201016c9352da81b44ba106f1d,0x8040403b1ca4d4b694dc91e81b44b88ad0,0x201010c03b1cb8503a906d1d,0x102d74c1260ae22f,0x205ac07fd5240e600f,0x100c202b50153639d2a41b716a52,0x101c311d9a13f0,0x400db5481b8520426284f,0x13d2acd1080b90964ca509643361a1,0x40308086b5f8054d8e5c2acd10,0x90155dab031d,0x401080ad7e0139281e95267fb5252,0x140dbe8f4d61ef27,0x10042021a450ab34,0x8020402e70d6454305b88bd2,0x5c4809c311d,0x80e2170d64638a8407d097423ff49,0x80e24043240c07868caf902dd54c7150,0x4010808691429a,0x8060c0257ebdbdb52,0x40e3f7150a1f07fe69f,0x100201e3f4ccf8a0b77bf9abd0,0x10042021a450a,0x201010df00ec72e2c0db546a1d,0x401080869144aa,0x10042021a4512,0x407119c4d318189fbe577,0x40108086914,0x10042021a4,0x13d2029aa29467b2b9ffa1d,0x3314d9d205331991,0x27b314d9d164d029987ecaa1,0x9e841b31c8ca6c11e94392c9d6a074b29987eca,0x13d3020d98e465363283dc44ee9654392c9831e56b5450,0x8061010d31c8ca6c6507b889f3cee964e4b260c7892,0x100420218e,0x40991519e0f7793efbf7c0509e0c720f9ca67d0,0x204c5284fa9c191,0x4099d4a514840509e41f393bdac3ca,0x1004202192,0x100348626b3a4a06d606723e3,0x40108086,0xc04042ab1c887811d,0x4c093acd0e7e320bf490,0xc02ab1c7efb2af86541703dac0f,0x8061010a849d6221e4,0x201012dd1a6eccd98a4a675a807eca,0x100808556373f469bb3366294a56b50,0x60305568125,0x80404b1a6ec98a4a91,0x201012c69b35753f7d99b314d6a40ca,0x100c2021558dce71fbeccd992,0x4010808e,0x18101e42c023366884b1d9aec89a6c81e653,0x182a443f4b335d1ffbb7fc,0x180c71202098d0192a,0x10080949,0x22a63c1d3e6,0xc09df7120259998ae995f0]
def lit31 : Array Nat := #[0x2005d2ccd778fdc9f71470688705be8f28ffd0,0x98b0f6f147fe823,0x1004202,0x100420639449,0x201970c9d755894763971d5658,0x980a1b92ab45142c9541e0bb,0x265c0a1aab838b2d08909450b25,0x265c0a1a8a938b22254305b88bd0,0x983a9150c45f629bf,0x265c0a1a724e5cacb42242503,0x27a93732e0d55c1c5968d48494a,0x4f526e65c1aaaa2b2d1a92933cb3e0bb81,0x3764a2b2cad0887ec0c633b,0x1004206394,0x4010818e,0x400171143f6ecf,0x8060d93680ec92288eca,0x4012e1a20151252,0x4010819449,0x1d5050d43cb10f1b49a1da,0x40108194,0x1004206,0x4430809b145813c33d4,0x6032c56487455a5a,0x3018b242a077,0x6010cbac563921d55c8a,0x38224e48b396b4d8f79,0xe14a893922cebaaeb2d717b443b,0x301963852e48939185d575b8bda,0x2008460aa883a5d18,0x27a9df15311943cffe7db,0x401083921d,0x70f5c1039e83b3,0x383524ff98a483e9bf,0x60c1a927fcc857a5,0x40108392,0x13225f783678e1cd86529bf,0x312b3e8f6cd9e6df21,0x180cba2567d7584bf057c9b3ea,0x100420e,0x40108,0x88650a5b38a,0x26648db60768154c225c65464,0x40106530382a98e11951,0x1326520627721614a6373,0x40106530382a98e1,0x40106530382a98,0x4c25084efd5afc9bf,0x261293ec48e4af,0x2650326e04a158277f864ffe573,0x100419448e0aa,0x1004194382ca4,0x40106512382,0x10041943ae624,0x66435c05fa6,0xca961eec96595a114df8cee2,0x981ae244b702acb2b422429bf,0x4c2cf92a83db49f6ecf,0x14f3983a1a59f9525267e4d08a83e2,0x100419448e,0x1581fca21544ff,0x40c951e535240d8095dfe0aa,0x40106512,0x6f4c4e,0x40106502aa2,0x14f3b862567,0x100c19c4dbd31cb9465416cc745,0x1004194094621e767,0x8020ca7ebe95f2f6f49,0x8020ca04a310f,0xf0c6f,0xeac4c57,0x100419445,0x1d5a3c263878f44a,0x1004194,0x40106,0x30277cc99a12d950e9d344da67ca,0x1804326680949154,0x180c29be4b49c252582bd118aa,0x44328090a2c8e,0x401120a2,0x60912b3aeb4bea,0x1004482,0x300865012b449d1433fc6a,0x1804328496bac4ec8a,0x100449c81,0x30194b82dbb9224e475698,0x603326951705a3776272449c8587797527f943da,0x100449c,0x6010ca5c16ddc91264b227ada,0x40112,0x110c4078ee4953e9424c54,0x4012a,0x1835688ae466f795d5f4a5df9367b9d2cce03e827,0x3019404ad1717232037bcaeafa52efc9b3dc,0x40138fd85bb094abf49,0x100488245,0x3019404ad1b1717232037bca767d97603e7ef29c,0x1004882,0x2219418adc5c6332be4e,0xc065012b45c6ebabe948caf936780ae81edcb9,0x100489c,0x40122,0x1004,0x1e9059d0d98a,0x1021417c8779f7c343ee41be30,0x200c829df3119f7c2,0x13d7870fa223ee50f225ec3ea7a3585953381befe,0x4f467870fa223e16e74538f3a87912f61f53e3dc7a3585a35f82a66a70,0x401927aa20a,0x1f205f3f6a4ff,0x100649ea88,0x10068927aa,0x101e0a44a40dec9e7dc,0x203cc34f0942ddbeb0795,0x10147b20a44a,0x406d112bb923e430f8a1d0,0x101489ec82,0x2064d3e078da,0x40c814a85356943c2299f1f0,0x8093d902949df,0x80f640a51cdf4,0x4019b5e2b65a5cd5,0x551e715b266770c76c2d37b9,0x8031c820a56cb4b887912f613eb9e7f0,0x10066d49e052b65a5c,0xa082ecc01ce7f15f0dad35,0x467814ad9e18039cff0d5]
def lit32 : Array Nat := #[0x8884e82199db766c,0x408161aa4429a4d4f6042,0x8884e82199db436c,0x81024563586c2a44,0x2020911437d4756c,0x7c4ecd6229dc913661b,0x1f1a08a73050a627d1,0x10123a8888a6357982c8dc72b0aa5b,0x20245ba20e6b045114e914cb270df9946042,0x810250cf58b70d105c,0x100ac736e8af08e8295de8,0x100c1b43894c4a22c91,0x40306c34412880ac,0x291981c54d9492a3b5246c168,0x1008938479e0a8ab0fc9,0x101238a4029255161561f0c799,0x40812306c0e252880b291,0x2040919a1c5284059226e2624,0x10122dd104a9880b28a1bec40910e76a,0x4081230b74412880b2898,0x40812306c104a202,0xa4fc6e91ffa8bd1a8b7,0x6018a41ecba,0x40812316188,0x1012330d0ee951656d0ac,0x148e2a65d3d0b2aa56499,0x2a8f48cc0e2a65d3d0b2a81476564,0xaa3d230b703894a9974f6042caa,0x584e2a665814e9d110d7c758,0x4081230b70d0e252974f42,0x3a14daf44dec,0x12d29ecaa,0x102048c586,0x1015780ac6a10e,0x8ac69459f214001e0a3,0x8ac6942069a967ef4850fd25,0x1016085634a1314c561a6aa03,0x202a86a1137ae8f,0x8ac695622069aa17a43facf725,0x202c2b1a558898a62b0d3542c,0x1016e2a10d7225,0x1016e2c6a110,0x80b09b2667d1b6c,0x405b8b1a9a44,0x403054a315101d05d9,0x27b71598741787768,0x4008a51390707a27d6970c799,0x20187b70854a3901d05e1581b83ec,0x809481147210baa8b32b0f,0x2025204529ad44e422cf0ae0fd54599,0x80919c481547189ca88251c758,0x99c60709bc2530e87f,0x12b1f0160a01a4fb99,0x1012338902a8e25313953048,0x20246701547139cf58,0x4048c0ba70513995b6c,0x40812316,0x7c404a165a3cb5d6b7b65e29dcda322399b8d8,0x4001281942c6,0x400153a59a84202,0x16101284411526425,0x4050a10e507a4357bb7e8,0x545954ba20c439b0726f7f3c7a4dde7eba7,0x8002a2c9421ca0f591320e4cd5e78f55,0x10007154e966a108b24,0x407828440c76e8f55,0x100c01a8422c,0x4449b8e3cd9e973585a70e18ea37,0x4080c01108,0x2000a8b22cf3539f94b9891c2,0x20349cfca60c7261e3,0x4053e52e701f71,0x4080c016912c,0x10203005a44,0x587a59e9c0ea144f901c8,0x102048c,0x2a8f1a5979da776639506,0x80f67594e22,0x200d2da56,0x40812,0x1020,0x101c,0x1004188,0x40106,0x1004590cd,0x401099678fc1,0x2062ac1e340d7f0c7,0x1004590,0x40116,0x1004,0x40190,0x1006,0x803a32353,0x101019,0x1010,0x40,0x74,0x72,0x2977,0x2cb7,0x29ff,0x29d3,0x3153,0x48112465364,0x68112485bfe3f7e5,0x4813c19,0x90276a4ae940fe210af4e,0x2409da931226f5d4d68856,0x118813c,0x46204,0x94edf3484f,0x253b13fca27f08fee5a,0x94ecea4ffebeb9fdf521,0x91b30ea4ffe867e513f847f5a1fb,0x907cfd947d09751dbf433f,0x4a4c7276e579b96be,0xe489dde40c6343,0xd1118e4bcf4587b9f847e537,0x90627cfd94457be84ba8edfa,0x48313e7eca22bdf4209,0x30b753d512eeb5ad8f,0x253b74c3cfd5b721f3,0x94eca72f5ea89761d5e7e,0x118819f1f42,0x462067c7d,0x12065376530b599a,0x2426ed8224ed668b3ca818c2,0xc09d6dad5e]
def lit33 : Array Nat := #[0x462067c,0xa2cc74f68142d1,0x587c629d8139c3250ea4a1d3da,0x1226ea14142d1,0x118819,0x2aa81d1261b68a,0x1188,0xb2b4e2cdee,0x4669c89,0x4669c,0x5ab815bfe14c74f45,0xc4427,0xd017f,0x13d68ab98,0x119a91,0x466837a,0x16ad434c19,0x119ab8261,0x119ab82,0x466ae,0x59622cb8e5c0c601761,0x595a2a22cb95dd8,0x33a1a50f,0x119a,0x11ad5c,0x46b9809,0xbc01b,0xc8433,0x7809,0x34a857,0x285fa5,0x1a9ad,0x222aa7,0x222573,0x269b11,0x2226c3,0x2723a5,0x10911,0x2227c3,0x2adba5,0x1a511,0x111a9,0x2afba9,0x5e5471,0xa862f71,0xa8e264f,0xc0bc3b7,0x15a25e,0x56e1e,0xeebc3cf,0xacbc3d7,0x14038f5de,0x14138f9de,0x903c3ee8e7,0x485e1ff,0x490e217,0x3f22a217,0x929d66e21f,0x98567,0x56a1,0x10d05,0x498e68f,0x1a1c1,0x342a7f,0x602e38771,0x8fdc3ef01f,0x5c474f037,0x340f9de,0x1a083e1f7,0x34481ff,0x4acf0df,0x95cf6,0x61fe68f,0x4d36f6f,0x9afd4ff117,0x212f8f,0x212f97,0xaa1dc,0x12911,0x5ffeafb,0x2dab03,0x12da1,0x13d05d9d115,0x46b98,0x11ae,0x119c,0x8caf7,0x46,0x29af,0x109,0x2cbf,0x1d5,0x27c3,0x315b,0xf6a4fcaa26f2119744442d26fd342,0xf9730cc7,0xf973011c9ce,0x950fd601ffade74d35,0x1f2e602,0x9fcde1f19b5cdbe397,0x7cb98,0xf971ebc265,0x1ed49f8221197444aa429acc7,0xf971ebc2,0x3e203de91,0x16111e3f9c05f94dae807,0xaa8c4f915e1af18ed0,0x172e,0x1f1811,0x5c602,0x1718,0x170291,0x214477f29,0xb81087eb,0x5c084,0x170229,0x1702,0x5c91,0x1710,0xb82213da,0x2e08997,0xbc21a7cd4e4c7,0x1704,0x5c,0x2a8b,0x1ad,0x22cb,0x17d]
def lit34 : Array Nat := #[0x119,0x13d,0x131,0x66,0x109,0x115,0x10117235,0x42034,0x108041,0x495c220555da90,0x1112,0x42018,0x170744,0x1080,0x62e8a7cb124e91a01,0x139af8a,0x1196,0x1098,0x4621,0x42,0x68,0x5e,0x44,0x70,0x6e,0x76,0x105,0x56,0x169,0x4030e50,0x444352,0x1014,0x4065,0x40,0x48,0x159,0x161,0x4a,0x171,0x151,0x4c,0x54,0x78,0x12d,0x14d,0x16d,0x1]
def litRead (i : Nat) := ((if i < 2176 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then lit0 else lit1) else (if i < 384 then lit2 else lit3)) else (if i < 768 then (if i < 640 then lit4 else lit5) else (if i < 896 then lit6 else lit7))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then lit8 else lit9) else (if i < 1408 then lit10 else lit11)) else (if i < 1792 then (if i < 1664 then lit12 else lit13) else (if i < 1920 then lit14 else (if i < 2048 then lit15 else lit16))))) else (if i < 3328 then (if i < 2688 then (if i < 2432 then (if i < 2304 then lit17 else lit18) else (if i < 2560 then lit19 else lit20)) else (if i < 2944 then (if i < 2816 then lit21 else lit22) else (if i < 3072 then lit23 else (if i < 3200 then lit24 else lit25)))) else (if i < 3840 then (if i < 3584 then (if i < 3456 then lit26 else lit27) else (if i < 3712 then lit28 else lit29)) else (if i < 4096 then (if i < 3968 then lit30 else lit31) else (if i < 4224 then lit32 else (if i < 4352 then lit33 else lit34))))))).getD (i % 128) 0
def litA : Array Nat := #[0xfc1d41f83c0620b8010ee1b8364690d00fa198140250420740880a0fe07c1601c1a63343b0cf0f6000100d1,0x2c0538848f01be994ee1af30e618c19113cc764e499832c6247fa0e29e3e077a1c32e4b4881e0396610ee9e1,0x44287d0a9e83cc3b83d020010af14ba8b4ec974f381a4be9251200656ea8d3f8764f494c02002438ad40e000,0x1e0341141cc3083906608e1182281809c0f80f1160de4fc9d8f31d81dc4c04d02c35c660990780f487097076,0x55ca69452664bc971131c84ec7983ea1230c608a72a24fc728cb27443c00cc22c852cb083dabc59cad90e001,0x3a06566a894de3f52ea1f2823c46987f50298c68a994ea9950987b4a633ceead558292477a5f25aad466ad9,0x676b055baa152e9dd2fa5d3b26549f805426724848034fe92cc182d00301dd1b3d25e9d567a495aa4b55aad9,0x3a064e59853062743e83d006ecda6ae73da7844788d0ecba55aa5f25aedd0f87b002d444dc1b81a22e0fc11,0x29e3f0798f01de38d5a8ff1dc355e4bc725ac1c72bc57863c5b0b5f6ba3b46fb6319f084708d185b0ac66c2f,0x442664c496528b0e5edb756d287cc39592a24cde7a8332e53ca1c374f64fdb5b6f7924bdeabd125b0f61dc31,0x32f14e22ac1546a8540a7f4f6974ee9af7e69dce6b7743e79ce5c4b7bedfd24c417031255bab57cede56cc4d,0x8b29d4a70310489e8a787b4be785268b13baa580545781a030ee07f00c078c28303089aa088200389ec16000,0x25c3f845a6a3cc770ca14c1a41ee2ba7b3c23380ec495409e8682764e8728660210381fccb14e544a592f800,0x4d68c503c2f53284cc788b586af4fd98b2b23bc2facd56e6254ba773ba424ec82d30e6153fa75306b3d2e8cd,0x3051353ba511a6ab914983058798ee14e30d125e89974f6b393529659e780a78cd43ea895b80070261468a5f,0x3970bd2e8df4524bccb87a43c6b8cb0d030660869a653c09eccc18559eb3877c113b8784668d156ea890fa5f,0x1a2a81351e17a2a054c9976d6a613ac1130444617ab70f69dd319e61de37d6727b25e34d3b2ae3c03343d25f,0x30c608ae94728248c7a8f31bc3646a8ce16027c4501c00d0be0dbf560eaf554a794987f0ec12e1983bc3d0cd]
def litB : Array Nat := #[0x2183d0780ed1c63886f0b015c2984688b1141c03285e0b21582a04d098128178270460500680700a004f09852ba52c5f0b1136268478790600b40d00900c4b47e8e01a8338660a71102103d04b036060a68ef1d837c6a890,0x35c694ce99531e620a99432824f89111a21e438810fe1fa3f07c8f61e63b876a5742e768e79ce394614b295d2b2544a61422644bc9710d2183d4790f11c8924ef9d83906ecd51a3332650a013f22a97d2ea4f43e7b4e6182,0x41c7f8f89f03d4430840f21cc3905a09c1342300f00c5b2b21612ae552a814d29952ca0d412815009993025c4aa9412624b48e8f51322043c85d09a083ec7b8f58f01d82983f078014b555129b51ca293ca774ea9792c232,0x3405d0b71662c8568aa15229c4007e0d61502401f036528a393525c48c8c0f91be374670cb14c27c4d89a0fe1e42804907e59cad9572964f4899071e83c0688c41822a0508a00ec1c0348670b21480b93a24c3b86c0cd186,0x10ab19592644788c9122224207c8f51de360670c51832dc4d8968fd13624445805540a2135234458838ed1d839c6e0c29522a03bc76aa85309f1302304287c0e619a1be1fc3ca9451ca094027a450880f41dc330650c4142,0x32a62cc39812b650c9f8f310a02c03a7f42a81cf8997312574a793321a42c708d91aab5d3d9fd34e5349892f2123fc5384b586a7d3ba2142e7a4ef9db1c61f42f84d05a0840faa14e27ecf39d939660d3c9851ea784e48ed,0x5bab5d54aa353e9bd30a5149a8c514a2740e7eca894f29a4cc4d87b0f20c4053a774acfd72adf52aa2533a4142e734d195907a0bc10405586abd35a533ce72ccb9432824c40c000812ce55ea9950287cc381c73eb34ee985,0xf815c228330500840fb455e6bb53ca7546674cd898f31653ca193125e3fc7a8f11662c4548a612617c2c84f05e0160ac0f772d55a9a6549289cf49dd3926acb395316a1e42684b062d2da0af750288d0b98714a1f83d02d,0x4ee95d19a2b45285cf89ed3d2784e99d139a6e4d99b134a66ccc94d27e4d49892f22a430849011fc3f4790e21a61fe13b09606a2540a794ea9952fa49446884f59e73966bca89432663d0738d70f6d654ca2743e65cc3983,0x21240c7f8ef1da394718d51a6f65b1b1161ea8540a4d46a7ecfb9f33e27bce79672b8568a994c28e508788d119adcd8ab13532a253ca754c28c4f59e7306538a00cf56aa2d3ba6745a89cf49cd3966c4d793556e92514a25,0x712e0dbeb7b656c8d8caaf52ea3946a674c09011ea3545a855011fc3d6780ef9d93a2720df9b3336664cac5764ac856aa9b516a0d352614be97914a2542c7ecf89dc3926c4d3c43722b354ca894f29d532a3144284cf49cf,0x340200241f580abd4024943c7347f82d04b09dfbacf578a84869071fa0b94728144888cf699930c344140108930c616bc74ca944a68f11da334110214b872ccb4013c03bd6caa24ee5449982f81e9e4f312f07b01cf387a,0x1de3786c0d71a83443c82c04007800c4d552a5d3fa6b4a0939011e73ba760d198a2b24c89812121a3c4780ec19a2c8470810f80c1fba9a5329f13aa644bc9350f99730c60c9f1091f83581680b006e05572883b272ce4185,0x3ee7d4f69e73ca77ce99c734a5e4ae95128240c7e8f31c62e43d86f0c61360fc114e29852fa5144e7ccf89812ee56c9892186eafd51a954f699d20a1f3fa7a4f09cf39a68cc690d1b2b0557aa153ea04ed9cb3923d469a79,0x8a7105fabc552a8c4f51e13143b4708185028b50b9eb39872ccc0e3040994f4941222431e7a804fe7cce49871e23bc6fc2f4ba9350b21237626e2bbc34b8884d702d876af03fc114fc99cee99625f1653aa271fa3414521e,0x3444c847c3786309de1a8b4fe9d93522d3d6544a713479e89ce49081e22343e28042c7b4888fd514a24f30cf0f6ab9289fd2b04b84dc2b4cc9846ac3d7a2970ec4495786ecc30ee70285ca08e529e6c4c21e94fcad9409dd,0x69ab054a28e4528a1119f23e27a4f41d035c620c214103905544a7e442879091d9876ecdc0b0740c774ea9cf32c60c78879802a2d3d27942c7f4ec1cd3304d0840cc55e6889708a892fd49988d14261491abc3ce770c38ee,0x44986f0ba15bca6eed95a6b2061eb055e2ae51099d31a154247b4f39e63b6728e41b535e650c4987]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (11 * ((x >>> 1) % 32))) % 2048) :: litDecode p q n (x >>> 6)
    else if x % 4 = 1 then ((q >>> (11 * ((x >>> 2) % 64))) % 2048) :: litDecode p q n (x >>> 8)
    else ((x >>> 2) % 2048) :: litDecode p q n (x >>> 13)
def litList (i : Nat) := litDecode (litA.getD (i / 256) 0) (litB.getD (i / 256) 0) 26 (litRead i)
def reason0 : Array Nat := #[0x894b081c,0x8a8f0602,0x9a33060a02,0x1954b31ed0aef20463b9e17c952759deb58247677bddd3036566fa5122dbe2049fc90b19b62e831884c24812acfcc0f89c934d26b96fb16308e896cfa95191f08de0c222870a9f0c08001c0a2e020406,0x54d3564b09514b5f96bb26066288d7022e28,0xa41927076ad2769d68581bb198f58ed0c371866829e70d1fc2daebc4aa01330cca2770d229c9276dd19d0eddae2b1920348fc6824dbac004be077a130e294569e320809159b161a180a000c0206081404,0x1e88254dd8a27902b207f328,0x249dcb01959705ae6ecdb186dfcbd1c0a08,0xee3baef2ab5d0525de6288d702,0x86832f4a908,0x502b55e724b59969f021c,0x4f12e06148c63875591c0602,0x13e4586b43d489041ad12ecd69a584ebb9c3b0ef4222c2a1a180c0802061e04,0x1866514048a6bc8d8cae7e5230025b7cb83ea645866c7cd4dc93389ca920a7240ef40206000c04,0x1217e6a6cd79d34d5c6b024b14,0x6e191569791080be712ec2b5a9780602080014,0x6e92b57d2ac641ba711ce41c62d175940cf8b7bf66e569bad33d43640af81671c0800,0x7fb795267b8d4bbad53b4992209bff794e0b8cc7da183036020a08,0x1aa44dbd4ab4fd49989230a,0x81b508224087df624b5294c7a209663a46ded4d289a449f220a2f97502b04c07f74c0e260602082804,0x1787f9d5ef6a103411c602,0x1de7fb71445fbac415f3ea02,0x2409ff7a85605bb81ac5b0ad13047e85e3b37ea7e7ce9a1a971136153e44407cba3cae582619113fa60713082b0006020a04,0x398bcd880668e1902,0x3b84c5d02a15e03730119043902,0x16c177a82176094492fd604a24b3036080602,0x2d82c9f973c4415511cb4cd080602,0x54dae4fcebaa00a2425d7a051f55ede6212b56e41323482021c0806,0x270f8d1212cfe0812fd7aacd21282ab010a8bbca45d45662ebdb0fbab7d5aceec2ffe210d598eb115aaf7ea4274b42873805239bfa910d197292dd2d6096a98809159b0e261546568b42181b1116150d0c2a3f5674060208001c0a0c281e04,0xac3ba565fa5001c0a08,0xbca704cdff98a64b103a0cd5a2d0e852ab5cf10b5565eba204db9bec070060200,0x5a1713f3e7c88f974c1306864baa9a20acd0d8b642b2a6ec4c7dd228edd1585ae758f6a1a9d0809100bcb5a2eab9f5af0f2686164584453aee70ec39c0c106021c000a0c04,0x9e2569c29453f0eab22cb54d6dd370110122e25ee9104f70d36439cfdbc429587272bd6c0277c3538b474c264a1c060200280804,0x9c218b4868306eb56c3902,0x5f52b87e4b2cd11997bf0a,0x282eda231f216c1abc73076124c90a4090b4f13e2f6e5eed71020006,0x1dc779dd49599925b2c41020a,0xbebe4570d10dacb3e80a28,0x52d5b1694a0a988a0308,0x6696c0b7a8c908,0x282ac93578eb22cc1647bb5dab65f216c9b2b90c4a571c5ffc42d0b61dad04c6404d7d802fbccdbb3be4b80e002cff0204,0x1156653c504592f1e32dd261a0bb688c7c846301e8ebe252b966fcde5382662892710cc0fbe214812e485a70b28cf8c17e4a863cc0bbf3e6c52d9b266e6fb0179677c970080200061c2e04,0x628ad3980b3c4290a0f0e98471c080602,0x22dbd6cf99b7677c97016b04b582020006,0xa55323468ead7fd456d39d575af6cef92a838b808cf2e4315e56bb8b7b02f7ce813b080a0014,0x1357d996533f24ccd8118f54e6022e0a0800,0x520c9383b50c1a4ab6bc952664d53beac64fc68c00ebe0327daca3473c640206,0x11986563e48edfda4b12474a5f5d0ca3a80951d79513abf8c99203f86876dccd983b7688dd52227ca096f412b0f714c6c6d5d1d5a9782e02060014,0xa4b616848f85f27044a422051bba60987e5662da07620f506781d656dbaa374aad5cd0cc8a92ca744918206eb5a25d9ac7934c8b09d7738761c04ee00ad843036222c2a1a180a060208000c1e2804,0x368702d25796c0dff922c420df3f58c44feb108d1e70d4dd35c682e28ca759515bc63742a7d36a2282b40bc5f016fdd1e27ffae582605dbb228134c0e220a06020004,0x19692356c3d92eee5ded992e020a,0x3612492ce5a5946aedc5c40a41f578121a139910b70ed16dba52f9d551b9ab9a1926fa4cf47415fb124e33f7519045a18721f8c3cfbc401d573234822e0206080a00,0x4992564d3b5247adc302,0xdc2a34c1d2d5d032e3ab6ab72cbd39d9300,0x15769875b83fb7a0a222266bb2dcf166e924da97800060214,0x449025d8f8fefbf289147d9c135d22e232dd39d6556a64526fa4cf49c67edea5e4d4188303616222c2a1a18060208001e,0xa52fb44751bfa547b035ceb5ae68ccb952dd146b6db11bba32f7e7a8f9db7d885a9783036161a182e0a0800060214,0x37c92244e0a88a0bee8f13ffcc3228134c0a0602,0x648997e0aa8b12d2458fe3171e82cba8ca2febb71701540a4834c978121bb269980afe096ef9b6b4fbf18628a26ed3b028fbd806a1208ad88fd0464116861cfd079f8430362e080a020628,0x30aa07eb5c8bb74c0602,0x22aed1999f93315112a79f6b475d94a4e3f7c2535be10e0b342e999735b6d9d48c9dda2182e14db5c61bafc9f6fab78c64ba50143d0ced23036161a180602082e0a000c,0x9a8ba62a8e6a3da9bd00,0x1443ed67e4dd96847ef84a8c4cd6f842e2cd0bab29adb6c8cea375d9f988608fb85df56f1adef5bd6a444582c542e2cc069213618d0ced2060208001e0c,0x280bd5ae63932087bf021c,0x459fffb9489870a1c,0x658d592f66c0ac9958f5470599022e0a0800,0x5dbaa21,0x55e59810ef274aa7b664340b28e5d713c3e15409035e04cc09580e31c0008,0x7215e5ad933021dec293a553ca5f6001c14,0x2b054ace2581bf001c0a08,0x553faaa3554e593c6498187020c,0x5bbb8d57c34710bf031e8a819b01f76880ef019602dec5940c0014,0x4ed254b6f932e6e2274cd04ff0a2b62cc94fd62fafc10e26022e04,0xcb1ab24465dcd022e,0x5e1fe7556a1974742efd886acc74b87cb73b324bdd69384810570d966f13ae155dc8712b76d6bfa8cb9496e96a4ca81ed659120809766b4d2c35ea53a2b3f2707191a010504020600032cff14,0x2cc19bce9499b5746b298d4a0ca535483a9689b75c46153c2d9816336e6e44458543431186e86afb2241012ecd69a586bd4a74567e4e0e28080a0c040002061e,0x1ca404097ae235a56153e495a6eb89f5a6961af52b80657274567e4e0e06020c0004,0x3d9ac6ecd461ae7594a50814,0xa3a94bd2a3da2a2b7fee0eafd37e2ba6c6c75e0501d6ca9a025e6b8d6ddb52156dc9383ae1917806578323471488b0a8686280f96e866346980000602081e040c14,0x52739d5f499ff8936cd16c40bbad3b5c676cae2b74567ed436780654e8868581940e140c04,0x5e5381e6fdc9018cab05c6c4912d2d183e94a33f4c7a209663a6a135285146deb6ed3e5e1b24a36b54458647dec83d524406834c9119b90598823ab465eb8f920b7122b7e7d46850b09f778be052f0236c130f49eae37157e2aeda568607d09a5350d924de589c385ae191488b0a8686380657806020828000a0c1e04,0xe13fc9aa27fffba16a1d656365c82e8cf57407c6ac64b8adf8d1c8f19138586861ad241012ec617a1940e0228080a040c0006,0x4e0bbca409bff198ec5d4eabae83bb2b32c032ac75b0d5ae80ab50bc7e48344d3f3e449cbb3e443916f97472cc29bb04c2e3faf5289b50d9723c644ea4048e2f4e11bc18445e252241012ec617a1940e222c2a161a180602000a081e040c,0x15c66b4ecf56c769d159fb50d9e01953890404bb185e86503be3ad1a5721ae3b18020800040c,0x2323e955a767cb6edf008db03d2e475c86b8ef50d9846f0611143ae191488b0a868638065780c060200081e04,0x9abfd84a22f441e30ce495a6eb89da188607d251adacb274567e4e241012ecd69a586bd4a0e32340208040c00,0x15c3659bd013351144225727bfb588d65c8b8e948ad6e993f16a684c155dc9387152241012ecd69a586bd4a0e222c2a1a180602081e040c0014,0xc12cdd0289d2629fada8817d5a59cc4d45860ca530a9f03a96a03e01d3ae581e9729a9120809766b4d2c35ea57a130557720e16222c2a1a18280806020c001e04,0x1335114051151d06e29be1574d8d8ebc09ebb4acfcf4046d6ddad3b6c49042284949da23ba0f8635c53e7ad1a60172bd4be554beb3c9d47020eb92ee191488b0a8686350d9e0195a978724e0e0602000c080a1e0414,0xc515a3c95608177449416e04a0b30f067c834cb1dd2a322c64790cf5aef8eaae716f78a862e0b96e11bc184450e1c08000a06020c04,0x96e71426b87dcd5a4e8e041204841ec0e260a0804,0x13f87a88af74752bba54f314ff1a21f67a45c46515b5a64c0dad338a8a5289a51b66622e0eb52feb1b1054f991a16370f7698585434301c7e8c7b060200082e0a040c1e,0x15c3659bc38714a001404,0x4e9a9984d444e7dd004a6224a52ec96ae6bf27d429f95cb580e925dfd465c10a41204cf6ef6131116150d0c253437e974b156ec0ca07046f507693036280806020c04001e,0x4fefa23b1f6712690095c3e467e6998a5cdffeae6757d758afbd52c888f87be8981b0b2516a646858dc3dda616150d0c075ea5e4d410602080a040c1e00,0x526fb9acc953ea147526781ba8a4e3044fe19fdf44205d8bdb9f67125629009774c0dae1f79b148c2bed715ad700a7635ce77a9793685071135da6cb434b13036161a184a4c0602001c0a2e0804,0x2b99c9dac546cb20f7d12a4c0d858c8d0b1b87bb4c2c2a1a180e080a040c1e060200,0xefa7c2d0df9045714b5ad73dae77161a184a08000602,0x573dae734a00,0x6d971703a374402125d117b4440b0d0c07630602280008,0x425085d9174163b60b83276215d0eba0fcb19f59e411d9d47020e039c01bae7f4c3036161a180602080a00,0x386ad4754b20f7916a9a97ba21dc868b0d36241c7c391872709f70465ad81745adba6e02944c2d08606d229116150d0c700cb9a9be3080a280602001e04,0x2b87c3bb8773fe4ab3c42dc39c35374d70b7fd995470680f9000a08,0xa52fb44758b51fa0602,0x15bae4eae975d26755d69db6363c854f00caf0606c2c3430c6aa382348b734c3234080a000602,0xae975b86b75e2151c1a03e40b385af08000a,0x3612492ce5a59aedc46405c1f578b3fdb21398ba5d6e3c821c873c2a382dd0cc6c01d572e0206000a0804,0xa92b524e766d4a180e36c5bb64eaea35d3e755c0b385af4e574d99260b7334d436572f95a2d08606d70c8bc0329f2107c05ddb362ca072da8a5dc5222c2a1a18786e8663469800a080002061e0c0428,0x56df8c7f825d4ea5dc95e7056e7c805b1a6d95d1e57ec1698b7f222c162a1a1816aef0b97d70bf00ca696cd2f8766a6f8fd5060208001e1404,0x1db7214d0a4bdfaeab28cba38a3f582f861a902b6ac971a4df4aa6041c29989af499e8eb14f226ec87da4e3187fa8fd6307bf0f3e60af25c8625a991a2d2370f46868581940e2f5ea0a601000e0503172cff0c04,0x1498682edb14231f21196c3ad830a51d780373c4fd16293eb69cbdd978bb059d5810ae11bd6fd87c35d5e5f4da56850579297dafb01c0b90c4b54c0200081c14,0x6651542d3c9a4596c5c16cae4312810b01ce00dc596d3d82b0b7ed6fbaeb34c2d498a5f6bec0702e4310800021404,0x56a9ada2da6ab380898f122ee891082d7bf745f3890c030d3640043c393de2076e08cb5b03d09df5d6e4c233fd9790006021c2804,0x120d63766a30d73acabaeca5f65d56b97fd55c2fc032e6a6f8cd2d9a5f0e140004,0xae2b5c66d0c4303fcc93c8e8aca80cb13ca0716bff40c04,0x2ba4da0dc1a1234db23eae8b5d86ccda781c2401076e10679517fb482a54ef095166479c4bdae13242cee808cadb884642365fb142536980ba90d32f69b6a1b39a9be378ca03c674a877299e064c0f3991a24430e0a020c2808040600,0x1306697bc571970b4b0656dc53da5975c26061c937a02b5dcb13b90a9fc77150e0a0c280400,0x48358dd9a8c35ceb2aebb5d96528b7bf65d8e910c215b51aa02544ceb954f5308157b69e03ae06cc0b98137012794079c0f181c3022671bce359c6738c6717ce2d9c5738a6baffd55c2fc032e6a6f8cd2d9a5f0e14000c06020a04,0x10b3615ad43ba8730c,0x1335114051151d06e29be1574d8dad37d4cc5c9e2d140af3ea0630e060200040c,0x330fc0b8d581dda064f5d67811d576bb6248211424a4ed11dd07c31ae29f3d68d300b95ea5f2aa5f59e4ea3808300fe00bf89e000e676af533116222c2a1a18724eb37a19400be0a9c595a4274afa869631ae20da007ed140af3ea0630e0602000c080a041e,0x5e1fe757bd5a7fd8b3054b8a570dbfa94389339166f76ca384c0dafd484e95f50d2c45b3bdb51553c008db14a81ed6591208095328cb96d9cba2b3f2707191a3d6c282edb020c00140608040a,0xaed71047548e04e0f5f0dab4f85d26e29b83379634db2bb7db8dd3b6280ccde39202ab40362119c9e881038a121637368b6774a65221bdaac648d50fc68b95594f56d3c70ec67200a82edb78b4502b805fb367d054fd0a0634e72940e1b44b18b2b484e95f50d2c635c4222c2a1a180a000c0806021e04,0x425086611740d5b62a3b8849d565d0ee8ba0d30c0d85868638dde06020800,0x2b51c65dae22072fda048f8e45f0a13fdf0e59c1304c2ee74a1b45a10c0d94bb9e35213a57d434b1222c2a1a18060200081e0428,0x4619ad375ba688bd18839ae56521944026b34274161c12dbf18f77ab6452943447741f0e29f3d68d2bbaf0d524fe58c76cd495beb3c81cb3b36751c03f8067005fc4f000733b571ae20dba998981b0b068b2cd77e8729773c6a4274afa869624458543431bcf1ea801f080602000a1c141e04,0x127719a041804085ae835cfe606c2c3431bdea801f4c7ad8e356d44ce055ce4d8700777b6a2aa78011b62a99465cb6ce5b05d08425984e4fa82eef0a080206041400,0x6c249259cb4b35db8803eaf21398d0ba4ed3c0e120410e7183951c12e020a080004]
def reason1 : Array Nat := #[0xdc2a34c410d5d0b3e3aadcb8818764e97a72d47feaef76e5486704dc18d36caef38c18f77ab6454da2d9c5da65ed320851aa1d930d0255caaca7a986da78e1d8393f9c802a0bbbde1a9f41b458686210c0db8dde000a080602142804,0x2dddd0d1cc6a2a34c05a2029f990e001404,0x3aab31720a9d512a2eda8e115989af89f04b7449640e5a5fac42691542540eeb07810945bca60859174a90f2e89fc8d5b63b4da07014a0e26bf5213a57d434b116222c2a1a18060208001c0a1e04,0xda781fe738447c4fb5945fcb5d952562a84aa49cf021b052862c8ba665c8d8eee6e86634f91a60178199870ef6da80c7b345abaefb003ebbfd4bb9e3488b058a86921180e3a57d434b10a0602082e001e04,0x248205e892d7320723c644ebc184450c,0x2597cc5124577981f024f0b85a7c77af257e4ef7c52f0b16b071038c1bec07006022e0c080004,0x2a69a1b2f0f1191da95632f7e1a97a74497c880b12224ac92efe944c7aeaeedd228ec45dba2b0bc3cc8b5343071dc562d3c644e0e020a000c06081c04,0x4045807be24ffd952b0056b0040d7859022285e375b0c130f4bc4c3a35c400d606ddb98b46dde0a1c0006021404,0x22acca78168b376b62d975c16d0b61c5ac15865718ed9e433c81cb89408580e700fe00cc017f1200ac081b5a404d1ae25f6038006b036edc8dbbcbcc5a5aa62f17081c000a140204,0x455994f141164bc78cb7498682edb90caa3180fc851d7c4a527c019802fe25f10a4ec79d070b4e0f1162a05b6cee4a863cc05d82e48b6b1336b060bdddf362978d9346b897d80e001ac0dbb73168dbbcbc5cb50802001e1c0a1404,0x455994f02d166ed6c5b2eb82d9568c84073ad878956cd826317de2dbccdbad7f677c9261b4a5f6bec0705e5ad20081c00021404,0x2686f214d2f7e5e1da2216fbaeab7eee91476b0bc8fb50d598e8404881c0c1c77150ede5e62d4c5e2e64682c54dce55a82f1f02000a1c06040c,0x8ab329e2822c978f2046930d05db72195301ea13e2550066fcd407bca5a3ce098c2b314bb3981f7c507385a70327f25431e149aef67561651cd24c7774c0beb79b14bc9d18597328a9bdb1c272af39505e3e1c4c18b721b4cc1bec05a4698bc5dc22df40802002e1c0a060414,0x241ac6ecd461ae7594a514,0x81cb03be4b2c03f808f5af7c4803b0056048c0818c032b7e40a0043ef1d803b704c0f49e89df5e5795af17de8d710467806b036edc8da5caf2ff60c62d1c002802061404,0x9c2d2f898b32e5a2a9e0b22d0e852666cf10b4cc7cd2b194a0c7236cd4d5799a33a2972bcbe3afa81c0f60c5c22d26060208002e1c0a04,0x409124f901136716aa44ea290e2610122042222c2a1a180602081e04,0xbaa861de138a4522714b5294c7fba1113f62cc152d79dc821d7685a588606528089fd62abc4a444585448202440842c34301de5469d3f5a8430360208280c0400061e,0xc5348c8334e202c12ec3cff19a289aa88a7cbc2513f922579f9303442fe5469d3f26a284303652222c2a1a1824101220425a0ea0ac06022808040c1e,0x24a9da5b7c99325cdc4691f04ea290e26101220022e04,0x15267fd52ad8baa691,0x5e1fe757bd430e709042af4bec5982a5af479043aed2c4130e29444fd55e252222c2a24101220425a161a180e020a0c040006081e14,0x5e1fe757bda24e120855e972086ac62dfc29efda174e7a9e6b9c347f0b6baf2043328a00b5e9e78acf17bfaf6a3543b2e55655b4f1c39c802a0bd0eb28152c83de47456327e342624101220425a182b4c0d8714a724e0e020a000c08060414,0x50ab9c120348183ec5d4a33f4b55dda36f157e949934ac0a62bd0c89b2e494c3555e252222c2a24101220425a161a180e060208040c001e,0x50ab9c12034862ea460f83bb2872b0655b5d537756ba2f57580e161a180602000804,0x2d07e7e0142561eec2a8bd6ce5e841ee886c62bfc289fd543566517e740ab541a26d2be48c7d46a22823ab7c0a5f75b1f6b04c3d27abd4e11bc3c18590454e7226843036e252222c2a24101220425a0e161a184a0a08280c020600041e,0x13a6a66136093ee80253112529145d92d814ec99d970e26101220425a843036222c2a1a18280806021e04,0x598337af475a9eed9470a82f63f27d429f95cbda56038267902f46925c239a1d75cce44fd5f58ad3696b15f7ae7bb2223fe8981b2abc4a4445854482024402c34301c018f781498e2081d08fd29d764991a3fa8cb96d6ab1298bd7e395a264a06020a080004140c1e,0xc52cd8cb56c9d688057b3abdb58423036161a184a3f4a75d9264688cb96d6ab1298bd7e395a08000206,0x56b3b406acd009d07bccb7ed517b5a473465cb6b55894c154648202440841d08606dbd1cad2f5f00080a060228040c,0x601b2685ec7c292080910210759294bd7e094361e9191d5fda9eaf6f5a020600040c,0x9d075aa67bdc3d545eb6bdccf49f42da7aee09d34577b360274309c489b50a2a0ad41d89b029e27ff3e44500feec8a04df2eb63ed8260987a4f57b7fba1a6d7afa5621312080910210b16778430360e029e02ad6b99222c2a1a18080a280206001e040c,0x405901e57a3ad8b405e915070ed54b4e54f39a70803e0a84533a94a4d44606c014f11a888b0a86861539a82b1493a0e10122006022e140004080a1e,0xf81c4b290a86f708551490ffc324a8cb3b5719a8088af227cb8c9fa72b0f714df86a6cd19ce07913d5b1da7456327e34248430366a222c2a1a955911854e6a0524e840488109158eee724e0e020a2e060c000414081e28,0xf85a1c1fe34851588855626486fe1426e560f41b8a63455d3967075425e8d1da58822649e4f44904048810b79158eee0e44ba985606ac1ccefc2a815ca2c33e7c60f406020a0c000414,0xf81c5a2424ac5d4d803bb29220cab0813ab5d1395f073aa86c7daf49eaf7f3c644e726ac355398e955e252222c2a2410122042161a180e06020a000c04081e,0x151550dab3f9665909bee571ca81a4af0c6b5628e6054d4f9fe20bbf94b0d9a28c946f9cf0419ef0114ce177ba43110a1cfd635112080910212a73017f017e027cc8d158dab1f3006133d158eee6e860e465cb6b55894c5a020c00060a140408,0xaa370410e982cfaba3a8c3b5b965a8cbd3fa17a3000a04,0x10eb674ccea9add31d461d9fdb3f8688a0889c266e53b2f8f166e924e209d3036161a18de00060208,0x1019ef0552c3b1aef768e4625f17f4be4c57fa457465cb6b5791624c930d313d210c0d88a3aabc4a4482d1c94ebb25a888b0aa55235ec88d0c2a73502928ac777017f5f0edd0c742024408500bddc05fad009f0e0006020414080a1e0c28,0x7c0e2d1218885fac649785b088246754696787ca0204c3b1a72c8f9b0be0e0981e97cbaf87c3551b88d7b573433227500bddd55e252222c2a24101220425a161a180e06020a0008040c1e,0x1482926707683ab496df2541973499d67c1c45aa293a0e2610122042222c2a1a18022e06081e04,0x5e1fe757bda24e120855e96ed9470a83d342c823286af4518b7f0a7bf6833bf62303d997cfd6502a5907aa77dd158c9f8d098c0d94888b0a86860904048810968714a02f602bc04fb6bce80a328799724e0e020a0608040c00141e,0x4e289482058ba947260eecab087cc1956d854ddd5ae884ae8590397a119435683dd10de8a316c629fc28a350a7aa8c0f0d598e8156a8344da57c9e93a4ea00cfa8d505016f814bf63ed32d6c0f49eafa3846f0f0616411539c89a10c0db894888b0a890404881096838586860a14a0602000a280c08041e,0x1585d55eda9a4c5d3f3d421ab31d01bb9888221cbfbd48ced5d0cae65205b1c2bd6aa8663139e99261a1315a9aa50fa28c0abe9fe95e06661c3bdb6bce80a3e654888b0a8686090404881096838a1843036001c08020628040c1e,0x685d751958d1761207e1095d43aa9cacc06b120f33a047e8613b57eaa0ec4d7a4e9382b0a9e27ff3e5050fe80c8a04df360a7dd7304c0f49eafab5f4e037d78199870ef6daf3a944dc4a44458544820244084b41c2c34309a80a328799000a060204080c1e,0x19c3454effe23f73a668e7de11ddadff18e768054fc105d9c2322b5d228508af38bd2749e8b894888b0a8905868a1a0525158eee6e86e44c8d1d36a55644ea02310e101220425a1862000c02060804141e,0x13d46506cf4b9da7bfd2508a6b6be70d1fcc65790095864999b6518c40166d7e81493234000c0208,0x91fb44075de48146af2023c67e5fc346714efc9aa88d571a1cf47b7208e7c05477631bc639815341768cd0abedcac38ad708ae803deda8aa9e005417d9d115b08606c451d55e252222c2a24161a4d4a14563bb9ba18f192f06111791ac3234525d36959f93a55644ea02310e101220425a18020c00080604141e28,0x7f0fd39a2087d1270765a23ac99a0ca020eafbb4d4a16a222c2a1a184563bb9ba18ea0231101220425a720e0c0006020414081e,0x248a1f74247207280ba48c6f18d6a34c0a98c1f41767edd1915d742849f0ea20a04,0x1b02452510269cafc3540a0008,0x9c78245a051b620602,0x64005439e42cd4c1a620ca520ea5abf2d7e382a47de0d44074af94eaf49d273ea351141f0297dd6c304c3d2fbf846f0f0616411539ca8a10c0db89489058a1e6525a888b0a86861ba18ea02310e101220425a28080c060200041e,0x5015a1f796643c00592a8381e65aa8575a46e574f049b21500015f161ce32f280fbd5999efd2469534508606c9a942a9cd1ddcdd0c98bf3f91ac3234524ea02310e101220425a2e02060a08000428,0x1443fce7dac5abbb2740ed02522efe010d8206738174ccbcfa9046a0539c73d8eee62000602082e0a,0x5525cb361e124712c91b95c42a00738cbc3ef5667d2468ba1084b309c9f505fae9cafd38430364d4a154e604a68ac77737431d08091007262fcfe44c8d20231425a2e020a080600140428,0x48d1673d3c50154e1cb729d97eda6181b0b0d0c1431ddcdd0c750118880910212d072fcf0806020400,0x15f8ebf2c15fa5197faa2b79d5e93a4f0a91a787c88a0801ebd91f2eb62b98260987a5fbebf3e3bb9b9ab9a18ea02314d4a1e252222c162a1a1824101220425a0e060200081e040c,0x29070524e890b481620206,0xa9a686d75ba721614ddebb588a3f021c000a,0x2a69a1b5d72160bdf97b72f0ed11198bc815ab9243bd3990f17f594ef147ee05ef6a1a9d06533079524101220420eb26395a021c000a0c04,0x8530e9e22cab2eadbc0646107445720602000c,0x5a16c3ae0b16b0589fa4c3f57f9b2b90c4a099d151afe77457f7991a17a497d80e05c862b6e9b80995f1827007460f2a1c20244c116e3920425a000402060c,0x4fcfa12b68d85711056b02daeab2bf9fc52f492fb01c0b90c512ea60f9f180f19208e541ee314d429a803501665ac35803a307950e101220425a260a0006021c040c,0x429874f1162f76b8b470bf4bfcdd1bb57fd9f3e41302ff72f79524101220425a0e0602001c040c,0x140ad579c928ae118c8d2ae73488170208,0x15e4028af5aa0c713379492cb5860069cc878bfacc8d17fdafe72f6fb01c23a81f6ed4350ca6488ce8a5cc01d1821c20244084b418f2a4c9aafff021c0a000c04,0x8530e9e22c663c5906020008,0x502b55e724a2b9447021c,0x270856df1256e518f2d0602,0x2815ac2ae4944f288e46b00b3c155809fd2ff30b5d1bb5803afff8ebea04a5c02f7d9c39524101220425a0e26021c00140c04,0x192206eeaad0b3df744ad27a5ce0f51a414172157a5c821ab18b7f0a7beb1da174e2e8cf53cd6daf3a9438fa13013f62e4eaa0acb224101220615b0a9d0ced2c20e2e0a001408040c0206,0x3f8529f199c044679acf5daf83796c06d790219374f289bc34016803ea2a8f15cf1e2f010e504d02be626cab1e4fba8fcc8818cd8994ab2b4c8d08a386af18ba442254890404881856c2a4388ae5d0ced2c2e40c000206082e04,0x19c5bde6abe9d34b72e9a5f2ad601bd459e92aa96a8dcae40168128af01ab55f30110e47d4c603e7dbd10895224101220ea425856ce42a43b433b4b0a3d22b94ad3234000c06022e080a04,0x1c1649245cb4bb5d4e8b8f54068c0686ef4277170115ab7b2c828149beaf02473e100e104e95fc7433b4b0ac5944e0e2e02060c04,0x7059249172d2ea3576e53a2e3d71000d0ddf6cbc08ad5bd955018117ccea4240d3c7364adf3604e6dad3a31f8dadab2def2ac6e861fd396046af6d50e95f50d2c7433b4b0a3d22b945959f16c5940ede32342e02060c00080a041c,0xa487461726b89fee90511fc76ec0a6dad894e8c6436b678558d7f587a2e8cdcf9e8f364e849e773656431c9778baff34f3d81bfc7575ca5dd2c0654ac91588bf1176e8ac302b3234d0ced2c28f45959f16c5940e06020c081c0a0004,0x15a65d935461a8970560d55e6ab8e110206,0xd3a6281ab77c1111461bc6067829b6b5bdf1848a722f3cdad8bc3be790fd1912454d48e199b9f38cd4d939d4b3c484437de6cad403efb2051bba03a6071f62098261e8389b433b4b09888ae50c0a0006022e04,0x448804185246c2f4a90ed0ced2c20c0804,0xafe7cc57f5ea1e1b13644c263234bec0700ecf7ce2a5cacb186d6cab1b03bd0ced2c216567c5f60c5817b0370c0002061c04,0x11fae5d5c5c59adf132e16a7bf9a335734a79b35b62ebdb1613cff52dfb2c8eb7dc3f3a7303fbec070605ec0df7ac5940ed0ced2c21c0802000c04,0x27a8ca0d9e973b4f7d9567,0x9ab84cb7f324cca8a210d82392a4cca2802ea2aa7801507a5488ae5022e0a06,0x50a59c11bf48555e524ced25525265cdc45bd62020006,0x15446873d0590525e02d4a3cd52b62c8526a20a04,0x1900150e78f2a88cd502,0xaaeb4faeb20c512554cfa7df267d993569428e7090b46d829b04fac42d3876753be1cec998945241012200e0a020c140406,0x320876c05546e804c799622af50851ebb72a8e10279217804388251cc167fcbf0921ffc294e031e71b50ea2d0ced2c20c02060a0004,0x4e5d2509190a72464982db05f60aea8958715ae115f6be345466850926c12eb28152c83d2410123bee815cd9bc203bd73eea0c2ad66822b3c3c2e818cd8994af0fbefc3dac7719027644c0e26a2008f89a19da5851eb04332340a2e080c04,0x6aaa279ed0066d508c6096f49b5f060208,0x178479214e18ff493947b3a11f02,0x350807ea9603cf2af3006f1415499d4bfc5445c1a0aa897934996f495362e7691674954c9ce10bf2c36a7cd59503a1cb9001479581fbc95fb767713ede7daf7544324fd9d86d22fac9153661e8d835d031c46ea59b9887135161304306020c00140a2e04,0xa1ebac500bdc076723874d38852cd47961b6f54f9d3aad2eaa374056876d0fba01390516a00592aa1e6588ab9c4f15fbaedc48004fb7a008206a8222f630221c8fb9e9f97cc2897f4d16867696147ac10d38b2387e70e0a000c2e060204,0xde2a9355e7f8a88b83560382a807d44bd449b544ccc33c4a9c9f004ed5032671020c06,0x3ec9aaa67c79214602a1af90a4583bb7a819c8b3a99349439d870aa3a2c20228001404,0x950f3946a7cd415a71540f48a1cb9001479581fbcee3baaabbbc550e587cb0dce307bb0da491a054d987a38e9f583591a814d839b06f26a23f538b2387e70e06020c000a2e04,0x500bdc11c3a642966a3dbda765d43d680ad529a1f742372072d400b25a4d50f32c42be7abb7021005002538505e28ce3ea467b9811ffe91040d60d78c0887345a19da5851eb0434e0e002e06020a040c,0xaa93bcfc557ba807965006a39d42da10f01862e3d4479e3b055a1512e823dbd351f4d707bfde2d13d2e84ccf4f88eb394f13940f210fa49e67bd4e0390af32e61f6ffd794cdb8beb37fe2fbe88e95f50d2c7092a81260c020a000406,0x1c404,0x813f0c,0x81bf08,0x81e30a,0x81eb04,0x81ef04,0x81f304,0x81f704,0x81fb04,0x81ff04,0x820304,0x820b04,0x82730c,0x82cb14,0x82e70c,0x1940c,0x82ef0c,0x84c714,0x84d700,0x84db00,0x7a508,0x84f32e,0x853b0a,0x85470c,0x854b0c,0x854f0c,0x85530c,0x85570c]
def reason2 : Array Nat := #[0x855b0c,0x855f0c,0x85630c,0x85670c,0x4a514,0x85df14,0x85e314,0x7ad00,0x85f300,0x85f700,0x860f08,0x86171c,0x86430a,0x86d314,0x86d714,0x86db14,0x86df1e,0x86e31e,0x59100,0x18600,0x86fb00,0x871b08,0x873b14,0x873f14,0x53900,0x876300,0x879708,0x4a908,0x879f2e,0x87a32e,0x87bf1c,0x87c31c,0x88670a,0x886b0a,0x887f06,0x88832e,0x888714,0x88b700,0x88bb00,0x88bf00,0x59500,0x88c700,0x88cb00,0x88cf00,0x43100,0x89330a,0x89370a,0x894f08,0x1a008,0x12c08,0x895b08,0x4ad08,0x7c12e,0x6e52e,0x896f2e,0x6e91c,0x7c51c,0x6ed1c,0x899b1c,0x899f1c,0x89b70a,0x63d0a,0x89df28,0x53d06,0x8a0f0a,0x8a130a,0x5990a,0x8a370a,0x8a3b0a,0x8a3f0a,0x8a6328,0x8a6728,0x8a6b28,0x11a06,0x8a7b0a,0x8a7f06,0x8a8302,0x8a8702,0x8a8b02,0x10e04,0x12604,0x1a204,0x8aab04,0x4b104,0x5a914,0x17800,0x47114,0x14a00,0x8c9700,0x8ccf04,0x8cd304,0x8cd704,0x8cdb04,0x8cdf04,0x8ce304,0x8ce704,0x8ceb04,0x8cef04,0x8cf304,0x8cf704,0x8cfb04,0x8cff04,0x8d0304,0x8d0704,0x8d0b04,0x8d0f04,0x8d1304,0x8d1704,0x8d1b04,0x8d1f04,0x8d2304,0x8d2704,0x8d2b04,0x8d2f04,0x8d3304,0x8d3704,0x8d3b04,0x8d3f04,0x8daf14,0x8db31e,0x8db700,0x8e2314,0x8e271e,0x8e2b00,0x8e8f00,0x8ecb00,0x8ef328,0x8efb00]
def reason3 : Array Nat := #[0x8eff00,0x8f0300,0x8f2f00,0x8f5314,0x8f5700,0x8f8b00,0x8f8f00,0x8f9b14,0x5bd00,0x901b14,0x47500,0x5c100,0x4f900,0x1f600,0x905700,0x90a328,0x90b328,0x90bf14,0x19c00,0x7dd28,0x916314,0x1e600,0x54900,0x4c100,0x918700,0x91cf28,0x91e328,0x920b28,0x922b00,0x922f00,0x71500,0x923700,0x928728,0x929b28,0x92a314,0x92a71e,0x12a1e,0x92af1e,0x92bb28,0x15800,0x5d100,0x92cb00,0x92cf00,0x1c800,0x92d700,0x92db00,0x11600,0x17000,0x92eb00,0x930328,0x1e828,0x93a71c,0x93bf0a,0x93cb0c,0x93cf0c,0x93d30c,0x19e0206,0x945f0a,0x948308,0x948708,0x948b1c,0x4850a,0x949b0a,0x1b60206,0x94a70c,0x94ab0c,0x94af0c,0x94b30c,0x7f10c,0x94c71c,0x94cb0206,0x94e708,0x94f30a,0x94ff0a,0x6610206,0x95070a,0x950f0206,0x951308,0x951708,0x951b08,0x951f08,0x95230a2e,0x95272e,0x952b0a1c,0x952f0a,0x17a0206,0x953b02,0x1ca0206,0x954f1c,0x95770a,0x4410a,0x1a40206,0x95d30c,0x95db0206,0x7fd0a,0x5d90206,0x95ff0a2e,0x1980206,0x4cd0206,0x4d10c,0x71d0c,0x96170c,0x961b0c,0x961f0c,0x1720c,0x14e0c,0x4450c,0x96330c,0x96370c,0x963b0c,0x963f0c,0x5550c,0x96470c,0x964b0c,0x964f0c,0x96530c,0x96c30a,0x96ef0a,0x96f708,0x96fb08,0x96ff1c,0x97070a,0x970f02,0x971b0a,0x971f0a,0x4b91acff,0x972702,0x972b02]
def reason4 : Array Nat := #[0x972f0244,0x975306,0x976b0244,0x978706,0x978b16,0x978f16,0x979316,0x25e6cc9,0x25e7cc9,0x97a306,0x97b302,0x97cf06,0x97d302,0x97d706,0x4befacff,0x97e302,0x97e702,0x97eb0244,0x97ef06,0x97f702,0x97fb06,0x97ff02,0x98030244,0x980716,0x980b16,0x980f16,0x981316,0x2606c1809,0x2607c09,0x982702,0x260ac18c9,0x983306,0x983702,0x983b02,0x983f0244,0x98430244,0x984b02,0x984f0244,0x98530c,0x98570c,0x985b0c,0x985f0c,0x98630c,0x98670c,0x986b0c,0x986f0c,0x98730c,0x98770c,0x987b0c,0x987f0c,0x98830c,0x98870c,0x988b0c,0x988f060c,0x98930c,0x9897440c,0x989b020c,0x98bf06,0x98c316,0x98c716,0x98cb16,0x98db0244,0x98ef06,0x98f316,0x98f706,0x990b06,0x990f02,0x99130244,0x991706,0x991b06,0x991f06,0x992302,0x992702,0x992b0244,0x992f16,0x993316,0x264dc1809,0x993b02,0x264fc18c9,0x994306,0x994702,0x994b0244,0x994f02,0x99530244,0x99570244,0x2658c1809,0x2659c18c9,0x996f0244,0x997306,0x997b06,0x997f02,0x998306,0x99870244,0x998b16,0x998f16,0x999316,0x2665c1809,0x2666c09,0x99a302,0x2669c18c9,0x99ab02,0x99af06,0x4cd9acff,0x99b702,0x99bb02,0x99bf0244,0x99c30244,0x4ce3acff06,0x99cb02,0x99cf0244,0x99d306,0x99d702,0x99db02,0x99df0244,0x99e302,0x99e70244,0x99eb0616,0x99ef16,0x99f316,0x99f716,0x99fb0216,0x267fc0906,0x2680c09,0x1340eb3fc09,0x2682c0809,0x9a0f02,0x9a130244,0x2685c08c9]
def reason5 : Array Nat := #[0x9a1b02,0x9a1f0244,0x9a2302,0x9a270244,0x9a2b02,0x9a2f02,0x9a4f0c,0x9a530c,0x9aaf0c,0x9b130c,0x9b9f0c,0x9bd70c,0x9c330c,0x9c7b0c,0x9c8716,0x9cc306,0x9d4b0c,0x9dab16,0x9daf06,0x2774f31,0x9de30c,0x277ef31,0x9e170c,0x278cf31,0x9e6f0c,0x279ff31,0x27a9f31,0x9f030c,0x27cef31,0x27def31,0x9f8f06,0x9fbb06,0x9fbf0c,0x9ff316,0xa0430c,0xa0630c,0x504dacd3,0xa09f0c,0xa0d30c,0xa1470c,0x285ecc9,0xa1fb0c,0xa23b16,0xa2ab06,0xa2af0c,0xa2ff06,0xa37306,0xa38706,0xa38b16,0xa38f06,0xa39b06,0xa4bf16,0xa4db0c,0x5273acd3,0xa4eb0c,0xa4fb0c,0x5283acdf,0xa50b0c,0x2955c09,0xa55f0c,0xa5630c,0xa5670c,0xa57f16,0xa5970c,0xa6030c,0xa6070c,0xa61b16,0xa6430c,0xa6470c,0xa64b0c,0xa64f0c,0xa6530c,0xa66b06,0xa68706,0xa69b06,0xa69f16,0xa6af06,0xa6b306,0xa6cf0c,0xa7370c,0xa73b0c,0xa77b16,0xa7bf16,0xa83b06,0xa85306,0xa85716,0xa85b06,0xa86706,0xa8e316,0xa91b06,0xa91f0244,0xa94316,0xa98f06,0xa9ab06,0xa9b306,0xa9bf06,0xa9c306,0x551fad03,0xaa5716,0xaaa702,0xaab302,0xaac702,0x556facff,0xaae302,0xaae702,0xaaeb06,0xaaf302,0xaaf702,0xaafb0244,0xab1306,0x5593acdf,0xab5744,0xab8b02,0xab9302,0xab9706,0xab9b02,0xab9f02,0xaba30244,0xabaf16,0xabc316,0x55ebad03,0xabdb16,0xabdf16,0x2af8c09,0x2af9cc9,0xabef16,0x2afdcc9,0xac2f16]
def reason6 : Array Nat := #[0xac3316,0xac3716,0xac3b16,0x2b0fc09,0x2b10c09,0xac5302,0x2b15cc9,0xac5f02,0xac6302,0xac6702,0xac6b0244,0xac8702,0xacbb02,0xacbf02,0xacc30244,0xaccf02,0x255fedd22cf20819e396024,0x40618b87437734a8b7,0x27ffd00fa003580ecf6dc519c9310085526a6b40bf25116a0e4fd047fa393b43bf1888aa4749605581e948fad1dc6df34718a579e56ccfd9b463e424,0x221b4aa93511ed02d41403a89f5006841d425a08ff48e642dd5bff00a1376e26862c4843b827a42bc30191a50da5d8438bef7287c84809fc814eea62f231ae54,0xf9ad1de29293f4e92e02a96db2da2a4d1858a2218fe0586,0x11c4cbb8da459c7dc8,0x12b0f809173266d3658b65b0fae429d5e7b94f1c,0x14a5256846a91ce4fa1df0872771874ed41445ca5c0ab03dca9dba45de41033c72c1c849fc814e31ae,0x4e8da8bb0850393f328b8f6846489e3b4a4515cb210f495b4b9e6751cea96eb568e68a9328df8c2c48d44431fb840b0dc8a1bd769d93247585a,0x332922a148a2ce78aa1862843d425b853,0xcca48a81caa23cd3695210100eaa4da05a8075006e57c98b16d1e429d5e7b6ab6d369f5d3e3d627df805bb9091c19d69d0f5a6187fb60,0x54265511648b8a3712eb01c4100faa933ffed02d001a80767b6212d4019c93439ea11c22308d60ee74ed117072b6457e058672c7caa08ff472aee51eea62f2316106113c83416926a53c6983ffc20bf15b62bad057845f0936832d833cf2e38ea171bf8c1acc88b911f2226d2eda6190e30cfe1f9c3dd87fb0f5831b1676054e4a83eb6241c2aae585ab470b6a1bd769d932479d69d,0xaf285cd245fa0ff38e5c24219f2dd3a4ed7e36d610bc12b9a28a22843b61aec34d48137910b365e2bacaaf848728a6c20d835ad4be4a83eb6241cae71be441d3dddf34a6e87093463b043d60,0x4d0e952262e557da9bc1f4f30b98ee9995b1a371c6e5ac56ddf10e308bf60b4a441d8b5aa541f5b1207ac0e37cdd,0xb78b987276e50da31b95772973cb953a87b2dd22eecd6d8a1c82067dc8e792d275a758a9a7207769773682307f20538c5cb7ce2f21044f62b7d8b967a83eb624383c36585aae,0xa8bb503f26e4ff95,0x128466685cc211b9770a8a4497e6b53f68ee94fc24a843f0554b6a39c4e7870beb17de24a8a1bd769d93247,0xcf2e50ea1f866679edd4c5e38834952968efe6c51fb372f63fccdb588a6d9d5092d275a758a9b15b697736af2139670460fe40a718d72d6f70585a,0x545d9f93503c6ea30d1998ff336d6229b2f3f6f2cbc941e537a5424,0xa84caa2ec913f2628af9551be8c4c8d20cee60c2a29125f9ad4fda3ba53cea4a843db4be0aa96d473d6a1c8a89308b5450debb4ec992382171521f770585a,0x54265511648b8a3712e20aa4da05a8075006a11d603b0779e6a1235999dd4c5e3883403e929fff4a5001b42367b6727ce49841d3b730ee5fc9a30b144431ff12e102ed432a7208336977368230462e5be717908227b15bec5cb3d41f5b121c1e1b2c2d577a3973,0x3753100de27df70cf58a49d3eba92b,0x1e55cb1a08fba54,0xf2ae58d0b9bd2ead9eef261cc98720eb6d56cf7dcc7b7398bf472e6910494a838d2ee6d04608c5cb7ce2f21044f62b7d8b967a83eb624383c36585aae,0x2a2ed40fc9cd3cafc2177c1439075c504b7f35a9fb4774a4989a4ad9bdc41de20931f4f31b974cd4d995b1a36054b470b6a1bd769d93247,0x80ebe64496fc14f8deef55,0x5ccdb8e38c5ccbb96f3756168227b15b9c9b57908113903bf62e59ea0fad89056db99fae383c36,0x26dac7f188aa2fcd97a8202750fe87cd003c61fff71c686dd001ed10bb67b676b5a724cd2b021493e3910b3a3e557ca29de0fa398dcba62c6cd3cd971d6d99db43e339a30f53a7103baf76284c57dcb3b02a3243a83eb6241c383c36ae585a,0x21cf4245056cd56bacab536e449c88ddc2732082d6f1404561a8d0ee35c4898152a0fad890134931585984f9b9a7,0x10e7a41d650518db3facabbc6006c03d68f87e70f5cd5b0541f5b120257262b0b34c5d6939a754,0x2873e312d436fd690bb6df7058eaf0d7633844446ca2bbb2a5246979285b9dc8bb16361269eb1e371d6da1da23b1d7641627ad9cf9bae6be62eb4999cd3ac2d2a3243a83eb624383c36ae,0x9fafb748dfc81c378e4901228fb9b47f1244d214e9e5,0x240a4bc39e087469,0x86a285e880cac0cd4178ff336d6229b2f3f6e87de10437884b0050eda1cf268c2c5110c7e457e0586e48a3ee6d1fc688841535b979c5338d6076c7181ca7664a50813a564cb72b1244d21492b82100e8f94642860b8a8a1e9503849c879e504,0x228201aad1bb07a9b61e40a27,0x2009342162ba90a77386dce6fde9539011886888410e12721e60729d9929420490b8a82100e9e5ae484a,0x10d450bd10195819a81ff4736e87acfdd85b15a480393148d09610437eba212c0143b6873c9a30b144431f915f81619815391491a221054d0e12721e6e5e714ce3581db1c60729d99294204e95932dcac49134852404ae08403a794833b9c72e2a,0x47c9d24cb3ca018f91effd957056b8823ff142c0d521d97adddc6537e6a07cdedfa1c07386e41fc8ddec2a67d69205d43984314010949b5d2c611214f90e6ee016e7397f0419e81cf5ce3a425307231562a4c51f731a221054dba4f5182e368fedcac491348560729d9929420490b8a82100e9e5ae,0x1105c14f20d541a59a6fbe1a9c155188415342100e8903849c879e5,0x1419682bd4dba0bf262641bcdd,0x6d349ce7b9c7,0x1101455ae1aacab697fd4c6f9616a5ce9a9a31f4e432d5998526e8ca2713e5a45bd23216cd818828603849c878eadb08f73aec0e53b325284092171504201d570d11082f2822a39db,0x4c50959fda97f20ea6c699c8725,0x22028b81af917aa032a8cf506e42bc8559624c00bab08417c8d73c6401d05da0af58ee832d637e3ab1cd995b9df6426e76d839011491a221054d60729d9929420490b8a82100e9e5ae,0x22028b81af917aa032a89f504fd0b6a42ec84390836df614a0f7829c49b1d37468cb6f74256444d9a79b2ce7dc3db1d7c66416e79ce9391436e4eecb7af375724a68d051baf94082218039e40a00823c74f2d7171e151b022a324324,0x2d26d7124ce274d81e9,0x4d1c91ac1b5c4aabb49b60a83eb624,0x9a39235837f4560c3a39fa773762b5d9df8457be54c1a967fe0974d52e6440dcf9a1cf3f3794872dd90fe641de499a3a21b946e5e0a9f9f6e7e714d0d1c5041c6f61c67ddce57b0976b1ed20da2bb9ef54a83eb62463d670cf0cb98dfb38b8c44599df211436966cdfdc69c12ba75756f4b0321b,0x5c33de292768b6a4ac87bb45f722e83acd1983960dd3a856cb67cea4add5e9d41f5b123d3041eb9f7608098ba54,0x6f18059d1f1a0852ae72bd6b1b6af68aee7ee62e952a0fad8919cdb1df7a4e190db9f7,0x4fd3dba45de41033c7220c51f776907fc814d0efa997d05a47a96b0954bba1cb3a3e1072bda2bad63a83eb624386436e7ddb63b038db1a52aedabd5e9ceb4ee939ff8c44599db8d382574eaeade9e4,0x19949150397c8d17160d8807ef551ed01d40d8caa07fd1d01a9a1072bdb57b45757a73ab834e9067d273fe1f8dcfb9731bf6716c86c91e9,0xdc11174e5fe6c8440d6b7b9f3045f78c02c688982a0fad8919cdb1df98ba6656e34d909ba07574eaeade954,0x152ae3455ed805acabbc4c5a2dac283ac877b3072bcba750adcea4add5e9d41f5b12339b63bf013174ccadc69b213740eae9d5d5bd2a81eba0b60,0x6f18059f971a8a52ae7dddb57b483741ee82e62e9995b8d36426e81d5d3b39b5756c77de9a83eb62454,0x3ce9e535f6595859746adf528e07609f0a969b9ae948388f92e2a,0x6f5ef518d37c92107c3df9f0ba4d85f31e9b567e6796e8f8144d41f85b02f5c843bf46a6c39742f1024d33cfd0e0bff6abd13ae00941a882c0080a612c2d314700,0x872488dd0bb4cf6aff1685fb94431d82ac7fc303a2172dcf62b716d3801c00,0x5d0d8c83a6d14a1b549d7086743fa1d8c50c1280405309616ad1c142,0xa71fef63823f5f03d7997d567ed8bd799747ce451879507e16c4b4f79bb6329f2c789bc56684435a19ac4860387165f7aa0d4802cde68865300,0x2f8afa3cab3b3a3c33e35adec89db8301c216b532b12e1a7f74b4f52cfeb46d685943a27d843b3865fea04a0e21014c270585a,0x31c9b8d38f8e07ef57d,0x4b94c3fa6109b377c5d17c5041e57937c04596517987936ffe4c1afcacec31dd6d123ef8e8f134d22dab7eaacf8d6b798248ed9382d54e527e50dc68ae8aeb9e05a59f12e166c33b50c094070ea401c1e1b1bab0b568e0a13a23484a,0x7995f479567674783d4a49c45a28a92b19b970869d38617b206cf6f46de7c710559df8da868dcdd8fad62f22838b691014c200,0x349b13dfa8631d68ff27a93e75f6f5e6518793de6acec3c4dabfba3c68050f50749880cd624301c38b2fbd0e5071366a40065300,0x2301da9dcbe4eff59211cd5d5d1d92a4acd0580,0x591cd4e24f771a2ba3f,0x1748712ba376e7466e88d0ad209212988688905805e9c,0x1e0527634ba37c8,0xdc27111b64c75aafacb3d2448390ab8c230d8ed2bc947a024acdd25a62e26c11584505b3576682621a221014c2,0xe422bb512c6221bc150d58c4f18b6a28e690296303c603a86e1f3e49c1c0aa33a8b2094a21413fdcb79181e748ee93d7040530870b8a90580,0x692159e9acb482356277a1d,0x1ef4d37deb208c6a6d38fc9210411c7c3df9f09a4dff749b0be6854f4dab3f0a2b6796e8f8d5ec289a83f0d6ad8e95c641d33147275c16168fd0476788800,0x53e9beb586c3f19563afee810047fc399f9f122fc2b493d96ba5703171ab627af32be304f56acba5b7678881218284382ad57a2dc68c93a7cb92c96c10b8ab51058070585a00,0xa1a30559e5b7a33d362cdd32c7c9d8d00,0x4b4b95a381cf89eb95200ffa1d31ec524f65b6a865f,0x2a2bf49af915aa9fcf164f2bcb31bd0549f15ab42dd33a5c34b4337f5b1060a92f8d4a1783abe0de1a412092128e1d480383c36daa60d5e84cc08865f00,0x1e8634a9963e164adfc5a16a4970c60d186fa5a1474b57beb709287ebc88db280759d3032ad5b1d35aa1beaa604484add75201099811699e17ecb97000,0x2b69403747a0923a7434e7e493f3a90c10167b82cb2d1a41dbba638d5b1ca20c848c0a10e076d57a04d48000,0xa4775e5f0e9ad5f8d3794552075609bff220602b09280400,0x4d9b9fd3745f141126f828bcd06bf2b091f7c746adfaab3e3165d3b9e5711658dbff9231dd6d3078149fcd3c2d70c91d943a7374dee97cb94c42e3421e25c19acd257f0ced430220904909541ba96d31c174613875200e0f0d8dd585a,0x66a1520a46fcf3c601899692d824494c9598734cf74bef417ec40d93a9818ed9bdb1ff4bae181cb73a158acd5f510580,0x1105a36283ddca58f489438f188a95b3166598d30475191ab4b360eb3b04a6183c325bc644c4c481923f948d5b67a2176f46dccc71054e29f00da868ce378d23eb58b68a6db0dc32012085d184e1d480383c366e484a00,0x9da69fca903b3fc8b45996637a0a98e183e4dde1456b287c36d100,0x28f5cb20d4837b69db949a2b7352,0xedb94c1aae1d1eba3532c0a483e31f8ea2e2d1665bc9255d43912b6e81147ec00,0x2a69c867acb3635698da2c2ea3e097b63d3736f0b15306af24240c91fb2b285b9e11cd687edb7d3d5d4a08d583aceb7ef30aa32065b0947c4a8092b37506e9fdb9d3daf2c4e2d0e022425310d116ea82acb402e8c270ea401c1e1b1bb6006ba5300,0x27c56953ecf41327b4cf67a348b20a4332c47ae44adb2ee82a37042e2a00,0xf41ed32a518fa452b641a6954253a30b544ebcea5e3d8341ab8943237e24fd95101eeaa2df5561050da425cd526033d8214c210e6e889db5eb6cd8676a1811042e2a00,0x882d1b141eee52c7a4498241ccf8993131c76db3d0e3a1ab1c633806d454691f5b61b70bc86e484a00,0xc1a8f5f6d2cca5217ab873a868d4ce019126f6f40e07fc0cab,0x54d390cf5966c6ad31b4585d51af2a1f8f533f802ca907326aa55611b6fe0a845c195d625405d4f8b9b4daf1d04a72b120edcea6f0945ee350ca19df852f080977a442f38890f24866e6c3815466e992681294428f51ca0466396f2300b8c8140c41e68fe74ea4c17ba6a06ba533747010b8a9212988688b75596805d184e1d480383c3600,0x1751716fe0b2312c15e4a3531cce35ef61636646ec8dfc12948c495ed5829a7b8218ef6c7b249d54f0b1531ede444e51912adb36b632f8eb4372e2ed57c523e3320b1c04821a2200,0x2feb5a3cd63b632f0a0c414bb345d15a8d00,0x96322905f60e9394d14bf0602bdd00,0x4286118dfe2b8356e794eda3efd1e19623eb26e7aceacde1d879f67f5ad7146ab5eb179284fae4cbd5221c24eabc7d988f35436f6f54d682e0197c329ee2c3a235a041a2210140d6e139919f3ba2b51a70786ddc66aa374200,0x14786583efd1f5eda4dcf297147acae0d79f7556baa1b00,0x190645094eaa803d4eaed1af121064dcea31b4216cf4fa1f67f5b59a4a3e029dc26541e910dce27cb72bf20e055191254d12944284d0872de46085401e3a756e843808b820281ab37719b95709cc8cf9dd15a8d383c362e2a00,0x28f0cb07dfa3bb68a3949e3f5707eeaad75c00,0x190645094eaa803d4eb0d1a5af13ca6420c9b9d4636842d9e9f43ecfeb6b34947c053b8a0f4886e713e7c838154654d129442821cb7918401e3a9c5e757f95dd70668e0217152e080a06a9cc8cf9dd15a8d383c3600,0x5a1f9732850fe48a130dcd942b08404d81aeb1f8d257f0ced430220890945b4c71d53baab174613875200e0f0db75,0x11229261c38bd0dae70c7d04,0x3f830ea2c2889c363d00,0x1fc56e63194856da8c7c7dfb1b34786420cb107ba3ef2626f6008d9b00,0x3383cbc31a014eb4f0d75af16bc3b0f3ecfefc3dad4da0fb762a6194f72fa48819890b247f62ffa203e52d12dcf08d0fd3d62feba9413382bd5221c24a0c4a4acdd67885355b6209c95eeb833788701188688905804e6467cee8ad469c1e1b3233da440503500,0x4e37b45338a6426db99b43f94287f24506e6ca15809b75b6dceb2dd53baab1746138753758004383c3682484a,0x57d7c55821744c609e09ed2ddad33416bc75,0x3e011cc73adf9387be472453fd760f5a4354f3c84e5b6c97f328d6cc93db,0x16a87bccc9fcfb9628224df051799f9f125ba5d34c085f11616eb9fe839206646eb8d4f791d30e165a1d391d7890b4b452847aa9297b553099f9ae0024f88120ef44fd04ae58a3efa052e8100,0x64d51629f8fe7be6f24af6a86973d99,0x2fdccf9e1f0843a57b950575de2c2dd73fd07240cc8d32692d392247ef9175d63cbb3c44093553aa0ea6099e3c94bfd1d17353f4a104a01d5a93986c6365607cf350b333e21014c2be7fb4dae58a3efa052e8142d200,0x4d53be284b74bb67c128efe2e004314a618a7aa5c3094b5da97f00]
def reason7 : Array Nat := #[0x423c2e5e6fa7e1e7c09ffaab237cf4ef96e1be5f53af74b43923f640cc8cb41b629ebaf3422ad2e2be7fb4dae58a3efa052e81,0x90072d8a9dbcd5aa38f31f79c1a22,0xe4b14e43814cb54b00,0x2c13d699a,0xe22595ea40fa4b8678232d40553ee33ce953f85bf4aa5db98a49c7f8be0b74b1bee4cfa34887092830e946bb65096e36cfecfd0400,0x1120e755e85cf7d,0x700a3bc536cb9e3425d85b71b20760eec3ee139919f3ba2b7b1e346866fe05d7de8211c1e1b7c5a6967adf5fe96fb7dc66880a613b03be7fb4d00,0x4b11dc4451af4eebb6631558279ddb74f456761f46fb0df73c6b99a545fa82d2860fc8803b510e44828214edb90c2035471e3a63eeebfe7179d89bb031a22f8b4d2cf7b8cdbe7fb4d5c1014c200,0x5f1354edd2d09f0481991db3e2a3473a6e4e4d08da13700,0x1719e16a40f6e6e1271fe2f82dd2c811a391228a3a588f3c80b8e03bf499d8da9e7d000,0x2f89a733bb7202a9a8b3baec0936700,0xa3cf202e597ea3a4c28802366dd91a347200e54edaf3b1f1adea35fd1411898e17f2f6957516a42822f86101aa3ffb943c74c7dee1693819210eb0c954eac23839a180f1520be46bb175cbe443f853bb4dc23378868887520ce5c55c4fc5a6967b0c1cdf18d900,0xf2223ee15,0x31c9c3ff5d839d67a897f161609fdaa9b54775de133d391d5c1d2,0x779bdfa2e70a449f709aaecbcf59a3492fc9b0b56358e22bcecfa5cf666e524bff47d6d893e66ec7cdde0e6f9cd3a05a939581f3cd42cccc151d30f05331c00,0x2496ce9ad50b39a6f0724675207562490fe4436af014bb2b23625ed1e00,0x124b6919ce9484d125da9121f09c65b5d05c04b9f14a4af00,0x156d61693a3718e893c93585093b48d68b9d21de071eacec9cbe026abb3b887e83a1bb375636f8ac7df9a15f31ca3f004621e00,0x2132daa79aacc893bb86e5485127fd1d670a624471fbaec47ccfdd6787666289cd308767e123c7812816a4e61b18d9581f3cd42cccf15a600,0x1d635f6c8ab6c1ac71456d09db5be02134cb1591a41f00,0x5912cd8481ee2fdc6785bacdc9c1f271e24dc38089a115890a80a49d3b47c009be14b7b76d52145bf10a167ad43b784aa90a72077e30ed0d50df5022cad49cd02169104d03c72641f60d8c1e1972caed88dcbaa8de1b18d900,0xbeaecfc01f8413e73adf2cb42dfec945ab2b0a59fdab23fa1c1e,0x5f5767e010c209eddcaed3c0b7828f6f9ff2b7cb,0xa16b2843b09120a721876a6ed2c9907d97209408ead49cb2bb6236df5fe96fb70d8c6cac0f9e6a16666974f15209a,0x1527255ac85629970,0x570411d142c144a547f776e0231c23a56f1071f2ea43ecec342ad216bc7500,0x216b8cf6e54f9b59b460640ed7d4ed96db1252e78509a10229c60854052478e98fbcdb38bced5ddadbb2bc552e9d5260d4b064210b2fbeb0a34d40d64cf60ec9c39bc330c38083444c46c839e7b8c6cacad49cd037d7fa5bedbadf,0x875222508e93b28633d499048b9bb533f34a64c8341621a22,0x11c4bf98da459c7dc8,0x2d5fc911850f2da624cc87557a294bdaa1d92476ddb58df76e97e0f8b14965b1cce43900,0xd221d08896bae590128f39bb317eab1,0x8e17354f68be24a8337084d5275b2dd2f156428f7e0a02ec0e11cd63ffe2e03b6b76df14965b76e61cb0efce5db3df221fc2859bf4dc2e2621a2234718d98078142d26faff4b7db00,0x1d94407bf8a1c1f2948943061c248909ba4b44b0c722786911b749c0c7fc91525ea67e6b43e2d34b3d00,0x143a64ac62b28a942b62d5c7bc05aecdceb3125a4c9a39043316b10400,0xa1d3d68c35f64aa1eb566f9651fcd63fcac92ca85b7cf76d70e96d73156f6bb7f094159a98b650e3b1d9b3c42971c216fce9861bc64276e351c46d1f5b61e402113f6e484a00,0x258c8a41bd83b4e5,0x164760b291205cf139f0c4f57e1adedc2863f148d1dc3a345ae30dc65c92f016bf2ecdceb13f7625acd9347a600,0x76291919e2c0c5207b8c3719e16b7370938fd63d5e707d19bdb8927b3c284d081eff088c10a80a60f5d1e3a097e8c577174c4aab249eec906f74cb3390d63928e1253636710b7e70400,0x9a1daa4488cb6b96d3,0xa24f27461422cf0d520c4d278e5a400,0xc9364a331ff3d6786b7bf0a449e4e8d5b585ae32e2d4816906cb191d8772efceb1b0b35f6ac4e7e9895358e6ab6bb6f96dacda13b543111ff2b32df3ddc9bdaee3d8d9c42df9cc2a8c8196c404931bb831c04c6365c1e050b49bebfd2df6ec00d76eecc2d991903b7b805b92129db1acad49cd03adf1a226200,0x419406a9b71e2a46bb9b035dbbe31b2eb7d917b73b63484a,0x24d1f59985a1d3525ea4ee3381158746900,0x923488fee78b031477655c1014144a5bb51b02f1384641fd0f5ec318b4a1af11b6ccdd8ffa99f1d595db11b00,0x42d7196dca9eb2d26882d991bba731594584ae07e95d75519e43ba312415680a1342251ac731c86085406afea4e20f1d2a1f540738bcee7e016e76c6b2b5272eb7e0921298b851c1a22a0,0x1ac6b53e5fb7768a0bcccd00,0x953d07ce98dd2d95b118850bc1d5d526461f6ee352e8762a2d6a1b58782d3e5d338a985ad1213308ef9a00,0x4a01f42da19bc333983c034a783ce015d31d94403d70c4624838cc838c10b5ab2195ddd98d434d5dd787732000,0x18e4e3ffaf7a7a842fbe1ccf30f2acfcece8f83cf0a0fc2e510241d48d803a617a99362a2869e0bd8a6a000,0x405b2ce07be9e0c315994b260d0ab2dfeddddb76b4fae8c7cbeb0693dde7d4d3eff00f0b7656a4bf91eb52d776ed887731c624266546ea64f411a229a20,0x2a2bf49af915aa9fcf164f2bcb31bd0549f4415a0eaca1793bbcc72ce1383c3600,0x12a4fba0ad634a1dcb290b268eacd86fe61d2d5eda1794cf6a86fa89d,0x1752e470ce89879353cf44f4bacb823555a028233061031078e9688abac06bb755c21050fbbc71386ef0f59855ee352e8762a2d6a1b58782c2e9a7cba6ca2e2a653684cc5008970d30b5a2,0x15450d7786782f715b4337d4a199cc1e01a530b5a2,0x1366e7f4dd17c50449be0a2f341afcac247c79f1d1ab784ffd559f18b2e9dcf2bb75711658dbff9231dd6d3078149f97254d70ca010e1383c36,0x306ba973a26250c8e1a72f53cf1d44f4b30c7bacb823557b0201b4050433a350f306102c184de20f1d5c375b5a4e3c5724b0eab21e2f9470143ee6b47b687eef4cc0c9b0b8a99930b59a2000,0x13056de03c16a4fd0d6c56a8b53bd7779ed70dde5a5bd6a99f4f4a1ddf9002310d115051329bea7851c66,0x14fa6fad676a9f6dc9,0xcf5265a491cc57a73f77be9dcf380590b2ee41ddc6a50bdc5ce585155dd746a9,0x42bd546ef650e80a784f390d575516a77c7bc6ab7acbbdd1,0x49419d29dbcd3394805287765dcfab992014d1daa37f4d16e4942fa83aacb7ef30326c71701bd,0x26a1ce8dc806eb461e69fd3d78b4fbe3dce9eaca14646fedd8c28201e9faa726ec9a09fd00a148cf09e70ddb437115d616ea8b2b76a77d6270db05bbe74b411947e037b9cd330a2abba84cbbdd1,0x2d3cc1d3926b6a4e8eaee700b65ea852327,0x4d3f8b4b903dce6a1d1918d9d1b6ec614101bfc375c420f4fd53936e4fd0743b26826783cf0980a86e72a29ebd3c1b6360bc65df9e206470c4e6490fd2c9cb37c605958d0a7ab5651fda7cf6ff620ec923928be45df7b2ef7447011947e037aa8de9985155dd42,0x6b13e9e32352ddf9a06b4d87fd9c813d5d69a6308baf0923b877798e5b187,0x3dc9d1390a25defeb28c4d1c1b40504660c20620f1d2d2c387b123b2486cebc2602e990c2d87097151c1e1b6037b9cb0a2abba9ab783407680fd3d2804,0x26d5d1999d1b4feea2eeb140450a084fa6a1ecda3faa726c6a58edb166f64d04c48fa06b3c2602a8db62a79c3bac91dff21b88d8bd5d6c56813d51656ed4effddfdb5c32877ee9cbd437c728779846adb5efa6249e9a858b615ad1b783ce5ded8853e24dd148e085c54c4d79cd18265462abba80ed01fd9bc6f53c28e24252616bb544eead099811,0xb0a431c741b5cb534ed84dc3db20ba2155dd,0xf9282e28c7104b4629a8baffc20a181e9c,0x57137b88036b14144a500,0x14dee742d73b9109014ed49ffbf324a35daf03e3814fcc2e4f6265b075307b267b0a2a17ed20,0x451bb51d462c3d7788a5b31bee78a8d7517ea1e4b95e8872228f02f5175ff84f04e95977bbd942067ed0a4c8dffed427670786c6ae037acc985ad104201d050c0f2cacade81c0bcda08d0cb2189c70c0caa920700ed1998938a7cdb0fb2a300,0x2a30d413fbaf3e558e28d70437c235a212eb2bec29ddeccaba882f3c23378930b5a200,0x29bdce85ae1b531011450d9f93ffe863659babb283c2533d8ebf2e7a89d,0x7a0f699528c470cfa454eb656c83429d1307972ad12cababacaab08287de0fb80f00,0x8ebf84055e39ede11a72f8e987b132fa60f64cf60f06ca1e0be774ad0a6bf700ee08dc07cb2d38da02820313b2b7cc1840c41e3a63eea7ce6d9c544f54bc954de01f130cf01d30b5b3768111c042e2a1a22a26536d87d951bbab,0x47fba1bff46303915122926e81c0d58f1738746f73a4bb8619760ca1d9d4b8e46aec5227e5aa5d76fde98609fcf78cab2354ec6498992936a642fe6633db67b8036f4638b420a8da964d0d19ba3eb6436b1790291c1208d16e484a00,0x1fc523e8668d5fced00,0x6927b6031fd6d13d57de647956767478d254188a000,0x1af4e5c44d0b14920dfa3f916871eb31200,0x3cc93e71e7f9768e78786710f0dde178e715ead80c3cd100,0x1c46bd2ca447df3c4dec31bb765a5611668f48b79f466e1c0aa5a3129442b3572de461e1d9f2f463eae7bcc789ed3a02078d4bc08a776e2eebf4569660bef08cde21c9f6c924f6d83dc54c2d6898e1b38f426600,0x1d0eca959dfb67d,0x5bb183cf4669ee7bbd36385171e179c375db17abac2dda9b1db6061b3230788760f0fd8e1b3338fa29a,0x1d94421114a470ac01d300e32126c6fa4acb3534e433d9aba62d85ed161788e1e2db18248289b0db29f,0x13c26869223545b1d98a76c0c369ebccaf8c13d5ab2cbbe998afba2c2b5a3ce67d,0x4d148edfc786e7acde19c726f33e967cbde1d8e382446f691014c2b000,0x28cdc7fb8566a30f14cf13d7bad1b01e4e4ad0bc083aacfdadfbcc0c9b119a8f79d8b8eb62713fe3c3d8cdb3c3383c36826e484a9f5b100,0x1af711a42c9e47de189d2f466e6fecf137b6a2fce0bb30cc7586694c541659f96cbb4ae080ff7f614d45d7f82f3c23567d70fe108075dc840dae793213bc06f6950a181e9c00,0x166af680ebc13b078b6609a5e95684c9a0282259aa7306101b1de20f1d2a33540738bcf12de2b903c4f423e4a3c9893dd92d84d09db60f9f4e0f0db851c1a22155ddc06e484a6c16498de15bc27355bda271589947bbab,0x4491b53b0df05bbff7dbbb71b805e666f1329b00,0x5abfba8bfe4a1d9437751e9c7c89d0ec,0x689d6517bb405660c620f3c67d66157b8a72ba963b4261eca26dbee6b5362b825b0db29f,0x1534eb2cc867a62d85d6178d6cad533a0cb7ef101f12a02214de03d8a1e2d4cfbdb049068344d86d94fb6df841a22,0x26876a97f250eca1bf7321dac73eb9930b7ef725a0927928f316e9a3ed31891fb37366d6f0b0ad69dc5a2155dd,0x533fb2ad155980ce2202a87e71e03af078b78df04bc73036c1e31b61b653f083444d49cc8e68ba30b62b,0x312b538d7c444ffd,0x1343b54bf9287650dcda988a6cfe38589e62727f25a179964d56dbddbabd12caec759b39f75578d12b3b60635ee187fbc7b6fbf8e91ab2496cf0de3ba4f33049ee64c49db05d4e6a1859211b15b9a9eaea50f17c931bc2b6e784e6ab7b44e2bbab1c0482484a621a22,0x203ced9761684e02dc6c9ab942279a9faa5fc253c4c52666193c12b100,0x388d7a58d98d1d609eb82028528a2035ceeb9a8b3c45590423e6a7ceedc724c848df7ae507d9a67cd484fa183387eb4b6240f20c103849ca99c87256607e89ecef9a500,0x2e33d38785a0e8db98eb849c7a6efc0650e138fd96f6f2ea43ae9fcb09621314f8b864f2076be0dedd95aca973d2e9a5bf4c0840d790fd43aa7b3a65e8990d26097cd288a71c0a18c87250e127200,0x880a3abb295413de7b743306e3f72eb587a393a237c8df7441fa82f00,0x4405170a547513f96223f479e89dc80b90131adf7e9a9f26424514236699c8953ce761d1a391c33e50a5ee0303042e2a00,0x1e76f16e2e8c68ee45347f20b02129c012641ee421d4f3f4ada85338a81f7f7d1e49baaaa9127ea791e96a16855b945c54e11d16d91af3c3628042000,0x8a14a2078fdd61cb28273c8f79edd0bfb306e3f72e87f98f4727446f91beec2282f00,0x1447e8a4d13bbb1f2026b97e88132a871adeec6da4b933353cef25dc238e179578b28f9dc2e2386852dd5224ef26ca010688aad2a00,0x880a2e14a8ea27f2c447e8f3d13b9017202635befd353e4c28a12008d9b34ceec8cec3a34700,0x289dd11f901345277eb547261adea76dd8d93330c9e1dbc81e51af3c9f1d5193e7701818f1b63eea49321a4dc2387093911fb50669ee4582c4385e55e2ca2e754893bc9b28044e6409ff252840850c0f04201d2e23297a34441a0ead2a00,0xf3b78b717463477229a3f90581094e009320f72106a09fa16d4299c540fbfbe8f29d55ea7936855c6888652f728341d5a5c10812528409d070939273204ff2a45b614303cb891af3c36280400,0x2ea6c29786712486885cdcda338ad50320bdc0d795784943c8b6576c47d16d821770a34443c6c7378683ab549656ea0ace0210228fb9850c494a1022489a429d5d27a8c171b47f05651de478705d184309e22e25446bcf3b16a58a4766228e08868f0f966c1cce19c8b0589c238ca5ebc7f,0x15c104dee28742ca13f7321dabf324a35db4acbaf03fd9a14fd727ed4d169ecdc5,0x2b8209bdc50e85942736a6229b3fe863659babe12ca0c75f9724ea67b84,0x9ed3e8462a6453e237f2095a99cc1e59d13a16899575955595ea796ea0bca1e59acbd290272f4b7ec2c755260aae08e614aa65abbaca6e89e57f611a3da0456a5e40a47e14706888737d824c869304be6958b28341d5a5c54cadd4158ca5e9c1e1b04201d050c0f3466181955388b8bc7f00,0x93211f4226ee9ec9806997a,0x2068337ea024ceaaea801a2595c3759844f57528041a22174610c26403c956e2426e11c652f5212a556516e07e1179761a4d89a3331328341d5a5c5414303cb8bc7f,0x31cf2ce61423e99d8ba5c992ebda056f422744e2d8acd5fd2c96a5e5fb629ece999f5e6190064f314f1094e0dd2baeb70f4f844909bcbb300e127213268120a13421415b847c96a9cc721821502f89919549c41e3a69434997ab8bc7f1a622204383c36484a00,0x53c1990d261c00e982c96c63b8177,0x1975255a45bbb553d9d28ca99d4fdde2a9ac895ea1475236e923e693a9a45f72070ab35b,0x6b13e9e32fab61cf3320cf69d1cc14f9a9fb3e3eacaf142e9eed504107198c99a2cffdad581ad87ecd6a575981172539f9247744e5e37a96b6638909468a4d6dec33805b2073ff8b4380b190675dd8afb5a7daba4f4d9cdb087e35cdaf7b2774d43d0d961a7c3f3bcc700,0x5f5625beb80430eaff49cebb95bed8eb40bcd36f9ff2b7cb761906f075dce69b46bfc5a1c0584331ab69a87ad79cd1820d46f31d8afb5a7da00,0x9d2496d20ba46788485e1b5760a58956461d5c4100,0x4935b8c748d616ef2b6b4806acec9d19397c04d57676d65de6dc4208d6acd1481d1ab1b563ed87ff1687017d48fa368e2276dadbb5b31c00,0x1887812760e6250b3874379be58c8d36c35ab00,0x156471485380de2d595a4b7982516822dbfdbce3261a9683edbffb2bb6852e9b11f96522fa46348def8fdcde010f35f58923924f62bee8b5a726b60fcc6ada6ad79cd182dab34e5e37a96b6638909468a4d4aeb30239c02d9039ffc5a1c059729810c323e8da3889db6b6e0687ae0b0b420bcc700,0xa46b53f664bc60e9bc1d74e7bebccf4c1ed0cb291bdf1fb9bc1210854a675dd69799640f39da8e54c5778d0859ba986768111f521296168419f59ffb5b31c6b5760069a2924a94b5d70d3e368e2276dadb935b07e6356d350f5af39a3059c02d9039ffc5a1c05bcc700,0x1395c18559ab83a6064d9a934169c8341,0x5c65a40b0b4b15b5b224e8c9cfec1aadf2daa1fcaccb7cf7726d65c455bb8f30326c6a3953a5abae0eb337362b60fadd179debd54a80c193b5b9018624c6f3af3805b226b60e7c1d183f334fc46ada93402f74d40d64cf60d79dadbb80b6b56d6cc3da034472092129e63e3319300,0x7bd15ef7a9fc3468a9264d7e545ed5fa41f0d49fc2755c2e3892e970e0af6f560b929ecef9a5]
def reason8 : Array Nat := #[0x13dc6dc73fcf639a7b161eac9aa3351f748c1b5d2e755c0b3f43ccbcf73e5746d22736c291f9211fe242274dba86b3c9d87b0531175c9d8e4324afb484f8b257756ac00,0x20ddda6f85e7,0xdeae4844cdb894108fb16b,0x66934e6776d59a14d459dd7de6c9e81ac4627c329d57a602cfba9b3d086a5ddcb6fcf2f3ecec3f811120e582988bae4ec721925257756ac00,0x9dd7b2a1508f9ddbe2ba507df0a427fed00,0x8d14570a35167cab247ccd39f0b34dd2776e853baf64f40e9b750d67929c6f42d0aba18300,0x429e678d5936634642d765632a5d34bbe7c1d18cb2c3d0f3650afb031cc47f7d54a6a92d231a4cb60381e7876201d5a09b6102726e1021e83a5295dd59957d63cff0e6e5ea6360b5304e4b14b6e07b01d1d6a59107d779058e8d579e7e0444838504c876bfc00,0xdd071fcfb81874d1616649ce7d24dee40e83c9bfd22f9f0f,0x10e96ba9a4eb59b0702de6cf42f45e8db4a4780e6d9d9300,0x64596721696157a36a0fe9f0b744a9a3582917839b6b49ccdf6811b057b2dbf4c99ac42c585d324a00,0x25dbceeb9167a14f0d9ddb,0x25dbcd459043564d839a73,0x2ecade8da5d3e443a5a697a4ef48d523b0512f184ad5b0523fc59df27749abac0f1372d66b769c0764cd900,0x5996809e11bbb00a25482278a,0xc8b2ce4284a3338b6f51872481e6d10b78b1451bb8133502f4bccbb844300,0x2dd129ec7b6161e134cd51a133ba78b854226427fed00,0x1366f16e474cef5649e8ccd1bfbd378eb643902096eccb4f0c0e890437a66757fe9c35b1a55e95827b367a1e65e8fe20307a60c7750d6793b0e2c082429e0444838d9ac3a79697556fb29a86a5b2728d506062e965f324a00,0x659915a5c8522f96df,0xab26a2cd39adcb365e9fcd2f48e5a890ec243d54524dfe3e8c2a4d5fb300889070a0e8d500,0x140125c51a2a8fae9d00,0x2cc8a816928ccc6b210a91662594262d187a8f4dba86b8ecf2a90ca699977bd48b3b961aa69b36314a14abd43744a9601e78201d5b08184087a76b03c4dcb59ad965f060795e0444838504cfe543520c489c304aadf3d1300,0x184086c6e76413c3c6091ed44bfbad6861e67964a03c8ba68057c85b8b96a5cff6574c682ed2a8ad3ebf8fa2cec2ad44c9abb51430bb00,0x1785a60096e54872a11c6c857ccd,0x7dd96789914632147a6a43dc31c723cee3d398eae93434150b9c707274acd6d9ab335ce410fa100,0x1024626cc82ad2baf1c0b028e7745eaba86f5da6fc0e6c6e5e81aff4267c483ec84fa847507f5d6979c0dcecec98b1067324a00,0x2aeda0f3be0521e53df2191659f7544ba84730ae8e67af23d8249a1a0a823cd941d12a581e07520421eadbd537a9ec0b11fb94603857f4c598bbd4b629794d9ac3a793250f44c1a086d00,0x2a2bcc0849cf1fcf6e763084193082c2f49b1b8b900df3182fb28f166fda5a9ba4ab5a4fd7f8846b675dd10de9f5ec9ca,0x7dd96789914632147a6a43dc31c731e9cc7268618a32700,0x13d8e2c3db8d39c4aacdb1a870866746ed9e047e9bd67d035fe84cf8918ba0fb02213ecca11d41fad575a4f5e701d4f6e76764c5989db14336483bb11712146079900,0xe3ae28d23fa027eb0c44974609935807a79e080756c2061021eb5a8bb3013544de5a052c83db333e8588bbd537ac6dfcd5b15699621bd3ebce1667045eafe5350d4b648db7c3994506abd13a8068200,0x1555e8fa52109d4e11a56c96482451ec85e9f96df,0x2d841083c10f50ceb594bf02de059c2d7f42f5cf91548eb03c4dcb59adfe5403410842b74ee874b2c3d6f6a7101b9844726410485181e1699d2838767e6e4091adbd13,0x96a08edb39b0c6bb8a75f5564895fc818a774c711d4f5dce1d9f9b9285e0dcd5102babc4223fa28d6ddd6a2760d4f3cc997a27500d04201d2cb0f5bda900,0x71d48d6e28c78437a01025cb127481afa2a091d4d8a2a581e169980bfd00,0x36d12acadc316c9ec7e240820587e8331026c1cd7fad0eb68f1c084cd2a3b0341b5676e8dd3d7fe213507dbb2bcb581484ba615dd9999b3ccb113064ef54c221bd7b4bf67c1d18cb2c083d6f0e6e0cd4c1651d1abe0444838ac6d58fb66b0e9e4c943d1300,0xa1e74327a0876cd7fa9b68465e2b81cc78f8770ce53de156ba6656d493accb5256b31dca7b6ab726edc0ca57b06f44c996aecc0ca2800,0xb71ec33db673bc5979a6f0835567c3e1035a35b0d31d224003cd9e58f33ef0a26f4ff7d69be5bcfed8e0bd60ddc1bd85ff2dbe857d885b14700,0x8c1b6e3694bc353e34c6951ce99b543,0x27b1db8587c4acf3ed9ba409c91279b442de2c517b1e427fed00,0x48fd872f5446f63dd7b970a2a7ce216aa6893c091b3bd93be61dec56fb500,0x4f6d8b2f6edb625d86d9dc409041a24f23e66d10a7676f16288c43385edaddaa19d574bf6951c650e3e968c561ecb9bdf37df6cdd0ceaf9d7362b7da87373a3558100,0x1494eebdc8fdfda969f85ba5612d6e972c971cee5871dcf76764e2e39099efaaced265ab1b1e563e40d0adb0e51c2043d9b38e276424efca283b7b2f216f022241c61dec56fb52bbe227db8189cb00,0x27d188cab016bd037b3e91d0f32c44dec587376a5b819107d7458e8d5113ff4de3f0867f6267e04448385044fc345b13fa626663c6d8a3f5064b564d4d8c7b62ae193de79bd8700,0x17f4d53aab34a5a9b5d3778cab7438e69c1ce27b54f38ef8e86add2d503a9ff34c6772c2659700f73b9e28a9f33b3f109d673b2675cd877b55300,0x19a4d53b74b0d4ee59a633b9e51ac9c5b0ef00,0x316a123130900c29c638d55ae422cd5b59b13a3272ede2c517b572c1c1ebfaaadf089f00,0x5c63a707ab5d15b5838f4dde4e8c9cba5a28aaaecec3d0e96587b5f8ea49749363c40d90810f69d607b52e4dd127acc70259968d6e15669631ecaef889ffa470a2f19d5919b9868b627e26e5acddfb5a626663c6d8abb147ea0c96c94cb65874b7b46193dec3bcf300,0xc8b90cb28ccd09bd5c962583aea2dff4600a9d66,0x5c909588b6586039ea387b8eaa0753fe5ca7ce61a15851ca31a08d2681455edbac0f6a5c9bacc75996aaed9170e680d0aa1d4a7a9a4d4c9a79b05b14a0f6cd2188796cb0e96f68e984d2667968f1b628ecddd8abb34bea065fda864f0c96c3bdec3f86511120e143cf300,0x16afe442d0cf96ab8a574ba2170af65b7dc9d8e4,0x55935166a3da838c1b237694bd2919f0ca755f79,0x2306cd47a52f564f8d458ca923cb55b4a442c515b57f6af6143d9efefa1ceba441d31,0x853d234442d192d56329f252f5f5e87c73dc71e206c84087b86847f8907d8167604d9e87997b7e94a57756ac144647ac84dbcff0ed6d97c3a3fe133602c4cac8ff9d1abae9107229e1a4ec14c5c9d8e4,0xbb6f760628c42893c091b5b2037b262dccb10b00,0x102449e8d7e21221628b6bb6a86223d2a39f462b0f73ed9dc9864fb000,0x429e91a22168c96ab,0x5db7bb03,0x6ad56d6e32c9d1a40b481e308f7c899bb97273e28bddb713e80aa1da4b88abb000,0x2adaead2746e32c1d1a70b4e1e0e5dd09cfa6ef1452d6a86f75d2a38ca7d18ac3ddf6856728c21ee9a8b65e5ae86970d0643ad8b5ceac850b93b1c81a3d8b9bb930c9ec56fb51157f4864b1cb000,0x2adac9d1d5a893dc5f812128cde2d1ff623bc61c8893a3ef5870eec80d56df7b18909b213e80d07c83ed543a94f194db8a0d04464d4c9a785aa0847c6c5bde36052399621ec42e99dc9fd24ccc1f3864f0c96f72c8cbb9244ad8a5ec114f0d06b52f903498f1f62d62c389e94583cf323fec8cca52656f6ece8d5ecc000,0xa077a24a3ef4560d3baf429ddbba52978c331f2407024a8e470d1bd96d36d2e45cc8b786e700,0x1e2461a548372c93b39162559076ca38300,0x78969462611f78577a3481a48928ab3013def6e834f6d9dff165f829b0f3c1ef7ac271e81aff69fe84cc31e2dd507d86ac0cf369ccb69b032fc0f54c221b65b0faed06ddd6d1eaf3cd18e3a2119728531b06bd628ec4dd3d2656746a932426c8f5b65ffc00,0x3d6a2310b342d96af3ef9,0x18a269ec55c1f3864f00,0xd75e28436c96411de0f03b01b254bd53063c2cdac15b3b9dff8a,0x9828b351368cad05e05cafbd6746ff5c0578ccdcee81b000,0x789f7462611f78577a3481a4892c71fad,0x282a89b72be615d3d7926be071d481087c07a06bfd099f1107b41f6c8052d8120c7d6f43cca17342c6857e38395360d7bfe20426d2b7f5365f6cb6f7cff0997bf794ab5438ad4b68a53da6583ad73db4df034327f0fb61f5da0db873775afdb68f7beef79ca52656f6ede799d1aac63dabb303293d28b000,0x241a43c64a46b1854fddd1fd72e0e1cc6e9ee59499ac0829236359ffa937d747d705c5ec406eec42c82d82090a123bf022241c28cd6a1a9,0x61021b0ebb9001831e194691dd3a7a22ef4d2fd9f21c152c9cfc69617d103a58d61f65cb82e2f6202090a123bf022241c,0x9fc33c96308619319a45a906b0f0ebf48ee59fc633a30c1b02d66dbd847b14b,0x37290a62863d5ea06c3248b4946df1c7881b21020eabbe17444f90a1a464b9be,0x136867f8d186136d664deba4a30c81111e6af6df1d86f9cff423cce18d6e9adc5cc3659eda5b9ddb6f2416fc9699d00,0x1d35ad6e2e19b2a16d3809457f200,0x4c50cbd40d4916928d113e42869f11b7c71e206c84087c3f728c07885a640fa486520b65cb16bb200,0xad0b7c377c44483998237fe1,0x4f259fc30c18630c92d74b588075f8f274f48ee889f2148c346dbd195a16444838237cb9,0x2188518c37cb56af7b6a23b0a767dc495,0x23c4091ddb111843e42028eab8d3e2f465f19943f74ee97ec3a59617d7c56f89e9be16296fa86835a9639cd02fbe13138ef83c4bbcca0de8d4d4417660660b4a0fa236cb9070e811d02dd91c3b3f03b7f25062d66c6683776216416fc0889070a33500,0xb1a21aeba836e06f8dd418b5ca0fa5c9b19a416fc0889070a335,0x3a440648f0c2df1cfefa11e67,0x3a6b7170aff72c4480232538aabd63be0d0ed6af65da7f1,0x33808c6aef0d3afaab241d212d10b020f90dad0c7c7e70ecfca883b7bc7d1f22f2fd980416cb9c40412146b5750d4fa08db257e222c46ff811120e143187068200,0x50ad8316531462f547868ccc7dfdca82d361a08a7f3589c964fd6247c39193aba243ee9049d327affb948104542cc40d4ab43ab5cf78525768c0a49f81b41952e19da0bb62a14abe47324a0412146acc16941f7a8b906eec42cd8cd20b6f8eea1a9068212efe8236fc0889070a335ecc000,0xa1065b18ab2dea308ccd1e1d35ca82b14b00,0xe9b3eb5a8c186d5cf1b9d1b4666a2ed3fb984e289b045f278fbfc35625883d87091f4436394d2fd890f5762945e74c9ea824d0cd810465212fd9881a856875a96d1b41b62f0d73f814295600fb6d06ddd745f258977f46a6a208c928104853b3013db0cc16941f446d8387ea2e4d8cd20b7e0444838519abe3b00,0x1731f0ab5d35996b31db55b937295f29be3b2e7c1abb30328889070a335,0x2a99d537aa772116e0de61c8991130a2f7e3406e027035eecbc909d8bc1a8063f10c7366b4e5bb81b9b3347179c8b66d6cc9d8cbb3a32dd648b4cf6e6e74c82ce1814665932ba8826a00,0x3a6b5adc5c336542da49d9945308f6442de90a1a7c4615fee500,0xbd214442c68a299457,0x2d4ed4478477308d5461ce0d634fe65d8c7f198a2ccfa8d0cbe630c035112f7f688e4b2226c297173a6416b52df2fbea42b4c3634251b5a93d7a86b200,0x5a1c4448f8d7798aa4912f4e1,0xa237234eb29c6e1b1e32c56a6569e3e6b188a520da19f,0x8e63aa49fd8e9b2d63031089d9be6f0a1a3a4b9501b5b300,0x24ecd20da10c066235435ec733bc7b53ceb8b42470c1950db8bb4a4656a22ad6cf98f1da2aded2adb0a62ecb8b9d320f261fbce0be7356865cad1d501ac4f720ef4b8fb0a1a3a5ad9d80b352b563cff7beec61d919919711fee048fca57cb602812d0fdb3df6251d980b8bd92a92f95f3500,0x1320ec83eb114a6c8216e75,0x53b1bc7b06750ed80df3d91576dd6449c2e7834b4b4952256f75c34786831ce61a4df3bc94844083e67232ed39cdcb9b9b2dce0e1c1c5d8353203cc16295f2dae2f64a02812d0fdb3df62a4f6603173b238767e076fe450cabde7fbdf77caec61f3500,0x66934e6776d59a14d459dd7,0x4d53cd21ab74b34c6772ca399dcf1449d188b300,0x1354f3486add2cd319dcb28de773c51,0x356b8cb56d6902c9d1939f7d16308f7c8999223987a42869f43a24f020eae8dac2d1a8bf8cc8d8adadc37d06989743414707ad4b7baef98c895beac684a36a5ab0950e31251e47fcf847bb1c73a20c6952c833f5acc9cd97cff65606494444838c80f3059ea18a57cb6b8bd9280a04b43f6cf7d8a939abe5728ecc000,0x19e4a6f86a4ceea4ccc6b1a33702664574900,0x50049ef51547decc300516a33700,0x33c94db0d499dd49998d637d2e849173987a42869f49fd38687074c6c11c8353d00,0x37904d720aa12cba1be9b1feee4b118ad4b23fe74418d99399a7c6c0e8cac3edb11ebea08085a362e957d1f60c80f3059957bcff7beec61ca57cb6b8bd9280a04b43f6cf7d8a939abe5728ecc000,0x1d0042ef81e09936f2b942595e37d363fddc9623123fe7c74418d2a5b3273360d366c629429521d63c6ddd6b56fa7ca57cb6b802af012d9ef25ec5a1fa92f7ddf2bb203cccd45bb3013d28b000,0xad4b0afec682fb52,0x52e5a45b49563c7aac8153db7361f2a99cf6dc229fb54d62cbc20b82dba524fecebba9df4ea60a7de65fe075c3147af48dbb9030a1a3a59adb143,0x2efac73b89c762b6ef9ceeff6afaad225116a15ba3830853253e1d7150a420fa9c7dc8696602868e928244e182,0x15106600ffc777a8a7460e7e2cfc1817eadcb76f,0x54effe173be753f6271cf923e6fabc94f83075c542934a9dbce1d9f9f59cc050d1d2489c30410af4249af5b0fb2a32c528a1d5c8,0x6713f5bbeb4f9e9d1c73ba9fb62b65c777fb577eefaac397928b23f6fadd225138767e7d66d2cc050d1d22c58a5361f654742b747f022241c0610a64a7c91386083ae04031065f539435e761e6329f2d332d40faa4d55e842bd09272160789b96b35b,0xb74f69bf82d61e0f56fa52bb98df4a5191c,0x115ee7f0ce778c21064c2693605c7,0x14b96916d2558f103ec33d867aadb8f6d8b2f34eeac9a83284694a57756ac,0x134ee2cbd593db66a2db91a1ef2dd8c08201e9b72726fe97e6826783ddb05386e9e9e0da6fbec722ae47ccf90a1a7d7ea92ff0993bbe39cc883eba1a4df5dd7ac51c72856e8e1d7164148fc981e1699d28194f969996a07d52c800,0x93fb2d4731866b74c6a4cd515247e6a937484f07289c3b3f372048c1f516aa806820679361c9ac564ade20fa9c7dc82800,0x5f9d9bb79c7ea9cfcfc3a9f3248ecbbcbbb577eefb3e602868e9e4257fb0629dc9ea7d9760d87d951830853253e489c3041d702018832fa9ca1af3b0f3194f969996a07d52c86a,0x630b50c27f6e0daa0abd59f09bbd31d7f58909d3d39fa783944e1d9f9116e4f902138e8c1dde7ea328d48312270c1075c0ca7cb4ccb50a420be832fa9c7dc82e7c08890702868e928,0xbf376f76fd4e0fc5ca23bad79ae1ae065b70,0x9c3b3e337e28760edf0100,0x7591875fc328ccd1b381372fc5abb1e0f38c16516e9e90fb7d1928afe4171fa8b9,0x900f3ec348ee795ed5,0x16c8420081e3aae91dcdb79828dac5ac6063ee7284616ac951d7e9d9d3a79c3b3f03b7c4,0x7591875fc328ccd1b3ef20410dc9c9b7e68265abb1e0f38c16516e9e90fbad113e42869f71d3314bf856a586831ce6441df6bbedbea24765ce63ed30657d7d4e328b16294ea834125fb0eb8f022241c3e5a665a81f54b21d9041214f228,0x659915a5c853a998e3,0x8b0b3f9e739c61083261349b0807924d87afeaaa94bef34deeb03dd04d4e079697acd6d8a1bb20824290aca270ecfcdc81235b06]
def reason9 : Array Nat := #[0x4b50476d9cd8635dc53afaab244afe40c53c408463e43ea7deef91ca17a44a270ec18fdf8f8fdb93bbea8815d5e3e8a35b745ad5beef60785a675d9b004121428616742b74706820eb8a852c800,0x6b50676362c65,0x22cbcf6d9a776e5662535076cdb1d0f02086620568757823e6c09dbdb4bba2709c5ee9d9ebfbf68a8083bbca754183ae1f7fbefb3e5a665a81f58a3d7a26e5acd6f19744e065eb1438252c81c2800,0x31454b0a7600506f0d1bdb03bb2627384c94539,0x36cb2c4a30dd169ebba6ba52d9847b28d7204c15d1d509517768f028ad159f0303697e05293a4cb6836e889c770a775c2d77fa2178043d1d10104d991d3873208a93835364a2873282d0750148f04104853491a10161fae81f7fac2300,0x36cb2c4a30dd169ebba6ba52d9fb28d7305176aea2b3e05293a136ca8e7e16e8423bfd4ade1c81042b04b766207155a1d53b5bc292bb460524fc0da0ca970ced05da87328a250913843ae0f969996a07d52e24277a124e407037e0691e0befb068204121400,0x15826b09d6158fcf490688ac3182479577cf10201869093ec091d155a1fdeceed9b2d4b3e0426a14fff5ebfa7ebbac007629433706a7b611c1ca5cb06bea6e51420291e0834102090a3efb0eb8a852c800,0x36cb2c4a30dd169ebba6ba52d9fb28d73051768aced90208662055d5a1d6d1e383814a4ec0d06d473ba2fc4e7109047850afe211d31101c854829afc2e4a29f87b85b1cca28244e10eb87dfe7cb4ccb503ea905bc484ef42490e06fc0d23c17df60d040824289dbdd5c800,0x1081e130d8c1b503082ed76d43ba873,0x20eedf8317bb26bf,0xb3012d22b3784a4ec0a2ed473ba260fc4d463ce25a3045c82bf8844481b494528075c3eff3e5a665a81f54b202d70b65cfa08db7e2e719ca86f7e360ea0291e0834102090a3efbf022241c28,0x4c144da8bb41515982f3,0x75875f96a997dc15f441f938b633de66d2db91a25306d8e87e8aaee320c4e31d1293862723b65473daac0dd22f3ff530082159313b31038ab6075a1d53b5bc292bb460524fc054b867682efc8cb91e0f98fc5ce33950defc6c1d40523c17df67c97ed690e996e01aa20858104851a94b23c0889070a2507d00,0x2a43e391e771eaba4d0e9919b8ff7721070408e52356cc975ee2d115360e56e08a50baac4fe653de152e1739aea427d71e5674ef380370ce21cdae989db6d9eb6a9275996e2a92b598ed90db55b9376e0652bf2b941f459abb30328a1d552c800,0x2309fef3245ade91b4b20461e86524d94538d670bdf822444c799b1ad2ac179b2f7,0x154cea9dd537b8372396444dc89cc17bf0a0346831198c921d272062edaefc4083f330b769498eb218eb03dc0e04d5cce5c79af74acdacdd674648e4ad84de13a641670c0a4c9c995d441350e29329bb200,0xaa032d56f49725214f10d2bb8d2b3ebffc266b065789ed37ddd6c16af3cd11190a14c6bd,0x5592b7d60834df7d4e498db09b18f52,0x23f2d5ff974f137696019617db3c229e0c59bec9441034313ec88d5e791dbbe41fb846b855dd6b56fcffa9f9de065328f52a15ba3b2337e6eec82090a1629451607c953c93db60f75722e1,0x2dcbf013b237b3822e7289e0f286bd,0x5e23971e2a032c6b67b5c8cbbdb1bbba784ef92447b0627cc5398af727a9fa38861337fbec15b1db6270666dd3d959b2af487e86d428c92fcddd9041214b8720b14a28b0,0x17a550185170d5525aad190b6e948ca639cfbf1692f5e39ccac87446ac8cb9426ea62c50d48a5ecc0,0x2a23cc1a9da8c308ee8887b688730a358d2fb9d0317605eebbeafa9df33b4c36346dbe6a4f5d5b200,0x14a46470cfad14ab6c297173a641e4c3f781a3b82a2be7353ceb8ab432e5696a80e61c83bd2143435ecb55bdd7464191b5493649cfce3391c92908870247e62dc41fa9f62fd3d5ab1a6fa43bb7cb1876407982c52bf3776410485320b14a28b0ecc05c5ec95497e9770b1c700,0x55a1ab4b7ce730e41de90a1a3a7b1,0x853d2349c6ca1d9437750e44ac341bf5b1cc6e89d5d381cea5e8663ec4e33948c94706cdb5ff,0x12e2e608e4b4627dfac010c01aa0c42276650dc1d9a71b7a5395853a0d0eb34dc6749d320f68433f930fde125ef1edc14e86fd7d3b1b5ff255297eae9d2d8e3b2352949364d93d7d61469cfce3391c70247e62dca5ecc00b8f25211020fd4fb17e9ead58d37d71792325525ddbe58c3b203cc7e962cfcdcb14ab8722c1d90412142800,0x5a93aca7227636adc83b1e3106e144897bf1a7eb606a32b48c31298c31d63a6c33191ab6a219fceed161e0336df,0x1320e4ad628c9d2341456b1e3614e8987b82fd9f68b0f019fb1b849123f904e7e62de2041fa9bf4f56ac3869bf9cae242f3bb92f62db7d901df2a4e631877e9652bf37b2766c058104851abb30070b1284a92722e100,0x151e6911d477a59f51ee920c6b192ff0c5061b9138247f185388fbc1e721a40ae2010d2449509fa5108a842f0ffe090e41607836b411e3e0c14383a1ec909a989cda0d614e82bd010b5c79a6280dbb1b0e831fa53759d18738236c1ed9edb27b6136d0ef09d320bb8814993932ba800,0x7bd404de62483674560d8a2a581e1699809175a71b6d36e8872d014e06864d20bd43cfe0b211972858a182090a6814afdbdfb5dc324b29b52757213db028ecc000,0x284cb316c8a30b20d65466ef0de99bbd8f79980f135166fc9d5d0b26949f81b65175b85302ae66bc4564d6400,0x170a75dc0de2bb04d345bec84980c4c288f47de15de8d2069224bf77b4e06d1ed06d5e79a220e040b8353d00,0x12b47e585222b1a0c7498264dbcae429ea0fc8eddf3805170f53f7300,0xde49b5c24a86340da556eda3dfbfaca72c3c1fd60cfdec7fbb9369b100fa71d14c40f7f0e50cdc829b069b0687928a501ebed59452bf6f65369ed8766030fb0b41d405fb587037e7efdcee1286c26c63d48f92a7babc484ef4249c800,0x9f2f3eae7cfc789bf7b7e4eae8ff74a4fc0f0ae14e3ab80839bc66095ed92d69a9dbc29d3579ec06854b1c744641c00,0x37cb68f32b7b5f458780cfe1c412b7ab62ad32d495da369b524f85c01e9dc33b6776cded05dfc1f11f3f3f0e0684ed2a79aac63dab40a57edf70c92ca6d49d5c84f6c0a3b303a9fb983a80bf6b,0xa88f30ef5461a00d6312609936f2b91150c768a0c31fc6c2a0af3a6416831df53b1736a00,0x3dea6f34074125381c9a2f7ef109fd77138577ef694acf96952,0x28024f7b26a88fbc30aef650c63f8ce9907930fde7f262cd43d7c1b38ff7297b301b4d87d736c68c6e2da0dbf8f723650108890920b5fb9840b836281d405fb7b29b527553db07ed6517cb1876cf6a4bf8bb874249c800,0x1614e842baca77136aadd0049936f2b9431ed161e0feb067f2ec5ddfc7b90844040b90834da4a2941b3db6dfbe549630efe2c1d4042d6a7edefdaee192594da93ab909ed8143f7300,0x169d6dd8f69b8b0f779e38acbfc196d527c17006d89f25487f36fdaee16a041214,0x2a5ffe3e152be12b487,0x5207b8cf18ab51f3ab631b4e4e3d517b78b2e36544e822dc07fc28d9d45324a2a00,0xfc297f52be3ddc9a3c3afe9c6a5832fe8e21d0fc66168dfd4cdbb5b5376c84c05025a1dbd43356358eeb1bd6398b36bf085858902224554c484ed2422c62a00,0x552792071aee855d1a3bca3,0x50ab9203763ea61cbbe14eda95f690ff8febc6b7a8d7306a8f3c8a4d69b509468a1d457d4f1,0xa8cf30215e401e7907fa0bb658ec8f120af4e6680848d065ba1a30ebc0fbf5fd98e134587f29e212d8298a9bb6426468cbd628602812d0edea19ab1b6bf08585898edf428d9b2a97cb960539ed48d8fb90876dd6464d16f88e758eeb1bd6398b03a96a5433e4a96feae7564285a015226edf5d277b7dba640889154908b189d2a174c928e8dd00,0x356b8cf56c6a7ccb49a2bb,0xd3a30c8a437401bce689bb3a06fd374e35dcde7a3473b0ecc8dfdda95f2ef85456a61d4d19207240718ac3fb74b52a19f36eb4a96464dfd5cea44ddbeba4ef6fb74c8b3402a2e992532142468ce8dd6286dafc21616240889154908b189d2a00,0x22cccf6f9a776e564f5bb7c33506735c90187172e4e8984eb4d269ddd345860b0706a4eabfbf6053559c26010426bf48489585a719da2ab12c7dd63b922c6f222346b1cf18e85d274ddaf58a18b192532132a00,0x33c7898017b113a82abaff114b971,0x4d81da0b2386cd5fb7535446524e892e897091170115587d89db00,0x1465fa804bf2c897f9736a8c730fa510e58e26cf019fe3b716b73ddea8cbed639ac6f695ed29d63b89eff46443c387735336a67d00339b323345875b0e7266ed28cb2f8db7c2c27fd9099502090a3402ac63cd50dffc9b0e487df00,0x4013e3fad46a35226dece6d9d6b00,0xf1baa9820a5d189efeb0043006a83109be38f103642043fd3d65513a5ae20c78705ce0599c88a10aa3f40f6ced58e7e683a7285e5c2c311861f58df58b1dc93f89ef56315e95bd851afa20ff3c20d831361efc9b0e48b152e2f6202090a07dfea00,0x1565eac5d189ab33417d9324a2a,0x26edc59374e7a1c72d9bc3200e8bed1b7a33bde4f6eff6c18f8d6b51a66079ce78f41ec2d1cd74f4e748c25184a746cea2bea2c5436fca649474444cf100,0x4f65b710ab3daea0bd41b9cfb4947a5a813371e4cdc0058e5f1ad62e5d1dda3cb51a63060402c803d3b3c82ed963b2282bd399a020cb7434681875e07dfaff7c89b9e28e5ce8082088986ab2256121425155897a01492180922645376d58da1da8ebc6140e2c6494c84ca9a015be50defc6c6d00,0x4f0bd2c2cc754fd6f1735571165055b35ab584ffae619e885164a,0x1c65d0e77a6ef3cae387c3020d81d5420b33a8e876c6ea6d2bc82d28925263c6aff096aaedf1d9f3ad6f867a095525171545f6e971108a409e7124160412142a64,0x1317506fffb28d3309e64500d16947c9b0855d3db870f,0x33e8e5316517998a0c6f53d8c11a7a195a3a4e12ac6d1aa6394536fbcffbc31c3b81a366c58abd9a23c5bd041214,0x141e6405f8ad14286c2a9b72406855c805a3cf479635bc6b59b8f1e87eca35d469a42730189ea75914034681bf5ff9aa1143095bc9bd20b38e3c4056086416fbe8101210a73c27f850b0a364481c7585a918aac4b1f77fd6c82c942428541f7da01500,0x1fa2f8ebfafe154,0xfd35576ad70cf412bffb1b3f28a88fc2dd2e2211491a015,0xb4a334791036156ba7b7fade,0x22ccfa628e53bd5393a8c3467430865375a8873a4ed4ad111b4768aa63616514dbc0030c70ee068d9b6f5163aa1143095bc9bd20b36086416e0410a73c27f850b225616a462ab12c7ddfffa502090a07df68057305afbd9a22c3c,0x2204e001b39b,0x5415a4a3cfd4099b8f266e35bd1e7901741e602f101284ad849da2a98da23b0b28a6de0058c28d747c6604dbd4439143546f2612a0b37a7136c082de19014e7b3c75ade68935f045f7ec00721a6acdcb158b9e38b3067fefecbfe7435c3d021a2235ff18da082428b8bc1f7da015cc1600,0x2a89d16197253baa4f9292f6314af6e09203de16324a1058,0xa503458693bd2d49fe9a0c8d191373a0d56444fe5,0x2735d2199e83183ce7889e8b7e6ed00,0x4dd39bbf3776744c014e5e7a2dd0f39a7336ebecb1d17da5ff0e1a60190600d8ec3226e64948dbc6d3aa2f2a,0x14a46470cfad14ab6290cea00fb4224bd4f3d525ca89d185c0174ccea68e009a367514c928a8416181d4419,0x147fe5e8c24ffa75277b22940d001a99a340c3b7ed6b008c869a1a36fd59bab33562ee0acbc921ab26ab4cae8e5eb130082030fa4244ac26e5ced15589014213920134c44c8a6eda1da8ebc6140e6494c84ca8401950dea1ddaf7b27700,0x13e46008c87d636fe8d469b7ba44eb59cdb00,0x3c6983aaa313ebd6008600d5062137c71e206c84088056a8f9a50bd28fd62b382a85eeb2b8d52a8bd3a5971c08aec2abf27112dc9521ae010ae2f6202090a51031293de1600,0x864601a3a5d1b3b83004d5ab3fd02805fbc2c20beb0a3435c0215c5ec4041214a2,0x25c4cc1474e878763234ba4028c9b4e41d61d5776803195418856c2ab55700,0x2147c8d2417c0551420c18aa47ce3a1e7500,0x388bf23120a417804f91a42838691dc0551e350ad500,0x851f2349c5ca1d942f304b89a3a1d8c8d2e900a3383390758745dda00d506403f10c6e0ee01d8f103642044037262ed0b55771bea824bc6d3ca6b2b8d52a8bedd4e965c447022923b0aafc44b72540ca68d0d70085717b1010485289a015,0x6a830745c03f477e3c304090adb09dd81276dd6218c6ef8bf7262ee0ed1c9b8df226f296e9c1167248140c55063d51b78da71046d0892faa4b9513a30b54324a43689c0215c5ec404121400,0x711187e56590589805611a4203a011a3a9a9d1c988232f07f7ea82090a34224bea92e544e8c2d5351064c9290da2,0x200eb5523061836a9d1745de18cc212adac27cc4a523242386cb0c8ad1705f6eb0b29012d3121d16023a9e721a6acdd58bab2f2ed643bfaa27465e8c2c1fdaa7aa649421a8832a68d0d70085717b10104852895ab3fd,0x28b1d29f92a7c99ed291a60e9f48631c379dae1ec306bd88b28068d9b08965ca6ddbd5c4415c04f02808700cc104851a015cc7fae2c20beb30f06,0x147fe36fc60dcbd3a02d02048401c758589114baa900,0x2028130eb42ff565171b74b888452400,0x1238e842d2038a5fe21b8ec2a143566eab4d4dba4271e6eac5fd5184da6acbe1d372f4eba265701681781e980484242071d613b58980b7bce097a24be02bab56323e6a02a268822fbf6b580a60c649420cc3d0d700868a013c00fcc7fae2cff0da0155c5ec404121400,0xbf320a1872e8e542fbe97c72926069b670c4680630dc187131d2e326dc156ac6ad65c2c4f9fd6f339b16,0x388bf23120b42904e017176568d2ad6c28395b98d23b80b3c72e26856ab55700,0x8d05143b2b4c1c644d19713744bd68ea6d30e1d563489478051a41d6bb4018caa0c80ce2ab4db,0x5c5dab5b6855c1e228d3df9906011a4391d184d4e908d311c9a4205a291301acbb59541ea8db3cc69a9b764,0x401d6aa460c306d53a2e8bbc319a55b3e4a46470d4f3972a0f54b4585,0xa5233e1d3e94fe311638612a06a6776f4415c073d65961a65b4f0e9804107090912b0a6bf3b455625a719209b32263c6e1eedd61652037c0632a43688b0f0869ab37562ee2cd91c0215c5ec4041214,0x30e80a3ddc0955aed10c4f3fd320700,0x40587409f55a17a9b700,0x91c34a46901cf86129f8dc747c60d6cdcb9bd3014dd58126ebd849da2e1eda23b0b2901fe03db89b40346fdad603bab37562ee2ccb190f202f875362a610b30f804ebe88400fcc7faeff0da015165c5ec404121400,0xbe1b2cc60c441f79691aaa5ede4903be6483d031b0846597e20850ae60bfc589d637e12d6ea8d2acb14ac622241c2abe,0xa723d55d0e15a6f737be739cdf384013384,0x33ea36ab0cf1a927c7881b20458b262831b,0x2ddec61164c98117a4d8403c925f1d6a6f3ca22cc3db5204789a18afcdf1f930b06596e7858feaa3f4aafe3e8c2a7aaf91bb60f77b92427f304f78b33ab23597d93b7c438dd904121400,0xb610420f04249f3b270c9b8b,0x19f47298b3023cc5,0x1165bbd9ce718420c984d26c201e492f8eb1076a6f3ca22cc3db5204da340971355f9930b0c596ef8fcb1fd547e955fc4235fa30af26c27b7de16675646df10e3764104853d9a200,0x10a3e4688839457fc61946240f3e968bd546ff8b25c4c39598a0c6cb3d82090a38df634300d2f6ea8d2acb14ac622241c2ab200,0x99230e91feb2016be3c6d2d24ba31317c7604bb537fc4235f2288bd8304f77eda9028c4d57f643bda8bc09f0a47e4b4ceb3aba265f6e37d8db272951a55962958c44483855021ec9d904121400,0x30afd400316,0x4c1463a87f9b5a91975f1367a843de051b517815658780d029e049fb3021fe1547d5a55d92c68daec82090a651629564148fc9699da2c622241c2a00,0x78dd54c1052e8c4f7f58021803541884df1c7881b21021fe9942f546b37d568e6fd685adc0215c5ec404121400,0x13e47468c87006913af673ece6d86bf00,0x5539bf2475d0c38d31c1dbea3aa8f1a856ab7c700,0x78d3051d285e1d5834ab11d7466fdea9cf58743dda00d50640bb1e206c8408816eb2dcb3eb789498b33ab435c0215c5ec4041214a2,0x12e542f00fdb758f1069026f42,0x962cb7595f02edc8593174460618f1069026f4267561dcc21,0x2609713285e8ea7170e3e46974252e3a9d19c19973754e7ac3a2c743dda00c6550640c76aaf02fe059aa6768553b891f109f3014276c68e9706e19fc411aa16294148dc6fa1ae010ae2f6202090a51273f277188890a8e3391c,0xe9101923c30a46b3faf59c8adb095bdc9,0x8f10249f7d86069e57,0x1d232480611e3fae916f9315d8564f6ee08e978c0c81a6211d11819e4c5cf90a1a53f68caaa5c16ac95055eb8a7631026d6fe065eb29d2c910638710104850e339a266564ee31538df22241c,0x71168461c5da41356b6cfad5bb9b672efe8cfc9b7f9040c3c0232bc696fee9b6c39d12f5a7131346d55da6db8f72b7e8284ed8d171d2a83d52b1435c0215c5ec4041214a2c622241c2a642c3c,0x2ad5895bcb85e67d406316,0x2568529f71a2e46551192a367cc7f97b76a2f037e06d96321e40d79290d45af5c430a3065939afac98c42057a1ae1e9281093b4446f85bb8c444965e439020dd92a5c5ec404121400,0x4de79d876616a68c5d0887005e214af881ba7f841766ecd4c390071bce3dece8815b10300,0x220e511a84ea9bb81cea0dd15390ab41fecb1c21415a63f4c5840a40d9057f124a987d313b6bf625b566925008ce831d08fb428134c6e170c7b5a27f09061edc3e587df05458c9281048519099530fb,0x4789bf273de6858d293b74723273d561c811f04b7665a568719bc1e0760de0c7052a5b37bea77fe285a89885b32bc622242aca6a1a96c906,0x240840eb6cf084c0185498aa037fcd8395b9167b00,0x2e18e3947a71e9cc7268618a3271fa6316ca2b3484e04377d9a2539af40db05034a00]
def reason10 : Array Nat := #[0xa527488e91fd479e3aa3bc4d51f6afcc985acb72c711ee28fe9026d0c443989304c9a3d3c403ab610308a22ec900,0x45af9b4b3de68cdc6e2e07b9d930881f67cb4a919a6ca03d6d9d591b44cbed995ef187b6a40f342ae480c5a3839535ccf801704121400,0x31cb8638f536fb3d739c6e8013d3818e3316be3c4dad3de61837cdb909159c0f7b6020866205687578602a607fa87f51766085ffdb52079b32bca6a1a96c9733e005c181048510ab92038e0e54d81dfc9b09edf785bd9c37a89d6c695a2c622242a00,0x130f69ed41d5c80d19b1b8b50,0x10e5610dc6b5821b577813afe10408eaf168c1c054b417820e6e1f891907f9b33658e377d399a3cb484ee830104f19594245e8b040c805a1572156480c5987de311121565350d4b648347072a6c0ef1c07501ca81d616ff101048502d00,0x23f4d223a47f51e78ea8ef13547dabf3,0xaabf5156b2bcb37960fc7596eb16c985c10f1e200a711ee28dd1d26f363480c0091e6d0c749125e0209c1326b5d7bce45116a1febb60c142fa7bbf62ebfa8e46ca03d6db37c10b8e0e54d81de0cc3ec1d4059d591b8c54e37f29a86a5b272a52dd22241c81d616ff101048502d00,0x26accd6d9acf28c62c9eab3c06dc3f4cf779757cc0c7056cfefa9dff8a16,0x260a2ad46397579b431,0xa90f8e479dc7aae934300,0x16cfea1f69b70ae5a885fe08dc11f8e0e54d822f69c0391c4e394f76d2fc9b05c2d3dbfd6f0b30fb0750165f7ece1bd44eb634ad1631565350d4b64e50a5b71bf296e91120e40eb0b7f8808242816961e411300,0xa887307136a31d026d12609936f2b942f975fd47236506cdf048e089b4b707501105e40ecc92b18aa52dd22241c81d616ff101048502d00,0x1b65950860311ffc617a3a5dc1563d71502080baecc40b6075a1d5e180a90600,0x52b7ab6656367f2e17f4587904ac6df9affb4dee06cded05e4a422042093b0cff494275987d111b6ee31112650e40eb0b7e16c0e3c4160412142a00,0x2510cd6bfd1ab32c35a6783abc193bfca270ecfc0f5d071c7216f1d0ea8bc012e3c1622ce276b2b7c15ba7b62394787a548,0x791183a35b,0xfd09db2c3a4f087183277f944e1d9f9b902826f04cf51065af5df30f306660d0dd90412140c46cabc949b5a31d9e784d8a9843b09edc74b9e0fea277056e9f44d89d909956f362394787a54816,0xb27f2d8e63efe8b0f32819f7f8f6bf0609de2aacdfcdb11fa4a11a7c76bc2d89dbf1b2b7e952209782090a32132a,0x268b4a34010555662cf5dcc6d26db9d647b6cf13f6b32fa2516638424eac8be66e1ee4ddb81b6d7592798c13f162a,0xb81b64de98ff8d13fa42387692116309ef640e0824286e9d12136d5bd38f9779575504a999,0x46cdd02ded3a04103044ac28f0c556247df88ae22cb83c7ae33a8302090a10c7632e429bade4d059a0b754095ea1ab9b360a3b877524d51aae19cdc37b402b02b82e2f31237859b59d13371b59140345a51a813495c23921379575504a99900,0x147863efc61c5da3e356b64dbd5bf8d9b462ede81113808d05389b2b60a5e1344b753559e355c6f7a00673345c37b87769464cdda140982a08c78c527a926ac0a92b8472426f2aeae0b8bcc48de166d636fb2429ba7544a812bd43573051c8a1b793416682decd505992a121400,0x48079b124f811f034db3862318a6dac6f78c0b4fcf39a89fbe0579575214dd3a54095ea1ab9b3541664aa0a3f959414f00,0x209dc6fdbec34ff641383d1aa44f2d5ec3cd493544d5b3af828ebaa0a7be66d674f50d5cd9aa0b3254c6c14f,0xa7fb9c1ac71aa4874936269d75524d53a504a999,0x22cb77b39ce308419309a4d8403d056dfd82aec41e7943f987b274b82a670ecfcddbff56ee63c5de55d4857a86ae6cd374e9699d041f6578b1b053d8b1b687505992a00,0x5b8b8b071bded6a7e74bc619381c851a87b80eca200c6b696a4614c03d69189b32b41a0aff931e3149ecc9c4d3c0af2aeb7c42bd43573669ba74a0b3254c6c14f00,0x1488e967d479a483711e3c804018893a504a8ef454123de28ff10060dbeb92d587a989dc25872605874bc6e08d94da0bb3350579b20c78a500b60b190a36b327374e84d3f4af0b14f6ca6c58db43c0af50d5cd9addbff56ee63c5de55d5412a6659d5c14700,0x241a43c09bf8d42b5432a9513b1d73669c3b3f376ffd5bb98f1747745e94733b86f6805605705c5e6246f0b36b3a4b86a88cb8453b5214c7037e846c1470e4b6ec9be0b3921379575504a999,0x3b0ee3b6a0d71646a91954188450ef011a0a2b41a0b5a5c31ccea88dc37973408a0ab1e3149e6ed7282cd05bd9ae0b8bcc48d9b59d7a11b051daef8840a1c96dcedd15214c7036c9be0b3921379575e95e1505992a00,0x41a7a52c40daf982af1cce4fec591c6065aa6eb82e2f31237859b59d35df1082cf02bcabaa8254ccc16f,0x8027f5ce7b8c21064c26936100f71b05cc351b82e2f31237859b59d23a1c96dd937921382de0aef594e9670ecfcddbff56ee63c5de55d57d82cf051d8a7b653505992a,0x2403cd9c6811f304db3a36b0b238c0c81a6508c2d592a9d8d5033fc177d653a5b327ae6cd6246c53db299c3b3f376ffd5bb98f175f5aefc0a8e8725b7828fa2a4298e06d937921379575b282de16c94844084167374e98b1b687e95e1505992a00,0x8b23db633610cdc6f14228768c9d3808d0515a0d05ee0b7e8a90c92648381b6bbf10c9bc420b3c0a484d8b1f4b5cbca6eb1e36d0ef0d9aba9d0a4f505992a00,0xb1d326,0xb1df26,0xb1eb26,0xabab26,0x58fdc183,0x59cdc187,0x55d3c18f,0x435354e698d9919d3752c62e90b34dcadd4e89d0c2621b6099e113548384d7f9a2c3f94257a863d410cb71f071024e62ce344406bef87353540aed8b7870026fe,0x26a9e690d5ba59a633b9674dcee7e813872436d21ff1991a9630026,0x51e18c0fbf595c5dbdaad6c295b7d042384a2a3a25b56ea689bee50e8e3eec8562a6246c5d2487068e0cfa0a19bdc49a9334040aea48fe0d16c549bb9a384da51b7874d499baff3089aa41b5161df3813105ff284af50c7a8127196e3e020e29820f7612207b16294346c38d8b38d110180098fdfe,0x60d1a293f86d54afa2870b46a2b32362be8d1d117be833669917485089aa48a50d1b0e3f94257a863d409398b38d1101810cb71f07126,0x2d6e9a419db8ba313b9531835619b2a120bb4c22083ca27fa2555ccb71f0f5024e62ce344406041c4b53df2905830026,0xcf2535c352648b5eea4ccf0da64c6c144e6a07c7ff906772335b5366c513fa852b06bdfd522d4e160e80115056153892bdadafe35502778ce2440e0d3a207c2b15805b402a0865b8f83887f7956294346c38d8b38d1101af86d2600fe,0x11667d315183219034a27955750d54d9177b9031bd4a050561492bdaa04e712206deaff3215509d71a706cc256016d00abd431ea049cc59c68880c0838937f419b,0x2cb5d1bd939be4445196cf9540939881c9a5df635edb1fa9eece0026,0x8aff27c6787c145921b1def06eee898fd,0x356b8cf56ce903c9cdc4228a37be4461169a3df244e40fcf0f9e4f954226a900939881c9a5df635edb1fa9eece0026,0xe8024f4706de2d9bd9b220f4106384e0e1cc055041bf0ca250b09244e18a50d1b0e33d409398b38d11018107126,0x2ac2d57f9387561ede2d9bd9b681c7f4117c491331926d2a3df477ee21e606153f852caaa6e82da11838e974cd9a64191a213244e1089a024e38a671bd84bd2452868d871b179b74909ca6083dd9c68880ca5ec11991a963f87345d32dc7c1c49800fd,0x40218b1727c6788c145921b1dee6cc1bba6409398b3ae898fd,0x8b1734ee777d59a14d41b747,0x22c5c0219e2339de489c147a2d3,0xd5ae33d5b3a40f2737108a28def9183ae308edd3c9a78b4f1e452dc81cc05303406cb11f839f4ca2db83a744e136c743f45c65d1377a5b072c9138655089aa4024e62484e53041049d5bffadae2b12b0726977d8d7b6c7ea7bb38d1101abd66b7f8a58fe1cd174cb71f0710026,0x1a260e7e13074e1128674014f6c1dbfc1aeea2a96352cea5efe1cd6ffeb6b8ac4afcdba484e53041eece34440604af45d32dc7c1c40098fd,0x15616abfc9c3ab0f6f16cdecd910fa08bd02267c4a3df2600,0x2788c73b92276ff68b4d9bdf228e0d1bde80a32a8127312dae2b12beece26,0xd5ae33d5b3a40f273710c1e7a2709b6594620f1a5d3a64226a90093a294346c38d881c9a5df635edb1fa9eece0026,0x38cba1d0f4dff074dd583d7f8a2a9df5c4b9a511661ed0aa02e67077c91384226a9121394c10411851874b58ab0352dbffb37f0648d7a60fc210836eb6b8ac4afbb38d1101abd174cb71f07126,0x4913934745a6cc2dede45494b1851da34e07f1406b1dd1cd846d1e079357045e6beeb583de2e996e3e4aa113548049cc40fcc18597a983f08416d715895f9b741d2d62ac41b7484e53041eece344406041c40098fd,0x7714587b0fcbb6d516a970c731c6298352ce19f084e6c2250ccb99996e3e1ea049cc446bfcdba484e53041eece344406041c49800fd,0x3b8ec28b0f6df94b5aa8c0c42b64b86b2a36b18515f35996e3e044d521ea049cc59c68880838bdab8830e63aa4bd0026,0x54c1a5c3f806a6e6c3a4d5eb52600,0x1744e078ca91d0f373707ee0ff9708af6855041f770248672a6574e7e888c2bbc1f3414bd1a961c983dbffcb61337fb14cb71f2294346c38d896d7158959c26c369e7d4b227014096e7e113548b8bc20b00c83f3061706dd21394c107bb38d11018107126,0x611454684da86227baa7e6ed0026,0x200eb5523061836a943345df748e870d300c83081cb9513b80f87553d552f7f0e697333d521c0215c5e4e4fd0026,0x1b659508603311aa7e6ed089aa43d409398b38d1101810710026,0x3ac8c0098354743c3319b55d1177a723474386980641841f0eaa7aab8b425c247c45987b42a8210590dbd4448bb8273f14dfac8424eb538d38406489c265b8f8049cc49002812dcfc226a917179394c1041071100653a5afb06dce1361b4f3ea7b9913e71a220300419b26,0x25a9e4895904ec710a84e9c26c369e7d4f73227ce344426,0x60e9d33f86ca66f39d62e804b4e1f182d2daa996a7e2c273edbfa860de374d0d84fbfa1025f4dde99dc127ee308a5a4aa520dfca19f9a530cb53f23741e87260f96c2b15c69c217a00a114f3afcaf6b6bf154345de219fe712207084c2c7ac326310836e8b8d21c27a72b69eaddfeb931c50218421407882c4ad38fbbcd3657ee626907481fdf3a553234dc44047c061c5805b402a007ec19b26fe,0xc2287bd090c98621b36b4c11b2cb1c6e728637b84bae97df9deb58ddb33bc271a6007ec19b,0x125533b96a74c0f5210fee76b1f3ac6716b5e08c86c50387421fda71a65878c92ec19b,0x43108f31c227a8ed3075e04a4cfa94e5247dcc4a4dc933c223ba0e843e09b584c86dc698a072c3ce759b9b24ba007e93419b,0x23488335f0954b7bd420786,0xf332bd008d56cf5fe,0x1e6657a011a19b73ffe,0xab43569ee2dd0c390db7e6115c3a0281308ce3b7d8450832aaed4354b7a0ab66be353c6906440257a86cf408213a698a93e0933b9ad6bd53d5ac59b9b6d36456b2bcb0f04fbb25137f70026fe,0x16b5e499e7162155388926,0x6fd3446cfa017bb5597d1ccca82298352f7f0e6b5af9c47b59ca46c22700fe26,0xdfa688d9f402f76ab2fa39995045306a5efe1cd0b5ad7b0fb00fe26,0x19f75516531d8d2987c593a637d62d4e8c6292b0c8ebbd44ceedea32f4c484a27cdafa8f23506692a8138c0c42847d11b26440e121b2b73b611fc2373948d844f9e81423b285925d0026,0x3d0d46f98879b2a2409091c6c9c243656e76c23f846f2e9ca46c227,0x2a45fa239e68f59526860936a82b44e7a83ffdc8422241b5369244fea0575efd614f092d4199924a1fac873a81322063c8e121b2b73b611fc2376016d00a942c92e9ca46c227fe0026,0xa36b1823aed177a32f,0x7a1a07f30e435a4eca8902425327c6010c01700e50cc76b9e63aa48122e189a8cc9086e78dd39b6114cc60ebd33a9107b9851832499c2561fed6bd52b1634ecdcce5235ea1b3d0026,0x1e6657a010c81a677fe,0x3096c952d4e440e121a632b7484ed847f095c3dba4743a12781423b0feece4d8c59ca46c2276497498fd,0x3b4b11dc69b1bb2c3c9742a8212fc19b,0x2904d9e38c2162218fcd5296f1d16cd7dc198d2e8d0882713700961d45c6b8f402a42f430129ce7b08cdc5da60104388756b620a74d2a7f56dfdcc549f0aa6c3a392677358a9b3732b42a81f01195e6e863cf097fd55484c672a5d7eb5925d0026,0x801300,0x851f26,0x87e326,0x2224cfd,0x889b26,0x446dc193,0x452bc187,0x908f26,0x91df26,0x3f6c183,0x921b26,0x926726,0x4949c187,0x1be4fd,0x92b726,0xe64183,0x497bc183,0x933300,0x933b00,0x934300,0x934b00,0x935700,0x1b200,0x936b00,0x54d00,0x937700,0x51500,0x939b00,0xb3c700,0xb3cb00,0x93c300,0x93c700,0xb4d3fe,0xb50bfe,0xb5bbfe,0xb5e3fe]
def reason11 : Array Nat := #[0xb5f7fe,0xb673fe,0x77500,0x9aff00,0x9c1b00,0x68100,0x62100,0x1b600,0xb7f3fe,0x6e8fd,0x729fe,0x29facfd,0xa917fe,0x2a4dcfd,0x5cd26,0x5c69c19b,0x1ce26,0x5647c187,0xfd4187,0xb00bfe,0x9f1fbb68d6b2748c2a385c6c50d0cb0f18a9b37364,0x118c45209b430b6dc5da12b5b0c56ff548d2eed435055bd4367a049d0d2df9906011a9e34832210afd3562df099d519b995a3dae712e115ed71fe08ca855037f7a2cc5aa1319ca975fad649779ba18f3c25f,0x53a17181522ded1a367cf8dc2bf8667f039fd4bdc2f3869ea88fd3316a84c672a5d7eb5921a1961e4ba3dae71046579ba18f39708af68550425f,0x56d4c16e28834eb4d5bb1c32f6e52467bbd497c27f3976a131be25878cbfca166e6c92ece2f68550425f,0xa42728b8d3008414eee627c046579ba18f3a5eb1346d50d5cad0aa084bf2e874353,0x4414c82669cc2ebd452f3832af1dac9a6a690a6e151c2970a61adfa66246b543570e86a6d7ad879824e2409d957b7982ba2818f3c25f62a6cdcd925d,0x11c80,0xc27380,0x924363,0x2c5bc79,0x2c5dc79,0x91436b,0x2fa1c99663e133cbb98a2fa0e16bb2df662e228d14da2d32e7709edb54160d7a283de7c9f58a1b5607980,0x19e4ec186a4cfd30c0e1579e1ba64c6c144e6a07ee91ffe419dc8cda25b5363be68a3d40a05c2cfd06135c37b504692a81b697e1fbc6a80cb71f14883bdc612f23686b70d86dfdc73bb4a764ee5b63844d523fbfc812731052688958a6ab12d62a5a971d9bfb16786c7003cc36f,0x17646cb7d1a1a2d3835658ee3e2f2a57184c8feff2049cc496a5c766fea2ef314c59c226a90293444ac5355896b160079,0x16b74df75b8ba897b9531,0x6ad719ead9d207c2d7862628c1a3f852d6d23c991761c190b0e1c11300c9c4537b2cf210c46adaed2b50c5d1efa35f4507bcb3be4a2c5196e3e2f371852ab6c7089aa43c5fdfe52d4b8ecdfdea1b3d024e620a4d112b1226730150dfc875b1674d5a53ac4b58b010dbc79,0x140551ec8c2cfa751478c36b16a273,0x30c0c35b0679503e761d25fc50370abe159d3438f4247ff906772334d942187e830e2e602a1bf844d77348149a2210eb0d6f58b16732dc7c5e4361b7f752b8c21b5355896b160079,0x81a5f2c3368e56b4b12eb8e373ceb79d06b8c2,0x30dec6a82f14d56079,0x5971a2d37d0706ae1c3cc05439b044c273659e8d7695a46bfbcb3a191406bfbe2a34b3c5bdfe5a00823954e9a6d8fdcb1520532a9a31c74464872e0896a5c766fea441dee309794d5625ac562bf0e4e0079,0x1063c442c34da0a443db142d34e66,0x6181d358289cd40fa82b6d525451ea06e167b4bf,0x186074d60fb438f512e6084fbb3ce25d9140551f0e9c7ff906772334d835509e7c5861e762da023959aee69029341066880865b8f8c57f4180,0x2667d4368d8e52c3352eb9e75a0d0eacf1028747a0c39f103f0e4c83ba92c3347b8966feec6ed79b1709f180,0x15b5bfdb8acdeda758a2f6ec7b4dc58d71cf779e111b65fe0c88690a9c292c771f17980,0x19883d6149bee829983770a4e0e9864ffc468e2ec616bb6ba0d77d85377a613dc52d4a4e8782219fc85c79c420f635862e8d7fca2945c232dc0e875e1135499e8127312dae2b12b1e3643aef162ce909c824eac8e04c3e7be2f32a9a22562e02d3041ee8766f8c36380,0x6159a7d7a69c871e08a123ffc2bfb969a20d6c47bad2f13a10c1c1bff233ea9971caecc1d1dbc2bb1846b452d7314e9b8be0f80a6443240ecba9776068100d8f33c907a172c3f7aa8f5039fe7f0cfe3c2cf861fa0c26b614f0ede553444480d6643aeb11e360d8d39701ee02da12e5a60c211cab17bea4413eef34db1fb9ee6907490ecd8b3e10219163b8f8bcbe21d0ebc7980,0x59f99be73e8e6f7cf979c273e9e2cb3937f5bb397ab5a469f5e354d67040958a045307a61770ce3a6d6d524ee98e8d7152e5a92b04cf48b4eb6a5f0b8cf55b763da8686dc587bbd85f9e142cbff9d064434854e14b1426f4e22709f10e875f0eee0079,0x2d1e2f2b15dca35f0a655,0x95a43dc291abd04507ef70ced2fd493a7d75256f89a834e0223a6e30a10c035bd877608bcf3a88690f0c3dfe6f83a1d78143bfc27c47980,0x5b8f759eab853ed4bdb55c3c7da2c617f0478cbfc1910d21e187bfcdf3e38c1d0ebc0a1dfc04377,0x3096c954cfe4410f7ba1e18521d0ebe1dd8143bf80,0x5b8f75b763853ed3adb21b8ab6a60fda1d365918c2fe08f0a165ffce83221a43cf1087961806b7a050eff1b0811797c61ddc377,0x13c2c06da5c617397023f70fecbce1d1a2637c61ddc3d3,0x185669f5e9a721c7822848fff0afee4a42066c47bad2fb71260313d4ee83897646183a0037f3690551f69c8a84942cf0827c0a65fc506c70c3cecbb425cb08e558bdcd773480e9c2995520d3c1106689840865b8f8bcbe30c7d8a9b15b87760e87a0cef41ad61e98743af80,0x226abff58163f2d195a3230c615bb6a78f53eb8fdb8e5a5f967352161fbdf01d6d37040d8c1e833bad43a1d7b84faebc3c40a1eb822f30c9e70111f5786b634ae830f4fa8a1e761ede13e23cc04377,0x1856f1e8631c975b52263f6d0a7c70730b3d547a02ac3075b4dc16307a0ceeb50e875fb458780ce13ebaf0f10287ae08bcc3279c0447d5e1ad8d2ba0c3d3ea2879d87b784f8c04377,0x823785be1ca1a38e8a50a7a1ff,0x30c2d0e19bdf70be6fae39683f1ea7d7856f0acc3146463f2e1f395a1540864e1efa1e384eece4d9b1c3e3864f38e13c11ae1f5779869e384f808bc83b5ab634ae830f4c0a1ebf3ac33d989f5143b458780d0f6df180,0xa58b5b5167a60b52b672b4199ff164a4220421f5ed161e1420d0f6c0a1eb833bd06b587a6f8b1bb80,0x5aa61,0x123661,0x2cbee61,0x127661,0x108661,0x1397c9,0x2c62fc9,0x585fc3fb,0xf543ff,0x58a9c403,0x3e8b24d5e3ac8b1f870cfe191b533a848a9d4ad2fcb3987ef85166814f930fcc79,0x8b26b3cf838e3f1f870c6e1919ab356a84d6de2b5294632d8ed74f9568f161779023578fe998f37431e7883746d230b8e1a1962d233c3d560cdc88595cf759a428b854614b15f26be4c3f3808827103c79,0x7559f51778b20c6cc5d4f646308667b795a08676686c7d20643c30a40d346f51010187154694e7890af50d9e8127441f986021ffc36f,0x11667d3151b55d4865177a82b6f661,0xf4351be60f8ecab6a380,0x149540dc427697e0c5c3f7cdb40a31c2bd0ad79487b90ef46ae08f910ac30c10a7a18bad04300f677ca686c7f73490f0c294d5f51b551a539e242bd4367a049d107e2118f3e4c3f38087ff30c36f,0x5f11abc42b,0x1cc7d3995e3f40dcf85fe08ce2a21990ef57966910bf3d024e883e9ac3f3f2479,0x185d638fcd6b829b35664fcca219ad3008620802987c7dc07c36f,0x473f9f1b0f56438c79,0xf2a5b1da193ff8b0bee21fc43ba34757d22af1e171fa4343cc4b398f315e86ec60cacc79db9112b598a36b267bacd0b1850f0a8c296706c4d61d3912b8830a385eec98fc987e7104e20bc40f80,0x3096c9554fe5c07c907b34c85de208d8fee878614c84408014443886f30c043ff,0x6155b4ef6ec7da882dda8a61ee74616e03c3d98ee75462ce0c81444388070dbe0261,0x398fa732bc7e81b9f0bfc119c5443321de8c1c6a3c2f38896af2cd2223e7a05110c19886f0fcfc980,0x35ac44f,0x6135c44f,0x3a0c0444f,0x30b1e1b9c44f,0x20ec453,0x20cee22dc453,0x2101e231c45f,0x425d823710ee150e171c3432c3c0644340a58a169a733444f,0x81446f,0x2a31fd0c1e99e0a64681026d0fdeaa3e159b4bf503692a32f505678ea391b2878ad1caf923cc46388e730c45b,0x31ec2b78e66d865689cd419f436a92f3228b502ecab6a388c7101e22fc46b,0x3d0217f99a5fe62a06c95fa4b11dd41582447bd41ffee46c64a03b7fc539fed011cacd773490dce1f9c40b98622dc04457,0xc32be88e79a3dcc615bfa062af1d1918fc31f97a8853f8585170a3df1c27824283aebc3c5b458f6357960c886814c47f87e7118fc988e730c45b,0x1e6cc7a095f885f88ef0b3e1658731d120c12141c47f87e7102e1b9c44f,0x884487,0x6221ffc48b,0xc8448f,0x64a233c493,0x3e2c497,0xb4449b,0x3cac49f,0x3dcc4a3,0x1459711ce229c4a3,0x6151c4a7,0x38ac4ab,0x14ad7122e209c4af,0x55a25bc4b3]
def reasonRead (i : Nat) := ((if i < 768 then (if i < 384 then (if i < 128 then reason0 else (if i < 256 then reason1 else reason2)) else (if i < 512 then reason3 else (if i < 640 then reason4 else reason5))) else (if i < 1152 then (if i < 896 then reason6 else (if i < 1024 then reason7 else reason8)) else (if i < 1280 then reason9 else (if i < 1408 then reason10 else reason11))))).getD (i % 128) 0
def reasonA : Array Nat := #[0x263922488041e20a0a950ca85440f959caa84c622f0bb841603f001ac614f07293591ab4d26690346955ca9e4b421f800180ab2e592aa80fb869a29411ec88a41658cabdd0007ff34a95cc55225428390c0d5858126502e95f086440d9b2056c2b00deabd4cde0525412250a982f657a2a10b104b91830ba88cc2b2180a950d1260f583a3b179a4b053899e88967232c5110c62483b4741f60012b0544829490508375782bbd5daaec59f0954954b40153209cd08b5b59b2ce853a67e25bacd103c81c1522ce1672b3559e2ced67ab37,0x40913b491241e1aa331944872526691b08902c767eb23d860a484bda0a098e44c1b28375996a784d7262c896dc06d9363da50cb64f2a095042de36e236d9a7cc9760827c12866901ceb92594ac3e58f2a094ee81b3c49b28d926954d6a190fb04ea26538759d2c4247623a10ae77b3bd1abc28ce396ddb4dd952988676a0783eec8d538b8a95deaed356b23960ea1a40e25819c2c6d3d22cf1508729346b6fda26cec63b2c1528c9446de239d8e64bc41b30154a8cd06b031ed4a489459aaa89076aa041bace112072359cb70567ae84,0x832b341654a515179304242e396c8b1b5896b2759327a106c6b026231bd6589e53678fe5a32cb657a12f03f2fa871c34d59e0ce161828052f697639a1ab49acc7b5002518f2c4c71abb4558d0b0651227c0e56e434b5b39527093341b9e5c6c093740f1c945390d769f3389038a754d926b503edf43d233f59d2a5244936d9ac6a7249aa4d1a9ec9a4a2111594a82544ba6218e6ca936438d4f20aa04a1b929b649ae40dabb1b78a1a538ac95fcef3182fabbd5da8ec474369d60e8e76e0b1d9b7ec974b01e2560a723676b3b1120e84]
def reasonB : Array Nat := #[0x2bd956caaa52d292945091048522b10605a82d215b89f44c4259124867c33819a0bd85242760fb02b00057f0bde5dc2ecd6f2b6c5abaccd664b31597abcd4fca70536a96144c94d44d20fd05e7ea3a39c94dee6af33999a4c025ba2c2158891846722691287f83171828bbc59c2b913209804b413904d814408e03c01a80d0058b685a0ac6962ea6a52f29354909ed4f624bd15687b433a1610648214091daceb074e3699988abc54025f11f08d844c20d0c405fc2ec13780d801ebeb5e0ae616c6b585982c5160cabe51227e13e292748ba3890d083a4069d20dec68830515f49864b123110f48324121f38cbc65832017c0bd45662ac14b0a144601bc0ae84841160845da2d1d5f28d8447a15cdba6ba3529a1cb2055f264117c8902b113c075c00caeb5752ba54cca384a1a0ad04c7dd2e5955898249921c104c5ceb2758fa86d06c72b36c9ab8d065832c115b09784602230c4c5f82ab12b87982ecbe65c02c8563ca6f4129f98a464c422110b480e3110042e2d706aa254aa9ad4aa9f045a984cb1656b22211046042345952c994eaa7252e29454349e84f2a25d0d8724,0x4f4a71937298a4aea4ed26693246ca2c91228543ed1e58ee677239d9a80d3a55826092708683eb1600aec55828c12e09243fa1ad0ae852c1c20ca71738a5c4ee1b70d3829be2dea6f0b575a52ccf622b0e97e4b3b58fab59582ac053727e92a48f146d22f10b084c41e2054f607af3d51e94eae73334d1a60b6e5af25391e88ca43f2000c184e22250f6861c2dae3b71ab8adbd8de56e3b2bd93cc95631abe95d8acb547289944a9c04b9258d1608673ec9ed8f5a7353721a8cb845122761388986495242920c8ce45321b90d485a4181bd0b2c58a2bc0ea39e9cd8df46e8b721b74d676acb2e9948c71615ab6159aa664fc27b53d09614ae254529c8f73cb9e20eee74836012f89764431cc076819ee4a707b7e9be0dd36e736bda32cfb640311184eb2554429d54e497747e22d50f686c3bc9a58b6447f23d9198708357723b919c86d35672b325968c3d618ace94aea4c50225f92ec83f3491a449b049f231115089441a20b0d740e8071726b751972b32598a9353fe93549a1e40ee273237d9bdcd90da7693b485a00b2056bab154a296b4ada5310ca29c64d2cf9364848,0x45ca2bcfae51223d917489644820d0fa47b811b07543f61a2fc1714b6adaced59665b2cd954c9563531194aa97348e23f90a884341d9d1cd4e6923489a3cd1c68d21f8eb472635016008041df0b0845bf1df04e4b71db841b14b1f580a71d28a8f540c9decef24ed26c12b07f839b1cd0df46f4fcb71d37bdbaadbd6ae34b99b2cc065d30d9854b4756ba9e13ce9e647e22d50287a63d29de8ee27323671a648a24431ac8af04930fb8433925c6ce0f698b0ad63ca7b520a9013e294c478a194f587333721b58bd24eb26f133c9904741c10d7c1090cd724391db7cd8c6a3b50d948a9652e27b12c895c46c224511e8123ca120c8ce43708fc141c98e2a693b44d9cecae64cb2158eaa844b0a55120e72935e9a54b504ea26e12ec6ca2920ff3825a4ccc6650b2793fe98b4be16b09be4be21910006a80cd8313919bdcdea6c7b5b59dece3669b2e58c8aa24109f64f226d4236118858e1ee722b881b76cd566a333d940c70633a251050727148c365a10c87618a59929a7d82330aedac0cb457d2a9150498c4b7a0e8d2c356067c339bc6cdb619309d4a89f83c79b28d922c4]
def reasonDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (13 * ((x >>> 1) % 128))) % 8192) :: reasonDecode p q n (x >>> 8)
    else if x % 4 = 1 then ((q >>> (13 * ((x >>> 2) % 256))) % 8192) :: reasonDecode p q n (x >>> 10)
    else ((x >>> 2) % 8192) :: reasonDecode p q n (x >>> 15)
def reasonList (i : Nat) := reasonDecode (reasonA.getD (i / 512) 0) (reasonB.getD (i / 512) 0) 110 (reasonRead i)
def db (i : Nat) := litList i
def hints (i : Nat) := reasonList (i - 2878)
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
def slice2878 : PLift (Slice 2878 2902) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2902 : PLift (Slice 2902 2926) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2926 : PLift (Slice 2926 2950) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2950 : PLift (Slice 2950 2974) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2974 : PLift (Slice 2974 2998) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2998 : PLift (Slice 2998 3022) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3022 : PLift (Slice 3022 3046) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3046 : PLift (Slice 3046 3070) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3070 : PLift (Slice 3070 3094) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3094 : PLift (Slice 3094 3118) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3118 : PLift (Slice 3118 3142) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3142 : PLift (Slice 3142 3166) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3166 : PLift (Slice 3166 3190) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3190 : PLift (Slice 3190 3214) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3214 : PLift (Slice 3214 3238) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3238 : PLift (Slice 3238 3262) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3262 : PLift (Slice 3262 3286) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3286 : PLift (Slice 3286 3310) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3310 : PLift (Slice 3310 3334) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3334 : PLift (Slice 3334 3358) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3358 : PLift (Slice 3358 3382) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3382 : PLift (Slice 3382 3406) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3406 : PLift (Slice 3406 3430) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3430 : PLift (Slice 3430 3454) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3454 : PLift (Slice 3454 3478) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3478 : PLift (Slice 3478 3502) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3502 : PLift (Slice 3502 3526) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3526 : PLift (Slice 3526 3550) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3550 : PLift (Slice 3550 3574) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3574 : PLift (Slice 3574 3598) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3598 : PLift (Slice 3598 3622) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3622 : PLift (Slice 3622 3646) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3646 : PLift (Slice 3646 3670) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3670 : PLift (Slice 3670 3694) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3694 : PLift (Slice 3694 3718) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3718 : PLift (Slice 3718 3742) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3742 : PLift (Slice 3742 3766) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3766 : PLift (Slice 3766 3790) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3790 : PLift (Slice 3790 3814) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3814 : PLift (Slice 3814 3838) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3838 : PLift (Slice 3838 3862) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3862 : PLift (Slice 3862 3886) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3886 : PLift (Slice 3886 3910) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3910 : PLift (Slice 3910 3934) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3934 : PLift (Slice 3934 3958) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3958 : PLift (Slice 3958 3982) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3982 : PLift (Slice 3982 4006) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4006 : PLift (Slice 4006 4030) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4030 : PLift (Slice 4030 4054) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4054 : PLift (Slice 4054 4078) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4078 : PLift (Slice 4078 4102) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4102 : PLift (Slice 4102 4126) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4126 : PLift (Slice 4126 4150) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4150 : PLift (Slice 4150 4174) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4174 : PLift (Slice 4174 4198) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4198 : PLift (Slice 4198 4222) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4222 : PLift (Slice 4222 4246) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4246 : PLift (Slice 4246 4270) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4270 : PLift (Slice 4270 4294) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4294 : PLift (Slice 4294 4318) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4318 : PLift (Slice 4318 4342) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4342 : PLift (Slice 4342 4366) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4366 : PLift (Slice 4366 4390) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4390 : PLift (Slice 4390 4399) := ⟨sliceOfCheck (n := 9) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 2878 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 4398) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice2878.down slice2902.down) (joinSlices slice2926.down slice2950.down)) (joinSlices (joinSlices slice2974.down slice2998.down) (joinSlices slice3022.down slice3046.down))) (joinSlices (joinSlices (joinSlices slice3070.down slice3094.down) (joinSlices slice3118.down slice3142.down)) (joinSlices (joinSlices slice3166.down slice3190.down) (joinSlices slice3214.down slice3238.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice3262.down slice3286.down) (joinSlices slice3310.down slice3334.down)) (joinSlices (joinSlices slice3358.down slice3382.down) (joinSlices slice3406.down slice3430.down))) (joinSlices (joinSlices (joinSlices slice3454.down slice3478.down) (joinSlices slice3502.down slice3526.down)) (joinSlices (joinSlices slice3550.down slice3574.down) (joinSlices slice3598.down slice3622.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice3646.down slice3670.down) (joinSlices slice3694.down slice3718.down)) (joinSlices (joinSlices slice3742.down slice3766.down) (joinSlices slice3790.down slice3814.down))) (joinSlices (joinSlices (joinSlices slice3838.down slice3862.down) (joinSlices slice3886.down slice3910.down)) (joinSlices (joinSlices slice3934.down slice3958.down) (joinSlices slice3982.down slice4006.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice4030.down slice4054.down) (joinSlices slice4078.down slice4102.down)) (joinSlices (joinSlices slice4126.down slice4150.down) (joinSlices slice4174.down slice4198.down))) (joinSlices (joinSlices (joinSlices slice4222.down slice4246.down) (joinSlices slice4270.down slice4294.down)) (joinSlices (joinSlices slice4318.down slice4342.down) (joinSlices slice4366.down slice4390.down)))))) i lo (by omega)) 4398 (by decide)
  have he : db 4398 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W129Proof
namespace W129Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x23,0x24,0x25,0x26,0x27,0x28,0x2a,0x2b,0x2c,0x2d,0x34,0x35,0x36,0x37,0x38,0x39,0x3b,0x3c,0x45,0x46,0x47,0x48,0x49,0x4b,0x4c,0x56,0x57,0x58,0x5a,0x5b,0x5c,0x67,0x68,0x69,0x6c,0x78,0x79,0x7a,0x7b,0x7c,0x89,0x9a,0x9c,0xab,0xac,0xad,0xbc,0x123,0x124,0x125,0x126,0x127,0x128,0x129,0x12a,0x12b,0x12c,0x134,0x135,0x136,0x137,0x138,0x139,0x13a,0x13c,0x145,0x146,0x147,0x148,0x149,0x156,0x157,0x158,0x15a,0x15b,0x15c,0x167,0x168,0x169,0x16c,0x178,0x179,0x17a,0x17c,0x189,0x18c,0x19a,0x1ab,0x1ac,0x1cd,0x234,0x235,0x236,0x237,0x238,0x239,0x23a,0x23b,0x23c,0x245,0x246,0x247,0x248,0x249,0x24a,0x24c,0x256,0x257,0x258,0x259,0x25a,0x25b,0x25c,0x25d,0x267,0x268,0x269,0x26a,0x26b,0x26c,0x278,0x279,0x27a,0x27b,0x27c,0x27d,0x289,0x28a,0x28b,0x28c,0x29a,0x29c,0x2ab,0x2ac,0x2ad,0x2af,0x2bc,0x2cd,0x345,0x346,0x347,0x348,0x349,0x34a,0x34b,0x34c,0x34d,0x356,0x357,0x358,0x359,0x35a,0x35b,0x35c,0x367,0x368,0x369,0x36a,0x36b,0x36c,0x378,0x379,0x37a,0x37b,0x37c,0x37d,0x389,0x38a,0x38b,0x38c,0x38d,0x39a,0x39b,0x39c,0x39d,0x3ab,0x3ac,0x3ad,0x3bc,0x3bd,0x3cd,0x456,0x457,0x458,0x459,0x45a,0x45b,0x45c,0x45d,0x45f,0x467,0x468,0x469,0x46a,0x46b,0x46c,0x46d,0x478,0x479,0x47a,0x47b,0x47c,0x47d,0x489,0x48a,0x48b,0x48c,0x48d,0x49a,0x49b,0x49d,0x4ab,0x4ac,0x4ad,0x4bd,0x4cd,0x567,0x568,0x569,0x56a,0x56b,0x56c,0x56d,0x56f,0x578,0x579,0x57a,0x57b,0x57c,0x57d,0x57f,0x589,0x58a,0x58b,0x58c,0x58d,0x59a,0x59b,0x59c,0x59d,0x59e,0x5ab,0x5ac,0x5ad,0x5af,0x5bc,0x5bd,0x5cd,0x5cf,0x5de,0x5df,0x678,0x679,0x67a,0x67b,0x67c,0x67d,0x67f,0x689,0x68a,0x68b,0x68c,0x68d,0x69a,0x69b,0x69c,0x69d,0x69e,0x6ab,0x6ac,0x6ad,0x6ae,0x6af,0x6bc,0x6bd,0x6be,0x6cd,0x6ce,0x6cf,0x6de,0x789,0x78a,0x78b,0x78c,0x78d,0x79a,0x79b,0x79c,0x79d,0x79e,0x7ab,0x7ac,0x7ad,0x7af,0x7bc,0x7bd,0x7bf,0x7cd,0x7ce,0x7cf,0x7de,0x7df,0x89a,0x89b,0x89c,0x89d,0x89e,0x8ab,0x8ac,0x8ad,0x8ae,0x8af,0x8bc,0x8bd,0x8be,0x8cd,0x8ce,0x8cf,0x8de,0x9ab,0x9ac,0x9ad,0x9ae,0x9af,0x9bc,0x9bd,0x9be,0x9bf,0x9cd,0x9ce,0x9cf,0x9de,0x9df,0x9ef,0xabc,0xabd,0xabe,0xabf,0xacd,0xace,0xacf,0xade,0xadf,0xaef,0xbcd,0xbce,0xbcf,0xbde,0xbdf,0xbef,0xcde,0xcef,0xdef,0x1105,0x1106,0x1107,0x1108,0x1109,0x110a,0x110b,0x110c,0x1116,0x1117,0x1118,0x1119,0x111a,0x111b,0x111c,0x111d,0x1126,0x1127,0x1128,0x1129,0x112a,0x112b,0x112c,0x112d,0x1138,0x1139,0x113a,0x113b,0x113c,0x113d,0x114a,0x114c,0x114d,0x114f,0x115b,0x115c,0x115d,0x115f,0x116c,0x116d,0x116f,0x117c,0x117d,0x117f,0x119f,0x11af,0x1205,0x1206,0x1207,0x1208,0x1209,0x120a,0x120b,0x120c,0x120d,0x1216,0x1217,0x1218,0x1219,0x121a,0x121b,0x121c,0x1227,0x1228,0x1229,0x122a,0x122b,0x122c,0x122d,0x1238,0x1239,0x123a,0x123b,0x123c,0x123d,0x123e,0x124a,0x124b,0x124c,0x124d,0x124e,0x125b,0x125c,0x125d,0x125e,0x125f,0x126c,0x126d,0x126e,0x126f,0x127d,0x127e,0x127f,0x128d,0x128f,0x129e,0x129f,0x1305,0x1306,0x1307,0x1308,0x1309,0x130a,0x130b,0x130c,0x130d,0x1316,0x1317,0x1318,0x1319,0x131a,0x131b,0x131c,0x1327,0x1328,0x1329,0x132a,0x132b,0x132c,0x132d,0x1338,0x1339,0x133a,0x133b,0x133c,0x133d,0x133e,0x134a,0x134b,0x134c,0x134d,0x134e,0x135b,0x135c,0x135d,0x135e,0x135f,0x136c,0x136d,0x136e,0x136f,0x137d,0x137e,0x137f,0x138d,0x138f,0x139e,0x139f,0x1405,0x1406,0x1407,0x1408,0x1409,0x140a,0x140b,0x140c,0x1416,0x1417,0x1418,0x1419,0x141a,0x141b,0x141c,0x141d,0x1426,0x1427,0x1428,0x1429,0x142a,0x142b,0x142c,0x142d,0x1438,0x1439,0x143a,0x143b,0x143c,0x143d,0x144a,0x144c,0x144d,0x144f,0x145b,0x145c,0x145d,0x145f,0x146c,0x146d,0x146f,0x147c,0x147d,0x147f,0x149f,0x14af]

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
  ((6,8,9),true),((3,4,5),false),((10,11,12),false),((7,9,10),false),((1,2,3),true),((12,13,14),false),((13,14,15),false)]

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
def source2624 : PLift (SourceSlice 2624 2688) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2688 : PLift (SourceSlice 2688 2752) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2752 : PLift (SourceSlice 2752 2816) := ⟨sourceChecked (n := 64) (by decide +kernel)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def source2816 : PLift (SourceSlice 2816 2878) := ⟨sourceChecked (n := 62) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W129Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) (sourceJoin (sourceJoin source1280.down source1344.down) (sourceJoin source1408.down source1472.down))) (sourceJoin (sourceJoin (sourceJoin source1536.down source1600.down) (sourceJoin source1664.down source1728.down)) (sourceJoin (sourceJoin source1792.down source1856.down) (sourceJoin source1920.down source1984.down))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source2048.down source2112.down) (sourceJoin source2176.down source2240.down)) (sourceJoin (sourceJoin source2304.down source2368.down) (sourceJoin source2432.down source2496.down))) (sourceJoin (sourceJoin (sourceJoin source2560.down source2624.down) (sourceJoin source2688.down source2752.down)) source2816.down))) i (Nat.zero_le i) hi)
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
      g 3 4 5 = false → g 10 11 12 = false → g 7 9 10 = false → g 1 2 3 = true → g 12 13 14 = false → g 13 14 15 = false → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  apply W129Bridge.semanticToH4
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply W129Geom.finiteOutcome h hp
  intro u hu
  simp only [W129Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
