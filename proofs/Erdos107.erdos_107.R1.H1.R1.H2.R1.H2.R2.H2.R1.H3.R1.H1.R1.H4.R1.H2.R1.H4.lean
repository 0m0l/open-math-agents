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
def lit0 : Array Nat := #[0xa5924,0xa5e24,0x2b504,0x456d04,0xe55ae,0xe00e,0x21544,0x459c0e,0x458d44,0x11670ae,0x458f04,0x33644,0x45ae44,0x22684,0x45df8e,0x45ce84,0x117712e,0xf9dae,0x3d6c4,0x463fce,0x8910,0x31510,0xc5230,0x469c48,0xc523a,0xfd049,0xb150,0x11af049,0x46ad50,0x35690,0x46ee90,0x426ed0,0x2e408,0x995a,0x475c08,0x474d5a,0x475cca,0x11d3720,0xbdd28,0x476e5a,0x2669a,0x8dda8,0x276da,0x47ffc8,0xddd2a,0x438e40,0x480e40,0x38680,0x483f8a,0x482e80,0x43cec0,0x484ec0,0x1213820,0x441fca,0x443f92,0x48ff92,0x447fd2,0x286dc,0x494edc,0x499fd4,0x44ffd6,0x880a9,0x129f101,0x2cc29,0x12a3c29,0x3558a9,0x4adc4f1,0x26c2d,0x4b9c281,0x12e7301,0x2f6681,0x4bae8ad,0x4bdccb1,0x4bffa81,0xdd9b8,0x1327138,0x4c8d885,0x4cafc85,0x99d83b85,0x443c4d1,0x4d9c4d1,0x9db839b1,0x26fa2,0x143f611,0x143f311,0x10bb6a2,0x14436a2,0x99b22,0x9d2a2,0x14532a2,0x515ce91,0x14531a2,0x28b614e2,0x28b61ae2,0x28c615e2,0x14836ac,0xe1b2c,0x148bb2c,0x29161dec,0x10f32ac,0x14932ac,0x149382c,0x88b84db5,0x284ad5,0xacb871bd,0x2b3618e6,0x2b361de6,0x569ceb9,0x15a31a6,0x2b561ae6,0x2b561fe6,0xadb881b9,0x2b961be6,0x579cebd,0x284699,0x582c699,0x162f1330c7,0xb238698d,0xb6f88ddd,0x2860e1,0xb9f87dc1,0x17cb11710b,0x18a712b127,0x18a713b127,0xc5989ba1,0x3172a5,0x4a6f2a5,0x94d8d3a5]
def lit1 : Array Nat := #[0x82095,0x9106,0x3a506,0xed8a6,0x29446,0xd046,0xd3c6,0x25a633e6,0x334c95,0xd8c95,0x70215b,0x225495,0x2c748,0x23748,0xb9119,0x23608,0x23602,0x2f4099,0x489f88,0x4cff88,0x134b23719b,0x1367d1d,0x9b391d9d,0x4dbf09d,0x137fe1d,0x24a62ffa,0x27462ffa,0x499f82,0x4edf82,0x4ede42,0xcd221,0x91221,0x91521,0xa9f41,0x144bf41,0x515eaa1,0x12038a4,0xc3c4,0x291f01af,0x1213924,0x1493024,0x295645e4,0x531d2c5,0x494e4a5,0x53ee4a5,0x543e5e,0x1593a2a,0x2c54cd,0x2b363cea,0x2b463dea,0x121b5aa,0x15ab5aa,0x2b7645ea,0x396ad1,0x579f0d1,0xaf5ad1db,0xb058f7a9,0x590d6d5,0x164327f1f3,0x123f859,0x72909d9,0x5b3f0d9,0x1703030,0x5c5eeb1,0x1717931,0x4a1ee81,0x5d1ee81,0x176f22b21f,0xbe5e523b,0x2fbf223f,0x189f25b257,0x250f2257,0x31f64ef2,0x91d20,0x1225c60,0x1225c6c,0x12efda0,0x1447da0,0x22680,0x513e80,0x513f00,0x12ffe20,0x1457e20,0x130f6a0,0x1477fa0,0x2368c,0x148f72c,0x148f72e,0x132fe2c,0x2f42e9,0x133f6ac,0x294e676c,0x297e6a6c,0xa5f9a9f9,0x298e6c6e,0xa7b9c9f9,0x13a30b4,0xa7f9d185,0x2a0e756e,0x2a1e766e,0xa879d9f5,0x2a4e5b6e,0x2a4e796e,0x2a5e7a6e,0x4f9da85,0x54fda85,0xa9f9f1f5,0xac3a11f5,0xac3a11f9,0x2b2e6376,0x23716,0x159f736,0x15a77b6,0xad3bd2ff,0x2b5e6676,0x26cf82ef,0x15eb377303,0x16033172eb,0x160338f2eb,0xb0f9d989,0x2c3676f8,0x2c4677f8,0xb179e189,0xb159e3fd,0xb1b9e589,0x16433df2fb,0x164f3e330f,0xb2d9fbfd]
def lit2 : Array Nat := #[0x167b407303,0xb53c930f,0x5ead31f,0x2d8e6c60,0x38a31,0x2e1e7560,0x286a0,0x3a6a0,0x3a820,0xea0b9,0x2e3e6860,0x279e6a60,0x5cbf80,0xb959e7ad,0x2e5fc357,0x17378a0,0xb999ebad,0xb9d9efb1,0xba3b532f,0x17473e332f,0xba99fbb1,0x5e5e4b9,0xbcfa15b9,0x17f7e3d,0x5ffe2bd,0x647574,0x647b74,0x323db3af,0xa9834,0x1527c74,0x283e7868,0x63ff88,0x18ff928,0x19078a8,0x320e8568,0x195f40b3df,0x1a2741b417,0x1a27433417,0x521fc2,0x85022,0x159faa2,0x23542,0xb942,0x2e122,0x294e8c62,0x1da8f62,0xa6381447,0x14cb9be,0x48a447,0x14d3a3e,0x9d4d745b,0xf5bbe,0x7add473,0x246681,0x98a81,0x2848cd,0x262aa,0x1533a2a,0x30a2a,0x3053745b,0xb27e1467,0x165b54f473,0x16a758347f,0xa6789487,0xb75dd483,0x2446d5,0xe06d5,0x5c1c885,0xe0a89,0xeac85,0x1d28585,0x5d1ec8d,0xba1a9f89,0xbc9ac3d9,0x17cb4cf4c3,0x17eb51f4eb,0xa54d74cb,0xa55374d3,0x54a8595,0x54e150f,0x18ff58350f,0x195356f533,0xcc1aabe1,0x19e3577563,0x48c597,0x265d6,0x5b2c8c,0x13ab5f6,0x16d3e36,0x2dc6bff6,0x16ebf36,0xb75f95c3,0x26765,0x38765,0x5c1cce,0x3842c,0x171361f5b3,0x58cf6e5,0x173763b59f,0x60b5ec,0x2e76c8ec,0x2ea6cbec,0xbb5b3be9,0xbb9b3fe9,0x5a0f6e9,0x2f9645db,0xb17f55df,0xc3899,0x297899,0x52b2399,0x301ebe64,0x301ec964,0x2caebf64,0x182f66b5f7,0xb39aff9d,0xc1db3f9d,0xb59f95fb,0xcbea1,0x32821,0x650617,0x3156cae6,0x3166cbe6,0x18b365f62b,0x3176cce6,0xc65b3bfd,0xc69b3ffd,0x18eb69761b,0x18fb63761b]
def lit3 : Array Nat := #[0x226a361f,0x9d6ab63f,0x2664b647,0x2666b64f,0x3a67f643,0xf9683647,0x196b68f643,0xa56b7653,0x199b667653,0x169367766b,0x1533fb1,0x1535bb1,0xcf1b43b1,0x193c6c3,0x71e6c7,0x71e6df,0x171f6e36c7,0x172b6f76c3,0x4126cb,0x4126d3,0x68db7c,0x1a2db7c,0x3459c,0x181b7576eb,0x305f66df,0x326b0,0x286b0,0x28030,0x140170f,0xd3d0,0x584703,0x267d0,0x26584,0x18ab74f703,0x1d3670f,0x3a6c4,0xc65bb7b5,0x44e564,0x220a4,0x882b9,0x179f7a4,0x9d7a4,0x9d124,0x3c5eb9,0x3c46b9,0x193f7c3737,0x9992,0x9ad2,0x9ad4,0x7abb781,0x1d3bb81,0x1fae9ec,0x142ebec,0x19870b4,0x198f134,0x52c5753,0xcdb8d75f,0xceb89767,0x154576b,0x1545773,0x548d77f,0x1a277a3787,0x1705787,0x173d5c1,0x2b44c1,0x2b46c1,0x992b8,0x6abf3c9,0x608c8c9,0xc6d917d3,0xc75c2bcd,0xc2dbf7cd,0x44fe78,0x3b48cd,0x13aff78,0x78c4591,0x193f8937ff,0xdda20,0x1eb02e0,0x1eb06e0,0x7503e0,0x7507e0,0x1843b20,0x195bb20,0x32c709e0,0x7ec0b95,0x7ec2bd5,0xcbdc2f95,0x286c95,0x2972d5,0x52e581b,0xcddc1bdd,0x672f0dd,0x156583b,0xcf1e1833,0x1a0388783b,0x54c25e1,0x1a7b88786b,0x1d31468,0x319f1568,0x32af1a68,0x1f31b68,0x661f699,0xa992b8e7,0x1a279138ef,0x176d8ef,0x5d2362,0x15b2062,0x15b2562,0x34bf2662,0x330f2b66,0x19cf426,0x33af3166,0x5532fa,0x54cd9f9,0xcd3a197f,0x1a339ef9bb,0x1a63a1f9d3,0x19f79e39df,0x34f740ea,0x1a7fa039ef,0x1aa3a1fa0b,0x1a3fa2ba27,0x350f4a6e,0x351f4b6e,0x1aa3a67a53,0x1a9ba7fa73,0x1aa3a9fa93]
def lit4 : Array Nat := #[0xc840,0x4a8c40,0x4aac40,0x4acc40,0x4aec40,0x4b0c40,0x4b4c40,0x25f62b60,0x131b0a0,0x13230a0,0x8d0a0,0x13330a0,0x26e62d60,0x27162d60,0x13a37a0,0x13bb7a0,0x13c37a0,0x27b62f60,0x27e62f60,0x28063060,0xea04,0xf204,0xfa04,0x51ae04,0x51ce04,0x51ee04,0x1923564,0x19a3564,0x29a63664,0x29d63664,0x1a23764,0x1aa3864,0x1593126,0xd9126,0xdd126,0x15c3126,0x15eb826,0xe1826,0x1603826,0x1ca3c66,0x2c563c66,0x1223d66,0x2cb63d66,0x1d23e66,0x16d38ac,0x16e38ac,0x958ac,0x132416c,0x13a426c,0x142426c,0x1da436c,0x2f46456c,0xbe591db1,0x1a121b1,0xc1d925b1,0x18ab25302b,0x5493df9,0x56941f9,0x1ca5e76,0x2c565e76,0x1225f76,0x1d26076,0x2d366176,0x12a636e,0x132646e,0x9d1ae,0x174b1ae,0xa11ae,0x1da666e,0x1e2676e,0x3436b05b,0xc599d1fd,0x529d9fd,0xad3e306b,0x57af48,0x38748,0x580f48,0x1ca8968,0x24788,0x594f88,0x596f88,0x59cfc8,0x3a7c8,0x5a2fc8,0x2d268c68,0x2d668d68,0x95938,0x1329178,0x9d9b8,0xa19b8,0x1e29478,0x1a26581,0xc1da6981,0xc29a6d81,0xc35a7181,0x62ae8b5,0x62ce8b5,0x52a85b5,0x2a6ab9,0x65aeab9,0x56a9db9,0xf55630a3,0x12ab26a,0x132b36a,0x2e26b36a,0x9db2a,0xa1b2a,0x176bbaa,0xedbaa,0x1e2b66a,0x2f46b76a,0x345e30bb,0xc35e10bb,0xa561b0c3,0x54910cb,0xf56730d3,0x17cb6c30e3,0x346cb0e3,0xa57130eb,0xad7430f3,0x1534113,0xd3df5143,0xea42,0x512e42,0xf242,0xfa42,0x51ce42,0x1925462]
def lit5 : Array Nat := #[0x148b2a2,0xf12a2,0x149b2a2,0x14b32a2,0x29a65562,0x29d65562,0xf5aa2,0x1503aa2,0x151baa2,0x1f25762,0x2a965762,0x2ac65862,0x2ad65862,0x2af65962,0x9db20,0xa1b20,0x15c3b20,0x29780,0x3f780,0x2a780,0xd1c0,0x588dc0,0x58adc0,0xdbc0,0x594fc0,0x596fc0,0x2ce66060,0x2cf66060,0x2d266160,0x81ba4,0x16e3ba4,0x16ebba4,0xad324,0x170b324,0x1713324,0x171b324,0x1626564,0x2eb66564,0x2ed66664,0x2ee66664,0x2f066764,0xbe59b1c1,0x151b5c1,0xc1d9b9c1,0x85c3a,0x18b3c3a,0x18bbc3a,0x16a757a,0x172767a,0x383db17b,0x893e317b,0xa5ca6,0xfdca6,0xa9ca6,0x688966,0x36d26,0x1653d26,0x165bd26,0x1673da6,0x167bda6,0x168bda6,0x2d268c66,0x2d668d66,0x102906c,0x2dd6906c,0x15a916c,0xb1e2c,0x174be2c,0x2ed6936c,0x2f06946c,0x2a4cb1b3,0x186b4e31b3,0x217ac5,0x62efac5,0x5aa81c5,0x2f7cc9,0xe3cc9,0x44a9dc9,0x813a8,0x16e33a8,0x16eb3a8,0x15ab368,0xb1428,0x174b428,0x1753428,0x2ed6b568,0x2ee6b568,0x2f06b668,0x2f46b768,0x54bc70,0x18334b0,0x183b4b0,0x30a6be70,0x186bfb0,0x1883530,0x85a0d,0x18b3a0d,0x5ab098d,0x5cb0d8d,0xbdb4d,0x38b4d,0x44b25cd,0x19db6731f3,0x2f96d872,0x54d972,0x1833032,0x183b032,0x30a6db72,0x30d6dc72,0x42ad20b,0xb971320b,0xe18d1,0x44ba1d1,0xcc9ba5d1,0xbd511,0x38511,0x196b511,0x44c0591,0x1aa392b273,0x1a7b9db28b,0x54bc7c,0x188353c,0x2168e,0x62ce8e,0x16ac26e,0x172c36e,0x2f6de,0xe2de]
def lit6 : Array Nat := #[0x13312fb,0x5f2fcd1,0x20951,0x257ed1,0x2648d5,0x275ad5,0x1b389d5,0x24a59,0x2ca59,0x133a1d9,0x1b39363,0x2405d,0x2c05d,0x99edd,0x8398,0x951b8,0xc11b8,0x30a6be78,0x18abf78,0x3106c078,0x132c17e,0x3166c17e,0x13ac27e,0x31a6c27e,0x6cc37e,0x93881,0xb3881,0x287881,0x99881,0xbba81,0x52b35e1,0x14339e1,0x54b3de1,0x2a6b346b,0x412483,0x2648e5,0x275ae5,0x1b389e5,0x24a2d,0x2ca2d,0x133a1ad,0x173a5ad,0xa576349b,0x2876b49b,0x24005,0x2c005,0xa1005,0x99e85,0x1740985,0x52c15e9,0xa0ae9,0x2a60e9,0x15454e3,0x1149523,0x229b3553,0x548563,0x114d573,0x22a53583,0x22a9358b,0x17cbf30,0x8250,0x95fb0,0xc1fb0,0x30a6db70,0x18adc70,0x3106dd70,0x9923a,0x18b323a,0x18bb23a,0x9d6ba,0x18d36ba,0x6ce27a,0x24a09,0x2ca09,0xa1a09,0x133a189,0x173a589,0xce1bb1ed,0x143b5ed,0x54bb9ed,0x2a7a35bb,0x227bb5cb,0x1b395db,0x901c,0xb01c,0x2841c,0x267bc,0x5d027c,0x52c158d,0xa0a8d,0x2a608d,0x15455fb,0x1149633,0x1a33331,0xd31cc5b1,0x2a775,0xd45ccdf5,0x229b3663,0x1a5b9cb66b,0x548673,0x1a9b9fb67b,0x114d683,0x22a536a3,0x22a936bb,0xd9cf9,0x9012,0xb012,0x28412,0x267b2,0x2288b6f3,0x114972b,0x54e74b,0x229b375b,0x54876b,0x114d77b,0x22a53793,0x22a837ab,0x22a937b3,0x17197cb,0x141d7d3,0xd31c81b9,0x2a9137e3,0x11497f3,0x14b2860,0xa080,0x67ac80,0x2a580,0x19b2b60]
def lit7 : Array Nat := #[0x1a1395b803,0x1a1b963803,0xd25cbdfd,0xd2dcc1fd,0xd31cc5fd,0x1a7b993813,0x1a8b99b813,0xc99ab81b,0x229b3823,0x1a639d382b,0x1a7b9db833,0x1a8b9e3833,0x22a0b843,0x1145863,0xc9a7386b,0x22a83873,0x110587b,0x11458fb,0x1105923,0x22a0b95b,0x1145983,0x22a8399b,0x11059a3,0xc9a439c3,0x11459cb,0xc9a739db,0x22a839e3,0x11059f3,0x1105a3b,0x1105a6b,0x2b2e4680,0x12a4680,0x2b6e4680,0x2b9e4680,0x2bae4680,0x587cbde80,0x5afcc5e80,0x2d8f7480,0x2d9f7480,0x2dff7480,0x186080,0x78e080,0x5ae080,0x2e8f8480,0x3d4cdc80,0x1739480,0x2f3f9480,0x5ebcd1c80,0x5efcd5c80,0x5f1cd7c80,0x7ce9520,0x186737f520,0x188f397520,0x189739f520,0x2f4e9ec0,0xf0ebec0,0x7cc6c0,0x320ec6c0,0x649cf1ec0,0xa8f3ec0,0x204f5ec0,0x1327be2fe0,0x1827ce2fe0,0x341e81e30e0,0x9d417a20,0x2c427a20,0x1a6742fa20,0x14286e32e0,0x95da34ee,0x15b7da34ee,0x3048faae,0xf549faae,0xb94a7aae,0x78a0e37ee,0x54a4e37ee,0x58b0e39ee,0xc0a8eb89,0x2d4a8eb89,0x1e30b8f389,0x1531b8f389,0x163538ff89,0x311edee40e6,0x2f5c1f46,0xf1c3f46,0x1f4346,0xc83c346,0x55c746,0x102d746,0x132e7e42e6,0x9d787b26,0x1639b26,0x1a6779fb26,0x2a7f723f027,0x40f923f027,0x265e92b8d,0x4ec779338d,0x2cf1338d,0x50c8b9378d,0xd43c8f9378d,0x1641287037,0x509d29703f,0x6091e54f2,0x1ea93e54f2,0x3c5075b2,0x3e50f5b2,0x2a5275b2,0x8152f5b2,0x58b0e59f2,0x2a6372f704f,0x19cf66f30704f,0xf1c3f08,0x1f4308,0x55c708,0x102d708,0x9973fc28,0xc1747c28,0x341eefe66e8,0x1639ca8,0x142f4e68e8,0xa9fdf4cd,0x103e74cd,0x60c079b7cd,0x265e9d3a5,0xd07c6f9d7a5,0x16798a5,0x699e41d8a5,0x509d417077,0xc0aed07f]
def lit8 : Array Nat := #[0x40f852,0x68f852,0x21569c52,0x3656dc52,0x5efd73c52,0x17ff5dffb2,0x54a712,0x649d8bf12,0x26647432,0x1a1157f0af,0x4cc60f0c7,0x15316c70e7,0x3c7f76c70e7,0x4cc7070ef,0xa15a0ef,0x1a11787107,0x2853110f,0x1ca6635,0x8d957635,0xe995f635,0x287453b5,0x1a118ef12f,0xdd6172f715f,0x2e64f2ff15f,0xdd70f3b0,0x55a3b0,0x1c3a3b0,0x19277273b0,0x1e013b0,0x265a65f0,0x2e0a65f0,0x1d2efe66f0,0x28aa67f0,0xedb267f0,0x54c7c95,0xf1fdfc95,0x64fdfffc95,0xb849b795,0xcd3c0f9b795,0x2661d3b9,0x46c6b9d7b9,0x2851dbb9,0x3b709dbb9,0x33ae63df17f,0x1a1141718f,0x1a3e13d,0x17675af13d,0x17bf5cf13d,0x22579febd,0x1e01b71,0x5c162f1,0xa2aa53f1,0x4cc4ff1bf,0x50a50f1bf,0x4cc60f1e7,0x285291e7,0xb84cd207,0xcdbc13cd207,0x26638399,0x46c6bb8799,0x50ad19,0x1a48bb8f99,0xd43c8fb8f99,0x72996c1,0xceb996c1,0x23655d6c1,0x14382c1,0x1a11787227,0x2853123f,0x28709247,0x34997817247,0x1ca6675,0x8d957675,0x287453f5,0x349df8cf25f,0x1a118ef267,0x2d8f2440,0x19b2440,0x2def2440,0x2dff2440,0x1d7840,0x40f840,0x68f840,0x21569c40,0x5d7d69c40,0x5d9d6bc40,0x3556dc40,0x3656dc40,0x5ebd6fc40,0x5edd71c40,0x5efd73c40,0x5f1d75c40,0x895e7fa0,0x37585f00,0x54a700,0x1c2a700,0x321ea700,0xf18df00,0x26647420,0x2e64f420,0x198f64f420,0x199f657420,0xe566f4a0,0x19d766f4a0,0x19e76774a0,0x8d67f4a0,0xe96874a0,0x50d4e8ce0,0x1dad5e8ce0,0x899a90e4,0x30fedde90e4,0xb1c1ec4,0x375c3ec4,0x156ac4,0x70eac4,0x7806c4,0x326e06c4,0x327f46c4,0x132d8a4,0x17058a4,0x19b775f8a4,0x1d2efe93e4,0x342eefe93e4,0x28aa94e4,0xedb294e4,0x350ef5e95e4,0x15314c72af,0x3c7f74c72af]
def lit9 : Array Nat := #[0xc9fbffa6389,0x1442a89,0xcc7c2a89,0x669e07ea89,0x66de09ea89,0x15417a6b89,0x13433a6f89,0x1208899,0x295ea8399,0xb90a8399,0x26b28799,0x699faa8799,0x83ca8b99,0x5445372bf,0x1c055372bf,0x4c853f2bf,0x41a57f2cf,0xd8ed92e7,0xa1aad2e7,0xa57675af2e7,0x7ab95df2ef,0x2885d2ef,0x120b2cd,0xa9eb0bcd,0xb90b0bcd,0x26b30fcd,0x5446472ff,0x4c864f2ff,0x41a69730f,0x2883131f,0xcdbc13b131f,0x120a92,0x153d2b2,0x52bd2b2,0x17212b2,0xd0ba12b2,0x4d63b2,0x34bf63b2,0xd33f53b2,0x20f2e3f2,0x151008d,0x153f408d,0x701408d,0x5d0408d,0x1321a8d,0x822ba78d,0xd43ccfba78d,0x41a78733f,0x26b39367,0x10797e7367,0x991036f,0x104581736f,0x15105c,0x52905c,0x153f45c,0x70145c,0x5d045c,0x99114fc,0x1045d3c,0x1a8799fd3c,0x824ed3af,0x6a1d4ed3af,0x20d713b7,0x2ffed8eb2ec,0x3062b2ec,0x5e95b2c,0x7a9db2c,0x192f72fb2c,0x12015ac,0x14355ac,0xcc7b55ac,0x19a77575ac,0x54eceb5ec,0x152edeb5ec,0x4cf2eb6ec,0x34cef3eb6ec,0x510bbe,0x331f0bbe,0x19a781fbbe,0x2a82fc3e,0xa9837c3e,0x3883fc3e,0x2e847c3e,0x410debffe,0x2416544f,0x172161744f,0x4d661f44f,0x544647457,0x1c05647457,0x4c864f457,0x104967745f,0x28831487,0x2086f6e7487,0x905448f,0xb909548f,0x15100d1,0x70140d1,0x5d040d1,0x1321ad1,0x41a7874a7,0x26b394c7,0x544111,0x14a4111,0x1c05111,0x1741111,0x26445391,0x4117491,0x824ed507,0x20d7150f,0x544165,0x1c05165,0x26b396c7,0x10797e76c7,0x4c8831,0x41a8576df,0x151054,0x529054,0x153f454,0x701454,0x5d0454,0x99114f4,0x1045d34,0x4127695,0x106b89d,0x106b8b9,0x68fe71c82,0x132882,0x1049fa2]
def lit10 : Array Nat := #[0x1a6fa279778a7,0x1a6fa279bf8c7,0x1bd3d2b,0x1e83aab,0xd5785,0x355fa,0xe978b181,0x37ae3af2,0xe9795189,0x6f5f8a,0x3d0fc824,0x1bdbd33,0x1e8bab3,0xd9023,0xd905b,0xd90e3,0x508b581,0x6c36e4,0x6c3bf2,0x5090185,0x362b4,0x5095589,0x368b8,0x142637a,0x369aa,0x1b243e9,0x1b2cbb5,0x6ec51a2,0xdd487224,0x37565f8a,0x1be3d3b,0x1e93abb,0x4ea9,0x4ee5,0x4ef5,0x4ef9,0x528b981,0x6037e4,0x603cf2,0x5290585,0x5295989,0x30938,0x14a647a,0x6089ea,0x18247e9,0x18263ed,0xc28b5,0xc0cf1,0x14491a2,0x28327722,0x283677a2,0x2844f824,0x2848f224,0x28323bf2,0x286c72b4,0x28a25cf8,0x14198b8,0x51478a,0x14199aa,0x1bebd43,0x1e9bac3,0x1ac7033,0x1ac7123,0x130bd81,0x2cfa2,0x261c300b,0x5838e4,0x261eb013,0x583df2,0x1310985,0x5842f4,0x16123e1,0x13129a9,0x1315d89,0x262fb04b,0x4c657a,0x16197b1,0x131d1e5,0x588aea,0x26493083,0x16267ed,0x264fb093,0xb2ab5,0x162f3f1,0x13381f5,0x2e2ff1a2,0x2e32f722,0x2e36f7a2,0x2e457824,0x2e497224,0x2eaa3af2,0x2e6cf2b4,0x1736798fb1,0x5d578a,0x2e5e79aa,0x1bf3d4b,0x3a9e667a,0x37ee8bea,0x1bfbd53,0x1ea3acb,0x3e03b,0x3e073,0x3e0ab,0x3e103,0x3e12b,0xeab931a9,0xdff99fb1,0x1bff66f0d7,0xeabbedf9,0x2030f1a2,0x2033f722,0x2037f7a2,0x4076e2ee2,0x203e7fa2,0x204a7224,0x409be36e4,0x40a1e37e4,0x40a7e38e4,0x40c9e3df2,0x206df2b4,0x40e2e41f4,0x40e8e42f4,0x10407923e1,0x10253953ad,0x1028795bad,0x1029f95fad,0x40b6e5cf8,0x2061f938]
def lit11 : Array Nat := #[0x40e2e64ee,0x83065ee,0x20a266ee,0x80ab905f,0x41a3df06f,0x816ded0,0x40c3e89f0,0x40c9e8af0,0x40cde8bf0,0x1038ba47e5,0x20c24be5,0x20c450b7,0x41a6470cf,0x10156cf0e7,0x208c770f0ef,0x41a73f0f7,0x20d44fe9,0x1eabad3,0x1ad714b,0xf57ca7c4fe9,0x1c03d5b,0x1d5f23301b,0x1c07a2714f,0x1c0bd63,0x1eb3adb,0x1adf0db,0x1d67353053,0x1d675cb0b3,0xe07d512f,0x1c0f9e7147,0x10ae5e64ee,0x10af2e67ee,0x42d53b7067,0x21573ed0,0x42d550f097,0x1c13d6b,0x1ebbae3,0x1ae716b,0xeb79558d,0x3ade6374,0x1c177a6,0x1c1782c,0x3d7f06c6,0x1c1bd73,0x1ec3aeb,0x6ca1,0x6cb1,0x6cb5,0x6e9598d,0x6e97991,0x1ba6474,0x7889e6,0x1e263a5,0x78b3ec,0xf24a9,0x1e363ad,0x9d925df2,0x27567ec6,0x4ec97a6,0x9d6c782c,0x1c23d7b,0x1ecbaf3,0xd7bf5,0x1af7253,0x1215d8d,0x1217d91,0x545ff2,0x486574,0xa9cf1,0x121d1a1,0x12229f9,0x548ae6,0x12249fd,0x15267a5,0x244fb1bb,0x245a31d3,0x2a8ac,0xaa6a9,0x2460b1e3,0x15367ad,0x12381b1,0x123e5b5,0xe19a5df2,0x1c316c6,0x70cd7a6,0x1c2bd83,0x4098191,0x1026674,0x409edf5,0x7c8be6,0x1f26ba5,0x7cb5ec,0x1f2f7a9,0x1f36bad,0x8173b213,0x81803243,0x1c33d8b,0x1ed3afb,0x9918b,0x991cb,0x99223,0x99263,0x141658d,0x1418591,0x506774,0x141d9a1,0x223e717f,0x14231f9,0x448ce6,0x14251fd,0x224a71af,0x2850b1bb,0x2253f1c7,0x44b6ec,0x2264f1ef,0x14389b1,0x458217,0x115121f,0x143edb5,0x227df23f,0x1115247,0x2282f24f,0x45a27f,0x112c3e5ef2,0x112cde60f2,0x89c197ed,0x226899bed,0x11255cf1]
def lit12 : Array Nat := #[0x2251efb9,0x225b702e,0x115d22e,0x2261f8ae,0x116192e,0x2266f2ae,0x88ea47fd,0x45b66fd,0x4545071bf,0x44a5371c7,0x88ed11d7,0x890d51d7,0x229191df,0x4546171e7,0x44a6471ef,0x1148289,0x892b6b89,0x22a6520f,0x112b4bd,0x44a89f257,0x1c3bd93,0x1edbb03,0xf1193,0xf126b,0xf1293,0x2638716f,0x131f7b9,0x303fb183,0x263ff187,0x3041318b,0x304ab1ab,0x264e71b7,0x265471c7,0x266771f7,0x306931fb,0x1337389,0x133a7bd,0x2676f21f,0x30783223,0x308eb263,0x132927f,0x30973283,0x2871f327167,0xa149efb9,0x286278ae,0x286772ae,0x1441bd91df,0xa205c289,0x14467e520f,0x50a74bd,0x142989f257,0x1c43d9b,0x1d9f2db153,0x1d9f72b20b,0x1c479e728f,0x1ee3b0b,0xd878d,0xd87c1,0xf73d1024,0x1ee75df224,0x1c4bda3,0x1eebb13,0x1b1732b,0x1b173a3,0xf5924,0x1ea99fa,0xf533e,0xf960b2f3,0x7cb818d,0x7cbe5c1,0x5ad5024,0x5a99224,0xb50a90f8,0xb50ab2fc,0x1c53dab,0x1ef3b1b,0x1b1f3ab,0xad2a4,0xad9b8,0x15a9afa,0xadb3e,0xb16432fb,0x58b858d,0xb173b32b,0xb180336b,0x1ef75af024,0x1c5bdb3,0x1efbb23,0x362cb,0x3630b,0x3633b,0x3637b,0x363b3,0x363e3,0x588ce4,0x589bfa,0x2c53f2bf,0x2c55f2c7,0x2cbbe,0x16612ff,0xedbb898d,0x162132f,0xedbbedc1,0x59236f,0x205b7024,0x105d224,0x2061f8a4,0x1061924,0x2066f2a4,0x203a91f8,0x204292f8,0x106d9b8,0x82499fa,0x204a9afa,0x4145072b7,0x40a5372bf,0x40dbeb2fc,0x101da3c,0x1021abc,0x20dab5fc,0x41233e,0x1025b3e,0x4146172f7,0x40a6472ff,0x2090531f,0x10256d731f,0x20a65327,0x2056932f]
def lit13 : Array Nat := #[0x3dff28f13f8,0x1c63dbb,0x1f03b2b,0x1b2f343,0x1b2f413,0x448dec,0x224af2a7,0x449cfa,0x112a391,0x225672c7,0x112ff95,0x286532fb,0x224b2,0x1133b99,0x2869330b,0x44dcf4,0x1438dcd,0x143a5d1,0x44e9f6,0x2876b333,0x113b7d5,0x143c1d9,0x143f1dd,0x14409e1,0x896a1,0x22837377,0x2885337b,0x288cb3ab,0x14475e5,0x144a5ed,0x8a1c,0x144b9f1,0xb96ffcc,0x2e627fac,0x2e4a8aec,0x5ccee8bec,0x2e5a99fa,0x2e829b91,0x17467b0bc9,0xba0c8f2,0xba0e7f6,0xba113f8,0x1c6bdc3,0x1f0bb33,0x89353,0x89393,0x893cb,0x89423,0x4c8fec,0x265272b7,0x132ab91,0x265872cf,0x2658f2d7,0x132e7c5,0x2a683303,0x99499,0x4cdef4,0x15395cd,0x133979d,0x153add1,0x153c9d9,0x267b734f,0x153f9dd,0x15411e1,0x2a873383,0x2a8bb3a3,0x4d17f8,0x1547de5,0x980e9,0x154aded,0x154c1f1,0x2a99b3eb,0x2a9e33fb,0x13517f5,0x20637fac,0x20528bec,0x40d4e8cec,0x40d7e8eec,0x20629bfa,0x410fe9dfa,0x103dbae3c5,0x10413af395,0x818afb95,0x206ac9f2,0x10394b2,0x4108edaf4,0x2062dbf4,0x800b8b9d,0x206ae8f6,0x2072e9f6,0x10017df367,0x40e56a1,0x4134f16f8,0x8279e1c,0x413ef2afc,0x20a6f9df3ff,0x10537d13f5,0x1f13b3b,0x8d35b,0x8d39b,0x8d3d3,0x8d42b,0x12497b1bc9,0x240accf2,0x48f5499,0x4911edef4,0x12497b979d,0x240aebf6,0x91ebbfd5,0x124179733f,0x24a877af347,0x902c13a1,0x240b17f8,0x49040e9,0x247b2bfc,0x920b53e7,0x1c73dcb,0x1f1bb43,0x1b474fb,0x38eeb4fe,0xe3baf3f9,0x1dcf70348b,0x1dcf7cb4c3,0x3e3ed9eb2fe,0x1c7bdd3,0x38feb5fe,0xe3faf7f9,0x1dd770b48b]
def lit14 : Array Nat := #[0xeebb9d91,0xeebc0199,0x1c83ddb,0x1f23b4b,0x66dd,0x6695,0x669d,0x1a2bee6,0x1a2cdf6,0xeefb898d,0xd1f6d,0x2c6df4a8,0x58e8eb4e8,0x2c767528,0x58e606,0x59e5a6,0x1649889,0x2c72d9f8,0xb3cdaf8,0xb24e7fa,0x59283c,0x1c8bde3,0x1f2bb53,0x1b57513,0x1b5757b,0x54b7e8,0x54bfe6,0x1532b89,0x54cef6,0x12349dd,0x2a6b8,0x1238d8d,0x123a591,0x54e9fa,0x123b5e1,0x153b7e5,0x123c195,0x123f1e9,0x1240999,0x1541bed,0x248534db,0x12455f1,0x5515fc,0x12465f5,0x124759d,0x124a5a1,0xa80f9,0x124b9fd,0x17354a8,0x5ce3eb3e8,0x5ce9eb4e8,0x2e76f528,0xba05e06,0x2e8375a6,0x5c05889,0x2e02e7fa,0x170183c,0x1c93deb,0x392ec0e6,0xef7ca9a1,0x1c9bdf3,0x1f33b5b,0x3447b,0x344bb,0x344f3,0x34523,0x34583,0x2063344b,0x20663453,0x2068345b,0x856bf477,0x206f3483,0x103958d,0x103ad91,0x103bde1,0x103c995,0x207ab4ab,0x857b74b7,0x103f9e9,0x1041199,0x208434d3,0x208734e3,0x42bd4ef,0x1045df1,0x1046df5,0x1047d9d,0x104ada1,0x104c1fd,0x2099b543,0x42c554f,0x209cb55b,0x209e3563,0x2277f528,0x44f6eb8e8,0x8a09e06,0x450cebee6,0x450eebfe6,0x227ac0e6,0x453cecef6,0x2292cff6,0x227addf8,0x228aeafa,0x8a4bbbe5,0x228b16fc,0x8a4cabf9,0x22a6f9df567,0x22a6fa2757f,0x1f3bb63,0x1b6752b,0x1f3f9b78274cf,0x1f3fa5798753f,0x1ca3dfb,0x1f43b6b,0x1b6f5b3,0x1dff71359b,0xd5730,0xd5f2d,0xd5931,0x1f4794160f,0x1cabe03,0x1f4bb73,0x1b775bb,0x1b77693,0x72bdaa5,0xd971b59b,0xd976b5ab,0xd97835b3,0x395f02f0]
def lit15 : Array Nat := #[0xd91b2,0x1b315f4,0x70c659d,0x70c75a1,0x36756,0x70cb9f5,0x3e9fa8b4,0x1cb3e0b,0x72b9199,0x72bc5e9,0x72c79a1,0x1cb7936,0x72de6a5,0x1cbbe13,0x1f53b7b,0xd55cb,0xd5633,0xd56a3,0x226f3593,0x1139599,0x2275b5a3,0x2075f5a7,0x2277b5ab,0x113c9e9,0x227ab5bb,0x207b75c7,0x227f35db,0x207f75df,0x228235e3,0x207b0,0x4108f2,0x228635f3,0x1043bed,0x2087f607,0x228bb60b,0x1146d9d,0x1147da1,0x1047ff1,0x2291b623,0x2092762f,0x2295b643,0x114c1f5,0x20e79,0x20f7d,0x229cb66b,0x101166f,0x229e3673,0x1001677,0x100567f,0x20a2f697,0x20a3f69f,0x40a6b7,0x93901f0,0x1251730,0x93d03f0,0x242305f2,0x12011b2,0x240b07f2,0x122a0ed,0x24a315f4,0x93d16f4,0x48a917627,0x242328f6,0x480756,0x1205936,0x122a6a5,0x48a9df677,0x48aa27697,0x1cc3e1b,0x1f5bb83,0x1b875d3,0x1b876ab,0xf0fb9999,0xf0fc719d,0xe63cd7fd,0x1cc7a0f687,0x2e9b77b0,0x5d36f17f4,0x2ea0f8df617,0x1752bc7ff1,0x2ea57e79,0xba9de6a5,0x1ccbe23,0x1f63b8b,0x1b8f783,0x375c89,0xdd1b8,0xf13c75b1,0xddd35,0x1e27973743,0xfb3ea2ad,0x1cd3e2b,0x735e0a9,0xf17c79b1,0x735e4b5,0x1cdbe33,0x1f6bb93,0x956f3,0x9572b,0x9575b,0x95793,0x287f36c3,0x99e89,0x4d08f8,0x288636db,0x1343ba9,0x2687f6ef,0x288db70b,0x1447db1,0x2895b73b,0x134afb5,0x28983743,0x4dc747,0x2899b74b,0x4de757,0x289cb763,0x289e376b,0x130176f,0x1305777,0x4ca7a7,0x2ce40789,0x5945c89,0x2c2305f8,0x16011b8,0x2c0b07f8,0x162a0a9,0xb257e2ad,0x2cf45bad]
def lit16 : Array Nat := #[0x2e348be5,0x5d39f28fa,0x2e8b29fa,0x5d261a,0x5c6971,0x5c6a05,0x5c6131,0x1ce3e3b,0x1f73b9b,0xa16fb,0x50e9,0xa179b,0x50f9,0xf1ffd6c3,0xf1fb9713,0x6ac175f,0xd5e75,0x6a9d7af,0x10418276cf,0x10198476d7,0x41c8676df,0x20967261,0x820c5fe1,0x10198df70f,0x826c7bad,0x20e47fad,0x80ec8fe5,0x827fe1a,0x20332bfa,0x826cbfed,0x1071eed,0x40c971,0x40ca05,0x4076285,0x40c131,0x1cebe43,0x1f7bba3,0x1ba77c3,0xf23c9de9,0x52cf785,0x5295777,0xa5a4f78f,0x2968f5,0x1e47b79,0x7dfe8c7fad,0x3efe8131,0x1cf3e4b,0x1e4f953803,0x1cf7135,0x1cfbe53,0x1f83bab,0x1baf7f3,0x818bb7cb,0x818fb7db,0x8195b803,0x8198380b,0x819cb82b,0xe7fc983f,0x39fe686f,0x3f0e6135,0x1f8bbb3,0xddbfd,0x1f8fe3d80f,0x3f1ec135,0x1d03e5b,0x3a0e886f,0x3cbf688b,0x1f93bbb,0x1bbf8fb,0xa98b29e4,0x1532604,0x1526909,0x1526a0d,0x1f9bbc3,0xde3b9,0x1bc792b,0x553af28e4,0xaa7fe04,0x2a332be4,0x154d97f8a7,0x54c909,0xa8eccf89,0x54ca0d,0x54c111,0x1d0be63,0x1fa3bcb,0x1bcf90b,0x1bcf93b,0x7d2de4,0x1f4f78d,0x1f158d7,0x1f51b91,0x3ea4f8f7,0x6cd31b9,0xd9a7b913,0x1b3692b,0x705604,0xe28bd8a7,0x708909,0x708a0d,0x708111,0x1c547d1791,0x1d13e6b,0x1d172b0,0x745d12,0x3cdf69b3,0x1d1be73,0xdda5b9cb,0xdda639d3,0x747d14,0x1bb6a0b,0x1d23e7b,0x749d02,0x3cff6a53,0x17cf,0x189b,0x17d7,0x1807,0x143b,0x1a23,0x18c3,0x1157,0x1a97,0x1aa7,0x18a3,0x1a9f,0x158b,0x16bb]
def lit17 : Array Nat := #[0x17b3,0x187b,0x1923,0x19a3,0x19f3,0x1a3b,0x1a6b,0x1a2b,0x19bf,0x1977,0x1943,0x19c7,0x1a43,0x40a5b3fee,0x82516e746875e1,0x41764f4e8d0eb,0x82ec9e9d0c36ef,0x2091d5e76eb,0x82ec9e9d6ef,0x82eca06de9d,0x824136e5ee,0x20904d8db97,0x2093a38df2e,0x1049e84d916ef,0x105d940dbd,0x1009ab6429d,0x2090db97,0x10124370e,0x2048fc013b78ff,0x4091ee16146e00e1,0x2023255428dc01,0x202304caad96ef,0x8182d11dcef06,0x808c1692e88f8,0x10118245281b,0x1011824dbc52,0x20c01b278ff,0xc55e748b447,0x107d5e7447,0x40e8497ad,0x814272d,0x1565f53481f978b733f,0x40ab17be98eb3b733b,0x400c7660b8b3,0x2ab249d346,0x550cbe8b7a7abe9,0xc572632e0fa,0x818e446707,0x402c4f,0x14fb4120b1cdbaa9,0x1020905809e6,0x204cfc21321657d13e4b8181,0x101b08535cc8595f44f930,0x80c2c214d732155a,0x1026789099238587fd3270,0x81861610a6b990aa,0x1011824c2,0x26b65f53d5d24e0a,0x29f6824161bada9eae9270,0x8104a2c126,0x207094abe81,0x838e12957d,0x20e11825c252a,0x40c12e139,0x20e11825c2,0x2077a925ea,0x40824177916e8cef25f0,0x28b6df5780f987,0x20435251609,0x206184a938443,0x808c309525c0c095,0x1010c260bcdf,0x10118612a4b8195,0x818612a4fd,0x40c3095a443,0x808c3095a,0x404606f984a,0x80c2c410a6b9944f0ba,0x204a823037cc0962,0x29f6824161bada8927a,0x72fa9a550,0x20eb6cbe2f7d2a,0x812a094581be6,0x1025e11c252a,0x810e129c19581,0x207428e273cf46f4f7e,0x204a8e118e129,0x40951c231c2,0x1020905d6dba,0x204a86a4a2c,0x102f38984e1ef97a7f9df,0x10783985a815f97,0x10783985a810795,0x18a4783379a53,0x208eb30833d94d491f1ffe4091,0x2027130b4a713,0x204783985a2b0,0x40827130b4a,0x204138985a,0x4099e22287099993a5f815,0x2012f4cf11142370990b32741f4beb970,0x10209c4c2,0x1476f9ade5a5690,0x41de8656b56e0f3be896a,0x957cefb73845999f9,0x4abdc1e77db9c22dcbbff9,0x62f5a01617797,0x40c5047e4e9fe26,0x204bc2384a,0x204a8e123afc1dc2,0x1031435251,0x206286a4,0x20ab656ae81c29d,0x4156cf778a06,0x41c703222715,0x1070889ca,0x20411141ce274c195a9,0x8088a0e453,0x408e4db22,0x315136d432d815,0x826eda2d713217,0x811c9b6da6,0x19ae8f48ff32f,0x1022ce82d,0xc5eef5eb98380b,0x40c7bbedb5d07242e8b705ee57e,0x818a1ab9d81,0x206286b0]
def lit18 : Array Nat := #[0x81d0023,0x105f52d59975f6c3367,0x8009c8ec799363,0x4440e97bbdd1e2817b5aa4,0x40e83154,0x4004e40fe603ccec791,0x207418a,0x103a0c,0x81d0,0x10394c6b472459b,0x10394c6b4724,0x81ca635a39,0x10394c6b4,0x1139447fdcf06f84f1d64,0x10394c023,0x2072994,0x12c74b6e677df3636c7,0x10394c,0x1039448e4,0x106d5508a132ba53,0x81ca,0x2073289486,0xf97bd8b85dd72b9df46b95f59b,0x81cca11cafbfc6cefa1,0x1039944a4,0x22db40f470b72f,0x10350b74caf091,0x103994,0x103bca5,0x207306a1,0x103986,0x40e621,0xbb98632ec8f38d,0xbb98632ec8d,0x40e601,0x81cc,0x81d4,0x40e,0x814c488b6cef55081,0x102989116d9deaa1,0x814c498c5fd16d9deab2781,0x20552c4,0x4149cf99fe37a7b3039417b2b99,0x102a96,0x8154,0x11457b9bc18275e7997,0x8144717,0x8144,0x40a,0x414b01,0x8296,0x105008d,0x20a61,0x414,0x406,0x1001,0x1025,0x1041f77,0x1041,0x20f77,0x20,0x36d2ede60ecc67,0x889054c1c53e71dfdb76736fc685,0x91d8fe2d,0x6c2241460f30714f9dc3bfb6ec,0x114146629f3a2fedf85,0xd84a490501f77,0x6ca67b3d78efe05,0xd94cf67af1de3dfc,0xd84a490501,0xd84482a4e605,0x1b0890549cc,0x8890549085,0x6c287779150b75f7afb784f88eb,0xd84482a5a,0x44485952,0x112925a0a,0x26120c99785,0x130a0802c,0x1312082adae56e258e5c25,0x1c0d95bd4700b,0x30a255b5fcbc4e5c7538d1bf5a7,0x13153c1144aa7df97a4789cb8d7f,0x1b0890401,0x4c54f04512bc70272b9,0x1b0a08971c09,0x1b0a0892de38,0x131112e09,0x98448225a5bc,0x3611208d2d,0x13089044829d,0x12698320b4e27e37e11,0x6c22411a,0x30472ef038d,0x1b089042d,0x9844d28832e05a11,0xd84a490,0x7c8a257091e9f62660fa9c6b9,0x26113c82b8d01,0x9848939,0x44bcf849320b00b,0x9844f231a909,0x9848d337f1391,0x984446a4764b818d7bd,0x984446a4764a45fabcd703,0x984446a4762de499,0x2611118d4bead,0x4c2223523bd66a45f9f57703,0x4c22791a91d0bd6699,0x889e46a47429bacd,0x4c22790571a,0x44bcec447,0x13110c909,0x984446005e5f64bd,0x130b0c945bd971f61ff57,0x888cb7f,0x13230c66f8ef,0x130888c00bcbebd,0x26113c82b8,0x13091cd01,0x26113dc95d45f,0x9844f239a,0x4de66bf89,0x4ca683f69c2ede278eb,0x984a7c8e317fc0bd,0x266592ff,0x13094f91c62ffb0581,0x1f503acdb97b1]
def lit19 : Array Nat := #[0x818e73afe0cf420b,0x28a2e20f59b,0x329e012194fea733bb9,0x3258a28a80b05b94f1eed5b7,0xb53237c744b2f792f703,0x194f9cb629a4f6df795c37,0x918890c50169377de0753ee3d173,0x192c5145aa80b05bbea9e3d5b7,0x2406e3899e,0x120371c4c,0x9002128706328bfadbf23e,0x994ce6e1bd5,0x52c97ba3993ed7f53dd,0x90024a645f2afd6df91,0x90024a607bcbf,0x240084a1c18cf88d5,0x240090250e0c8ae65de,0x240090250e0c8ae57e64ee,0x1200484a6,0x6ed9,0x42d9,0x85053,0x3402b,0x34063,0x106f033,0x84181,0x112b127,0x1361,0x1861,0x60a,0x7485,0x1905,0xad1b7,0x23774,0x6d4,0x361bf,0x12d319f,0x1d2a,0x23a6a,0x640,0x1f20,0xf92a7,0x9d58d,0x9ed8d,0x13db3af,0x9d98d,0x9f18d,0x141b417,0x1487443,0x159f48b,0x1497453,0x15a7493,0xb54c3,0x15374d3,0x384ff,0x153b50f,0x15e75db,0x2bdfa,0x2c8fa,0xb960f,0x166b64f,0x916c3,0x9d6cb,0x9d6d3,0xb8595,0xb9d95,0x173b70f,0x4c95,0x183c,0x18bc,0x609d,0x629d,0xc5747,0xba7c1,0x180b7df,0x18137e7,0x18237f7,0x18db7f7,0x182b80f,0x194b817,0x194b837,0x2c81f,0x2c83f,0x1843827,0x195b827,0x181780b,0x1857813,0x183782b,0xc98ab,0x195f8db,0x19878fb,0x19138ef,0x18fb8ef,0x198795b,0xce7cd,0x19d798b,0xcd97f,0x19e39df,0xa9a53,0x1a8fa5b,0x1a67a53,0x1243023,0x136b05b,0x13e306b,0x3a0bb,0x16cb0e3,0x28870,0x28970,0x28a70,0x28b70,0x28e70,0x29072,0x29172,0x29272,0x29372,0x29672,0xa69ad,0xa75ad,0x29f76,0x2a076,0x2a376,0xa99f1,0xaa5f1,0xab1f5,0xab5f5,0x157b2cb,0x9b1e5,0x9b5e5]
def lit20 : Array Nat := #[0x13e317b,0x361b3,0x153b1c3,0x261db,0x991eb,0x28203,0x38213,0x1535,0x1835,0x262eb,0x992fb,0x70b9,0x1439,0x3832b,0x1545,0x1d45,0x26443,0x99453,0x28483,0x38493,0xf149b,0x556,0x616,0x756,0xf54d3,0x9d523,0x3c553,0x2c583,0x70d9,0x1459,0x385a3,0xf15ab,0x17bb5cb,0x546,0x606,0x32d66,0x746,0xf55eb,0x3c663,0x19fb67b,0x3e683,0x2c6a3,0x548,0x608,0x748,0x188b6f3,0x9d72b,0x3c75b,0x3e77b,0x2c793,0x817ab,0x19938ab,0xa18cb,0x9d7f3,0x142a,0x33d6a,0x34070,0xd09f9,0x1a1b963,0x19ab81b,0x3c823,0x3e843,0x2c863,0x1a7386b,0x81873,0x2c8fb,0x1f79,0x2c983,0x8199b,0x2c9cb,0xd39a1,0x819e3,0x5c2597,0x2e115,0x2e15d,0x5c25cf,0x5c25d7,0x2c3e5ee2,0x262e2,0x16c7220,0x16cf220,0x16ff220,0x5c5e80,0x68e5e0,0x34d20,0x17477a0,0x2ece66e0,0x1797820,0x179f820,0x2f7e0357,0x207c735f,0x26cf27ff,0x26ff2867,0x3288f397,0x273f2897,0x1924,0x275e4,0x18ff24d,0x190724d,0x278e4,0x325e43cf,0x27af27e4,0x9efad,0xcc39f3ad,0xfd40f187,0x688d,0xd2b8d427,0xd338d42f,0x2c4a85,0x2c42dd,0x46fc2d5,0x10176171e7,0x52e520f,0x52ed217,0x125702f,0x95b823d5,0xd14e5,0x2a76bd,0xc9067,0xd1077,0x41ff495,0x157f0af,0x160f0c7,0x17070ef,0x1787107,0xce789,0xcab89,0x657fe89]
def lit21 : Array Nat := #[0x30f3c,0x3a12f,0x323b8,0x141718f,0x1028737,0x206ca5,0x817bf5cf,0x261bf,0x891e7,0x2420f,0xdd227,0x2a257,0x604afc,0x3a267,0x40d8ec,0x40deec,0x40dfec,0x20a28,0x40e5e8,0x40e6e8,0x20ab6,0x82ca5,0x103cb85,0x103cf85,0x207af5bf,0x207bf5cf,0x207c75d7,0x2061744f,0x814c9,0x254f848f,0x12a774d,0x133d,0x5e91507,0x5ee9517,0x257e2537,0x157f2cf,0x44c1,0x1822617,0x11292ff,0x169730f,0x492,0xc858,0x32238,0x196971f,0x2e121,0x2a42e,0x50ba78d,0xdd33f,0x9b3e97e7,0x9b78d817,0x454,0x1234,0x554,0xf5a71,0xc29c,0xe1a0d,0x4a9d7e5,0x3a3b7,0x2ffec6c7,0x301ec6cf,0x708,0x1907a28,0x325ee5e8,0x5d6,0x3cb55,0x198fb55,0x2eaf6,0x8aca5,0xcf3bb7a5,0x183cb85,0xd33bcf85,0xc55e781f,0xc583f5ef,0xc586f5ff,0x8944f,0x894c9,0xa94c9,0x9545f677,0x14876e786f,0x2448f,0x2274d,0x2a74d,0xdd4a7,0x446,0x1226,0x546,0xf1ea6,0xc386,0xe11a6,0x4ae5507,0x3a50f,0x1109,0x1509,0x18576df,0x444,0x1224,0x1da49e7,0x544,0x938f5,0xc09c,0xe120d,0xe0ae5,0x1d51,0x3a7df,0x602,0x4aed,0x81e8700f,0xf47b52ef,0x133d1ec,0x3056b5,0xc969d,0x4d9d6b9,0x995a8,0xdf7fd,0x5897fb5,0x2c509d,0x589b7b9,0xb1336,0x1f19f9d,0x1f1bfb9,0x22ee76fe,0x13e7f7d,0x99f05,0x7ce0f7,0x76f9eaf,0x1c0714f,0x1d6f2ab,0x103d7ec]
def lit22 : Array Nat := #[0x1d772b3,0x4cf63a9,0x1d7f2bb,0x1d7f23b,0x1ecf32e,0x1d87243,0x1d8f2cb,0x1c3727f,0x99d69,0x11bfd61,0x1d0f3f5,0x3a20f70f,0x3a257,0x1d97283,0x1d9f2db,0x16773a9,0x1da7363,0x59ddee,0x1daf36b,0x2c369,0x12b7361,0x1315fe5,0x1317bf5,0x605fe6,0x264ee1e6,0x130532f,0x131d,0x1dbf3e3,0x16783ed,0x197839d,0xc52d7,0xc534f,0x62d1,0x2c455,0x12af45d,0x12e742d,0x9d128,0x6883df,0x6c83ff,0x1451,0x38eee,0x1dcf4c3,0xf8fb67a5,0x38ffe,0x1dd74cb,0x15256df,0x54e747,0x54ecfe,0x550457,0xa82d9,0x1521,0xe47ed,0x1de753b,0xf3ea5,0x1e2971f,0x78e74f,0x78edfe,0x32e21,0x64d5,0xc94b7,0x64dd,0x5dfc1e,0x102d,0x1071447,0x107945f,0x204876ef,0x1757059,0x2077749f,0x89021,0x34065,0x416567,0x2057f,0x394f0,0xfa3b1,0x1e0764b,0x197a7b1,0x1c2d,0x1c71,0x3865f,0x1c79,0x386b7,0x245e781f,0x122f7b9,0x904b1,0x24917627,0x673e04,0xd090,0x1241657,0x6c4677,0x24697,0x1e27743,0x1901f67,0x8d6ef,0x8d757,0x8d777,0x8d7a7,0x1136bb9,0x117d86f,0x195f022,0x89022,0x322ee3e2,0x114e785,0x34105,0x114174f,0x6c276f,0x1135,0x40cb391,0xb8b918f7,0xba39197f,0x69dc8b5,0x1e477bb,0xd3fb5f7f,0x1e4f953,0xe7bbd,0x1e578bb,0x1e5795b,0xe7fb9,0x1cff86f,0xfc3bd,0xd3bfc7bd,0x1e5f88b,0x19159e7,0x12b4,0x62bcac1,0x1b158cf,0xcd9d7,0xcafcda0f,0xcd97f]
def lit23 : Array Nat := #[0xd3ba5f9f,0x1d0f96f,0x1e6792b,0x2cfa7a07,0x36a5ffa7,0xa5a7ffa7,0x1e6f9b3,0x1e77a0b,0x1d27a7f,0x1e7fa53,0x130b00f7edac96a,0x984358807b,0x1018457a7ddbd0a54cf7e,0x1018437e95e9f76f429519,0x8002cbfd6f1997c2f833,0x20308695e9feef429f2a03e,0x83d5fce47f1f0f2ebfa7a0399f15b,0xa1115e973b715f,0x40844cf57539e2e3b7,0x100982caa3d5fcaba5f8e178b5975adc6715b,0x10184358a,0x10184c425cacf65df0169d7c457,0x80c26212e5325dee,0x4066212e567b307d3d457,0x1941d377bcdbf31b,0x2030988529729915b,0x20309885297299,0x4c2fb8476b81457,0x192ebf65ac9f85,0x20332484aebea66e63c2ef,0x806b248ea0488d4cf897f8bdaf785,0x3246df01533731e613dd,0x10184358e15b,0x10184358e,0xa0ee9ef34dd,0x2610d92149d03c7e88fae69,0x2610d9214f97db3a078fd93d11f5c,0x80db8e2,0x11254f649300f56a5d1fe,0x449a98da9cadbef77d5c2d1e01ec36a,0x1b4b5cd376cf,0x203529e1,0x1136c214d65e,0x257ac9aae20f013e39,0x11262b6eb27ed5429c4,0x44a1867b75ab84297de5e,0x449a19cadbafdaa8b78429cbee3792,0x203529a9dc,0x6d39e8b705eec4ff57,0x101a94d4e,0x11262b6c215a7b2e35,0x262b6c215a7a265c,0x80db8ea,0xd99802893572b,0x9ad25905e051e93b84,0x50c33da73d905f803b3e894d5f772b,0x4d0cf69cf622dc1781d9f47a4e,0x1b3300759d1b65a7a4,0x4d66638dc0ecfa25a72b,0xa143ed9df3a7ae5e416c9fc,0x406dc7,0x101b0b738d,0x406c2e,0x20361,0x101890,0x1019c4,0x8943e0e88195b2db5,0x44f83a20bffc4ec06cb7b4e5ee2cea,0x44a1c6f60b4221c14995afff1399,0x1019ca,0x80ce,0x80c4,0x406,0x404a0dff97cd6d76e7a873a7,0x809055371c8b1,0x2014582a8f4666e45f6,0x4022410fa98,0x201120655e,0x404821734,0x101218a335d3d4fee85,0x202ff647,0x402240cb9,0xefb9212609d93f6e7a0f6eb,0x100890334,0x8044819,0x404801a29891,0x8044853d8,0x201121422a,0x100890a11,0x2011214,0x25373964853f81a3c4fe,0x101218a335d3dca9f85,0x805b9e068b95ef50fb27,0x44921b9f45c9d,0x100890,0x4139715af93cd5fbc675ef,0x1008999ee52d,0x402251ca,0x3bee4230173609ed967b1,0x100884602d285,0x201128c06e,0x201128bc6a,0x15c31df5970432ab,0x10456115c3b23bfa5978274afd6c29b1,0x45a756,0x10456488e95c3b23bfa5978275885,0x8044a19,0x201128e,0x208ac911d23bfa5976304e85,0x100894,0x10088e5aa,0x8044705,0x2c9247d1,0x10088e,0x77dc8cf27c2f5e829ded7f6f6cf,0x40d64a85ad1bb785daa,0x3158b56edeb614e09e0d9773,0x201102d9,0x402205,0x3bee464bde4f85ebd55c276cf,0x40225d,0x10285ad1bb7997addaa,0x402259,0x8044,0x402852e85,0x11115afe37,0x8050a11c27,0x20f15fad6d73b7]
def lit24 : Array Nat := #[0x24021722337c67,0x24001b21,0xbb9f97ac9cf1d5,0x480036,0xca7ee7e0cc,0x653f73f06cbe,0x126e7e0c60fa,0x480026,0x9000752,0x1fa048a9fb1533,0xca7ce581dcfc11cbb5ab1161,0x48003a622,0x24001d31,0x48003a,0x24001,0x9012,0x4805fbc6715dcdf,0x2400df38cf99f65e7,0x4801a6367c67ccf636,0x901a329,0x120346,0x906d5,0x2406bc2,0x12035e,0x412afaf26562,0x901a713,0x901a,0x1202c670d,0x24058ce,0x2400ac6,0x12010d5593,0x120056,0xfd3a3db1de274776f320c8d,0x3e4f4c2f0436036d72a3,0x1fa03e747d3fe4fb63bfcbc4a5dbcd0f0fc2f6035e7,0x900230d,0x1df7957f27da274737b7af5c07dd,0x120046,0x655e0b153f047,0x7e8007e55f6b1129c275e7,0x80fc18376d767384793f20f,0x480142e8d,0x900285d,0x15477c07c121cd9d4ce6c9,0x900280d,0x120050,0x9002,0x900e,0x480db7,0x480,0xc1be13ac9a1,0x924e,0x24921,0x661e03e0a47dd,0x4864f2,0x904e,0x9056,0x482,0x24,0x19e3,0x194f,0x19eb,0x1817,0x1837,0x1243,0x136b,0x14cb,0x15e3,0x16cb,0x1857,0x17e7,0x14c3,0x15db,0x16c3,0x148f4375d173a751ea1f9dd517ec,0x1f6dff9,0x3e428cdf83b3263f4,0xb852430,0xfac8af30e0,0x5c2921,0x88ef9d1c083365b4,0xf9799597,0x2740c16b5e02fbcf2bec,0x102d50f95f7bc,0xad50f04afbd,0x2e14a16,0x14192ac0535b2b636689,0x2695bb2a,0x20619ae1,0x44047639561ba1d6cadd9,0x5065ce0ab0c0a6b656c48d,0x880832e71d8e5586e77,0x3d2f4414e2ae685,0x1101065ca9ebd8e5586,0x1450ab010c8b05ad8db2a3,0x4ebb380889524fcd,0x9d78376702314e308aff89,0x40f4ba50b162ae8b21cd,0x69dcab12a49a82c5f5f997,0x2252955174b87e1,0x133f0282b2fb83d1,0x147232d2aa2fafe91bb,0x4467e0453ba9e312953a82c577ff5f,0x5c29438cb2a,0x117560d3b5f57a7b,0x891d4ab06cd24c69daf1,0xb852853b1f8c,0x10708895283f1,0x40444b05c6d85013,0xc808c53916ef7bbc8f67aff89,0x5c2f41ea52a7493505f5764f997,0x3e053b8549b6ab3278cf,0x22f029dd4c94aa0b1637f4a4db55e1,0xb852849e45bbdb2a,0x1101ee5997,0x41072f3bd1df772f48b327,0x1119f81107a958bf8b71b3b292634ed72f3bf1,0x2e14a1493c,0x4e813fc6ec8b87a84f1,0x22027fb5a7b,0x111d0628566242e1,0x88ebb383142b35ff509,0x111d76706285669debfea,0x170a50a49,0x17db179104cb9c79,0x20455e3750fd3bcfbefeefc,0x11552e7f6f60b323,0x170a50]
def lit25 : Array Nat := #[0x44e7837471a0,0x698e8dd72ff24,0x9852,0x8910a116d78b84cc9,0x224028a23173f,0x224428a231,0x4488508566f6299,0x44885144,0xa0ef2089,0x837fd8e17e,0x440a2d2af2fc8f6,0x14037ffcc,0x9850,0x11206900ad7f,0x11206900a,0x8903480,0x490698e8c3bbd,0x8b4fd8676df86f3345a7,0x45a7ec33d148f86f334,0x984492b,0x9844,0x8903780,0x4c2,0x10a48ae9ac,0x852026dd52,0x858208c9,0x852290e7ec,0x2a411c39,0x131010,0x9880,0x4c4,0x13465c9,0x42cd6ac,0x2683c9fbbad1f8bfcf991b8781,0x16b177aefa,0x70c59f4ba9,0x130212,0x15a0428022eee56e66960956bdafa,0x13020c,0x264282fb717687e177374ba,0x1038ba9f5f8ff,0x4c0801,0xf9463691cbf,0x131d434471c6b691,0x4c750d1ea38fb1a,0x9810,0x4c0,0x26,0x182b,0x15f3,0x1c37,0x1c5f,0x1ca7,0x164b,0x1743,0x1597,0x16db,0x1763,0x166b,0x1d8b,0x1db3,0x1dfb,0x16d3,0x12cb,0x157f,0x1b57,0x1f2b,0x1009c472a,0x402eb62efe576e3,0x1009c4b39,0x2013984b5d,0x10758cf,0x804e229c2ecfcbb1,0x201388ab59f97,0x804e61156,0x1001f55d7f,0x4027308a,0x2013984,0x2277156cdf,0x40277156,0x1101e387d0789,0x201339e,0x1101cc,0x1009c4,0x832e232d68946700fe17a0f,0x402909,0x1162af8aa5a7b,0x419703663b7ae15617603,0x8052a7b,0x385ab44b8aff6f,0x8052797,0x8052,0x8044,0x402,0x404,0x824c,0x20909,0x20901,0x412,0x40c,0x41a,0x20,0xcd,0x30,0x9d,0x1e7f,0xa5,0x24,0x1f6f,0x160f,0x15af,0x1d23,0x1b7b,0x129b,0x1b93,0x1a7f,0x15cb,0x12e3,0x1457,0x145f,0x172b,0x1993,0x17bf,0xa9,0x1643,0x36,0x1b9f,0x1e47]
def lit26 : Array Nat := #[0x38,0x22,0x24,0x30,0x89,0x3c,0x85,0x28,0x2c,0x36,0x32,0x3e,0x3a,0x2e,0x34,0x81,0x20,0x26,0x2a,0x1]
def litRead (i : Nat) := ((if i < 1664 then (if i < 768 then (if i < 384 then (if i < 128 then lit0 else (if i < 256 then lit1 else lit2)) else (if i < 512 then lit3 else (if i < 640 then lit4 else lit5))) else (if i < 1152 then (if i < 896 then lit6 else (if i < 1024 then lit7 else lit8)) else (if i < 1408 then (if i < 1280 then lit9 else lit10) else (if i < 1536 then lit11 else lit12)))) else (if i < 2560 then (if i < 2048 then (if i < 1792 then lit13 else (if i < 1920 then lit14 else lit15)) else (if i < 2304 then (if i < 2176 then lit16 else lit17) else (if i < 2432 then lit18 else lit19))) else (if i < 2944 then (if i < 2688 then lit20 else (if i < 2816 then lit21 else lit22)) else (if i < 3200 then (if i < 3072 then lit23 else lit24) else (if i < 3328 then lit25 else lit26)))))).getD (i % 128) 0
def litA : Array Nat := #[0x380a010150340b024020042001c050b00007806,0x1bc62170bc2e4ac260822b4a91d0591506a174a7,0x440f2715c0590e989d905a568450ed6097943cc9,0x711b3951f7761d173dc1a2dd09da27945c58fe00,0x459144402004a0029868050060b01e0100215000,0x2f8ba1725464182200762f06a800741a05815056,0x44978599108e9ce6c96499254a7a7697252aa200,0x8fe3120cc917457045c500e9592c1501c59aa001,0x59e4b7151348e9b07c59986278fe95944a943ca7,0x444e9a267d8fdc132603a0d0f9ce61a565189e9b,0xacd0f05013bdc07016f9e9efb07fa5d4403007a9,0xc2f07945d143c5815c1f05475c27631a75fc37a9,0x2ecb92aca9b263180f651a717947b7c3ca7ed7bf,0x43cf72ace932cc72fe53f04a7dc76fc6fc5c67c3,0x82d3f4952145ed794579f2fc9c8d0f44779f377d,0x9a66194db5645835ed79f5fdba6f8dcdfd5e172f,0xd0e9573fe9aa27799655f6e9df9e9fa6e27a27dd,0x598916402d07c59080c9957a9050069500a07800,0x1c69078689d8c9e14060101f9565494e9529c00,0x8e9c55e1422b05d2a0a6e16541a4071a276a54a7,0xa0a6c809d04c8c916e542e694949b25e05d15c59,0xea6618edc35a4e93269573d65955674fdc19cca7,0x5afcbed72f9de5594d915a4a7f27c3effd5f6fcd,0x710c980dd19856992e545e6558e86929c06a5676,0x3b4ad8e9cf5a475b2660808e91a26dd7e7616295,0x59910159c159e4bb26603b4c986bbf8091116295,0xd0b3acb64b8f63376dc46759461985448bf2f01e]
def litB : Array Nat := #[0x841b068110300815c3a0e42509017058031a03d0bc2d08c1904810150480c83009c1f0cc1805013,0x310b72ccae2a8a824490220811e8771d4711b468328c82c8831f4781b86916c5815d0f324bd2bc85,0x611816017b5cd6a5994e4ed2848917455083d0ec364cf338ca32229801835e9784fd3e4952448d12,0x9725794a4b8fa3186e1182a09812037d9f27a5e5731cb7099ca56839926090629809fd7b9e6791ce,0x600c9d9e07719e6097e5a9685313e49120200761702609008972548e9d4739c06e9903287416022,0x5f94c4f92445914440e8318b82b0841e8701b85a94a3a8c9ce701805e968590c82a0901e25c8a9b4,0x6d1b0651905a93448916368ca320c6a0a4a86a0e809f670992492809ba5a8ca2a831c05e9684c914,0x809ff765cb43cd933ccb31c891ac6305ea6a526189de5734ed2b45b0669ba265159cb902c05a924f,0x444d92546ba66839ce418c5e7795cd6cd65494851a45d125f773d8745d153248316e899f603745cb,0x94e459063b8ce2b60d7b5e5674cd252f677996578c5f7745b35a6799d637714ad70d3f32cab955cf,0x17c420e82f08c2106009e8ead5a567444bd2ec6916c590b4150440ad3f4dabd772046b15c1001800,0x1a8681785b16449087b3d76bb8fdd95e5775a565444db23882204771b45cec6bf80c56153b5eb761,0x1af69c4ec1765cf70d935f57b5a56749d1544cd82145feef6bc565382dd17157945d11320816cd0f,0x44d11414f83d8ed3b0da360ce334ca320bd2e695a0e6798619815a1654db324c12ecafb3ecd9b63f,0x5394d5013e4d53049d2646381ca721b4e7d9a62787e036e5915ed6b5954c509324a12448915c9e53,0x65d93649875fd6ce0f81ccf2bb7e679965589e1b8260573dc4705b96558661166b9673835b39f679,0x7f9ee795d3745cc71dc1e7799ce697a467d9e66d98640855e1717e5ceee7a8683a063b8ce2b76f95,0x87dbda6b36cd915b14d120310940c02d1729ca1090150200473d151d4690b385715681afade3695,0x3a0c82f4751641499a3e73d915e96444ced2169f641ce6cc83173718fd1500e4b6e5c4ed4e91772f,0x2f8b82c0ae1b06a168570540600a8198233761d071d904ccb92aaa19563f73dc4705b33a4e81641f,0xa0e56829d873dcd70db05b564505053b4e9368cf32cc62406917c1501e769299259cc718c4900ea0,0x17c49a0e5794e458ce2b785d9745c549515444bd2b45b15fa7e95915accb1641f9de75995835b469,0x6e59f615815bd6d535414ed2547505f9f27c6e658560f785835c5675953f3a469f97ddcde2d73dc1,0x701905b1143b0d9210681726d835cf590e8053a9d6dc5162601741f8ecb9eff2f8fdd001e53d7f85,0x2985d15802efe83715c06cd101d06f1ac5ce164b8adb959ba9a656829dd02ce1a4f876c8d1100e54,0x6097b50d22470e833cb92a4a8172738f9ce6e59c5fd7e2e8ad29c57f56979c8751a77d98468165c0,0x3dce6782]
def litDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (10 * ((x >>> 1) % 16))) % 1024) :: litDecode p q n (x >>> 5)
    else if x % 4 = 1 then ((q >>> (10 * ((x >>> 2) % 32))) % 1024) :: litDecode p q n (x >>> 7)
    else ((x >>> 2) % 1024) :: litDecode p q n (x >>> 12)
def litList (i : Nat) := litDecode (litA.getD (i / 128) 0) (litB.getD (i / 128) 0) 17 (litRead i)
def reason0 : Array Nat := #[0x478b003e,0x11ffd8108,0x133ad8108,0x1367d8108,0x1375d8108,0x1390d8108,0x1392d8108,0x1396d8108,0x139bd8108,0x139cd8108,0x139dd8108,0x11fac3a217,0x54073e0e0a,0x5403660e0a,0x137bc1869,0x14fde217000c,0x4e5f34622f,0x150b0612f2420ad31cf7314aadaa1371400,0x4c924267e81a10cf276c96b7ace848a203a706cd10c25e020e0a080c04,0x150f224267f316a1d623bab6c9277c1df10067c983bac0021400120c04,0x480258426ddeb409c72445ed4393c9a049f06ac18b88fc86b7046ec2d4010be020e0a3804,0x136cd1739a449b266c95b1098665bac012020c0004,0x5e89878448ac80dcf0979d26df40914393c9a01a770890c2d10c00e0a08023804,0x11a1836223426ae247197e24b100014020604,0x1545c8ce9498f257ed16abec208001404,0x1ce25ae290cf203a706cd1d6253a050c20e0a080c04,0x1846a4833309432c789632a47331362ebe08140004,0x581b3115350855774c999606da07390790d7261dea1080e9c19e47558896d1c3257cc924895c86b7046ec2d10bec221ed00983bac02a0e0a0602080c3e5e38120004,0x16a478a91c84362e20cc58c251df544967197e25f2aba624f64551c19fbebac00014080c1204,0x1216ef571cc9cfcd5653141b726bdb9c54416a5e9fcf84dc20373c25e749b7d0245a2d4393c9a01a74010020a0e000c0804,0x7311ef477c51f2a064d153895e81f8f10be08120204,0x6e9642a6c625b448c9226b120014,0x44952eee1b66a51c7be7a0a0e04,0x1606cc454d42155dd3266581b681ce41e89ce1081c110c20e0a06020c04,0x51276c5fbf6458bee9585441931d6277be061d63b060e26f660c3e04,0x592e96c56111f9e4ea27b89bc9226b899c86b7046ec2d40be000c083804,0x1b86e0491a52ec60573b2583410000c0604,0x611a920ccc251df2aba59078a96c470d91232e8a0d51be081200140c04,0x11a1836223426ae2478a1c49b259c95b197e27f40ac15f898c42f1001402060c04,0x6ad51ac8a0064b181151b705fc6ad565496f36426d20fd6628b10be3002061200145e04,0x1209d494a4c69b325e2738a7a840a0e,0x15558e36f9f056f4d8ef6f8ded000c44,0x1b86e0491a52cc6289b210000c04,0x1b054082b244aaf3114,0x5e2f186de1f8c788c94f54f241bd1a75c2e482b364f492ab88dc41316a00026145020d104,0x16650637753142325d8914a821949ce3e0a065e0e,0x1f04c63207cca2967bfd849208554ab8a245c41b0c0e0a,0x449b8629b8dc491f000c,0x16454bc4db15c8c9f0c,0x11c8a9c7841f3d650ea49efbfa080c,0x4fd7a08a24207fecc17a8dcbf13e33ada0066080c,0x41d3057c5eb07cc9833249280fd78a2070475aa4163405633a44eb68430aeb02f12878c6983403fc0075e0c0800380406,0x1071c5b7055c16f63496ff84810300604,0x1bb6d8b219e4431fed5b112592291344d757779590e0a000c02,0x12cbb79194ed64849fa529dc990f8b1c992158c2eb000f7001ce5537f7959f97ddf855fb6210000c060204,0x12750899845f457aee13baf5a8f6a4f3d847d8212b342db117f681c53729e41e15690c88181791429dc10300600080a020e0c04,0x1b054082b244a8e7984bd633d5d3e1335bdce275bfd217447ce87f78b3d5530560c0200080604,0x6294920a091490293a7fef688274c62d3c82b5ea30e7511008000c04,0x1d1528b2659927618f42af7116a4d81b14d1543132856de8f603d18345dcad15fd551030c208060e0a3e000c04,0x1074c15f17ac1f3260cc924a05248274c62db7c1df1e4746bda0953ca791273a48a659c80e9c1b3475aa493f058c1af4056338b5c430aeb02f1565e0a020e080c060004,0x65159fcf1717142564481ff7d084245a0d439012f59eeed2c8afe2df70280b5e056b25cc567c6c4056c92f98052e28f40108230ccd269ac98665bac026485630020a0e3804060c00,0x18ade2b3343d550c00,0x192fa9472bb62c78b9db557779590c02,0x1f04c881ff667be152094628f1497168191241dacc94f9dc8c63dc4c53135fb98a4493aed6c36b9119dcb22eb23afe558afdd7c064abe122415415b55a1c1d4862e32648a862cb56d64c2eb008e71f54f70c0e0a5e08001202440604,0x5467322c4567ced5208efd5fdcca42195b59533ce04e64d086c8957c8c67b3ff9e0a3f0c1204ace91a92a47870b8ab69ab68d22181a3610060e0a121438040200,0x1115467b54c8b425d2774e6c9a5f24ad11b7b8cf37938ada5318482f208d19717507b0260919731f58bccab6934ee3805655d92f64cd0a32a75d7c9d7a15c548cdd68d22181a36102b62106120a0e08e614000402,0x44bf8a1d20f258e28b8bdeada34c22122181a36105e04021400,0x65159fcf171e228265ff8173c808425e08e20d02f4058424d25a0d40b904bd67b581fb87870b8a8886068d840b099896a1402000a0e081204,0x58d7a62fba362ff22181a361004021400,0x4ca417f786769b6d23d5316a1e1c2e2a22181a36100e0a1204021400,0x17cbdf13338df236b6c54f3f1da37e2164f0319474156aeb1562debffe8555a7280c1e199e7e6dac1d23d7b92931187870ba3070800140e0a4e04,0x1116d9ec535438ded306,0x1117b1516d0e7336cbe323cdcd152ddcf663d99f660e4995b94664cf9cc8c3d9548262c8c2d71fd548e8c319cc6f755f019139cb58022415136dd575687076303641e005b11cb45a91232e8bbcc3092931192d897adde5648e7080612000a14024e04,0x62df70280b5e056b131f1b110269ac98665bac0380c00040206,0x1cb5c096789ee263988c5c86f5456099fb25a067b4010bebc759345e0c02060004,0x49678a1e631899b15bf2d0b516710349a6b261996eb0178e0300010081a203,0x1a251c78c5ce47267e31b6810be3408020604,0x18c5e6014b3406,0x1b81a6e4616522bd41b3069e317c44010072c9cbbc72039000c0204,0x1b25fbf06cfa989cce92d34a46862ca32be48c8f8d061c183898e327708c7f2039272f5110bc75934026608000c0604,0x182be08f42fe0a3070c9b38b7dc04128cb4a525cd0d165cca3066ea9215c4ab129c1634056338cbd0042ba089e308025e0c120604,0x62d3c87a8c39,0x62773a128ecd941d648163fa58ce337702b4a02d436de056b25cd41bb42bfc6c4056cb00198081e2bf043c0ff00ae33340001f0a08d269ac98665bac02648563008020c38003e0406,0x18b1e2b372,0x11c8a9c78e47343cf5107d559492fa08000c,0x68091498aacc93a248e2afda04ccb234306415077e5f77e1b09492fa5e08000c0a0e02,0x1f04c881ff667be152094628f0fd77168191241dacc94f9cc63dc4c53ee629124ebb5dae44b2ed8d1ec2524bea33f23afe558afdd064abe10555d415b5075218cec9922a18b2d5b5930bac0de5648e71f54f70c0e0a5e08001202440604,0x1c48a1c27b258e26fab62f7a35022122181a361004021400,0x1fec828087f383952f5f93074882aa907870b8a8886068d840b099896a1400120402,0x5ebf363ca23a7805b0749715216fb622181a3610000a08040214,0x1e23c0f70d8efc40524d2502e7ca357de46135dd19717518f0260919731f58d4eed581c10f00ae34fee2a22181a36a6440b099896a000a08020e12e61404,0x55172334898f7a69d63635b2c26625aad1c222181a36100800040214,0x1117b1516d0e7336cbe323cdcd152ddcf663d99f660e4995b94664cf9cc8c3df089654fd487c499c92c8c2d71fd548e8c319cc6f10304a4c46005a87870b95dde564b5139c4d646c5123b4708190541d08061202000a14044e,0x1805d921489a18b2153d42ff9492fa8d8c1980056dd575b507635f1e00471a8ba34b599d6638c4cc12d897adde5648e7060e0a0c0200141204,0x4a1e1e8fc64a2e89d151c326599275dd10be38083e0a04,0x719e260a01937aec75845f11428daf79847f08d05df6a2dc9a8fc80e4d0b6854562c919ed5510be3800060a0c0402,0x14a8ce882b3e4f51e1c8dbd62c919ec41550c08020004,0x6e964586c49b79e511fe74e8dcf0c000208,0x461ffc4957242e4d67fcf0816da489cc1b358100a0c04,0x11aea461fbf22b2637b8ddc9143cb90c97b68462d04451272da8b7210606cd8f4708c7f516602000a0e04,0x4018dcd55000c,0x1288b5de04c7c6c4a2435b8e0c1a7688dfd0042f981b363d0d01cf272f2039708c7f51380200060a0e04,0x12ca463372878131f1b126010f03fe38770c88c7cad0e75140001cd0992158c2991038000406,0x7298b6d29768100204,0x1597d66f59ce277e4325e38f4a2de8f45dcad15fd5510044eacdc23e000c08040a0e,0x1cd493cda041fd49209e393168d1ab86bf45264f09d714947af5917c2df077badf1e478a46bf257042203a104a32dc45c1b34a5434597170c19b1d486f148ea924fc857a744ab129c4f340460b8e2c17b4010c2566c51278cd1a935630606cd8f40a0806025e0c0e04,0x5904d545dc98c776427754872711e6658ab3d5063060a3e,0x152781cddb77df71fc735324928149242c13b3ada440a5e080c00,0x4f1c5f3591cd5ff70a,0x13f4cdff8e8dffb0600,0x590f67afe520f762be15279d3e000c02,0x7e9228ca10dbc97718e9cc924a08eae39f316fb98a53eb1248b7423aed42ef2576b91199cb239b106c529419b6582a0555d4141d8e5c9922a1561030de567d011145098e60d564c8d246118b585000c5e0a06080212440e04,0x1635e98d3e8d22181a361004021400,0x70d81fcf379e2184997174173194218d4da8b399f818d8e2f5e90156b4a88b9e67cad9a554cc10f8eccb09989a67b9a87870b991b1448c886068d8403820d1000a020414,0x1805d921489a18b39d3d63631a6c1980b6056dd5741d8edc7871a8ba3af606c04611d81462df4748d9c7d53dc8e730223d16710234d2d897adde564180800503828491220304,0x7e9228ca10dbc97718e9cc924a08eacc5bee6291248b7ed42efe44b01378e6ec55844ac41402d0868f1a0c19632ed8154255d0749a398e5d22a1835d158e80f304431bbc545411c1ef07ac0eb039c04b8eef79591030234d85000c5e0a02063e66440e081404,0x4fd070e0af599e08f598e0a3899c9b310020804,0x611f8b6da07329e41ea4203a706cd178c7524fe9d4063378f0dc0a02d7815ac973c6c4056c553b2345682ae40c2104a52a22102b502b0a02080c3806000412,0x16362f77a495fa351c7696f8b099891e1c2e140004,0x1a420ccc251df258e2f7636ad7a68dbe2a1e1c2e0814001204,0x788f03dc363bf1014934940b9f28d5f79184d77465c5d463c0982465cc7d635310ee000a08020e12e604,0x55172334898f7a69d636d1c208001404,0x6400d32cc5fdcfcf8f4e3d7043c02b8f3e3cb1e1c2e8f1cb09989a6407740e340bf2a22181a3b4037100800141204020c,0x6398350903be39b0c0da00c70e0a02,0x142ae03b86ce01f26603f275a1350d09f9b7f7df9c1b9a83e46c3e59800d3dfdb2414d323a092d103612d0ff0c2c03f2a22181a3b403710976c54a4c4608060a020e0c4e041200,0x17642528e8e197fb094c88242900d3a9e74091410039492fa72e41355437064cb48b7545c8c70bce3e38f7cb099216158c38d02fca52a22181a3b403710054c190541d0602080c0e0a5e120400,0x6400d32cc5fdd07b08,0x7e8c6f928c9413553c99170b9545f49107103d47870b8190541d0c0002081404]
def reason1 : Array Nat := #[0x60e72c5d9b2837d391412,0x1116d9b5535bf5833785cdce56a88fc7165150c511e5741ff4eab1224cc9eb7fe774e40a24a199e94b64a4c462a22103d47870b8190541d31ec182000503828690212044e,0x1116d9ec535f258337848937454a1825322090a403795054e150c2df981641e02f4a11e1c2e8f9e02dd897ad064150763db028d2d2a308e014886068ed00de3bf1006020a00040c12140e,0x13cc378a07f0f6bd185fe717609195f58fed6a88f18fdc9140fc3331d702190550e67e08c8e2f775015f9da63ef30ee2847870ba3e780b7625eb4190541d8f6c0a34b4a8886068ed00dc423bf0e08e6021a4d1000a12040c0614,0x1516c452f8c8f3ec5dcf663d8433292656c64f9094664e3fb034f9cc8c3dd57c224fd7c5715230cc72d595ad641f848e026652dc92c0efe3ff1e43bc735d2e8f9e02dd8f6f8d031c0bf028e3bf897ad4b4c18841293118182050080069120c4e04,0x180de01f3f8e03f165150c511d07fd34fdfdb707e5cfdf080014,0x53f3b65f6d8eb3dcf056bed8e7104a4c460e0a024e04,0x132f2641e103795,0x1c34f207fe2af43d1845d19640f62fd8bb426395a836880e33c41db8fde05331ccff80086411e78240783bcbdda65d832ca1833c0df3f7c25b902ec15c54399e2232397d3dd4057e63ef3d4c3b929311802f00cc09f02dc0bb900c190541d1e1c2e181a2a4147d58545655d92f64cd0a32a4db5d100e080a021a418d1000414124e,0x1f24c8c0b90102e19902cc1b060e0a,0x13c690f890f70f617b1845d194f9905e217cb229dd57c224fd7c571523238b5656b5807e12099c92c904c78011c6a2e1030ee4a4c4602ee4030a0e0814020012064e04,0x40db8f9c1e7acdb49e3906e4034406,0x4a1e53fe901f217021541e458fe08c8016dd953222f4f6d0bdc2db097c623db1a048ced037c3cf050c25b8f49811f62699907c0bb027c03300be4031014080200060c4404,0x1b5445bf6d973535ce5dcf5a786886d7e253d16515626c3144635d07fd621eb122bffa48a25279293119a50d5fd084ca400d7454a182520a4a57409143c17152337581641e02f4a1e8ec1b6987870b8a8c2380522181a3610060800140a0402120e4e,0x511457fdce6b1737fafd28b55e7f1159a7b653560cde1814d7d5aa23c6427224dd15286094c88242900d4a4c46a546530860590780bd287a07870b8a8c23805d02450f05c548cdd4886068d843b06da6081406020a0e0004124e,0x4f30de2fc43daf4617f9c5d824657d642b2450f05c548c8edd405ee287a3b06da61e1c2e2a22181a36100a0e08e60012040214,0x5dcf382cd579285ce3213f9454cf7c9f775c84bcb97dbf49f7b90bda5100d6987870b818019a23302081404,0x5737224d357458ef52352c85444d0df227e211e1c2e061400,0x13c696d08bb57893c3352c450f617b63bed918535175ed3197324377c226c2f0fd5f3e317c7c1722152055f8e323995ad60114cd209b05724b18e390cc9d7274d2d234c0b31030ee4a4c46a66a1e1c2e0a0e060802001244144e04,0x12d57cbf88826902e3d901d71508a797630797a4a136be0064be890cda5ec4a4c460d46da61e1c2e2a22181a655d92f64cd0a32a4db5d1000be43b12440800020604144e,0x13c696f893c30f617b1845d1953bf0a0e08,0x4f1a43e2800c3d85ec6117465819d68920277e1d13f3d1ccef2e7e4431cbd08b1c8cd4bb05f3e217cb63bc8a74d45b75cdef231f05c548c8e2d6b5807e1209b05724b18e390fc09f00ce43b1030ee4a4c46a66a1e1c2e0a0e080244060012144e04,0x1445d39fc982824aff9d1c88154821905e17e08e304bd014834a92a8c11d40a563d7287a3b0b09989911da86da61e1c2e2a22181a36101214000a0402,0x1e23c0f70d8efc40524d2502e7cb798d5c6135dd19717518f0260919731f5ee22181a3610000a08020e12e60414,0x7f0a13c7fe80c81e421901f8002f304bd2f5d2d20d2912e92aa44f974a1e88f5da5ec2c8f49989911d95764bca993322428c6078a91a1c6a36d74b841293118351b695a61406021244004e04,0x56bf9a22078962bee516509640c585f1372a1973e2e59c877b38bc096e76802df929311ba16088606ae1251eada50d5d15286d02450f0aaec1b42520a4a5440b19834476990208d508e60604020a0e0c004e,0x789a21656831fe618fca321d757b3ca1999e080a,0x1285d7f3297dfe56a88f1916c81c06e5643044d4a4c462c660d11d4082ec50435583564d3cf373524505feca52a22181ab84946da61008020c0412000a3e064e,0x18e8d543159d90897543c2d760edca45f42915c917fb503220f090a4aa034c295db55a69ac35661996eb03a3b0a52a22181ab84946da6100c0612040200,0x550cd5c676c1f20802,0x50ab80ee1b3807c9942be03f27484b42205a1350c4537e7eedf9b7f7f2d6e7096e49747a76a0d81b14d09cdb0f4a4c46100c06080a5e04020e4ee6,0x6e56462bc4d205ca13b76ca425d73d52774a212b9c5999e3d5da246b62ad098e60d03bc2771c6c3c7a4633a9e49142467b156088606ae3a141497b041293118351b6bab0b19834476990208d50008060a020e0c3e044e,0x575ca286b69120583bc0550fb9591543645c53c9f56d765a932837ca9f6670e494f48069fa4100d6952c660d11da6408272529311ac067f4f8ceb68b0992158d53008000c0a0406660e4e,0x5ad2072b015d6e52864a444d408c41293118352c660d11da640822c91bc992158d53000080c04064e,0x7c121481f526a7dd9ca477643d80c85d7683fda3ab3f6e151bec6f72448d25440351b69ac067f3ada2c91bc992158d530000a0ee6080c040666,0x4992761b31e1d0879f5797656a0dbfd5adf55af368728c4fb84f5e775d5e2e1f628124ca918a6477408c4d710bac04a4c460d46d2c660d11da640824f4ceb68b246f264856354c10a47b0a0600080c38044e,0x4a32943580f22acc5b60ed8375e0c3e,0x1f97dd227fe1920fc5000c02,0x15a5e7f53dbfd586cced2662af2750db1e1c8a3313fe9784a4c464f4cc968474f9f5d9836dffb24a04f7d8ca4877291fddd4291ec707a473c498344750298eb68b246f264856354c0003185380a0604085e4e,0x7d5b8fd6e15a12579ee500f8e9d71c94a248b340e7d685d91d3e0db7fec92813df632921dca47f7750a47b1c1e91cc413a1a2f6b552c91bc4129311835a8669ac98665bac026485630c498343551da640000c020a08063e04444e,0x4623c71a048c107b804bd250eec00762100d46da635648f000c0204,0x124a08e9cfd7428ac448181c16c1d76325a77d041405d068f391e918afd99391ccb2493656ca197f7825dc567c6056c92f923c9a0c39a661220bbac345682fcd547435a6401030c298665bac0060c0e0a023e08380004,0x73973602fd1e569e180de8a01f3e3d093e2603f629c59456350c51161cc84fd07fd6c8c403ac5ebffe181a36974a1ea2a4147d585454a4c4620cc3d35fccc7bb432900347870bba27352a1880a705ac71409a8f49be0401808482000511010694e,0x56a897d3c7f278a249b304a9051f561514714020a4f0aa1e1c2e9cd4a862109a0204140012,0x11e602037ce4f775a5f6c09ba2807d3f326ff8980fd89f79dc59456357362031445873bf57ab213f41ff5b23785b1b100eb17afdeabfe181a36974a1e89cd4a8ea62101e1c2e2a4147d585451c5012931188330f4d7f331eed268ca4008183828200050694e0412,0x1868d11330d157f9f39801e640773491bbf59c30f5b1f7878986b5f4f235639d6a51626f05a25253d63acf15c678a24a32d649f20cc3d37457f3527f4c7b8161821907438084724322f444750096434bc0800daaa430ee181a655d92f64cd0a32a4db5d974a1e8ec9cd4a8eab462101e1c2e2a4147d585451c6690129311820180848690e0a4e041400,0x11e5f9780423dfe720cd8e7af43d3c15f077b7d8eb247c9e509d7c0f3f9cd4a8ecea08bc3bb6210b49a02060a04,0x614fb6cf7ca12f2e64ab68bcf076fe2283edce2b0f505f7aac60f185c0b5175fc382644f194eb31f5929ce67ee694e5287a3b27352a3aad188407870b8a9051f561514719a400e02081a4304b98d1041400,0x11f8e357919fc8b9d21f4c0537de387db92bda5504e5a8eab462101e1c2e4147d585451c6690008206906000a143e04,0x5f1b7c5d16f7ccc6b74545944431868e18b0208,0x13d0d88b180e3521586b526c7ddff7b5ccc392dcb67535cd4b7353bf5c4ccef20cc3d44fda67e2de809cf148b5a5b503b819ec3b8c138163a0114cc6af7c3c8470fddd57c224fd7c570bbc8c7c1715232b548262c309cd4a862107264b34a4c466ab49a6a4a9361e1c2e0644020e0a14004e0408,0x513f809e01693c75f5b1b5eae217cf92eca9051f56151471406548470fddd57c224fd7c570bbc8c7c1715232b548262c309cd4a862107264b34a4c466ab49a020614004e040812,0x5f873d1c90b9f800d3c3690da5b3c3f7c72fe279ae17b0f56e3046c61282f8c9bf175eab7b4c65cc92fdf089594fd5aedf1f05c548c8e2d595ad601f84826724b24b36a30ee4a4c46b49cd4a862109a440a0e060802001214044e,0x1864c31b616506be279984ae8b3d5a84eff92058af426398340af622e35212d86720dc3ff6c0f283db0f5de835d50d784a4c462c574b5bdd6ff3defa3b273516088606ae1257c3df2753eccb9919d41397aad03bb6210a842d86b8c4b1dde0a60d0d9484719a400e02000a085e3804063e0c4e,0x5d9c94961f86fc740957d144816811a4a29691acf13ffe78a24c76e7e421c50352b340aac53a9e56088606ae1252450919d41396a2b8d9eab49a6210020e0a0608043e0c0012,0x13c68a45b5a937f93c207cdc057fb4a4c4658294a888606ae125cd64cb2450919d41396bb29752c661211c5020884b0ffc3d7785d2d6f75bfcf7be8ecea9cd4a86210b49a343650d020c5e06000438083e0a124e,0x599775a07246b1eac504e5a8b156088606ae125367aad26988424cb0a020c04003e06,0x120701fe6e5d159099550c9d644cd39f5d9837d7d5aa23c5c59e3c28f364cf5fecc99c39020036924d3cd64cb3a9e4a5582a222418501a919ee3a141497b0c12931187140397aad27352a188426ab958d90c080a0212003e06044e,0x481584dad049f28bff1dedd9d1522155ff643dd05d78b63ab8446fb2448d4f5c954a4c46a8eab462102c660d1211c669020ac067f3ada2cd24992158d9300c00080e0ae6040666024e,0x61b33dbc995e49d5af61e1ff5329f7d5c05d9b82060db210c84b6b43ef0fff29a10f5cbe75d5e77437e9784a4c469cd462102c661211c502093d3538f7948be34b34926485630a89a7b4d0d942936c28300018217985384404024e,0x1205adc0745b949964275543334d91714f27d5b5d96a4ca0df2a7d99c39253d201a6e9129311a7352a188426ac067f4f8ceb68b349264856364c10a4db000c080a0604660e024e,0x1ee591125c5b84f2e3cdf56083fd529311aa11fed07feab49a62c94a24df10468bd5441a11d3e7d7660db6b7452649d42936cb349264856364c000302818102008f8d1444e,0x1f04bf3328eafd9713dbd15f5e56a4e786cc99277aad27352a18842693d33ada4fad0a4dbd54b349264856364c329938ca24df020a000406080c,0x120fc3e7b87bdfd57cfd505b225a17a3cfd1d2e05f1bcc7831f9c753381e0574a4c46b49ac94a24df10468bd54b349264856364c040de793ac70f1cee4db000c0a3e08020644044e,0x1f04c8bf3f68ead3d5c515f5e56a4efca64e328937d3eb42936ceb6b552cd24992158d99cead4b4a89a623010020a0608000c04,0x1561d57f7f558368dda53,0x640fec600455aaed95a4d355a5d83356fde169ad77383bd757832d763833d5c7117dd1b7b666c519653f3047d15b4e9e0403baa1e1c2e2a22181a360602160e0a141200,0x1b6bd5e9656f5b9020e0a,0x640c80d93ec03b93fcf24f7018ce13e47870b8016a34ec41296217d32a22181a3616120214000c,0x15d5d7675d8ea5571c06f740a8db7b6cdc51c265904483d15b610e9e07587870b8a8886068d85852850e0a120200,0x1f248b33280fb4551e5b8f07368e584837a6f65074b0e3d359cf0993916ce4df8b2255f22a9c6940d95b226e219979c5f4db1bda6ad7e57d81bcf9005aaa87870b8a8886068d9e10d7b3cd9323dff8e5385881808583829104850d15e3800,0x58b7ac4d8fd0619342431617c593e1cef300ec7a3000e0a16,0x12d57cbbe622f1bd5a650f367a120a0e1400,0x16f4ef3881657e30c52d864c0bb363fc9189d39916c8aef2b5e5132032849022adea199cb6268e0043fe6513fa2809d6a50b7b1ff90d784c4e1181a363e47870b8016a16060e120a02e6145e3800,0x48b3f25ff380173c79745f97383ce2b7082ae18b7f6e08f0c48af232cca7826c59621d897624cef38d5b9361dfd93c1c45fe5549bb7115d8e77e618917c1731d07f57163acf1246e0e45c2425329e509648240433f46100d3a78100ec78fae759316a386a87870b8d3b104a52a22181a360a77050180858382830004a81,0x48a7fa5f2e48b594be6f588bc5964ff5a5b9946c063363e47870b8016a0c12021400,0x5f9e5731fc243054080433843a7814c5a8e1aa1e1c2e2a22181a361416120200,0x14461a3454d33478dc87258d19c4b216bce2b359fed22cd73f807e1e4c56e368f159642d622080602,0x4993063d23f4640d3fc216d7d33064588206f611ea527be6f169948d2c38f49be03476348f3755f275e84ad394e162884f9005a922b286d39faa1e1c2e2a794c886068d829dc120e0a44140c00020416,0x67251f054e52b02,0x194bca2517,0x1606a8db161b832296463d11a3a4edb0e0a021600,0x16413551772612d83b321554d586c15dd82f5955655a5b994dd555b2d70f5abef16db5cdc8ab226c05b9c464153485e5784377d79bded340c0e0a02000844065e3816,0x1a9519746c95b9b42d756dc12e37f1f29c871decc9f71edcbbfb5f8c56ec565922b3e52db7a4a6853800080a0e66,0x5d5b9b5827746d507a943285,0x4c571ef15256d5d3466543644b8ee9ca266df9f0b5c1fc7732de929000838020a0e66,0x196606db97237e545625475caccfb827a4a5d3d360c855535b182550c0a0e006606,0x791a1c099f0b6708bb226d73f5cdef254b94fd6eb4bbd65025b94b6e537004698fb143c6289b2c694edc5b718d243ba0d3c33bdf48fb23bde6f7b2fe978421e3eb9d6394e1627b4d0d031ddccfb876b20808e0200038283221761419105a81,0x1bc952d733141d60c9f738dc5b718d243658c8249000a0e0c,0x1c446689257fa55c54336799d68966e7e954d8c30050925585b234f0f244497ce4bbdb2280960207a4b6e5592529421e3eb9d6ae34340c77782876b020080058283831981a81,0x154335719de951c3257e78956823658917ace6f57a388ef765032db8197465f951c458b222181a955d0b59e5ae34083e00020e0a0c0616,0x5d949ca19813f14c85553739b22983f08255ea649020e0a00660c,0x5a877a6d810fb6c02785802cad1549001c84ca8095c67c5e748dc76189149cf3979f5e8e23bd9c7655201fdda9d7258be48af061691a957ef550afa9e562503d413595b908160e00020a0c,0x4b47255a08d96245eb39bd5e8e23bdd95b80cb7e078c6cb06ecb5b105fcf700b40972d0e55b958d0b71e5876b0a254f00020e0a0c380616,0x1606c6a0f85798c27347de100920802c25245c6811ef61ed7b78d6218a3ef765032c19701bd1954560886068edbd602160e080c00,0x49176edf43d9246e4d71503bcfc510cc59323a43190aa864e19e4960e0a1602,0x15c543a4cd10cd9d9e6895bf1256b700b5b856b7ec658b22218105c6823b3b7cedb959d08e1794d361ae876b0a254f081602383e0006,0x623bd5e8f65ce033e1984bf15e50c0e0a0216,0x13c2e1776e5d53d9335bbb67442b630d3100409798c6ab255b77425a83403c8d966396086245abf835b2153c1c04fe17d8553295de7194529276fa72be6f52b1ef16509ad696e6b9386b96088606a55f016d1948657328953d08582000083828301a81,0x1243e537cb6a9c07a795be59b9f96088606a55f5ee602,0x15c543a4cd10cd9d9e6895fc41708ecedf95ec05b4652195cca254fd86ba533794e1420816023e06,0x4c571ef152c0d5d3534d72b950ef12e35ccf28b437e7c2d707efd915e7546d60bbf33ee09e929de521ced0008380c0a0e6606,0x1226d5135cdd92f153f8c5627578e59b9f951961cc9d055f453761b181ea55ea5291a2e4ee91bf1840433ba26caa923bf190dfa5e358d21daca6430382801997985380206,0x11def292dbfb52e31a6e7a8c61f674048ac9129d60c9f33ee1dac820800120c0206,0x6890a6f1086f,0x154335719de951c32c1d5cb724cc572ecb33575e593578c95742344f3f42449539ed8ce49cda1b2299679660fc207a957a992529ae3454759b9f8dd083e000e0a02660c06,0x4914343ca1a514a49dbe839c89142520847a960e0a020c,0x5d3d15cbd8724db0c56071cda8f7aee1171c1ece4a4c41b2c26c8f80e5cb4d6e7e37429dc0e0a000c,0x1606a1db1e9bd881afd169d179572d15f724e1b3a2880c566adcbb216711d40952a75eff7640659f2c1ec1a34d6e7e37429dc0e0a02080c00,0x5d949c8853059ab208ace247f08d4f8c95968cad7bcdf0893f5f1e975ac279a34d6e7e37429dc0e0a66005e020c,0x738918a234809566ae5a32b7217cc65e47c751af49cd1c35ebd79f67620cd5f7d5072717fea9737d35ce5a72b0cab7d6ae0c4f6d080f12c86068d2c1a34d6e7e37429dc0e0a003e08020c0644,0x1767252f8214983df2c968ec34d6e7e37429dc0a0e0c00,0x10f7e5a72145eb52aa5d901a465af7c04ce75090fa1e97c35ac279a34d6e7e37429dc010c3eb3bac31851602000a0e,0x5abf3c1e5909bdb2b0c8ea8d732f6e5b30816,0x196dc28b08ac21396af12c8606a59728962cd02030406,0x13b54871ade1853aec9ed000c44,0x5d949ca1961f6d5d3d36339b22983f08255ea649020e0a00660c,0x16a3debb60845db07360781473fcd537642bbd5130e4b93000e0a,0x181ad69e9b5e5a87403d8219b211d88b7d1d161b024adb7bfdef35276020e0a085e,0x452712cc70713ed1af404c4b7791c8902,0x49143410038694529276fa0e4aef588db574146c0110e0a020c,0x48245842bbe5c70e429dc0c00,0x65cb2167117ad48ae7764065d76896974d01f2b6f21c671d7c3df25cf970db9f8dd0a4a1e0ad796fc06396ef70d0300985000e0a3806,0x194ddb963ed65185baecb7dc679bde1ed3408384406,0x17aee00b6a3c918281b13de17d85532605c29dc160e0c00,0x606b7a6d69a875e5811f3724db21773d9f8554f6154cd3217dd17f603d1772b721c6409c75eff49cdf179f22620c53f7bd72ec859c60afd947552823c0ab058dda0a3075c39167c177c8978da2c34d6e105f86bf3742928977c013017e99d6dcae0e163e00080a020c06,0x631578c9574237d091b6d8ce575b22b7980814877a956493b529000e0a020c66,0x55c3745b62d3c845a7b24481235ad254b0ea396160e0a00]
def reason2 : Array Nat := #[0x6513cd068ac90a4f50555fc15bb1f631745846771441ebb00465ef6e7e5c3cc23309e5375a65ebbcbe5c8bffdf5e6f7b729752c6089920a17133de25bf34560e0a1666120604380844,0x5b57486f4ced88a6c206067bda9f5276020e0a0c,0x6c085943a3ce7f299e5f7529276fa97cd90f2648285c4cf435e1895a5bf340e0a160c045e380602,0x550cd5c677c0f4f083e,0x104ce91090e31,0x65ff9e,0x55bb945d0f34170f145a37243f2c1129bd4257f9639fd0033ffe6072c3d2e6035a5537bc2664be7e04d0e5c98aba5c3979db9f8dd160e0a0c020006,0x5b97f64f0b6e6e1775c54334c5f743da9b62cd81096c7a6e399b76206b83455752fd1680d732294c877741aad7906ffc53a0cf176d500f024c28316080e0a3802,0x66d743dd4b6e6ca17f6521b8b263b1cb0a83380416,0x1752c8779b550b756cb336b5cbbca31477371dd7e75ecc8db547f6d8238000806,0x4b33c4550b28ac877759dd4b9b5d0f6e6fd9606e2da0f3b1cebf5e8e22617984d7150cd64317d52b67ad5ff294d5b7603e097207432824e2841b8b7da0b7ce8453d1bfe1971983da3b3c69ed7272b1ef0ac309ad69ae7715b61aec8719c765c3422141178e05820f8382b9818003281,0x1bc5c9d707983ce8316,0x5f177cfdf1b6c3d16f570e09774824e2d82de1186987e61b9c5a08596ae58959b9fa5f75276025eff982dfd978cdd2897ef21c671d7c3cc4b96fcd361ae7c973e5e7976cd031dde0a1dac960d080858382820180281,0x1d02486506d50037494146c011988d4a49dbea60b7f65e3374a25fbc8719c75f0f7c312e5cf96fe5e7976cd03874777d86b0d20ab90a5830e0a020c0006,0x5d3f9b7395c9dd1b454873a9511534e1a3debc363d68aff357d4875a5c9f71ce8bed7d5cff3e04c5e65b96d325f15b696359c5b3648f58606a8508160206,0x5d5f9b57c3746c87fa9685,0x124cc540bd3f0d60714,0x13a7d16f659886cde62fa9544711545f98ccb1b67cd9c3207484145e81198ad22b286d39f2a22181a36b44347297c2034a4cb09be0adf755f275e84adb886a9a87870b92cb654f80214e45a85060e0a1214000204,0x4e9f45bd96621b3798bea551ce252c2d43bc2560f207484145e811368c7980322c64b98dd2cb654cf3813993421b20cdc957c8c67b3ff9e358a8886068dad10d1ca5f080d2c38f49be0adf755f275e84adb886a87870b85a850e0a02061214380044,0x13c98ae4db2217c85bc4181a,0x1868d112f1d1538adc87478fed2c2caff534e63f546d9379537521cff38420307f17d5a648e89fa00c5e65b879325f15b696368d0b58a92c38f49be1e5322181a0806024412,0x13f0e7952fe65928950b5a2cdd7d48fd2b3216ff2453048211ea6430a772a8a888606929302120e0a0c00,0x1583dd143b14625046dd5b600ff398dd95354dcf3813964934210cdd57b134afb2bbcad798edecffe7828991cb09be03472b7ca5f755f275e84adb080cda216a1f56151522b286d39faa1e1c2e0e0a02061214380004,0x4e116,0x5e516,0x402716,0x403b16,0x404316,0x404716,0x52102,0x41eb66,0x41f704,0x41fb04,0x41ff04,0x420704,0x420b04,0x420f04,0x421304,0x421704,0x421b04,0x421f04,0x427f02,0x428302,0x1d602,0x16202,0x432f02,0x446700,0x446b00,0x446f00,0x52966,0x447766,0x44930e,0x449b02,0x44a302,0x44a702,0x44af02,0x6a144,0x453706,0x453b66,0x453f66,0x5ed44,0x45b306,0x45b706,0x75100,0x460f0c,0x463744,0x464b06,0x464f06,0x75500,0x466f00,0x467300,0x467f66,0x468366,0x468f3e,0x46bb0c,0x46bf0c,0x4a50c,0x46cf12,0x470b66,0x470f44,0x471344,0x11c5e81,0x473706,0x473b06,0x473f06,0x75906,0x18206,0x474b06,0x474f06,0x475712,0x475b12,0x11dbc69,0x478f00,0x479700,0x479b66,0x47a30e,0x47a7e6,0x47bb0c,0x47bf0c,0x47c30c,0x47cf5e,0x47db14,0x5f5e6,0x47f3e6,0x47f708,0x52d06,0x491b06,0x492712,0x49bf06,0x49d706,0x49eb04,0x49ef04,0x49f304,0x49f704,0x49fb04,0x49ff04,0x4a0304,0x4a0704,0x4a0b04,0x4a0f04,0x4a1304,0x4a1704,0x4a1b04,0x4a1f04,0x4a2304,0x4a2704,0x4a2b04,0x4a2f04]
def reason3 : Array Nat := #[0x4a3304,0x4a3704,0x4aa744,0x4aab06,0x4acb12,0x4b1b06,0x4b3712,0x4b6706,0x4b9712,0x4ba306,0x4bc312,0x4bcb06,0x76d06,0x4be306,0x4c0312,0x4c0744,0x4c0b06,0x4c2712,0x4c2f06,0x4c3712,0x53506,0x4b512,0x4c8b06,0x4ca312,0x132ac69,0x60106,0x15606,0x59512,0x1331c69,0x4cd708,0x4cdb08,0x4ce708,0x4cef44,0x18006,0x12a12,0x134de22f,0x4d4708,0x4d4f06,0x13406,0x4d5706,0x53912,0x1358c69,0x4d8708,0x1364cd1,0x4d9708,0x4d9b08,0x4da706,0x1ac06,0x4db312,0x4db708,0x4b908,0x4dc308,0x4dcb08,0x4dcf08,0x4dd308,0x4ddb44,0x1ae681,0x77d08,0x14206,0x4df706,0x1ae06,0x4e0306,0x4e0706,0x1387cd1,0x5a108,0x1ca08,0x4e3708,0x138ecd1,0x4e3f08,0x4e4708,0x4e4f08,0x1cc08,0x60908,0x13a08,0x1399cd1,0x40908,0x4e7b16,0x4e7f16,0x4e8316,0x4e8716,0x4e8b16,0x4e8f16,0x13a4e8516,0x4e9716,0x4e9b16,0x4e9f16,0x4ea316,0x4ea716,0x4eab16,0x4eaf16,0x4eb316,0x4eb716,0x4ebb16,0x4ec316,0x4ec716,0x4ecb16,0x4ecf16,0x4ed316,0x4ed716,0x4edb0016,0x4edf3e16,0x78116,0x4ee716,0x13bad8516,0x4e916,0x4ef316,0x4ef70c16,0x4efb16,0x4eff16,0x7850e16,0x4f0716,0x4f0b16,0x4f1302,0x4f1702,0x4f273e,0x4f3b3e,0x4f4f3e,0x4f630c,0x4f7b0c00,0x4f9f3e,0x5413e,0x4fcb0c,0x4ed0c00,0x1d80a0e,0x4f102,0x50270a0e,0x502b0c00,0x78d0c00]
def reason4 : Array Nat := #[0x503f1a6a,0x50472c1c,0x504b881c,0x504f1c,0x1414ef5,0x50571a6a,0x1418c49,0x50b31a6a,0x50b70c,0x50bb0c,0x50bf0c,0x50d32c1c,0x50db2c1c,0x50eb2c1c,0x510f1a6a,0x5123881c,0x1449ef5,0x512f1a6a,0x51330c,0x513b0c,0x513f0c,0x51430c,0x51470c,0x514b0c,0x514f0c,0x51570c,0x515b0c,0x515f0c,0x51630c,0x516b0c,0x516f0c,0x145dc49,0x518b2c,0x1470c49,0x51db2c,0x521f2c1c,0x1488c49,0x52331a,0x52372c,0x52431a6a,0x525b2c1c,0x1497c49,0x526b2c,0x52731a6a,0x527f2c1c,0x14a0c49,0x14a1c49,0x529f1a,0x52a32c,0x52ab88,0x52b71a,0x52bf1a6a,0x52c71a,0x52cf1a,0x52d32c1c,0x52d72c1c,0x52df881c,0x52e31c,0x14b9ef5,0x52eb1a,0x52f31a,0x52fb1a6a,0x52ff0c,0x53030c,0x14c1c490c,0x530b0c,0x530f0c,0x53132c0c,0x53170c,0x531b0c,0x14c7d450c,0x53230c,0x53270c,0x532b0c,0x532f0c,0x14ced45,0x534788,0x534f1a,0x53532c1c,0x535f2c,0x536388,0x536b1a,0x53731a,0x53772c1c,0x537f2c,0x538388,0x538f1a6a,0x53972c1c,0x539b2c1c,0x539f881c,0x53a31c,0x14e9ef5,0x53ab1a,0x53af1a,0x53b31a6a,0x53b72c1c,0x53bb881c,0x53cb1a6a,0x53cf2c1c,0x53d32c1c,0x53d71c,0x53db881c,0x53df1c,0x14f8ef5,0x53e71a,0x53eb1a,0x53ef1a6a,0x53f31a6a,0x53fb2c1c,0x53ff1a1c,0x542b0c,0x151bc99,0x54770c,0x1530c99,0x1531c99,0x1532c99,0x54e70c,0x1540c99,0x1555c99,0x1556c99,0x1557c99,0x55770c,0x156ec99,0x156fc99,0x1570c99,0x1571c99,0x56170c,0x563f2c]
def reason5 : Array Nat := #[0x564f1c,0x565b6a,0x15a6e1e7,0x56ab0c,0x15b0e1e7,0x56e70c,0x15c0e1e7,0x15d1e1cb,0x574f0c,0x15dfe1d7,0x15e6e1e7,0x57eb2c,0x58070c,0x1608c49,0x160dc49,0x1611c49,0x584f2c1c,0x1629e227,0x1634e1e7,0x58eb0c,0x1645e1cb,0x591b0c,0x1654e1d7,0x59a30c,0x1672c49,0x59cf2c,0x167ac49,0x59ef2c,0x167ec49,0x59ff2c,0x5a032c1c,0x169fe227,0x5a830c,0x5aa71c,0x16b4e1fb,0x16bde203,0x16c9e21f,0x16cde1ff,0x16cffd1,0x16d0e203,0x16dcd45,0x5b7b88,0x5b7f1a,0x5b831a6a,0x5bdf0c,0x16fae1cb,0x5bef0c,0x5bf70c,0x1701e1d7,0x5c2f0c,0x5c330c,0x5c370c,0x5c432c,0x5c4f2c,0x5c532c1c,0x5c670c,0x172fe227,0x5cc30c,0x5cc70c,0x5ccb0c,0x5ccf0c,0x5ce31c,0x1746e1ff,0x174de203,0x1752fd1,0x5d730c,0x175de2030c,0x1761fd1,0x5d8f88,0x1764fd1,0x1765d45,0x5d9b88,0x1767d45,0x5da388,0x5da71a,0x5dab1a6a,0x5dd72c,0x5ddb2c1c,0x1785e227,0x5e1b1c,0x1799e203,0x17a1fd1,0x17abd45,0x5ec388,0x5ecf1a,0x17b6d45,0x5ee788,0x17bcd45,0x5ef71a,0x5efb2c,0x5f0388,0x5f071a,0x5f0b1a,0x5f0f1a6a,0x17d9e227,0x5f6b1c,0x17eafd1,0x17f2d45,0x5fdb88,0x5fdf1a,0x5ff388,0x5ff71a,0x5ffb1c,0x17ffd45,0x60031a,0x60072c,0x600f88,0x60131a,0x60171a,0x601b1a6a,0x60571c,0x1818e233,0x181de233,0x608b6a,0x182bfcd,0x60b76a,0x182fe1d7,0x60c36a,0x1834e1cb,0x1836e1d7,0x60e788,0x60eb1a,0x60ef1a6a,0x60ff6a,0x1842fcd,0x61171c,0x611b881c,0x611f1a]
def reason6 : Array Nat := #[0x61231a,0x61332c1c,0x613b1c,0x613f88cef5,0x614f6a,0x61631c,0x185ffcd,0x61831c,0x1861ef5,0x61936a,0x1869fcd,0x186efcd,0x61c36a,0x1871fcd,0x142696d4392495768685c0d52a93f98b1,0x5a00d926a4f694dd42cc494b5d9eeb954945098bae2bb66d9af3e0e70284846d214c530e206e0e2590324edd1c0790d18724deb735a36040212227c545646,0x7155d7d94fba8c576764dcc7fe74d152e65e7fa998c237f5af0d80b1b240d2,0x56eb352db94efec9c2601a90ebb7809e3380c168522f896bb819d03b214f53b8ccbf77a5f3174,0x5b9f4a744ef022e15dca3c46708e976b24541332c39f2d4,0x1678e3f32a645b8edb9602ee9e7f5d6cc77814f9d68cccff520e604ea3be628695751c6d7179924090c5e2d5afe21fe68ed7653042d8c03526718ac0c3a6ce79fd6bc3a78c3bbb8ccbbb2c4c1bd278fe6f9227c,0x43966541333cc77b52db532a42df2d4,0x17cffbd0f8df1baede933,0x40977ffb5386d267b90ca53b91ded9e3cea0b33c824c6b7825e96b6e2d29bc7adcdd11686240a381a9c818c522d03b626acdc1ccd1469bb278388850402125a,0x1699ee3b533caaf31dcc63b52da33499ca90b4a53,0x5f3fef4bf77c6ebb7a4cee4f522b0f9ae4bb25b95baebbfba352cc2bb053bfc870962a90ebc76acf89809e5a3381c106305a345554d48be2cc3156bb819c69b40ec853d4ee3f42b8df4ab735a040212989ad878fe6f9227c54564674703d5b8bfd9,0x15dae863ba679f958fce06f925a00d10fd19944d5630a3e626b6089f151591838a14289f,0x1aadf959cba065dae254667185619995e6338c6863650d9e78fcdeab996e57e2c17804cf678ec94a568d810084889f15159185098b838a141d331,0x1046bff8f5693de56979d6bdfe85a6b52e74c7f5d9eeb95b77e06fb6de0f36883dc0d118c43fe2b10e513e00a3d9039b5685098b838a14289f,0x1764fba1709d4fc3de545f,0x5e56b5a6b6c6bdf3f7d69750ed6935f6bffaecc118f6e635222635e76b0c7fb344eb996e5f2f4615a8d4634e6e6e5b806990b4d8100849d1c0f54553f45098b838a141d331,0x15f6baf50fe82758dddcf8fcddd3a18d93f9f5e317aafad134d947a0afb1044353af2ff5fc693bb99dd34a626b61515919d1c0f545514262e,0x1036953689c92769e26941b81813e25903,0x52af3a5b89c30,0x4c9a8445f0eb8416208b22d5d46625067c487f9c4f2153a866657c898cc398c675f650d9e79a63f3a3705678c333227c54564614262e0e2850,0x108758d5d6d4d1931dd76bb8ecccb620e45b1409ba626d35b0487f76721a6ccf988dd70ae48510c530465a,0x441085f0d5d21fd199c62585705865dcf3f0fad377b19e6a0c132621,0x108758d5d6d4d1931dd76bb8ecccb620e45b1409ba626d35b0487f76721a6ccf988dd70ae48510243b9fc1ae7b2a6e778d6b319b3526f0fec2d29ccd810084ad6750155e533dade5fafac4ef588deb3165d1c0f5665b9bd0ae6b4945098bae2f5c8b6a37b94fd9227c5456465a,0x1574227d7105907660f82b3057d0f8a35773fbda53fad7c6cddec4227a4cff5ba0f4855c044ef588deb3165d1c0f5665b9bd0ae6b4945098bae2f5c8b6a37b94fd9227c5456465a,0x1046bff8f5693de569708dc257,0x133fe053a8eda20377940d405dada78de6b6c4dd5952144090ee8b2f56a379fd9a7,0x42db37f1acc2489103ee8fd2,0x150fd0335f709aebff10b5e6bb358efac637e35638ee934e6e6827ba1e65b9be01f810de5f42b9ad25afac397050a22d263f45550a8dcbae5374703d5b8bfd9227c36540456025a4612989e583d2,0x684b51cdfe3d54f88d7060a96c971,0x1a12d27751cd45f2c1cfbf471ee9b5f543b3f9c61975447095e80744482ee0be2b10d3a15335ef81290cdee07463d903ae2b3c61b2b7d8a45784db33024af7ed45fb477c89f269f,0x13f0dc145f3e49ddfe3,0x151cf55a12e55ba8d7d50ecfe71865d511c257a01d1120bae226354e35ed8ab1290cdd18f6ccd97b2b3cadf2bddedf746d67c0790d187f2742e033f455ba7d17b216caf32b6e6d409e4e8a7fb6b6f554510a51a348f63a675f0e5093950d477c89f15159513d669fd6,0x6b98911b63884313048d9e580b1b2,0x1224e0a4506024c1351b6a2b108c2ff,0x68bba92eeab2c6eaf240e85d364ad889f1515a69b,0x5b4b2a58a45ae02513f5ed4233baacb1160cbbb,0x62521cf05132ded391700099c6ed4d615a99c18758646b331441f3efc6973d4eeb7d2,0x10253577fc75ce107e1432c742a4bf268bbbaee6df2d4a3ed1a348f63a4c47addc653156c89f1295456baceea70e5093950d555513d6a5ba31f5bed40,0x1641e59c144cb7b4dedf,0x535026db7915a0a980ce92fa86eedc0bb0ec9e0e2bafe6dd2d6a96e8c7554f5468d23d8e99d7c39424e5436ea7,0x15a5e9775a4e8b7affea3f6adc116249ddb5fde6eab,0x575a4fdb6bfa58e7627f8d8dfae3eb0fd11c0b108de94fa52eecb,0x543f40bd7dc26baffc42d6d3d8a656accd4b640dc163bf806b3637f8b31ae7638eecfb82e1532f6e075a8d3a88f6e68279baeec740d2fb75955227c5456544f5ba9ee97,0x6b98911b6388431306d9b9e4f8dd70,0x60889306774cc3ad44ec4433a92eed7a164889f1515a69b,0x5b4b622a6b8563447fac233fd4faed7635cdd70,0x121ce259c41a1531619484fc3bb6f8b82ec3c1701c2b773eed702fada99dc27ec46b3a96a4bbb7cc47addc653154d29156e69fd255489f1515951,0x799a8230cc99551127710ef79bb5d66b92b6,0x17e5e93f5958e7fa5118df7f8c233b0fcfaed7635cdd70,0x6b2cd2242dba2c227090e94f,0x150fd0335f709aebff10b6cdac8d6eef995e6be256eb06304c55aed21bbaeee72f56a34e6e68279baeee3f243b40a2e033f45550bb4eea7633d65f422a229d7d8db59ddebf468c51b5fdf0392f7c9e7480a4d43544255aa6339555547da8cb434f5d6a3ece9ba5e6dd2,0x1976fd9406f5913b505326758d355f5,0x195ae57b94beef742159dd0ad32b5c5534a5f15158a1a0a29f501bd644ed414c99d219d8d355f5,0x198ee66742019e52ff644dbbec8676f5913b505326758d355f5,0x4dda91c43395fc23b44420a657b953c516f5913b68676b1c29017a84414c99d63500d57d6effb692,0x1940c44fac442c247662ee5bb8ce997e80493343cf31740442d340a52f5a12bc0e626abf3591d64bafdd653089e85595e4b482539a4ec7bb1fdbd644ed414c99d635e3f9be669bbbfcc47addc653156c89f1295456286828a7d355f540,0x4c6be25a9f06299e70227,0x4c01abe3e2798c6b52146a7da2b567ca678069f3aedd3d8c4e548b5869efe2a52ec8a1,0x1af2e012ffda2b784d4809e8535764f9c1aeb9d6beb98e2149a9c3c9a66b154baf0fbc2d90fe0641e7d7133ed3b74a0a29f685b,0x1574227d7755d9077cff83bd643df1b0f7c38fa9aebe3825c52093567edbfa7cd35987e61b77cea47ed6cb52d670a405ea1285b97dc09784fd9eff982cc7f978c291450af1360234c4b447c1aa32d5f25e7ba1d295456286effb4bdde3779ec73a0a29f6f076f5913b505326758d40c0bb5ad7355f5d2,0x5d93e4d5c2beba92c53b126154baf17027ad784ed23982cc7f978d0af1360312daa3235110a65e72d7c051ba1ef074a74ad2f778dde7b1cdf15158a1a0a29f501bd644ed414c99d634d57d6eff,0x18c5937b12c94baf4e5035a5eb1693113e39442ebff0c48c3a64119bff318f59f742de422794be8592d26f5913b505326758d227c5456286828a7d409a6e614ea25fb8bd5a8db9bbfe626b6038a1b13040212136f1b355f5,0x150fd0335f709aebff10b5e6bb358efac637e35638ee93807e6580fee6f794d0ae6b49570522d263f455a8dcbae53b8bef1f0e28a1adb136b2c130102b45d6849384d6e68279baef1bbbfe8676b1c2889bd405f1917a543b6115905284ca819da26367d355f5d240,0x65475c14aa565ea0fa77e8a812ef28503cb514900,0x5a1b45e9a0d0a23869a71c426f30bc9f9989fa40d4ac51a5fa762588ff04352b5b1e992138d66f80643a35669801065b7e29d4691802ab46c6d0020607802d911f09bdc15,0x12a7f3e0181fd44caf0a9d89345a1b5c528b79b651c5523309606552e7bd09bb2d8dc7bb33c5835866c24640a66206a33ab6eb5f9dac5905511f0,0x5e968742d13868071a230a69ef27aae3699701982f8a4695b691f6f0602de72a020d4ad7ecc11b091902999017a84f83428614803b699db4008181e0005511f0,0x471e63854b41897a435685927b455298c15818a18a68351a468a3a2806b7e7d2a356d2f2bbccef2f233e951bbe892d48d60b24008181eb605511f0290ed33a67317200,0x1a0a2b469a7686a9e9a65c1a41982ff06295b4ada45b20190a999fc7b37d01851debda12de7f802d061410e10e491eaf7676c57340f2d4737e108181e00f0056713,0x654bbe6d561b85014e5e92bb4f613d875f84a9c44b0e9cc272990149928e0f44d10000d511f0,0x7e185840e7ab17dcdb405800,0x426fa83c2b7bcfe89d57e3441a021419da5aa3e05599c004196db827ea142c7a845532d6f3b9c4d0020607a49159b8c4d74290ed33836f43299ed3b7200,0x529bcb2b1ef1a1c66e31db1bcc2994819898a751a46d815,0x14a6f3ef2c6fb852324d1a8785f5d9dfb47f3caa02f4b1a5e7b8a1158295232dd5a26f333e420607859b614262e0e283c3ac80a4512b435649d515a6b750bcdef47290ed33720005511f0,0x182067e9ca16c670b1cb5bd3c38a142f37bd1e0dbd0ca67b4edd1c802484d,0x599903876ca6792c19ae38a751a4601b0b2a356d2f2bb6055e8b737e100,0x17a406119be192c1b6ca828ef99bccd01c800152efcf9,0x1bd5ef2f42bd4e95a24f9b6233c6dfac2d15,0x1bcb84a325bb3a8796d7d7b2fdfcf2a80bd2c691dcdc3f8a114352b5b190f081983850e8d26db289adc9b22b6b502ebd7d81d51008181e00164150a451447c10af53232e95a24f9b6,0x140599e99211b3e0a3bb06ef3ba8bd6f99bd8cbbf3e501c80015,0x11a477381cdc3f680b7c0d820bad1d706238db5bc6700cbb31ecc3b19ebef3c200e143a342826c8adad40bac9c27105892135c0b708deb34c,0x66bfa211ec427a0a63c44b6a8ef3f9c4092,0x11a477b7a6de7d002384111cb24be6d6f10a585cd7b85cdb405397a4f61075f83358540105800,0x166def9b5586e14e5e93d841d7e17a3b06ea2c1f238c0cf091ec6792,0x182062dbef6fbdce6df146ef9614e53d1d4cd0ebddef6b60236a1154cb522bd9d0af538e0f4294544df014500400059,0x6cbf787f3cd12a5d7e02eb51e458947435446b231000,0x6f2e128f1ba73ab78d41840d69841dd1f0d5923623c9d8148b34b445788a157ef7fb154989fe6d9471996fcb5020607859b692545646206b1f6c3c4d9203464669010485e1686240402120a38fa4c00,0x465d265a7b71065e4c0ac3be0c2e7a75785a19311a916181d5da6c3c4d910002034240402120a646638fa,0x15ddee8ada46c17760319ea2a0eafb2d041,0x1b78e1036e9e107747c35648d88f2760522cd2d115e2c58a157ec37bdfcf8f52998ec6f9e7dbcf4abcb83c3ac8485e9016a0523fbe2ced414cb21b0621e6b910c29841302060780059b692545646362034240402120a60755b0f1646638fa14262e,0x13eae1d76ce59daf195dbb48fe813a04f1367163ab4907b4a91d1dfe02d87b60cb7b5b4b3f2cef49829e06be3ef876c3c4d910586466da2034240a383e70abec573737e10036040212fa,0x6caf905e2cb334405520ee6281c4c01a78b63a56d7f074aad20fb9660f3666ccf83dc5aaeb865d6d91881da2034240a384e4f298ec9410084be9385578aee,0x488f512f7d184bd606bfb,0x529bbfbc976e2bdf3c69ace949ed3475d78b2be414c6cb3016f9ba541d2aad6d04108181e00,0x183de96f83ce5d83ed2cb,0x5ad6c5e5596f9f4430a646,0x6d1732c06c2b584581016cb390461b2bd44b2d6c88f9e06be9c1d2ab4106fa30e142826502ebe5c5574e986f93a2fde5774b4cc20607802d8db6880d09010084837bca63b250a38fa,0x18765923f19680ba04c2af4d9cf2bb4014caa11d2602c27856b32066c176f8f3c6f93be1cd9105800a8bd9198dabd7989ad8da2034240402120a38fa,0x6c0c879b3ed12fa730460a38a2fc6d3,0x1229d7cb512ea06132581b83eac39f76ccf1daf3a76dd213c8b2ccdc7906ce3b2bcb5b9e06becde81d0e14717caa8bf2826aa1ed06d369540ba76fbe8de73be5c5574e986faf42beac37bca63b6b25b6a45800362034240402120a38fa,0x582f83b243cc10084b4d5afa,0x5f1e83ce43af47b5c4b35ae897e46eac1c645098bafbb7e174ad32c85ddb0620e9a7a879ae28a37b11071da444fa14c27172f08181e9246204d888d910002034240402120a38fa154f35,0x170a94f9b5b66eb47,0x1443247950b086321617641f8897a8020f99269c8c3296081afbfbe8e0f4400168d89010084828e3e88b35,0x17c4f328eb09ed934d6be8b60f908b3f460fdc479246,0x5f13cca3ac2e850491e4a849d48692d2d5e5216e686f2d44c08181e00229c0e28,0x14a6efef25db8af7cf1a6b3a527b4d1d7695,0x1c8483a5e3c167c7a9e8486f93c5274aad0f076fd34c32b01e5e56b5b159489ac8e671113b03d9d328fdc931016bfb2f77d046fcb3e7010cd10d89035ab65c8b765996fb88880d172f0e284ebf1c2060785098bafcf1c4c081781f691600335240402120a3846fa92,0x6a1245b6748188d79c6f16ea521bf14a81dd764dc2caa26efd7afecbddf59d3046fcb795ad6c4f9716570620e8b48910ceb8a365ac441c665b8e5113309c5cbec0f4c08181e9246240d6ad881362034240402120a382228fdc87dcd693e96003b93afc7,0x1bc4ab8e94f328eb09ed934d6b0c6d83294f9d2370e810cf911038c92850a8b25f8d827971140bb22cfd229711e489035ab6,0x1624ea1b154161dceac9f3c621ccdab7a5ee977489fec72f5e4b0c72b1c8db8f165d52b0d865bbdbc7120d40c132621f2d44c20411826a399230e55bf7c1afdb8a4eeebf1c80d09028e10f3d3568d810084be8206078008b35,0x6f12ae3a53cca3ac2e850491e4a849d48692d2d5e5216e686f2d44c08181e00220e28,0x4e8f322e122f179285ba5ea7a121be4f149d2ab43c1dbf4d32dacb732b01e53101438a2bfb2f77d0460914262e795ad6c565224fdbf9c71205e07da458ac8e431956fdf06bf6e293bbafc72034240a3843cf4d5a08181e009222cd512fe336040212fa,0x6a1245b6748188d79c6f16ea521bf14a81dd764dc2caa26efeb795ad6c565224fdbf9d8ab91071bf8ebfbac2f639df6cb70c60904655bf7c1afdb8a4eeebf1de07d22cd480d10f32436204134d0a02a45a3812fa92584c08181e00]
def reason7 : Array Nat := #[0x1961d7052cd7aa565cbb3406a0fa77d4db7aa28c84a0fef8286adb7143a330a64052569bf5159bdc15142e6cfa00c267a72c0c30becbbf3e457b737e10094,0x124340a20ad7ecbf7eced1fcf166713,0x6f4383552b576d5ff14566fb5a79eb6bb4ae10d0097a2077becd7b2dd6d802abfdcbb32ebcb5b023e299e294dc9cdf8400155a6fd456dc782eedc3a265951b2efcf994,0x5a17a6d11a683c1a2d02aa69ce17ecc2731c46d4008181e00,0x12abfde01e0a7f34589,0x529bcbbc2b1ee3193c143a26c82ee6b1bd4b0032a7f15989aa7fc691dcdc3f684831d340e0e3ca2fff8a114352b5b1919aa1f9a2e687bfce981affb607567131008181e00167c0150a4515a6fd454c23a24f9,0x12a7f4e02ce35b4b5b,0x12af05fc71a61477a740e168471b46ff3a6069ec02fdade72b409b011917966dc6cdf404a17aa084a20e4e9e7a77ec1b566d59734a81420e6525dac01e5951ba24bbf3e503cb502060780253c015,0x6f981b5857235c4e6e1aa4f5eaa0f1d61288cdf8b2a00e0e8d40a1b1ae6bb9add808da6,0x10d6efa94b5843679c4e5aa34f6829f3a2567e9df14051ebe3a6997cc3013,0x68a3ae2c633ae0da1e76fb1d52146c3b9838f28c05ec820607801808d0e0f01340a6,0x1689d49d6fe8600b764fa759fcdc270547486c67c74c50e149c3ca098d855502e9dcf01ba64613bd0d707a6407208181e948e0f44d10002d700f,0x1a77d597a214a0589ed154fcb338765829f3e5c653c6ef9b5835fd586e1736df9397a744f6110875f8bdcccd61561498e0f69c7942dbfc2c9808d2d700f40861690476081b01f13569bf5151000,0x5f9ceb7f5ce7575dcef2ccc4149,0x1747e42196f1835e134e1c091a5351dcd7c75f9ea2c1bf8236e1151f7a96b8552f6d6b4b580d9b7145f30b47bef0a08ec67,0x17e741950a59a58757cb57ce0d0ab30f2d20a8b657a3ad2c754f539ae3d61c0ad60598e0f6199d728fdcac9808d2d700f40c77027a045a411d5a6fd45442081b01f134003b023,0x5f86517658ca1d73fd5f30dce0d0a706cc3cb7452074bed90dbe7599ff02fc770275808181ea06185a411d8206c07c4d5a6fd45440003b023,0x59b7be6d561b85397a4f6129f3a79d59f566c530330ec08eca383d1344001808d2d700f40,0x4657e9674875095efbc6dd81cdd9683e035c069475ea51dcdb58371d70fecc7b30f0273c200e143a709cd0a098db2055adad40ba773c0de8116702e41c1f474b6f2dce081b01f2d700fb71d6982ec294544df0bf6dc314441600059,0x18948734c4b949ef28aff817099911491711e2b614eee7d5e0be57e536d80655d571b2174c2e74b0c854818be9d9fef317a401a5a30263093c58c371fec36186d5e4483502865bccd104c08181e94465aa458002034240402120a3876,0x1157de2f7f3455732a7ca7f0760059989ad82034240402120a6c64663876,0x6f2e128f1ba73ab78d41840d69841cbb3626051162b91747ee99237e5d7c9d55acd14b42cf78bfdcab043dd4f1366b1ff2d408181e94545646a75205d318bd793240436880d09010084828e3150f1c2da4587200989ad876,0x687f582d76f2d8ca9fbab5fc1db05ca95ebb402cefb3be8c1a3155d3a619e8f047c57683c7940b69161c802626b60d880d09010084828e03bf2ccf304676,0x1cac2812c914c761014d9ecea776592ead99116498a687d5f75650c0dfa631a54e93f653efcfbf9de07d2208181ea458989ad820340efc292e4041c921785a189028e130006d30465d5113b03cc1b60b2295713d4cc55a943604021276,0x5e2caf346412a7ecb3074052a966d199be8e293bbb15c11f683c7c13d814acb98c2b3d4c6d444cc530b03e5119682da4587200989ad820340efc1686240402120a3876,0x430f1bac2cb0b4cb63b33e9d5e4c00,0x1504bc73a6d9cf1887336ade97ba5de7fba2dd2c31cac6475d5d63536d883f9487fb163d2e589f81431d5765114a54840c3605c4bbbb221733cb5020607968813672ed0123909d4b5e07d0efc229ec15db8f4a6f1e33f951b944e8aee827e1965b715e5182e7a7691605d318bd7932405a189010084828e1d840001b053,0x104fe79b56cdb6f4efd58bd8682f56bcd835058a947362e78f3a6ace02782ccf1c168824c6b71ace067825c44310dcc1ba5ac237c16e09f865966e2f714a121c6d11fd796f1fcb505946204d9c6f273d202e7a7691605d318bd7932405a189010084828e1d840001b053,0x571294850c423b36040212,0x72b0a04b24531d84057d5d3a59fa60999a4fc2df8a5d5bfb410e4168523dc0303630a5a54ebbb605c4c1bb21008181e36a75217933909d4b43bf08b063bf9de07da458009ec15c5a189010084828e01b0532b0f05f76,0x1bc4ab86efcf328eb094124761698d3197405aefe5930ad994efe2a82f4eeea51ec9809e3381a148be2819d03b217067c18d4afe7e62b0f05f781f67b05706c14d20a4b5e901686f2d4104c7208181e5aa45800240402120a38760efc,0x1777a8adec115bcf8a4ae46f2eae2c13cc64eac6f7ec85255ad2304bc15d7932626b605098b821607576880d09037bca63b25c858ab85d32b01e510c118d8100848284001b0f164663876,0x7918a7e11556b2ead6dba77602c1ea2ac67b2d03ab48fe8116c1bdb3753c652626b6191985098b821607576880d0929b2162ae1744000ed414cac079443046360402120a3876,0x164ee8538c560bb12ca9f583c1d04ac1032aad6fb3b4106610467a7be8cd9196f073a61008181e00360efc14262e0876880d09010084837bca63b250a3876,0x176ccfab3c76be1d3a76ed23fc8b40e4a845802ced6d0a387608581d596546e81b94a045b057,0x1b45ccb01b0ad61160405b2ce41b2bcb5b074aad061be8d4533c7e56cc1ee8116c15e781b0770def298edac96519198d880d09010084828e1d83bf05098b821,0x17c4f3a0eb93209d35bd2d901008181e,0x17ee46ada25ea9712eb1f4,0x1c83ace3caaedf1720fa39308716c20cbab785ddea9a7b3756d1dcd336455b10229c5cbeb51042060785098ba9a0172,0x4bc7245b67c2188f2a89b7c4f3a0eb93209d484b579c6f4c08181e0efc494885098b82194781f739a458009c62ae4430463604021276,0x17c4f328eb09ed934d6be8b60f9205f48f5c4746,0x70b2a4dbf4f5d074abc54c5b3b016f9b577c11f97093ea45b08f4e987bb08b795ad6c45d594cac8fad489ba3eb062106b395701e6b9607da639aadd21449c314c29840206079196a626b60d880d0901008483bf0fd7a717ea879dbc28e0a3f72494885098b82194781f739a4765800,0x1b45ccb01b0ad6110a38,0x15efea0f2b5f2ec1a5229cc90aad175d2a9c21eb1c26c06b58af91c03905bfb2dbcbab777abb041bada79582431296fa3b75823643d156c402060796a9162626b60d880d09010084828e12522,0x68a318ce04f7fbda0f80d703d7d21,0x461517d4473f0e62f748ea029b5f3f0a30a4cf28073a01721d4396521995e72ed01314908181e36040212157316a2bbb75989ad88163d4ec27c1b097ce45098b8217694000efc,0x52af3a5b83cca324eb0aa1ed9357bb35aeddb60c753e112dc3550c6a5295c7f16c29fa39205f48f5c4708181e362034240402120a3850aabf316a76f22ee4ec27c1b097ce45098b8210efc769400,0x15f543b51cd60f98be5da8095cc95014262e,0x12f1c916d9f08623caa26fa54a62bcaeb844c2bcf355e83ae4c8275212d5e71bd3149495e07da4584ea12c89ac8e43195488fd9b5d9c760461514fe5c2af09b104206078d810084a897eec27c1b097ce45098b8210efc769400,0x70b2a4dbf4f5d0770af2a01cfc5573d21bea5e56b5b147fdc9716c2cd31a01e6d7ab0c05671c89606b061581e39577d4530c684bf9655c2af09b1054908181e360402129dbcfd22781f691613a897eec27c1b097ce45098b8210efc769400,0x6550c53c7da70b74ec27c1b09722ce40251d83bf05098b821,0x12abddd699fa94bb3a18a925d9650da0fa31035c2633a54d0c7e2bee08eb243daf4d3a83f5a3604021299ee657a0df15989ad8768045d3273fc3737074574bc36f9d45098b82108181e99ff0bb107200,0x1c22472b61812dfe7fa693f80dd2033c4c4e805c8965d6348665a23e74594adde85d974eda0f965035c042fa54e94f226350efc154fd807e043a66d034c72c06d173273fc3737074574bc36f9d45098b82108181e99ff0bb36629c3f9cef0bf2034240402120a38761000,0x6947809fe9684f1e49105983acc30f0bfc06d173273fc3737074574bc36fa0de75c5667fc2ec5098b821989ad87608181e00,0x4452ced8279d522,0x6a9ab6b18251dfac0f0cbd54f23297c97f6fb408938e850db2083dce3c53a7579b7cb5149a31f5955646614429db43910f63a6dd1d4cd3e8e1940597921093950d4c000aad3c18c06d28fb5513d73d,0x160461481d44b726c88bab1e78dbf229c9eb13371e5da5cd96fa3ecfa38650165e484c0aad3c18c06d28fb5513d661495f0cfd62a76d0e5093950d10f63a73d7200,0x6a570f43e4dbdfe3,0x51fbafed752f56efdf411c35e09ac0f0d3295c9771feac3aabe17bb82e153b81e88f495f0cf306219fec6d50a5cca196fa3efedd614429165e484c2a76d0e5093950d10f63a73d7200,0x1ab6a9826b1ac0c893477f0cb82720c1aabb300c51211297c9bed08e850db03dce3c53a7579b7cb5359515559198510a76d0e440597879b032762d21093950d4c00f63a42ab4f3d73d,0x405a01d810aac613cad44b7f729222e3a7b25526b13371c3b0dbcc5566184418c112e0b854ee07a23d257c37f58a9db43910721e6c0c9d8b48424e54353003d8e90aad3d513d73d,0x1ab0e7fb725e97747fc72f605f971856ef51ae09269f0e30470d7294c171fe21aabd121185eee0b854ee07a23d257c37f33595514429165e2a76d0e441c8a9fd7371c37f740ec3b633d8db2f7c79b032762d21093950d4c00f63a42ab4f3d73d,0x1b6dda2dd80cc36f70695f99ff0e70ddec3b73fd8cf1632636d79d8b2f7d2109397d90da31ce9cf530026d,0x67876e,0x6ba76e,0x68dfde,0x673fde,0x6743de,0x681fde,0x683bde,0x6857de,0x6887de,0x68abde,0x19d6c25,0x19cbc25,0x19b4f10b,0x19b8df9,0x19bdf41,0x171ecb03162e5caf950ec275caa535958c4a257f92f7b56ad7ab3dc59470ef,0x102b7cc11a6f1b69836e,0x11671edcaf2c0e9bb2e486318088cba7f92f7c4adc5944c312fb04eb9af699b69df129035296c61a5fa762554b1e1fc10d499b341cad6c64e3598195640106e167889712c67135080c3bf79bb41,0x1564010656df662ecd92cd76c5b713329fde177603a8aa8bfecb41b4ca1ea13e185c49f41,0x74919679b258199371a04cc199794d9eadbad7c6d9daf41,0x12cbea8b0ace1d3cae11f2742df7b096389cc8657f533f75ff492dacb73106c9e827c6406542e3c2998c15ab2fad3d513d68fb9e4f13bb04eb9af46da67e76bc4de6cb22a13ca1977dec3ff117d05f9,0x5e97edf70ab120318a7f35bd8968ad4b12f804c05d0d6d5326c4ab974191950ebce1ba5994dc3522f066a9595c0041982fe167841c85779c1cf93420da08181ea94dbb41,0x1564010656df662ecd92cd76cc49f41,0x547b528d49b064b7f729eadf3ebf3ae5c632c4b3df728c3ab5c256e,0x7131b7339e9b7bf4008e10448bc91b825,0x1c6c4cedcad8eb5b0ac53c256e,0x19a2c192acdca7c54f14b7edc58aa42011d5b7490aecb57c50cd1cd384c83e1101b1eb07daa94cf928c4ff5a69a37147787abb1ea13e185de,0x14a656d5536e9aa085c18950c8632e6fb1152ad47b9652fd54f270e3a403d5d4e33f9c5ae6bda66e6afc48df9,0x142bc5d2a732b5d71b10,0x70d6afea98972c93b0bcd0f314d17ff6516e,0x573bb49ec2b770d71dc7aaa97d4d80bd95684a816ed5ba4215d316d195b3d6d300781c471639c679c57c43fd94711f6e,0x1725723f4c56dc7b,0x52ad5656e953422a86170863b09e9bb72bc5b16b5d4f1674abc95dcab3ffd946b9af699b9abf8d85619a75e71f96e,0x152af1151ecc8f525cb9,0x1e07110071635b3e79214f173314ea93295ed53c0bb6a671b8de53425c8dd1c9313c43d241c7b16729eadf1e1cd6f379f3b1b1316fa75f8d9cd6633f9c5c46c256ede,0x15caab0ad4dee595424a74b55f889fba6ad08aa6cefac67cf,0x6e5320ebc5dc35faa9fd5c3c7d81f,0x1bea9de05b7ebcb272aa6ee0086b2c0f17f722eda3683e80bda913fd1f347bdc9c5ed22725773131b3aadf72bdca7b745a384df900f5753130c19ab3ffd94410b716b9af699b9abdbb10b095f9,0x1323e2bb2e7173,0x6a271a1c2972c3f187a9ccae32c8df47ab7d1a33f9c5,0x7b9a9bd28b2b6f3057f,0x16a4f8fd7b63d4ab179d47ba88d4970a1f11,0x1a9bfb92b6d2277cdcb2b2c9c19,0x12c4cb91a4cc93c63f193c65cae7a9cef1479ead7dcc4c6cec62c19ff6518cfe715c9d65b825de,0x1ceb57f18ae3c4464c95384d1b37c7fbdc66de5b6970109e477446bc8532b5caf7336a9f659f5a69a368ff787abb3157ab3fd3ddfe442f9c4fc256e,0x56cf004c53e06a93c44a57342ed53ab7cde7cec46c25,0x4c5b498d6cf294c01b49f81770d28b771dd53b08ec275caa53495dcc4c6c68f02ed656a1b4a1b8ed5e8ba4215d46487bab3cd17ff6516e,0x1b63cf8c576a4413b49cfd7a75ddc3865dc78569b7533e71c69e79c67dc9f4f77183476258206c5de33f9c51d4cdbe713fd69a68d0d71477a84f8615e1eaecd67157088c19c42df9de,0x43b30e5f0db96c2a8c9705db09df887b7f419,0x578f5c3cbec2bb97b93242175d1f889f,0x1345ea773ccefa03bb63e01f3e80fda9e847bdc9ac6a9ab71b3c6bd22f489c95dcc4c6a73ea83ce72bedefb7cc08102090621add1e168e137d29900f5753130c7533540a0196e095f9,0x6d9f2c3cf8b9708c474d71fe1edd29b3fdce130438519302d02b8f32def850ed5fae4d40e0fa3fde1eaec,0x60832c4da0b90363058b2c571fe181c855e4e104d002852edf3506e,0x18c2e7f8b133fbcc931a4cabfc6ff18fcc,0x12b9f193a9cf197bc6b97ae2e703c70fbd7c7d1b3479c95dcc4c6cec6efb9a9bd19f2b6caebb53ed63796da57acf0109e477446bc8532b5caf7334a2a9f659e77bd69a68da3fde1eaecfe442f9c4fdc9f4f7759c55db825de,0x4108502ccb7beb93,0x572aac27535d5325528baaacc93b7cd95024a046eac85dc6e,0x15cb09ea9d53535263116cc5b80bd6cf6825401ae5e05badff812a1f331cf294ed4fc0bb6a5a86cdd1b8d0ba1d0204cf5751921efd3dddc6e,0x1324e9d3b7cf300ad8f043e1a6da93f5e19854f1b9c71d3c4c6cec72cb19e6697c71dc9f4f771b7476b98960abd06542accab709acabb3056c6ac1933540a35a69a35e733a35e1eaecd67157088cc1885b825c42df9de,0x602f47cda27c3817d37b25773131b3ab63ee48dfb0aec335caac343afb94c9085d747e227c07b7f6b53b64832d7344bb6e09711f,0x16a4f91efb64e7c32a3eb3fc44d0bad8cde7ceb64832dc46c25,0x6b13ebea9b96ad32c6ced134a3dc9343f305135b6cd17ad9e7dfa39eb5bdcc4c6c77f85005590a7344bbc47dbb123,0x547b528d49b3e6f1b32e0dc8b817ed8fb68da0fa02f6a51f347be7c3acff1e3167371db9012ee68f5b6ed920cb4d17ad9e7dfdc257131b1dfe1401566b530a6ec47f123,0x5caba33c5ad5f722cae3b68d1eba9ccf9e5bc09bbda942791cadb47bdd11affe433ff4133c43ddc79dc13b64832da39eb5bdcc4c6c77f85005590a6e,0x54d656a92971bb3b08ca9b797de5bb68d08f9d1a9133d0cfa85d7539a5f1eb25773131b1dfae6bda66d1d9aced95b6f852afc800114beb67cb6b535667e39f7c2b1d7616f9c4ff5871f1d7e7839cade1eaecd671576e7e7123de]
def reason8 : Array Nat := #[0x4296ebc697d7818ac885c84047246163660f0ead0766ccb89778169a2c1741c3544580e6c59378d1a294878d865c509ce98b357c268b0200,0x1a04b1b8385a261442d51addaef200,0x12e0c758753a25,0x68da46959a679498d752c780e1b42e61fd465c7eddd6d4fb1f732baac6c6130eb90594a23d17028ba127af040c493ecbf3744a65b67d202150f00dacdb6d77117c92d7cb4f2d4c8879a6f1efc7cc8b157cac51d2a710ba0d38aa8c59cad5b6594716dc63aa3d9639c8f13f001006,0x15c225c093cdea13534cea71325cb177872cec2850f41d1aae2d7d4874e32305d8fb6d3fcced64538bab6ce9756493544d02,0x1c344151789dc9d76133fdaf802,0x12cbd50bd7409f355950e14a17982457d69966552f674fbfcc9c45d04c81cb6b7830d846820c14e76aacc79dc7e2acbeccb720322356b031371ffc4fdd5d955a501901a402,0x1614d87f61bc8da68d567123c5032c0f41a77b26ed1d2580c4ea9ffb05abb2a6d56f5d47975c51a5f9f7e9d99d8f53c1abf55daf4c9b222a0600,0x42120c171516b9306cc72e52ae46446ffda282e0e9bf35c6feeb0b6b781a0a5ed6b4f900a402,0x13c66bf415af720f22e840dca4e702d2dbc8c5e61888847a24262a06a42c02,0x1f6ea4e0daec63e7731ad55720f3166771888842e9d6df36fa2a8eb4bde2ede4f80d77bd81782ddd6d6f133d32399e89098a809b0029105,0x59df995fcf1a4cf0e16687415c86c0d77bcbb3ac6056df095e0b9a4d9ddfa6d7217bc4ce6f47ac824262a9ded05c200026c,0x1bd450a1202bac1104,0x51119a285cc8200,0x569bb7b24aa3d46da7a84229d826cc2c0773769,0x1e96c63,0x4999236a025529c8bf22b2e7059614b4eca670e6f8fd50564811b4a17af181324d1a8a2a5c297e7b600880186fc6941321f4a9c42e8344f78aa8c59dec9098a8e2010006,0x598f25d7f3ec1ae561d2bb1bdbb36f3d6ac9d4715c46e132f458283019985cb44ead51a5d8f51888847a24262a62cac0b4b62a6c6c7e84f8e99444d00062c02,0x13cbfdd9a650555d1ac8dd24b1b1c8ba19444d3e03702d2d8e9e67a24262a06022c,0x130085147198495c4b67de0e3424ac8ecb93952c0aeb4dc3eb6944ed3a5884dd8daa42c02,0x4c32070830479dc4895d955513a655273e9c6b0d3d441d7789741ed59d780e933f760d723d3e2e3eb2ffc702d2d8e5062c02,0x5b5b0c5256aec7171421d8c06b69577fd,0x13051420c11e77122c91ccffc0b4b63941b1172c,0x17dbdf737ddd25675e17367df30e0b9d59db7ff89664417d70dd853be13903702d2d8e5e6067243cf678beccb5d96c5e89098a9f9685fdc8ffa9388050100022ca4,0x4c023691c61d2cff24bc93c19c90f002e3b47e4b8fdcb6686b2ff83973d7f7b28fbcb678bc8fdd96c7d361eb236bf124262a38807a92c0600026c,0x150564fd204391b608a1cd5e0f68560324e225913b5884d925b91a0a5ed22fc0424262a0600,0x1542cb2f0275d567cd50e14a2995e54bd80fc3915f56659dcc174c361084e1e7e3b32571a0a5ed22fc04c94fa924262a388050106,0x46221d3384811deb3d686e01f247e9d6203b263ce3698ba5fd8d474c91c02,0x4d825faacf2d6b756060a59088144b5e6849c5f72297306e21c97f81e0485d4c82005f76e95279d5157bb195a51963d8dacaf84787349c202002c,0x16f69ff7e7ca9d23c1a742fd0d8cf1af535221e1c303f4906a42c,0x4a91a60733d4586829e032b0195c3a5c520c8203d30344cd1888847a24262aae5ad1c0200,0x4a91a5e13d4586829e032b0190200,0x6d132adcfb8d3e5a73b8583ad65cc9be81a9ae6f52b1c9aec995b642d987909fbf81b46f81cff0dce9679357d18726775ac62239a11e89098a8e32634a4234e2aa1c40620002,0x1326443dcc4d13c7d5d0dc3ed23b4e9a80f27340d8da02,0x1081e4c135334f1f574370fb4be0e5a7dfb3277d8da400602,0x126a5fc911dfc4c48a70b40046e06,0x63166903cd058dcc326a0bf84787349684446002c,0x5b9b743d3355d16f196c04505880602aa19032684961850ec8c13d48d478710011ba73a2ab394a42e200106a,0x6ed14aa4c816c790,0x629f8bef80dd745,0x1b65b9f187464a29acd5a1fd65e072c7dea3bb551143620ca2e4328fb0084b57c4753672874c7ad107095ad6122c355860459295df7384c513746dbabfdad9c6f27f6844284846b94c82005fb6e9527855eec6569459478710010d2a8914a42e26e6c00,0x579b34605990288d0c5aa944ac91aa2d4570774826ef8b950a6cf05286e6f793e5af51420909658a19b9fc24262a006a1006,0x742bcbd22fee66b3f6a070e67182d072972757973e0fadd658204a58e4a121e43080fccc1c5996c3bb344cd474c9195893d9ce8aa245290b899df1e1c1467236e7f09098a8e3b1046e400600,0x192ad618f6171182cf15824c6b7825e96b6e2d6acd160a0c12a2bc744c9650229fa021811b86d0010,0x1dd6c0bf7085f3f40eeb9b,0x4285832f9122fcc7d68a4dd118546ca8cad625c1ed4a179806af9345179b85d235f608806039286a192f8fd9bce6942847586ad3e6c8f8c13d4fd53d349ce8aa66edb9fc24262a046e38ec62189729b1e1c400010066a,0x12a4697867eb6f44f779eed3b,0x7b55e6f8a1c66f514caac6af748f214030fe70fae1ca1e43461e4af13229fa021a81a9046e00a4,0x64358816051a6fc67c2f9d97071aa948d6418cabec870c5ab3a59e883533c58720518717ce4af13321402a8a7e8086046eae1e81a9b0084d96a00,0x6f9b84586029903268f912584f9e5b2136cad2fad90f2fcc343627757072b3b008680d96a72a789621ca6e29fa0218e3b12452a710ba13de2aa1e1c40046e6200106a,0x4302848bda2ed5d1c182624392b4506173f5f4349bdeab50a11eadb2d428734d15e380f58250c889ee64649cc4f1d0d23b6a039ddf2b7621e1c40046e001006,0x60a7789ce0b787edb378ccb93274b6ee033a4bd8178a2a9be1542adb2d4334c020794d7313c44b41f9d2687e29f7a96dfdeca31f2bb046e1e1c400610,0x673b0e,0x45bb020e,0x15f8f1030e,0x1667f1070e,0x5dcf020e,0x45bf020e,0x465b2c0e,0x6aef2c0e,0x46572c0e,0x46638172c3,0x45c7cb1f2c3,0x15e0f2cb,0x1656f2cf,0x10e72d3,0x539a4a6,0x6c1b8c,0x6a8f8e,0x1718f303,0x1716f307,0x13ab46e26121187c17d76226ebdbc3e44d1b47852d6831106dd0d6c5c27c8599e48bfeaa90a790d89d1a0af242560cde032b019cace729a2548b9f06222127d292c45ce06708e0200a6c20e,0x431b15b579e6f6a9b7ec9d10582bc2463b494d95aefa36555252cfedcfcbed05c2a6,0x5501d08981c6b3bcc4d092a09292c45cede522e7c020e,0x7177761a78c5ff912c0c1566343c9d3cb14d2e81a77905aa10af00c4844ae1711f5a121102119ca754aef2077d146dc45ceca689de522e7c387f98f5d96c67dac9ce97331702728e70a600100e2c,0x146ae446d5a1dd00,0x7177761a78226d41fe463105598d0f274f2c534ba07905828329d12502ea11f5423f0729e9cf487c845ceca689ca8f5d96c67db83a5c8260d522e7c02708ea600100e,0x4302848587d4d5cb7f9a691a36959e5752c780f2d076605655554dbeb323f4c883548b9f0e19800108ea6020e6c,0x1a4655a3555a54da79fa2e2c543ae4d6d1913327cc6dd5c8522e7ca68e020e6c,0x5db163,0x71b3c6bde06b32f4a2d41f16502c294230ca73c4bc39de56a778a48a0a6de9661ff732bb83a5c8273bd3237363686583548b9f0080041ca3818850e6c,0x1e560a6dcc5c767ac9f3331948510,0x71dc7cc11348c5f9b66227472a8bb17641724123298b2050670,0x10a0c1612479e07fba4b132c3c514d320b002411521f1d3fccd5634f333b4832080f4c1c97345d9b1cdd18489d10498c973900108c067072,0x4508318f045d10470,0x7997a7343349c1267379d9d28b16a9428683149ccbc494df0e569d38a4d1382343e6de942d19401697cbd118489d10498c95a800408506708c,0x71d2b4cd5fe5951c508212a4130ccfdc917734704ccde05a68c,0x134c60c492adf9d825f11d71fb1c421501dde2ef47ccec8d942d8646434b6707094d8951eeaf64e435ca383809b309058c,0x4caea08747cd71a44f78e9eef2e72ae2dde4fb1972b5f1f46cf9028304b35a2c64cae32b9f59347a8c49479de1adffabd8a2e546bee93770ef001072,0x1c5ccb235edde55041dc77c4950302029f116a42f3531420024112bdc2daa7d65df52da04a7abdac021365390d044455a304003b9,0x12acde5c68c48011eeaf610,0x154504214d1d5492e0de9aa4e9bf234a5b226ea05abc2,0x415fa7ae5cf25fcc532879735bc77c493a19df52d0444499ef4d8954355843b9,0x5e07604c5777dc754800,0x1e64c57bb5e9de629492e7e5377a01410776d2a2f7d4b4619c1c508335f922668129ef5110047babd825544d8950b4d273a0497845828333634e435580231b30bb9,0x4355a165bb3aa4a9b27522c23089654cdaf90582833363ba4508335f92267bd37411110047825547a8da82b7ff6255294e435582d0072c26c8c,0x152f64b9117c8e0e02,0x4491f2cd39982c8acb9c1479f2f459f270a7c4c31f2b7a44a8ef2068ad471b4a1495ebc535805e717be2d4c50489299dd22a5af9f852d950800059bb205a619a598a804c9737318649a0e696d38cdbc2d6221400400819c1096a0e8c,0x13275063b2d595b72d092b263b238642d9e39034e05d7be05d4c805f76ea7855c6f6436f52de2e115f338731105020e8e,0x52908916575a41eb4c9fe0167b195960a5480854ee9414712057200,0x7552b6ef18d701cd4e8a3146cbc80aeb024112bdfe5d3413faa9f594cae8550c6c58e5202153bbe9144787131cdfda11118059ec694c456007270,0x16e6dd0f4c5ad5673450d6f19cde5859c0453905880602aa190326849611f6c8bb7d48d7e5d34787013fbb86e732ba1569c34c737f6844460167b1a515a653c400106a7270,0x6d96e7c61d192888dcd759a6df367c66589954450d88328b905ad60d491164b54aca3c7d73442b0a3ac49b73c21b6adf11d4d9ce1f38358294a2d9b48b94c823ed1b9ee9527855eec694597214d74dfa4511e1cc404fe6c00720670,0x4302848bda2ca5dd341c8bcd13351d19478719e3be505a49d5e4cf6b994f10811b4a1798089961420a89a5b61813f988e3c1001021439a8190902,0x192ad618f6171182cf15824c6b7825e96b6e2d6acd2f45828304af28931d25962c4be505a629fa017918642846d285e602246a3ac738f1c0e585082a2696d8638f0413f8004039ab2f3cbac1909,0x10c0a12161f6f9314e4ab58351185755d1b2a32b589707393ac738fb84f93e8b452288061faa192026969865b4e3c104fe1e1cc40010cbcd096a0e,0x1a41e11,0x131611,0x7b211,0x17f611,0x17b4c083a15,0x14ccc083a15,0x17f8cb03a15,0x1adbd15,0x1ac3dc915,0x16873a7,0x4a33ab,0x4133af,0x4233b3,0x17e73bf,0x57b3c3,0x169519,0x1463e1542519,0x1466d15cbad19,0x4c33cb,0x448433cf,0x1604673d3,0x692fcf5f3d3]
def reason9 : Array Nat := #[0x5401b3db,0x45d4673e3,0x180cfc5,0x1b6efc5,0x645cf8fc5,0x14ccedf3ef,0x6a9b4573f3,0x1822173f7,0x4cb3fb,0x12e73ff,0x17d7403,0x6a97457407,0x174cfbf40b,0x6dafd03f413,0x609f407417,0x166741b,0x5e33cf9f423,0x639ceef42b,0x59d40742f,0x1787f433,0x4947cf7f437,0x192d07f43b,0x5e2bd09f43f,0x501bce6f443d11f44b]
def reasonRead (i : Nat) := ((if i < 640 then (if i < 256 then (if i < 128 then reason0 else reason1) else (if i < 384 then reason2 else (if i < 512 then reason3 else reason4))) else (if i < 896 then (if i < 768 then reason5 else reason6) else (if i < 1024 then reason7 else (if i < 1152 then reason8 else reason9))))).getD (i % 128) 0
def reasonA : Array Nat := #[0x7b07a97756405e45654513d620508f0890308877ec68964a51f4fe4f33fe0c90458a78064af39438c25224c2142042032015bc4874273470036474fb37e36a1ec0029088a480a7e47930209258a67d777276f5e54ff85865a5e077e65c1d133c7d878e4be7a178456331a7df7d26844f645087c53b0ca68288385f80834932d8547777e287e6b46aa64120687237c0008786813988814b73545e120284664434b78d63c7e064665784484363f63d93c88488920087788a88687b875879876873,0x521c0fbdeaa3a479ef9d89d29b983783174969c66e64463cc3cb87b2ea7ea43a349a88493852a0b86b8586d86a86678e6f96e45d5a659937ef7d77416ae6565e25e0b02acc6846825cc5c353e53c53bbfb99471a6f451f35988472c7185cdb5c226b1171634ec0eb4d99c7e2c3ab2a8778086f66f56ab7d271c5e1ae19ec63f63d681ab9a249ed6e1363ab4a6478da367e0857855ad51ec70673d5c5a8188a7df65c56848aa1e7039ee873886b3a715563b7a9ea6578769f673c5bc844843bc8,0xcdeb11b00adeacfacaa9fa60a57a459f09cc99c86c83773d7056f96f86f468a64453e53c43034534012e093cddc48b2ab17b1680b72b6f66f563c51f48a2dd1d8133cb7c3fb57ae5a6aa359f59ef79765a316293cbfcbbb49b3ab139ee77277177070e6475cd5c5298cb9cb6c9ec47c42b7cb5cb3cae8a9978f71a6e168165c7e47063192a0294b75b68844843831c969f67df7156575aba3c8087e2703c44b1a78e63f63d348b4d9a999f5bc73cb8778d385c3ecaf86d86a7e0c3c9eac43c3a]
def reasonB : Array Nat := #[0x86781c8168047d67a77767717706e16c16ae69360f6015fb5fa52d52751350d4b947346145645244243a40d3d73c03b837a35f34a3152f32412381f71e41d019a17696693586e8608498128058037f27a479678677a77872c6a569166e6376005ff5c75b959058055253f52451d51851048e48d45341d41c38537732e32026925021814a05903e0218ae8a88a587f87483a80179077c73c6fb6f66f56bb6ab6a969568568066c64f6456186145d056752b50c4ee44d44b44340f3e439533232c31f2301fb1ac1691640078fc8488317c07806bf6b96876735e95ad5855484f74293ef38834634532f25e24e8b088287a81e80b79e79769c5c55ac53e53952049f47642c4204123ee3da35630e24023511c08d05301a0198698667ab61555d46245a43c4194013fa3bb04400596393091487d85a7ff71566b65336e31c31024d20e1b08fa86d86a7da7d47d378f7836c553c44c26201400888887187086f8575e256854e51e50b4553371840068557ea7ac66864d5095065024153e039a34822f,0xab8a95a49a48a41a0ca059eb9b099297388187b84b7e87e77c57a378377276f7286eb69568d5f45de5dc5ca5c75b55b25a95a755b54d4d04ac3e035734f3482c223f22f2201c1c44c31c1fbedb4fb32b29b28b25b15af9af3aa8a6aa1ca179f99d19c887c7a878f7537427377247056f06a56636426145d85be5bd57d50850750247334c2e629b24422e1d81b2022b34b20b01af6aeaa46a3ca11a039ff9f49be9aa86781e7806fc67c66566464a5e55cf5c95ad5495055033e92e42d229d293015c43bbcb9cb83b7eb76b75b74b69b5ab56acaa9ea76a59a1ba109f18338327e47a975673e7276e56b36b068f65851550c3fc3683252d01da117b5bb3cb00adeab2a6b99d8838627d47d377e74f7236475793d62dd21d1f11ddb89b88b47b39ae7abfa45a2c9fd9e286f84a79370e6aa69465a5e95d05ac5a353434934733e291bf0b1d9f293c86c8687d86664a41eb1630e6aafa62a61a3d54450bb3fae8ae6a38a228787d67576f838a3402a42971f7c3ec1ab5ea9fa2ba1d80a7776705ab,0x15c1591441301010f20f00ed0eb0e40d70d50d20aecface2cd5cc2ca7ca4ca0c8cc89c84c79c74c72c50c4bb7db55b3fb36b32aedad0ac5abeaafaa9aa2a9ca9ba65a55a50a4aa49a40a3fa33a0d9e49df9b099593f8ae85785584b84a82a8177ef7ce7ac7a37a279679175475374472d71e6e86e46af68f67666f66a6646405e25c95ad5ac53b52852651e4cd4a448945c3eb3893473422e12d52d129f29a2201ec1b81b51ac18f17216615f15a1381050ef0d60b008ece7ce5cc7cc3cb8c82b89b88b82b62b19aeaae4ae2ad9acdab9a94a93a91a64a4ca3da1e9f79ed9c79c09a886f85985483581e7ec7c67a477774974574272267066b6596415cc5c75b55b45055034733f538333d3073052a32a129e0e208dcf1ce8cd3cd2cb5c49c3db48b14b02af3ae3ad7ad3abca95a7ba61a54a53a52a439f186b8238167eb7c575669366c5e15b35b231221d1c1cbdc88b7bb65b63b61b58b15aa8a9ea92a6ba58a569da9d499b84980a76f6e56ab5e85c35b652247b35b2d02b528e214120089]
def reasonDecode (p q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else
    if x % 2 = 0 then ((p >>> (12 * ((x >>> 1) % 128))) % 4096) :: reasonDecode p q n (x >>> 8)
    else if x % 4 = 1 then ((q >>> (12 * ((x >>> 2) % 256))) % 4096) :: reasonDecode p q n (x >>> 10)
    else ((x >>> 2) % 4096) :: reasonDecode p q n (x >>> 14)
def reasonList (i : Nat) := reasonDecode (reasonA.getD (i / 512) 0) (reasonB.getD (i / 512) 0) 111 (reasonRead i)
def db (i : Nat) := litList i
def hints (i : Nat) := reasonList (i - 2172)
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
def slice2172 : PLift (Slice 2172 2196) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2196 : PLift (Slice 2196 2220) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2220 : PLift (Slice 2220 2244) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2244 : PLift (Slice 2244 2268) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2268 : PLift (Slice 2268 2292) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2292 : PLift (Slice 2292 2316) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2316 : PLift (Slice 2316 2340) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2340 : PLift (Slice 2340 2364) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2364 : PLift (Slice 2364 2388) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2388 : PLift (Slice 2388 2412) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2412 : PLift (Slice 2412 2436) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2436 : PLift (Slice 2436 2460) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2460 : PLift (Slice 2460 2484) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2484 : PLift (Slice 2484 2508) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2508 : PLift (Slice 2508 2532) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2532 : PLift (Slice 2532 2556) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2556 : PLift (Slice 2556 2580) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2580 : PLift (Slice 2580 2604) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2604 : PLift (Slice 2604 2628) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2628 : PLift (Slice 2628 2652) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2652 : PLift (Slice 2652 2676) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2676 : PLift (Slice 2676 2700) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2700 : PLift (Slice 2700 2724) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2724 : PLift (Slice 2724 2748) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2748 : PLift (Slice 2748 2772) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2772 : PLift (Slice 2772 2796) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2796 : PLift (Slice 2796 2820) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2820 : PLift (Slice 2820 2844) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2844 : PLift (Slice 2844 2868) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2868 : PLift (Slice 2868 2892) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2892 : PLift (Slice 2892 2916) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2916 : PLift (Slice 2916 2940) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2940 : PLift (Slice 2940 2964) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2964 : PLift (Slice 2964 2988) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2988 : PLift (Slice 2988 3012) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3012 : PLift (Slice 3012 3036) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3036 : PLift (Slice 3036 3060) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3060 : PLift (Slice 3060 3084) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3084 : PLift (Slice 3084 3108) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3108 : PLift (Slice 3108 3132) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3132 : PLift (Slice 3132 3156) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3156 : PLift (Slice 3156 3180) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3180 : PLift (Slice 3180 3204) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3204 : PLift (Slice 3204 3228) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3228 : PLift (Slice 3228 3252) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3252 : PLift (Slice 3252 3276) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3276 : PLift (Slice 3276 3300) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3300 : PLift (Slice 3300 3324) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3324 : PLift (Slice 3324 3348) := ⟨sliceOfCheck (n := 24) (by decide +kernel)⟩
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < 2172 → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := 3347) hop inputs (fun i lo hi => (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice2172.down slice2196.down) (joinSlices slice2220.down slice2244.down)) (joinSlices (joinSlices slice2268.down slice2292.down) (joinSlices slice2316.down slice2340.down))) (joinSlices (joinSlices (joinSlices slice2364.down slice2388.down) (joinSlices slice2412.down slice2436.down)) (joinSlices (joinSlices slice2460.down slice2484.down) (joinSlices slice2508.down slice2532.down)))) (joinSlices (joinSlices (joinSlices (joinSlices slice2556.down slice2580.down) (joinSlices slice2604.down slice2628.down)) (joinSlices (joinSlices slice2652.down slice2676.down) (joinSlices slice2700.down slice2724.down))) (joinSlices (joinSlices (joinSlices slice2748.down slice2772.down) (joinSlices slice2796.down slice2820.down)) (joinSlices (joinSlices slice2844.down slice2868.down) (joinSlices slice2892.down slice2916.down))))) (joinSlices (joinSlices (joinSlices (joinSlices (joinSlices slice2940.down slice2964.down) (joinSlices slice2988.down slice3012.down)) (joinSlices (joinSlices slice3036.down slice3060.down) (joinSlices slice3084.down slice3108.down))) (joinSlices (joinSlices (joinSlices slice3132.down slice3156.down) (joinSlices slice3180.down slice3204.down)) (joinSlices (joinSlices slice3228.down slice3252.down) (joinSlices slice3276.down slice3300.down)))) slice3324.down)) i lo (by omega)) 3347 (by decide)
  have he : db 3347 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W129Proof
namespace W129Geom
open W40Coloring W40Rules W40Atoms

def physical : Array Nat := #[0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x1a,0x23,0x24,0x25,0x26,0x27,0x28,0x2a,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x45,0x46,0x47,0x48,0x49,0x4d,0x56,0x57,0x58,0x59,0x5a,0x67,0x68,0x6a,0x78,0x7a,0x7c,0x8a,0x9b,0xab,0x123,0x124,0x125,0x126,0x127,0x128,0x129,0x12a,0x12b,0x12c,0x134,0x135,0x136,0x137,0x138,0x13a,0x145,0x146,0x147,0x148,0x149,0x14a,0x156,0x157,0x158,0x159,0x15a,0x15b,0x15c,0x167,0x168,0x169,0x178,0x179,0x17a,0x17b,0x17d,0x189,0x18a,0x19b,0x1ab,0x234,0x235,0x236,0x237,0x238,0x239,0x23a,0x23c,0x23d,0x245,0x246,0x247,0x248,0x249,0x24a,0x24c,0x256,0x257,0x258,0x259,0x25a,0x25b,0x25c,0x25d,0x25e,0x267,0x268,0x269,0x26a,0x26b,0x26c,0x26d,0x26e,0x278,0x279,0x27a,0x27b,0x27c,0x27d,0x27e,0x289,0x28a,0x28b,0x28c,0x29b,0x29c,0x29d,0x2ab,0x2ac,0x2ad,0x2ae,0x2bc,0x345,0x346,0x347,0x348,0x349,0x34a,0x34b,0x34c,0x34d,0x356,0x357,0x358,0x359,0x35a,0x35b,0x35c,0x35d,0x367,0x368,0x369,0x36a,0x36b,0x36c,0x36d,0x378,0x379,0x37a,0x37b,0x37c,0x37d,0x37e,0x389,0x38a,0x38b,0x38c,0x38d,0x39a,0x39b,0x39c,0x39d,0x3ab,0x3ad,0x3cd,0x456,0x457,0x458,0x459,0x45a,0x45b,0x45c,0x45d,0x45e,0x467,0x468,0x469,0x46a,0x46b,0x46c,0x478,0x479,0x47a,0x47b,0x47c,0x47d,0x47e,0x489,0x48a,0x48b,0x48c,0x48d,0x49a,0x49b,0x49c,0x49d,0x49f,0x4ab,0x4ac,0x4ad,0x4ae,0x4bc,0x4cd,0x567,0x568,0x569,0x56a,0x56b,0x56c,0x56d,0x56e,0x578,0x579,0x57a,0x57b,0x57c,0x57d,0x57e,0x589,0x58a,0x58b,0x58c,0x58d,0x59a,0x59b,0x59c,0x59d,0x5ab,0x5ac,0x5ad,0x5ae,0x5bc,0x5bd,0x5cd,0x5de,0x5ef,0x678,0x679,0x67a,0x67b,0x67c,0x67d,0x67e,0x689,0x68a,0x68b,0x68c,0x68d,0x69a,0x69b,0x69c,0x69d,0x69e,0x6ab,0x6ac,0x6ad,0x6bc,0x6bd,0x6cd,0x6cf,0x6de,0x6ef,0x789,0x78a,0x78b,0x78c,0x78d,0x79a,0x79b,0x79c,0x79d,0x79e,0x7ab,0x7ac,0x7ad,0x7ae,0x7af,0x7bc,0x7bd,0x7cd,0x7de,0x7df,0x7ef,0x89a,0x89b,0x89c,0x89d,0x89e,0x89f,0x8ab,0x8ac,0x8ad,0x8ae,0x8bc,0x8bd,0x8cd,0x8ce,0x8de,0x9ab,0x9ac,0x9ad,0x9ae,0x9bc,0x9bd,0x9bf,0x9cd,0x9ce,0x9cf,0x9de,0x9df,0x9ef,0xabc,0xabd,0xabf,0xacd,0xace,0xacf,0xade,0xadf,0xaef,0xbcd,0xbce,0xbcf,0xbde,0xbdf,0xcde,0xcef,0xdef,0x1105,0x1106,0x1107,0x1108,0x110a,0x110b,0x110d,0x1116,0x1117,0x1118,0x111a,0x111b,0x1127,0x1128,0x1129,0x112a,0x112b,0x112d,0x112e,0x1138,0x113a,0x113b,0x113d,0x113e,0x114a,0x114b,0x114d,0x114e,0x115b,0x115d,0x115e,0x115f,0x116d,0x116e,0x117d,0x117e,0x117f,0x1205,0x1206,0x1207,0x1208,0x1209,0x120a,0x120c,0x120d,0x1216,0x1217,0x1218,0x1219,0x121a,0x121b,0x121d,0x1228,0x1229,0x122a,0x122b,0x122d,0x1238,0x1239,0x123a,0x123b,0x123c,0x123d,0x124a,0x124b,0x124c,0x124d,0x124e,0x125b,0x125c,0x125d,0x125e,0x125f,0x126c,0x126d,0x126f,0x127f,0x128f,0x129f,0x12af,0x1305,0x1306,0x1307,0x1308,0x1309,0x130a,0x130c,0x130d,0x1316,0x1317,0x1318,0x1319,0x131a,0x131b,0x131d,0x1328,0x1329,0x132a,0x132b,0x132d,0x1338,0x1339,0x133a,0x133b,0x133c,0x133d,0x134a,0x134b,0x134c,0x134d,0x134e,0x135b,0x135c,0x135d,0x135e,0x135f,0x136c,0x136d,0x136f,0x137f,0x138f,0x139f,0x13af,0x1405,0x1406,0x1407,0x1408,0x140a,0x140b,0x140d,0x1416,0x1417,0x1418,0x141a,0x141b,0x1427,0x1428,0x1429,0x142a,0x142b,0x142d,0x142e,0x1438,0x143a,0x143b,0x143d,0x143e,0x144a,0x144b,0x144d,0x144e,0x145b,0x145d,0x145e,0x145f,0x146d,0x146e,0x147d,0x147e,0x147f]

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
  ((6,8,9),true),((3,4,5),false),((10,11,12),false),((7,9,10),false),((1,2,3),true),((12,13,14),true),((13,14,15),true)]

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
def source2112 : PLift (SourceSlice 2112 2172) := ⟨sourceChecked (n := 60) (by decide +kernel)⟩
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W129Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ((sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin source0.down source64.down) (sourceJoin source128.down source192.down)) (sourceJoin (sourceJoin source256.down source320.down) (sourceJoin source384.down source448.down))) (sourceJoin (sourceJoin (sourceJoin source512.down source576.down) (sourceJoin source640.down source704.down)) (sourceJoin (sourceJoin source768.down source832.down) (sourceJoin source896.down source960.down)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin source1024.down source1088.down) (sourceJoin source1152.down source1216.down)) (sourceJoin (sourceJoin source1280.down source1344.down) (sourceJoin source1408.down source1472.down))) (sourceJoin (sourceJoin (sourceJoin source1536.down source1600.down) (sourceJoin source1664.down source1728.down)) (sourceJoin (sourceJoin source1792.down source1856.down) (sourceJoin source1920.down source1984.down))))) (sourceJoin source2048.down source2112.down)) i (Nat.zero_le i) hi)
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
      g 3 4 5 = false → g 10 11 12 = false → g 7 9 10 = false → g 1 2 3 = true → g 12 13 14 = true → g 13 14 15 = true → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
  apply W129Bridge.semanticToH4
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply W129Geom.finiteOutcome h hp
  intro u hu
  simp only [W129Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
