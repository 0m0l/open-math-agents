import OMAStatements.S_mo_358692

open OMA.S_mo_358692 TopologicalSpace
open scoped unitInterval

namespace SectionExample

abbrev Y := Prop × Prop
abbrev X := {z : Y × ℝ // (z.1.1 ∨ z.2 = 1) ∧ (z.1.2 ∨ z.2 = 0)}

def f : C(X, Y) := ⟨fun z => z.val.1, continuous_subtype_val.fst⟩

def A : Opens Y := ⟨{y | y.1}, continuous_Prop.mp continuous_fst⟩
def B : Opens Y := ⟨{y | y.2}, continuous_Prop.mp continuous_snd⟩
def U := A ⊔ B

def V : Cover U Bool where
  opens i := if i then B else A
  le i := by cases i; exact le_sup_left; exact le_sup_right
  covers y hy := by
    rcases (show y ∈ A ∨ y ∈ B from hy) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

def s : ∀ i, Section f (V.opens i)
  | false =>
    { map := ⟨fun y => ⟨(y.val, 0), Or.inl y.property, Or.inr rfl⟩, by fun_prop⟩
      projects := fun _ => rfl }
  | true =>
    { map := ⟨fun y => ⟨(y.val, 1), Or.inr rfl, Or.inl y.property⟩, by fun_prop⟩
      projects := fun _ => rfl }

def path : Arrow
    ((s false).restrict (inf_le_left : V.opens false ⊓ V.opens true ≤ V.opens false))
    ((s true).restrict inf_le_right) where
  toFun p := ⟨(p.2.val, p.1.val), Or.inl p.2.property.1, Or.inl p.2.property.2⟩
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' _ _ := rfl

theorem impossible (t : Section f U) : False := by
  let a : U := ⟨(True, False), Or.inl trivial⟩
  let b : U := ⟨(False, True), Or.inr trivial⟩
  let c : U := ⟨(True, True), Or.inl trivial⟩
  have h : True ⤳ False := by rw [specializes_iff_nhds, nhds_false]; exact le_top
  have ha : c ⤳ a := Topology.IsInducing.subtypeVal.specializes_iff.mp
    (specializes_prod.mpr ⟨specializes_rfl, h⟩)
  have hb : c ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.mp
    (specializes_prod.mpr ⟨h, specializes_rfl⟩)
  let r : U → ℝ := fun y => (t.map y).val.2
  have hr : Continuous r := t.map.continuous.subtype_val.snd
  have hz : r a = 0 := (t.map a).property.2.resolve_left (by
    change ¬ (f (t.map a)).2
    rw [t.projects]
    exact id)
  have ho : r b = 1 := (t.map b).property.1.resolve_left (by
    change ¬ (f (t.map b)).1
    rw [t.projects]
    exact id)
  exact zero_ne_one (hz.symm.trans (((ha.map hr).eq.symm.trans (hb.map hr).eq).trans ho))

end SectionExample

open SectionExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358692.main) := by
  intro H
  have e := (H X Y f U Bool V).1
  have g : ∀ i j, i < j →
      Arrow ((s i).restrict (inf_le_left : V.opens i ⊓ V.opens j ≤ V.opens i))
        ((s j).restrict inf_le_right) := by
    intro i j hij
    cases i <;> cases j <;> first | exact path | contradiction
  obtain ⟨t, _⟩ := e s g (by
    intro i j k hij hjk
    cases i <;> cases j <;> cases k <;> contradiction)
  exact impossible t
