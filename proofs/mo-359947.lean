import OMAStatements.S_mo_359947
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace Counterexample359947

open OMA.S_mo_359947
open scoped Classical
noncomputable section

local instance topology : TopologicalSpace Bool where
  IsOpen U := false ∈ U → true ∈ U
  isOpen_univ := fun _ => Set.mem_univ _
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hU, hx⟩ := Set.mem_sUnion.mp h
    exact Set.mem_sUnion.mpr ⟨U, hU, hS U hU hx⟩

private theorem mem_true {U : Set Bool} (hU : IsOpen U) {x : Bool}
    (hx : x ∈ U) : true ∈ U := by
  cases x
  · exact hU hx
  · exact hx

private def sections (b : Bool) (U : Set Bool) : AddSubgroup ℤ where
  carrier := {n | (true ∉ U → n = 0) ∧ (b = true → false ∈ U → n = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    exact ⟨fun h => by simp [ha h, hc h], fun e h => by simp [ha' e h, hc' e h]⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨fun h => by simp [ha h], fun e h => by simp [ha' e h]⟩

private def restrict (b : Bool) {U V : Set Bool} (h : V ⊆ U) :
    sections b U →+ sections b V where
  toFun s := ⟨if true ∈ V then s.val else 0, by
    constructor
    · intro hn
      simp [hn]
    · intro hb hf
      by_cases ht : true ∈ V
      · exact if_pos ht |>.trans (s.property.2 hb (h hf))
      · exact if_neg ht⟩
  map_zero' := by
    apply Subtype.ext
    change (if true ∈ V then (0 : ℤ) else 0) = 0
    simp
  map_add' s t := by
    apply Subtype.ext
    change (if true ∈ V then s.val + t.val else 0) =
      (if true ∈ V then s.val else 0) + (if true ∈ V then t.val else 0)
    split <;> simp

private def presheaf (b : Bool) : AbPresheaf Bool where
  sect U := sections b U
  instAddCommGroup _ := inferInstance
  res := restrict b
  res_id U s := by
    apply Subtype.ext
    change (if true ∈ U then s.val else 0) = s.val
    by_cases h : true ∈ U
    · exact if_pos h
    · exact (if_neg h).trans (s.property.1 h).symm
  res_comp := by
    intro U V W hVU hWV s
    apply Subtype.ext
    change (if true ∈ W then (if true ∈ V then s.val else 0) else 0) =
      (if true ∈ W then s.val else 0)
    by_cases h : true ∈ W
    · simp [h, hWV h]
    · simp [h]

private theorem res_val (b : Bool) {U V : Set Bool} (h : V ⊆ U)
    (s : (presheaf b).sect U) :
    ((presheaf b).res h s).val = (if true ∈ V then s.val else 0) := rfl

private theorem sheaf (b : Bool) : IsSheaf (presheaf b) := by
  intro U hU ι V hV hcov
  have covered {x : Bool} (hx : x ∈ U) : ∃ i, x ∈ V i :=
    Set.mem_iUnion.mp (hcov.symm ▸ hx)
  constructor
  · intro s t hst
    apply Subtype.ext
    by_cases ht : true ∈ U
    · obtain ⟨i, hi⟩ := covered ht
      have eq := congrArg Subtype.val (hst i)
      simpa only [res_val, if_pos hi] using eq
    · exact (s.property.1 ht).trans (t.property.1 ht).symm
  · intro s hagree
    have eq (i j : ι) (hi : true ∈ V i) (hj : true ∈ V j) :
        (s i).val = (s j).val := by
      have hij : true ∈ V i ∩ V j := ⟨hi, hj⟩
      have he := congrArg Subtype.val (hagree i j)
      simpa only [res_val, if_pos hij] using he
    by_cases ht : true ∈ U
    · obtain ⟨i, hi⟩ := covered ht
      let t : (presheaf b).sect U := ⟨(s i).val, fun hn => (hn ht).elim, by
        intro hb hf
        obtain ⟨j, hj⟩ := covered hf
        exact (eq i j hi (mem_true (hV j) hj)).trans ((s j).property.2 hb hj)⟩
      refine ⟨t, fun j => Subtype.ext ?_⟩
      rw [res_val]
      by_cases hj : true ∈ V j
      · exact (if_pos hj).trans (eq i j hi hj)
      · exact (if_neg hj).trans ((s j).property.1 hj).symm
    · refine ⟨0, fun j => Subtype.ext ?_⟩
      have hj : true ∉ V j := fun hj => ht (hcov ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
      rw [res_val, if_neg hj]
      exact ((s j).property.1 hj).symm

private def embed (U : Set Bool) : (presheaf true).sect U →+ (presheaf false).sect U where
  toFun s := ⟨s.val, s.property.1, fun h => Bool.noConfusion h⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private theorem subsheaf : IsSubsheaf (presheaf true) (presheaf false) := by
  refine ⟨sheaf true, sheaf false, embed, ?_, ?_⟩
  · intro U _ s t h
    exact Subtype.ext (congrArg (fun z : (presheaf false).sect U => z.val) h)
  · intro U V h s
    apply Subtype.ext
    rfl

private def constant {A : Type} [AddCommGroup A] (U : Set Bool) (a : A) :
    LocConst Bool A U :=
  ⟨fun _ => a, fun _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩⟩

private theorem eval_eq {A : Type} [AddCommGroup A] {U : Set Bool}
    (f : LocConst Bool A U) (ht : true ∈ U) (x : U) : f.val ⟨true, ht⟩ = f.val x := by
  obtain ⟨O, hO, hx, he⟩ := f.property x
  exact he ⟨true, ht⟩ (mem_true hO hx)

private def trivialize (U : Set Bool) (hU : IsOpen U) :
    (presheaf false).sect U ≃ LocConst Bool ℤ U where
  toFun s := constant U s.val
  invFun f := ⟨if ht : true ∈ U then f.val ⟨true, ht⟩ else 0,
    fun hn => dif_neg hn, fun h => Bool.noConfusion h⟩
  left_inv s := by
    apply Subtype.ext
    change (if ht : true ∈ U then s.val else 0) = s.val
    by_cases ht : true ∈ U
    · exact if_pos ht
    · exact (if_neg ht).trans (s.property.1 ht).symm
  right_inv f := by
    apply Subtype.ext
    funext x
    change (if ht : true ∈ U then f.val ⟨true, ht⟩ else 0) = f.val x
    have ht := mem_true hU x.property
    exact (dif_pos ht).trans (eval_eq f ht x)

private theorem constant_presheaf : IsLocallyConstant (presheaf false) := by
  intro x
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ℤ, inferInstance,
    fun V _ hV => trivialize V hV, ?_⟩
  intro U V _ _ hV h s y
  change ((presheaf false).res h s).val = s.val
  rw [res_val, if_pos (mem_true hV y.property)]

private def point : Set Bool := {true}

private theorem open_point : IsOpen point := by
  intro h
  exact Set.mem_singleton _

private theorem not_locally_constant : ¬ IsLocallyConstant (presheaf true) := by
  intro h
  obtain ⟨W, hW, hw, A, inst, e, _⟩ := h false
  have ht := mem_true hW hw
  have hA (a c : A) : a = c := by
    let ew := e W (Set.Subset.refl W) hW
    have hz (s : (presheaf true).sect W) : s.val = 0 := s.property.2 rfl hw
    have he : ew.symm (constant W a) = ew.symm (constant W c) :=
      Subtype.ext ((hz _).trans (hz _).symm)
    have hc := ew.symm.injective he
    exact congrArg (fun f : LocConst Bool A W => f.val ⟨false, hw⟩) hc
  have hp : point ⊆ W := by
    intro x hx
    have he : x = true := Set.mem_singleton_iff.mp hx
    exact he.symm ▸ ht
  let ep := e point hp open_point
  let one : (presheaf true).sect point := ⟨1, fun hn => (hn (Set.mem_singleton _)).elim,
    fun _ hf => Bool.noConfusion (Set.mem_singleton_iff.mp hf)⟩
  have he : ep one = ep 0 := by
    apply Subtype.ext
    funext x
    exact hA _ _
  have hn : (1 : ℤ) = 0 := congrArg Subtype.val (ep.injective he)
  exact (by decide : (1 : ℤ) ≠ 0) hn

end
end Counterexample359947

open Counterexample359947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359947.main) := by
  intro h
  let _ : TopologicalSpace Bool := topology
  exact not_locally_constant (h Bool (presheaf true) (presheaf false) subsheaf constant_presheaf)
