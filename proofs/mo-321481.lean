import OMAStatements.S_mo_321481
import Mathlib.Topology.Closure

open OMA.S_mo_321481

private lemma closure_interior_idemp {X : Type} [TopologicalSpace X] (S : Set X) :
    closure (interior (closure (interior S))) = closure (interior S) := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset isClosed_closure
  · exact closure_mono (interior_maximal subset_closure isOpen_interior)

private lemma regClosed_union {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B) :
    closure (interior (A ∪ B)) = A ∪ B := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (A ∪ B) := by
      rw [← hA, ← hB]
      exact isClosed_closure.union isClosed_closure
    exact closure_minimal interior_subset hclosed
  · refine Set.union_subset ?_ ?_
    · calc A = closure (interior A) := hA.symm
        _ ⊆ closure (interior (A ∪ B)) := closure_mono (interior_mono Set.subset_union_left)
    · calc B = closure (interior B) := hB.symm
        _ ⊆ closure (interior (A ∪ B)) := closure_mono (interior_mono Set.subset_union_right)

private lemma regClosed_compl {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : closure (interior A) = A) :
    closure (interior (closure (Aᶜ))) = closure (Aᶜ) := by
  have h1 : interior (closure (Aᶜ)) = Aᶜ := by
    rw [closure_compl, interior_compl, hA]
  rw [h1]

private lemma regClosed_inf_sup_le {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hB : closure (interior B) = B) (hC : closure (interior C) = C) :
    closure (interior (A ∩ (B ∪ C))) ⊆
      closure (interior (A ∩ B)) ∪ closure (interior (A ∩ C)) := by
  have hclosed : IsClosed (closure (interior (A ∩ B)) ∪ closure (interior (A ∩ C))) :=
    isClosed_closure.union isClosed_closure
  refine closure_minimal (fun x hx => ?_) hclosed
  by_contra hnot
  set U : Set X := (closure (interior (A ∩ B)) ∪ closure (interior (A ∩ C)))ᶜ
  set V : Set X := U ∩ interior (A ∩ (B ∪ C))
  have hVopen : IsOpen V := hclosed.isOpen_compl.inter isOpen_interior
  have hxV : x ∈ V := ⟨hnot, hx⟩
  have hVA : V ⊆ interior A :=
    Set.inter_subset_right.trans (interior_mono Set.inter_subset_left)
  have hVBC : V ⊆ B ∪ C :=
    Set.inter_subset_right.trans (interior_subset.trans Set.inter_subset_right)
  have hdisjB : Disjoint V (interior B) := by
    rw [Set.disjoint_left]
    intro y hyV hyB
    have hyAB : y ∈ interior (A ∩ B) := by
      rw [interior_inter]
      exact ⟨hVA hyV, hyB⟩
    exact hyV.1 (Or.inl (subset_closure hyAB))
  have hdisjC : Disjoint V (interior C) := by
    rw [Set.disjoint_left]
    intro y hyV hyC
    have hyAC : y ∈ interior (A ∩ C) := by
      rw [interior_inter]
      exact ⟨hVA hyV, hyC⟩
    exact hyV.1 (Or.inr (subset_closure hyAC))
  have hVB : Disjoint V B := by
    rw [← hB, Set.disjoint_left]
    intro y hyV hyCl
    obtain ⟨z, hzV, hzB⟩ := mem_closure_iff.mp hyCl V hVopen hyV
    exact Set.disjoint_left.mp hdisjB hzV hzB
  have hVC : Disjoint V C := by
    rw [← hC, Set.disjoint_left]
    intro y hyV hyCl
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hyCl V hVopen hyV
    exact Set.disjoint_left.mp hdisjC hzV hzC
  rcases hVBC hxV with hxB | hxC
  · exact Set.disjoint_left.mp hVB hxV hxB
  · exact Set.disjoint_left.mp hVC hxV hxC

theorem OMA.solution : type_of% @OMA.S_mo_321481.main := by
  intro X _
  let supOp : RegClosed X → RegClosed X → RegClosed X :=
    fun A B => Subtype.mk (A.1 ∪ B.1) (regClosed_union A.2 B.2)
  let infOp : RegClosed X → RegClosed X → RegClosed X :=
    fun A B => Subtype.mk (closure (interior (A.1 ∩ B.1))) (closure_interior_idemp (A.1 ∩ B.1))
  let complOp : RegClosed X → RegClosed X :=
    fun A => Subtype.mk (closure (A.1ᶜ)) (regClosed_compl A.2)
  let botEl : RegClosed X := Subtype.mk ∅ (by simp)
  let topEl : RegClosed X := Subtype.mk Set.univ (by simp)
  let leRel : RegClosed X → RegClosed X → Prop := fun A B => A.1 ⊆ B.1
  have hinf_le_left : ∀ A B : RegClosed X, (infOp A B).1 ⊆ A.1 := fun A B => by
    have hcl : IsClosed A.1 := A.2 ▸ isClosed_closure
    exact closure_minimal (interior_subset.trans Set.inter_subset_left) hcl
  have hinf_le_right : ∀ A B : RegClosed X, (infOp A B).1 ⊆ B.1 := fun A B => by
    have hcl : IsClosed B.1 := B.2 ▸ isClosed_closure
    exact closure_minimal (interior_subset.trans Set.inter_subset_right) hcl
  have hle_inf : ∀ A B C : RegClosed X, A.1 ⊆ B.1 → A.1 ⊆ C.1 → A.1 ⊆ (infOp B C).1 := by
    intro A B C hAB hAC
    calc A.1 = closure (interior A.1) := A.2.symm
      _ ⊆ closure (interior (B.1 ∩ C.1)) := closure_mono (interior_mono (Set.subset_inter hAB hAC))
  have hinf_compl : ∀ A : RegClosed X, (infOp A (complOp A)).1 = ∅ := by
    intro A
    have hinter : interior (A.1 ∩ closure (A.1ᶜ)) = ∅ := by
      rw [interior_inter]
      have h1 : interior (closure (A.1ᶜ)) = A.1ᶜ := by
        rw [closure_compl, interior_compl, A.2]
      rw [h1]
      exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ => hx2 (interior_subset hx1)
    simp only [infOp, complOp, hinter, closure_empty]
  have hsup_compl : ∀ A : RegClosed X, (supOp A (complOp A)).1 = Set.univ := by
    intro A
    simp only [supOp, complOp]
    exact Set.eq_univ_iff_forall.mpr fun x => by
      by_cases hx : x ∈ A.1
      · exact Or.inl hx
      · exact Or.inr (subset_closure hx)
  let inst : BooleanAlgebra (RegClosed X) :=
    { le := leRel
      le_refl := fun _ => Set.Subset.rfl
      le_trans := fun _ _ _ => Set.Subset.trans
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (Set.Subset.antisymm h1 h2)
      sup := supOp
      le_sup_left := fun _ _ => Set.subset_union_left
      le_sup_right := fun _ _ => Set.subset_union_right
      sup_le := fun _ _ _ => Set.union_subset
      inf := infOp
      inf_le_left := hinf_le_left
      inf_le_right := hinf_le_right
      le_inf := hle_inf
      le_sup_inf := fun A B C => by
        change (infOp (supOp A B) (supOp A C)).1 ⊆ (supOp A (infOp B C)).1
        have h1 : (infOp (supOp A B) (supOp A C)).1 ⊆
            (supOp (infOp (supOp A B) A) (infOp (supOp A B) C)).1 :=
          regClosed_inf_sup_le A.2 C.2
        have h2 : (infOp (supOp A B) A).1 ⊆ A.1 := hinf_le_right _ _
        have h3 : (infOp (supOp A B) C).1 ⊆ (supOp (infOp A C) (infOp B C)).1 := by
          have hcomm : (infOp (supOp A B) C).1 = (infOp C (supOp A B)).1 := by
            simp only [infOp, Set.inter_comm]
          rw [hcomm]
          refine (regClosed_inf_sup_le A.2 B.2).trans ?_
          simp only [supOp, infOp, Set.inter_comm]
          exact Set.Subset.rfl
        have h4 : (infOp A C).1 ⊆ A.1 := hinf_le_left _ _
        exact h1.trans (Set.union_subset (h2.trans Set.subset_union_left)
          (h3.trans (Set.union_subset (h4.trans Set.subset_union_left) Set.subset_union_right)))
      bot := botEl
      bot_le := fun _ => Set.empty_subset _
      top := topEl
      le_top := fun _ => Set.subset_univ _
      compl := complOp
      inf_compl_le_bot := fun A => by
        change (infOp A (complOp A)).1 ⊆ ∅
        rw [hinf_compl A]
      top_le_sup_compl := fun A => by
        change Set.univ ⊆ (supOp A (complOp A)).1
        rw [hsup_compl A]
      sdiff := fun A B => infOp A (complOp B)
      sdiff_eq := fun _ _ => rfl
      himp := fun A B => supOp B (complOp A)
      himp_eq := fun _ _ => rfl }
  exact ⟨inst, fun _ _ => Iff.rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
