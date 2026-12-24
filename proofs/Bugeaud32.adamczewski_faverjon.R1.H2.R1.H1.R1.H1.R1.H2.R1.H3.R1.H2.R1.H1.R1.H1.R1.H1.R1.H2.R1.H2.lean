import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Subadditivity of transcendence degree. In each block, a maximal algebraically independent
subfamily makes every member of the block algebraic over the subalgebra it generates. The
union of these subfamilies generates a larger subalgebra, so every value is algebraic over it,
and the transcendence degree of all values is at most the size of the union. Each block
subfamily is independent inside the field of its block, so its size is at most the
transcendence degree of that block.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

open scoped Cardinal

private noncomputable abbrev K := algebraicClosure ℚ ℂ

/-- Transcendence degree bound from algebraic generators. -/
private theorem trdeg_le {k Ω η : Type} [Field k] [Field Ω] [Algebra k Ω] (v : η → Ω)
    (J : Set η) (h : ∀ j, IsAlgebraic (Algebra.adjoin k (v '' J)) (v j)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) ≤ #J := by
  let N := IntermediateField.adjoin k (Set.range v)
  let u : η → N := fun i => ⟨v i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hall : ∀ y ∈ N, IsAlgebraic (Algebra.adjoin k (v '' J)) y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
    | algebraMap x =>
      exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (v '' J)) x)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  have hmem : ∀ x ∈ Algebra.adjoin k (u '' J), (x : Ω) ∈ Algebra.adjoin k (v '' J) := by
    intro x hx
    have h1 : N.val x ∈ (Algebra.adjoin k (u '' J)).map N.val := ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.image_comp] at h1
    exact h1
  have hmem' : ∀ x ∈ Algebra.adjoin k (v '' J), ∃ y ∈ Algebra.adjoin k (u '' J),
      (y : Ω) = x := by
    intro x hx
    have h1 : x ∈ (Algebra.adjoin k (u '' J)).map N.val := by
      rw [AlgHom.map_adjoin, ← Set.image_comp]
      exact hx
    obtain ⟨y, hy, hxy⟩ := h1
    exact ⟨y, hy, hxy⟩
  let f : Algebra.adjoin k (u '' J) →+* Algebra.adjoin k (v '' J) :=
    { toFun := fun x => ⟨((x : N) : Ω), hmem x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := hmem' x hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (u '' J)) N := ⟨fun y =>
    IsAlgebraic.of_ringHom_of_comp_eq (S := Algebra.adjoin k (v '' J)) (B := Ω)
      f (N.val : N →+* Ω) (hall y y.2) hfs N.val.injective (by ext x; rfl)⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (u '' J)).trans Cardinal.mk_image_le

/-- A maximal algebraically independent subfamily of a finite family over a field, over
which every member of the family is algebraic. -/
private theorem exists_basis {F E : Type} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (φ : Fin m → E) :
    ∃ J : Set (Fin m), AlgebraicIndependent F (fun j : J => φ j) ∧
      ∀ j, IsAlgebraic (Algebra.adjoin F (φ '' J)) (φ j) := by
  have hne : ({J : Set (Fin m) | AlgebraicIndepOn F φ J}).Nonempty := by
    refine ⟨∅, ?_⟩
    exact algebraicIndependent_empty_type_iff.2 (algebraMap F E).injective
  obtain ⟨J, hJ⟩ := (Set.toFinite {J : Set (Fin m) | AlgebraicIndepOn F φ J}).exists_maximal hne
  refine ⟨J, hJ.prop, fun j => ?_⟩
  by_cases hj : j ∈ J
  · exact isAlgebraic_algebraMap
      (⟨φ j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin F (φ '' J))
  · by_contra hcon
    have h4 : AlgebraicIndepOn F φ (insert j J) :=
      (AlgebraicIndepOn.insert_iff hj).2 ⟨hJ.prop, hcon⟩
    exact hj (hJ.le_of_ge h4 (Set.subset_insert j J) (Set.mem_insert j J))

theorem main :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro ι _ m v
  choose J hJ halg using fun i => exists_basis (F := K) (v i)
  let V : (Σ i, Fin (m i)) → ℂ := fun p => v p.1 p.2
  let S : Set (Σ i, Fin (m i)) := {p | p.2 ∈ J p.1}
  have h1 : Algebra.trdeg K (IntermediateField.adjoin K (Set.range V)) ≤ #S := by
    refine trdeg_le V S fun p => ?_
    refine IsAlgebraic.tower_top_of_subalgebra_le ?_ (halg p.1 p.2)
    apply Algebra.adjoin_mono
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨p.1, j⟩, hj, rfl⟩
  have h2 : #S = Cardinal.sum (fun i => #(J i)) := by
    rw [← Cardinal.mk_sigma]
    exact Cardinal.mk_congr
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h3 : ∀ i, #(J i) ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range (v i))) := by
    intro i
    let M := IntermediateField.adjoin K (Set.range (v i))
    let u : J i → M := fun j => ⟨v i j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp M.val (hJ i)
    exact hu.cardinalMk_le_trdeg
  calc Algebra.trdeg K (IntermediateField.adjoin K (Set.range V)) ≤ #S := h1
    _ = Cardinal.sum (fun i => #(J i)) := h2
    _ ≤ _ := Cardinal.sum_le_sum _ _ h3

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2.main
