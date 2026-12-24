import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1
import Mathlib
 
-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Opposite
open scoped Simplicial BigOperators

noncomputable section

namespace OssermanBarLine

abbrev F := ModuleCat.of (ZMod 2) (ZMod 2)
abbrev H (d : ℕ) := (SSet.homologyFunctor (op F) d).leftOp

lemma add_self_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have e : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, e, zero_smul]

lemma neg_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zero x)

/-- The bar simplicial set of the additive group of order two, written as
vertex labels modulo common translation with the first label fixed at zero. -/
def bar : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id A := by
    ext v i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v i
    dsimp
    abel

def generator (d : ℕ) : bar _⦋d⦌ :=
  ⟨fun j => (j.val : ZMod 2), by simp⟩

lemma generator_succ_ne (d : ℕ) (i : Fin d) :
    (generator d).val i.castSucc ≠ (generator d).val i.succ := by
  change (i.val : ZMod 2) ≠ ((i.val + 1 : ℕ) : ZMod 2)
  simp

lemma eq_generator_of_adjacent (d : ℕ) (v : bar _⦋d⦌)
    (h : ∀ i : Fin d, v.val i.castSucc ≠ v.val i.succ) : v = generator d := by
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact v.property
  | succ i hi =>
    have hne := h i
    have hg := generator_succ_ne d i
    change v.val i.castSucc = (generator d).val i.castSucc at hi
    rw [hi] at hne
    exact (show ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z by decide) _ _ _ hne hg

lemma bar_degenerate_iff_adjacent (d : ℕ) (v : bar _⦋d + 1⦌) :
    v ∈ bar.degenerate (d + 1) ↔ ∃ i : Fin (d + 1), v.val i.castSucc = v.val i.succ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    change u.val (i.predAbove i.castSucc) - _ = u.val (i.predAbove i.succ) - _
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · rintro ⟨i, hi⟩
    refine ⟨i, bar.δ i.castSucc v, ?_⟩
    apply Subtype.ext
    funext j
    change (v.val (i.castSucc.succAbove (i.predAbove j)) - _) -
      (v.val (i.castSucc.succAbove (i.predAbove 0)) - _) = v.val j
    rw [sub_sub_sub_cancel_right]
    have h0 : v.val (i.castSucc.succAbove (i.predAbove 0)) = 0 := by
      by_cases hz : (0 : Fin (d + 2)) = i.castSucc
      · have hz' := congrArg (fun j => i.castSucc.succAbove (i.predAbove j)) hz
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hz'
        rw [hz', ← hi]
        exact (congrArg v.val hz.symm).trans v.property
      · rw [Fin.succAbove_predAbove hz]
        exact v.property
    rw [h0, sub_zero]
    by_cases h₁ : j = i.castSucc
    · subst j
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
    · rw [Fin.succAbove_predAbove h₁]

lemma generator_nondegenerate (d : ℕ) : generator d ∈ bar.nonDegenerate d := by
  cases d with
  | zero => simp
  | succ d =>
    by_contra h
    obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent d _).1
      ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h)
    exact generator_succ_ne _ i hi

lemma eq_generator_of_nondegenerate {d : ℕ} {v : bar _⦋d⦌} (h : v ∈ bar.nonDegenerate d) :
    v = generator d := by
  apply eq_generator_of_adjacent
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    intro i hi
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
      ((bar_degenerate_iff_adjacent d v).2 ⟨i, hi⟩) h

lemma generator_δ_val (d : ℕ) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (bar.δ i (generator (d + 1))).val j =
      ((i.succAbove j).val : ZMod 2) - ((i.succAbove 0).val : ZMod 2) := rfl

lemma generator_face_left (d : ℕ) : bar.δ 0 (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_zero_apply, Fin.succAbove_zero_apply]
  change ((j.val + 1 : ℕ) : ZMod 2) - 1 = (j.val : ZMod 2)
  simp

lemma generator_face_right (d : ℕ) :
    bar.δ (Fin.last (d + 1)) (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  change (j.val : ZMod 2) - 0 = _
  simp [generator]

lemma generator_face_inner (d : ℕ) (i : Fin (d + 2))
    (h0 : i ≠ 0) (hN : i ≠ Fin.last (d + 1)) :
    bar.δ i (generator (d + 1)) ∈ bar.degenerate d := by
  cases d with
  | zero => fin_cases i <;> contradiction
  | succ d =>
    let j : Fin (d + 1) := ⟨i.val - 1, by
      have hi : i.val < d + 2 := by
        have h := Fin.val_ne_of_ne hN
        simp at h
        omega
      omega⟩
    apply (bar_degenerate_iff_adjacent d _).2
    refine ⟨j, ?_⟩
    have hpos : 0 < i.val := Fin.pos_iff_ne_zero.2 h0
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    rw [generator_δ_val, generator_δ_val,
      Fin.succAbove_of_castSucc_lt i j.castSucc (by change j.val < i.val; omega),
      Fin.succAbove_of_le_castSucc i j.succ (by change i.val ≤ j.val + 1; omega)]
    change (j.val : ZMod 2) - _ = ((j.val + 1 + 1 : ℕ) : ZMod 2) - _
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, add_self_zero, add_zero]

abbrev barN := bar.normalizedChainComplex (op F)

lemma signedF2 {M N : (ModuleCat (ZMod 2))ᵒᵖ} (a : M ⟶ N) (j : ℕ) :
    (-1 : ℤ) ^ j • a = a := by
  have hneg : -a = a := by
    apply Quiver.Hom.unop_inj
    rw [unop_neg]
    apply ModuleCat.hom_ext
    ext x
    exact neg_self (a.unop x)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih, neg_one_zsmul, hneg]

lemma bar_d_zero (d : ℕ) : barN.d (d + 1) d = 0 := by
  apply SSet.normalizedChainComplex_hom_ext bar
  intro x hx
  rw [eq_generator_of_nondegenerate hx, comp_zero, SSet.ιNormalizedChainComplex_d]
  have hsub : ({0, Fin.last (d + 1)} : Finset (Fin (d + 2))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hi => by
    have h0 : i ≠ 0 := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hN : i ≠ Fin.last (d + 1) := fun h => hi (h ▸ Finset.mem_insert_of_mem (by simp))
    rw [SSet.ιNormalizedChainComplex_eq_zero bar _ (generator_face_inner d i h0 hN), smul_zero])]
  rw [Finset.sum_pair (by simp), generator_face_left, generator_face_right,
    signedF2, signedF2]
  apply Quiver.Hom.unop_inj
  rw [unop_add, unop_zero]
  apply ModuleCat.hom_ext
  ext y
  exact add_self_zero _

lemma bar_d_zero_all (i j : ℕ) : barN.d i j = 0 := by
  by_cases hj : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at hj
    subst i
    exact bar_d_zero j
  · exact barN.shape i j hj

def barProjection (d : ℕ) : barN.X d ⟶ op F :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).desc
    (Cofan.mk (op F) fun _ => 𝟙 (op F))

lemma bar_incl_projection (d : ℕ) (x : bar _⦋d⦌) (hx : x ∈ bar.nonDegenerate d) :
    bar.ιNormalizedChainComplex x ≫ barProjection d = 𝟙 _ :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).fac _ ⟨⟨x, hx⟩⟩

def barDegreeIso (d : ℕ) : barN.X d ≅ op F where
  hom := barProjection d
  inv := bar.ιNormalizedChainComplex (generator d)
  hom_inv_id := by
    apply SSet.normalizedChainComplex_hom_ext bar
    intro x hx
    rw [← Category.assoc, bar_incl_projection d x hx, Category.id_comp, Category.comp_id,
      eq_generator_of_nondegenerate hx]
  inv_hom_id := bar_incl_projection d _ (generator_nondegenerate d)

def barHLine (d : ℕ) : (H d).obj (op bar) ≅ F := by
  let S := barN.sc d
  have hS₁ : S.f = 0 := bar_d_zero_all _ _
  have hS₂ : S.g = 0 := bar_d_zero_all _ _
  let e : barN.homology d ≅ barN.X d :=
    (S.asIsoHomologyπ hS₁).symm ≪≫ S.cyclesIsoX₂ hS₂
  exact (((bar.homotopyEquivNormalizedChainComplex (op F)).toHomologyIso d) ≪≫
    e ≪≫ barDegreeIso d).symm.unop

end OssermanBarLine

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H2 := by
  intro d
  exact ⟨OssermanBarLine.barHLine d⟩
