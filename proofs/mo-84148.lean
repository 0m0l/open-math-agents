import OMAStatements.S_mo_84148

/-!
For a matrix of polynomials over a field, a g-dimensional subspace in the
kernel of the specialization at z forces (X-z)^g to divide its determinant.
Extend a basis of the subspace to all columns, multiply by the resulting
constant change-of-basis matrix, and extract one linear factor from each
of the g selected columns in every determinant summand.

Replacing one row by the given vector preserves the original specialized
kernel. Equality of algebraic and geometric multiplicity makes the base-changed
determinant divide every row-replacement determinant by comparing all root
multiplicities in the algebraic closure. Divisibility descends to the original
field. The Cramer identity then supplies polynomial row coefficients there.
-/

namespace OMA.S_mo_84148
open Polynomial Matrix

private lemma basis_columns {K : Type*} [Field K] {n : ℕ} (U : Submodule K (Fin n → K)) :
    ∃ (B : Matrix (Fin n) (Fin n) K) (e : Fin (Module.finrank K U) ↪ Fin n),
      IsUnit B.det ∧ ∀ i, B.col (e i) ∈ U := by
  classical
  let v (i : Fin (Module.finrank K U)) := ((Module.finBasis K U i : U) : Fin n → K)
  have hv : LinearIndependent K v := (Module.finBasis K U).linearIndependent.map' U.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let T := hv.linearIndepOn_id.extend (Set.subset_univ _)
  let b₀ : Module.Basis T K (Fin n→K) := Module.Basis.extend hv.linearIndepOn_id
  let std := Pi.basisFun K (Fin n)
  let f := b₀.indexEquiv std
  let b := b₀.reindex f
  let j (i : Fin (Module.finrank K U)) : T :=
    ⟨v i,hv.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i,rfl⟩⟩
  let e : Fin (Module.finrank K U) ↪ Fin n :=
    ⟨fun i => f (j i), fun i k eq => hv.injective (show v i=v k from congrArg (fun t : T => t.val) (f.injective eq))⟩
  let B := std.toMatrix b
  let _ : Invertible B := Module.Basis.invertibleToMatrix std b
  refine ⟨B,e,(Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible _),?_⟩
  intro i
  have he : B.col (e i)=v i := by
    funext l
    change (b (f (j i))) l = v i l
    simp only [b,Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    exact congrFun (Module.Basis.extend_apply_self hv.linearIndepOn_id (j i)) l
  rw [he];exact (Module.finBasis K U i).property

/-- A specialized kernel of dimension g forces g powers of the linear factor in the determinant. -/
private lemma local_divisibility {K : Type*} [Field K] {n : ℕ} (H : Matrix (Fin n) (Fin n) K[X])
    (z : K) (U : Submodule K (Fin n → K))
    (hu : ∀ v ∈ U, (H.map (evalRingHom z)).mulVec v=0) :
    (X-C z)^Module.finrank K U ∣ H.det := by
  classical
  obtain ⟨B,e,hB,he⟩ := basis_columns U
  let P := B.map Polynomial.C
  let S := Finset.univ.map e
  have hs : S.card=Module.finrank K U := by simp [S]
  have eval_entry (i j : Fin n) : ((H*P) i j).eval z=((H.map (evalRingHom z)).mulVec (B.col j)) i := by
    simp [P,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.col,Polynomial.eval_finsetSum]
  have col_dvd (j : Fin n) (hj : j ∈ S) (i : Fin n) : X-C z ∣ (H*P) i j := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact dvd_iff_isRoot.mpr ((eval_entry ..).trans (congrFun (hu _ (he k)) i))
  have product (σ : Equiv.Perm (Fin n)) : (X-C z)^Module.finrank K U ∣ ∏ i, (H*P) (σ i) i := by
    have ww : (∏ i : Fin n, if i∈S then (X-C z : K[X]) else 1)=(X-C z)^Module.finrank K U := by
      simp [hs]
    rw [← ww]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    by_cases hi : i∈S
    · simpa only [if_pos hi] using col_dvd i hi (σ i)
    · simp [hi]
  have det_dvd : (X-C z)^Module.finrank K U ∣ (H*P).det := by
    rw [Matrix.det_apply'];apply Finset.dvd_sum;intro σ _;exact dvd_mul_of_dvd_right (product σ) _
  have hP : IsUnit P.det := by
    change IsUnit (Polynomial.C.mapMatrix B).det
    rw [← Polynomial.C.map_det]
    exact hB.map _
  rw [Matrix.det_mul] at det_dvd
  exact (associated_mul_unit_left H.det P.det hP).dvd_iff_dvd_right.mp det_dvd

end OMA.S_mo_84148
namespace OMA.S_mo_84148
open Polynomial Matrix

private lemma cramer_membership {K : Type*} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K[X])
    (r : Fin n → K[X]) (hg : G.det≠0) (h : ∀ i, G.det ∣ (G.updateRow i r).det) :
    ∃ b : Fin n → K[X], b ᵥ* G = r := by
  have div (i : Fin n) : G.det ∣ Matrix.cramer G.transpose r i := by
    rw [Matrix.cramer_transpose_apply];exact h i
  choose b hb using div
  have e : G.transpose.mulVec (G.det • b)=G.det • r := by
    rw [show G.det • b = Matrix.cramer G.transpose r from (funext hb).symm]
    simpa only [Matrix.det_transpose] using Matrix.mulVec_cramer G.transpose r
  rw [Matrix.mulVec_smul,Matrix.mulVec_transpose] at e
  exact ⟨b,funext fun i => mul_left_cancel₀ hg (congrFun e i)⟩

end OMA.S_mo_84148
open OMA.S_mo_84148 Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_84148.main := by
  classical
  intro K _ _ n G r hdet hgeom hann
  apply cramer_membership G r hdet
  intro i
  let L := AlgebraicClosure K
  let f : K[X] →+* L[X] := Polynomial.mapRingHom (algebraMap K L)
  let H := f.mapMatrix (G.updateRow i r)
  let D := extendPoly G.det
  have hd : D≠0 := Polynomial.map_ne_zero hdet
  apply (Polynomial.map_dvd_map' (algebraMap K L)).mp
  change D ∣ f (G.updateRow i r).det
  rw [f.map_det]
  change D ∣ H.det
  by_cases hzH : H.det=0
  · rw [hzH];exact dvd_zero _
  apply (IsAlgClosed.dvd_iff_roots_le_roots hd hzH).mpr
  rw [Multiset.le_iff_count]
  intro z
  rw [Polynomial.count_roots,Polynomial.count_roots]
  by_cases hz : D.IsRoot z
  · rw [show D.rootMultiplicity z = _ from hgeom z hz,Polynomial.le_rootMultiplicity_iff hzH]
    apply local_divisibility
    intro v hv
    have evalH : H.map (evalRingHom z) =
        (specialized G z).updateRow i (fun j => (extendPoly (r j)).eval z) := by
      ext j k
      change (extendPoly (G.updateRow i r j k)).eval z = (specialized G z).updateRow i _ j k
      by_cases hj : j=i
      · subst j;rw [Matrix.updateRow_self,Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hj,Matrix.updateRow_ne hj];rfl
    rw [evalH]
    funext j
    by_cases hj : j=i
    · subst j
      simpa only [Matrix.mulVec,Matrix.updateRow_self,Pi.zero_apply] using hann z hz v hv
    · simpa only [Matrix.mulVec,Matrix.updateRow_ne hj,Pi.zero_apply] using
        congrFun (show (specialized G z).mulVec v=0 from hv) j
  · rw [Polynomial.rootMultiplicity_eq_zero hz];exact Nat.zero_le _
