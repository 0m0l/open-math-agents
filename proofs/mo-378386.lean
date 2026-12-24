import OMAStatements.S_mo_378386
import Mathlib

open scoped ContDiff

namespace OMA.P378386
open OMA.S_mo_378386

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sm (f : smoothFunctions E) : ContDiff ℝ ∞ f.val := f.2

theorem diff (f : smoothFunctions E) : Differentiable ℝ f.val :=
  (contDiff_infty_iff_fderiv.mp (sm f)).1

theorem smooth_dir (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (u : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x u) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

noncomputable def Dop (u : E) : Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x u, smooth_dir f.val (sm f) u⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x u = fderiv ℝ f.val x u + fderiv ℝ g.val x u
    rw [fderiv_add (diff f x) (diff g x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (c • f.val) x u = c • fderiv ℝ f.val x u
    rw [fderiv_const_smul (diff f x)]
    rfl

theorem Dop_apply (u : E) (f : smoothFunctions E) (x : E) :
    (Dop u f).val x = fderiv ℝ f.val x u := rfl

noncomputable def DL : E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun := Dop
  map_add' u w := by
    ext f x
    simp only [Dop_apply, LinearMap.add_apply, map_add]
    rfl
  map_smul' c u := by
    ext f x
    simp only [Dop_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]
    rfl

theorem fderiv_dir (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (u w x : E) :
    fderiv ℝ (fun y => fderiv ℝ g y w) x u = fderiv ℝ (fderiv ℝ g) x u w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp)) x
  rw [fderiv_clm_apply h1 (differentiableAt_const w)]
  simp

theorem Dop_comm (u w : E) : Dop u * Dop w = Dop w * Dop u := by
  ext f x
  simp only [Module.End.mul_apply, Dop_apply]
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x u = fderiv ℝ (fun y => fderiv ℝ f.val y u) x w
  rw [fderiv_dir _ (sm f), fderiv_dir _ (sm f)]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    simp; exact WithTop.coe_le_coe.mpr le_top
  exact (sm f).contDiffAt.isSymmSndFDerivAt h2 u w

end OMA.P378386

open OMA.P378386 OMA.S_mo_378386 in
theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F s hs
  let M : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) := (DL (E := E)).comp s
  have hcomm : ∀ a ∈ Set.range M, ∀ b ∈ Set.range M, a * b = b * a := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact Dop_comm _ _
  let A := Algebra.adjoin ℝ (Set.range M)
  letI : CommSemiring A := Algebra.adjoinCommSemiringOfComm ℝ hcomm
  let M' : (E ⧸ F) →ₗ[ℝ] A :=
    LinearMap.codRestrict (Subalgebra.toSubmodule A) M (fun v => Algebra.subset_adjoin ⟨v, rfl⟩)
  have hM' : ∀ v, ((SymmetricAlgebra.lift M' (SymmetricAlgebra.ι ℝ (E ⧸ F) v) : A) :
      Module.End ℝ (smoothFunctions E)) = M v := by
    intro v
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  refine ⟨A.val.comp (SymmetricAlgebra.lift M'), ?_, ?_⟩
  · intro v f x
    simp only [AlgHom.comp_apply, Subalgebra.coe_val]
    rw [hM' v]
    rfl
  · intro D' hD'
    apply AlgHom.ext
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | ι v =>
      simp only [AlgHom.comp_apply, Subalgebra.coe_val]
      rw [hM' v]
      ext f x
      rw [hD' v f x]
      rfl
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
