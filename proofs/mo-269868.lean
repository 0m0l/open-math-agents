import OMAStatements.S_mo_269868
import Mathlib

/-!
Pointwise multiplication preserves vanishing on a line. The Fourier image of this algebra
contains all derivatives perpendicular to that line. On any compact set one such derivative
agrees with an injective real-linear coordinate map, by cutting off a quadratic primitive.
-/

open OMA.S_mo_269868 SchwartzMap LineDeriv in
open scoped FourierTransform Topology ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  classical
  intro claim
  let e := Complex.orthonormalBasisOneI.repr
  let m := e 1
  let a := e Complex.I
  let A : Set SPlane := {f | ∀ x, inner ℝ x m = 0 → f x = 0}
  have hA : IsM1Subalgebra A := by
    refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro f hf g hg x hx
      change f x + g x = 0
      rw [hf x hx, hg x hx, add_zero]
    · intro c f hf x hx
      change c * f x = 0
      rw [hf x hx, mul_zero]
    · intro f hf g _ x hx
      change f x * g x = 0
      rw [hf x hx, zero_mul]
  have himg : SeparatesCompacts ((𝓕 : SPlane → SPlane) '' A) := by
    intro n K hc hd
    obtain ⟨r, hr, hball⟩ := (isCompact_iUnion hc).isBounded.subset_ball_lt 0 (0 : Plane)
    let cut : ContDiffBump (0 : Plane) := ⟨r, r+1, hr, by linarith⟩
    let L : Plane →L[ℝ] ℂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let P : Plane → ℂ := fun x => L x * L x
    let F : Plane → ℂ := fun x => cut x • P x
    have hcF : HasCompactSupport F := cut.hasCompactSupport.smul_right
    have hsF : ContDiff ℝ ∞ F := cut.contDiff.smul (L.contDiff.mul L.contDiff)
    let f : SPlane := hcF.toSchwartzMap hsF
    let g : SPlane := ∂_{m} f
    have hvan : 𝓕⁻ g ∈ A := by
      intro x hx
      dsimp only [g]
      rw [fourierInv_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply (by fun_prop), hx,
        zero_smul, smul_zero]
    refine ⟨g, ⟨𝓕⁻ g, hvan, FourierTransform.fourier_fourierInv_eq _⟩, ?_⟩
    have hLm : L m = 1 := e.symm_apply_apply _
    have hval (x : Plane) (hx : x ∈ ⋃ i, K i) : g x = L x + L x := by
      have heq : (⇑f : Plane → ℂ) =ᶠ[𝓝 x] P := by
        filter_upwards [cut.eventuallyEq_one_of_mem_ball (hball hx)] with y hy
        change cut y • P y = P y
        change cut y = 1 at hy
        rw [hy, one_smul]
      change fderiv ℝ (⇑f) x m = _
      rw [heq.fderiv_eq]
      have hD := (L.hasFDerivAt (x := x)).mul (L.hasFDerivAt (x := x))
      change fderiv ℝ (⇑L * ⇑L) x m = _
      rw [hD.fderiv]
      simp [hLm]
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rw [hval y (Set.mem_iUnion_of_mem j hy), hval x (Set.mem_iUnion_of_mem i hx)] at he
    have hxy : y = x := e.symm.injective (show L y = L x by linear_combination he / 2)
    exact Set.disjoint_left.mp (hd hij) hx (hxy ▸ hy)
  have hsep := (claim.1 A hA).mpr himg
  have ha : a ≠ 0 := by
    simp [a]
  let pts : Fin 2 → Plane := ![0, a]
  have hp : Pairwise (fun i j => Disjoint ({pts i} : Set Plane) {pts j}) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pts, Ne.symm ha]
  obtain ⟨f, hf, hd⟩ := hsep 2 (fun i => {pts i}) (fun _ => isCompact_singleton) hp
  have hz : f 0 = 0 := hf 0 (inner_zero_left _)
  have hperp : inner ℝ a m = 0 := by
    rw [show inner ℝ a m = inner ℝ Complex.I 1 from e.inner_map_map _ _]
    simp [real_inner_eq_re_inner ℂ]
  have hfa : f a = 0 := hf a hperp
  have hdis := hd (show (0 : Fin 2) ≠ 1 by decide)
  exact Set.disjoint_left.mp hdis (show 0 ∈ f '' {pts 0} from ⟨0, rfl, hz⟩)
    (show 0 ∈ f '' {pts 1} from ⟨a, rfl, hfa⟩)
