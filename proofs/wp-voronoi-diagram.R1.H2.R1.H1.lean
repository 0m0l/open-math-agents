import OMAReductions.R_wp_voronoi_diagram_R1_H2_R1
import Mathlib

-- Step wp-voronoi-diagram.R1.H2.R1.H1
-- Credit: @minimumnz

/-!
The integer span of the doubled coordinate basis has the closed unit cube
as its cell at zero. In one direction all squared coordinate distances
increase weakly. In the other direction it suffices to test twice each
signed coordinate vector. The scaling construction follows the parent
reduction's proof of lattice tiling.
-/

open Set

lemma coord_sq {x : ℝ} (h : |x| ≤ 1) (m : ℤ) : x^2 ≤ (x-2*(m:ℝ))^2 := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rcases lt_trichotomy m 0 with e|e|e
  · have a : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (m:ℝ) ≤ 0) (by linarith : (m:ℝ)-x ≤ 0)]
  · simp [e]
  · have a : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)) (by linarith : 0 ≤ (m:ℝ)-x)]

lemma cube_cell {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hb : ∀ i, b i = EuclideanSpace.single i (2 : ℝ)) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1} =
      {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x-l‖} := by
  ext x
  constructor
  · intro h l hl
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have coord : ∃ m : ℤ, l i = 2*(m:ℝ) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hl
      · rintro _ ⟨j,rfl⟩
        refine ⟨if i=j then 1 else 0,?_⟩
        by_cases e : i=j <;> simp [hb,EuclideanSpace.single,e]
      · exact ⟨0,by simp⟩
      · rintro u v _ _ ⟨m,hm⟩ ⟨n,hn⟩
        exact ⟨m+n,by simp [hm,hn];ring⟩
      · rintro n u _ ⟨m,hm⟩
        exact ⟨n*m,by simp [hm];ring⟩
    obtain ⟨m,eq⟩ := coord
    simpa [eq] using coord_sq (h i) m
  · intro h i
    have t : b i ∈ Submodule.span ℤ (range b) := Submodule.subset_span (mem_range_self i)
    have hi := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h _ t)
    have lo := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (h _ ((Submodule.span ℤ (range b)).neg_mem t))
    rw [norm_sub_sq_real] at hi lo
    simp [hb,inner_neg_right,EuclideanSpace.inner_single_right,EuclideanSpace.norm_single] at hi lo
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1_H2_R1.H1 := by
  intro d _ F h
  obtain ⟨A,hA⟩ := h
  let scaleTwo : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := {
    toFun := fun x => (2 : ℝ) • x
    invFun := fun x => (1 / 2 : ℝ) • x
    map_add' := fun x y => smul_add (2 : ℝ) x y
    map_smul' := fun r x => smul_comm (2 : ℝ) r x
    left_inv := fun x => by simp [smul_smul]
    right_inv := fun x => by simp [smul_smul] }
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map scaleTwo
  refine ⟨A.symm,b,?_⟩
  rw [hA,Set.image_image]
  simp only [AffineEquiv.symm_apply_apply,Set.image_id']
  apply cube_cell
  intro i
  change (2:ℝ) • ((EuclideanSpace.basisFun (Fin d) ℝ) i) = _
  rw [EuclideanSpace.basisFun_apply]
  ext j
  by_cases h : j=i <;> simp [EuclideanSpace.single,h]
