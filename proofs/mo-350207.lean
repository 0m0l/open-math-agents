import OMAStatements.S_mo_350207

open OMA.S_mo_350207
open ContinuousLinearMap

namespace OMA.P_mo_350207

lemma closed_mem {A : Type} [CStarAlgebra A]
    (S : StarSubalgebra ℂ A) (hS : IsClosed (S : Set A))
    (a : A) (ht : star a * a ∈ S) (hat : a * (star a * a) ∈ S) :
    a ∈ S := by
  let t : A := star a * a
  have ht' : IsSelfAdjoint t := by simp [t]
  have hpos : ∀ x ∈ spectrum ℝ t, 0 ≤ x := spectrum_star_mul_self_nonneg
  change a ∈ (S : Set A)
  rw [← hS.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := ε ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f : ℝ → ℝ := fun x => (x + δ)⁻¹
  let g : ℝ → ℝ := fun x => δ / (x + δ)
  have hden : ∀ x ∈ spectrum ℝ t, x + δ ≠ 0 :=
    fun x hx => ne_of_gt (by linarith [hpos x hx])
  have hf : ContinuousOn f (spectrum ℝ t) := by
    exact (continuous_id.add continuous_const).continuousOn.inv₀ hden
  have hg : ContinuousOn g (spectrum ℝ t) := by
    exact continuousOn_const.div (continuous_id.add continuous_const).continuousOn hden
  have hid : ContinuousOn (fun x : ℝ => x) (spectrum ℝ t) := continuous_id.continuousOn
  let b := cfc f t
  letI : IsClosed (S : Set A) := hS
  have hb : b ∈ S := cfc_mem f ht
  refine ⟨a * t * b, S.mul_mem hat hb, ?_⟩
  rw [dist_eq_norm]
  have heq : 1 - t * b = cfc g t := by
    have htb : t * b = cfc (fun x => x * f x) t := by
      rw [cfc_mul _ _ t hid hf, cfc_id' ℝ t ht']
    rw [htb, ← cfc_const_one ℝ t,
      ← cfc_sub (fun _ : ℝ => 1) (fun x => x * f x) t continuousOn_const (hid.mul hf)]
    apply cfc_congr
    intro x hx
    dsimp [f, g]
    field_simp [hden x hx]
    <;> ring
  have herr : a - a * t * b = a * cfc g t := by
    rw [← heq]
    noncomm_ring
  have hstar : star (cfc g t) = cfc g t := by
    rw [← cfc_star]
    simp
  have hnorm : ‖a * cfc g t‖ * ‖a * cfc g t‖ ≤ δ := by
    rw [← CStarRing.norm_star_mul_self, star_mul, hstar]
    have he : cfc g t * star a * (a * cfc g t) =
        cfc (fun x => g x * x * g x) t := by
      rw [cfc_mul (fun x => g x * x) g t (hg.mul hid) hg,
        cfc_mul g (fun x : ℝ => x) t hg hid, cfc_id' ℝ t ht']
      dsimp [t]
      noncomm_ring
    rw [he]
    apply norm_cfc_le hδ.le
    intro x hx
    have hx0 := hpos x hx
    have hp : 0 < x + δ := by linarith
    have hg0 : 0 ≤ g x := by dsimp [g]; positivity
    have hg1 : g x ≤ 1 := by dsimp [g]; rw [div_le_iff₀ hp]; linarith
    have hgx : g x * x ≤ δ := by
      dsimp [g]
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      g x * x * g x ≤ δ * 1 := mul_le_mul hgx hg1 hg0 hδ.le
      _ = δ := mul_one _
  rw [herr]
  have hn := norm_nonneg (a * cfc g t)
  dsimp [δ] at hnorm
  nlinarith

end OMA.P_mo_350207

theorem OMA.solution : type_of% @OMA.S_mo_350207.main := by
  intro H K _ _ _ _ _ _ V I hVc hV hIV hI1 hI2 v hv i hi
  let s : Set (K →L[ℂ] K) := {a | ∃ x ∈ I, ∃ y ∈ I, a = x ∘L adjoint y}
  let S := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hs : ∀ x ∈ I, ∀ y ∈ I, x ∘L adjoint y ∈ S := by
    intro x hx y hy
    apply StarSubalgebra.le_topologicalClosure
    exact StarAlgebra.subset_adjoin ℂ s ⟨x, hx, y, hy, rfl⟩
  let a := v ∘L adjoint i
  change a ∈ S
  have hj : i ∘L adjoint v ∘L v ∈ I := hI1 i hi v hv v hv
  have ht : star a * a = (i ∘L adjoint v ∘L v) ∘L adjoint i := by
    simp only [a, star_eq_adjoint, adjoint_comp, adjoint_adjoint, mul_def, comp_assoc]
  apply OMA.P_mo_350207.closed_mem S (StarSubalgebra.isClosed_topologicalClosure _) a
  · rw [ht]
    exact hs _ hj _ hi
  · rw [ht]
    have hk := hI2 v hv i (hIV hi) (i ∘L adjoint v ∘L v) hj
    convert hs _ hk _ hi using 1
    simp only [a, mul_def, comp_assoc]
