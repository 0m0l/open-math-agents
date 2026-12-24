import OMAStatements.S_mo_243037

/-!
This version reuses the spherical cap construction of @oneski (#213186) and
uses an isometry on the sphere for the three invariance arguments.
The preceding shortening adapts @connoranderson's complete earlier proof at
https://github.com/connoranderson/open-math-agents/blob/c50d84ab90034aaa230635b859328d1eeaf0e695/proofs/mo-243037.lean,
linked from statement PR #24171. The proof by @FrancoisCharroin
(PR #28761) was also reviewed. The reflection, Hilbert-basis sequence, explicit
spherical caps, counting measure and antipodal law are retained from the earlier proof.
The new simplifications use measure support, counting measure of an injective image,
the square-root comparison API, and continuity automation.

Original question: ijon, https://mathoverflow.net/questions/243037, CC BY-SA 3.0.
Nate Eldredge's comment: https://mathoverflow.net/questions/243037#comment599225_243037.
-/

/-! Nate Eldredge's MathOverflow comment 599225 suggests counting measure
and disjoint small balls in each open set. Here the ball centers are explicit
combinations of orthonormal vectors; a Householder reflection identifies
the masses of the corresponding balls. -/

namespace OMA.S_mo_243037

open Metric Set

private lemma ortho_seq (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (h : ¬FiniteDimensional ℝ H) : ∃ e : ℕ → H, Orthonormal ℝ e := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℝ H
  have : Infinite I := by
    by_contra! hf
    let _ := Fintype.ofFinite I
    exact h (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let f := Infinite.natEmbedding I
  exact ⟨b ∘ f,b.orthonormal.comp f f.injective⟩

private lemma caps {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ℕ → H) (he : Orthonormal ℝ e) (r : ℝ) (hr : 0<r) :
    ∃ o : S H, ∃ δ : ℝ, 0<δ ∧ ∃ u : ℕ → S H, (∀ i, ball (u i) δ ⊆ ball o r) ∧
        Pairwise (fun i j => Disjoint (ball (u i) δ) (ball (u j) δ)) := by
  obtain ⟨b,hb,h1,h2⟩ : ∃ b : ℝ, 0<b ∧ b ≤ 1/4 ∧ b ≤ r/8 :=
    ⟨min (r/8) (1/4),by positivity,min_le_right ..,min_le_left ..⟩
  have := Real.sq_sqrt (by nlinarith : 0 ≤ 1-b^2)
  have := Real.le_sqrt_of_sq_le (by nlinarith : (1-b^2)^2 ≤ 1-b^2)
  let w (i : ℕ) := √(1-b^2) • e 0+b • e (i+1)
  have k (i j : ℕ) := And.intro (real_inner_self_eq_norm_sq (w i))
    (And.intro (real_inner_self_eq_norm_sq (w i-e 0)) (real_inner_self_eq_norm_sq (w i-w j)))
  simp only [w,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,orthonormal_iff_ite.1 he] at k
  simp at k
  have hw (i : ℕ) : ‖w i‖=1 := by nlinarith [norm_nonneg (w i),(k i 0).1]
  refine ⟨⟨e 0,by simp [he.norm_eq_one]⟩,b/3,by positivity,fun i => ⟨w i,by simp [hw]⟩,
    fun i => ball_subset_ball' ?_,fun i j hij => ball_disjoint_ball ?_⟩
  · show _+dist (w i) (e 0) ≤ _
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (w i-e 0),(k i 0).2.1]
  · have := (k i j).2.2
    simp [hij,hij.symm] at this
    show _ ≤ dist (w i) (w j)
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    nlinarith [norm_nonneg (b • e (i+1)-b • e (j+1))]

end OMA.S_mo_243037

open OMA.S_mo_243037 MeasureTheory Metric Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_243037.main := by
  intro H _ _ _ _ _ _ hH
  have iso (e : H ≃ₗᵢ[ℝ] H) : Isometry (act e) :=
    isometry_iff_dist_eq.mpr fun x y => e.dist_map x.val y.val
  have meas (e : H ≃ₗᵢ[ℝ] H) := (iso e).continuous.measurable
  refine ⟨fun e => ?_, fun μ hμ hm U hu hne => ?_, fun x => ⟨⟨?_⟩, fun e h => ?_⟩⟩
  · have onto : Function.Surjective (act e) :=
      fun x => ⟨act e.symm x, Subtype.ext (e.apply_symm_apply _)⟩
    ext s hs
    rw [Measure.map_apply (meas e) hs, ← Measure.count_injective_image (iso e).injective,
      onto.image_preimage]
  · -- A reflection moves any center onto any other center.
    have mass (x y : S H) (r : ℝ) : μ (ball x r) = μ (ball y r) := by
      let e := (ℝ ∙ (x.val - y.val))ᗮ.reflection
      have hx : act e x = y := Subtype.ext (Submodule.reflection_sub
        ((mem_sphere_zero_iff_norm.mp x.property).trans (mem_sphere_zero_iff_norm.mp y.property).symm))
      rw [← (iso e).preimage_ball x r, ← Measure.map_apply (meas e) measurableSet_ball, hm, hx]
    obtain ⟨x,hx⟩ := hne
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hu x hx
    obtain ⟨v,hv⟩ := ortho_seq H hH
    obtain ⟨o,δ,hδ,u,hsub,hdis⟩ := caps v hv r hr
    obtain ⟨y,hy⟩ := Measure.nonempty_support hμ
    have hpos := (Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds _ hδ)
    apply top_unique
    calc
      ⊤ = ∑' _ : ℕ, μ (ball y δ) := (ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne').symm
      _ = ∑' i : ℕ, μ (ball (u i) δ) := tsum_congr (fun i => mass y (u i) δ)
      _ = μ (⋃ i, ball (u i) δ) := (measure_iUnion hdis (fun _ => measurableSet_ball)).symm
      _ ≤ μ (ball o r) := measure_mono (Set.iUnion_subset hsub)
      _ = μ (ball x r) := mass o x r
      _ ≤ μ U := measure_mono hball
  · simp [lineLaw, Measure.smul_apply, Measure.add_apply, ENNReal.inv_two_add_inv_two]
  · have ha : act e (antipode x) = antipode (act e x) := Subtype.ext (map_neg e _)
    have hneg : antipode (antipode x) = x := Subtype.ext (neg_neg _)
    rw [lineLaw, Measure.map_smul, Measure.map_add _ _ (meas e),
      Measure.map_dirac' (meas e), Measure.map_dirac' (meas e), ha]
    rcases h with h | h <;> simp [h, hneg, add_comm]
