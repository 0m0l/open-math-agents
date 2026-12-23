import OMAStatements.S_mo_325603
import Mathlib

open MeasureTheory OMA.S_mo_325603

private lemma cube {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) : x ∈ convexHull ℝ (Set.range (fun a : I → Bool => fun i => signValue (a i))) := by
  classical
  have e : Set.range (fun a : I → Bool => fun i => signValue (a i)) = Set.univ.pi (fun _ : I => ({-1,1} : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩ i -
      cases h : a i <;> simp [signValue]
      norm_num [signValue, signProducts] at *
      grind
    · intro h
      refine ⟨fun i => decide (z i = 1), funext fun i => ?_⟩
      have hi := h i (Set.mem_univ i)
      rcases hi with hi | hi <;> simp_all [signValue]
  rw [e, convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.mp (hx i)

private lemma outerMem {I J : Type} [Fintype I] [Fintype J] (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) : (fun p : I × J => x p.1 * y p.2) ∈ convexHull ℝ (signProducts I J) := by
  let S := convexHull ℝ (signProducts I J)
  have hs : Convex ℝ S := convex_convexHull ..
  apply convexHull_min (s := Set.range (fun a : I → Bool => fun i => signValue (a i))) (t := {z | (fun p : I × J => z p.1 * y p.2) ∈ S}) _ _ (cube x hx)
  · rintro _ ⟨a,rfl⟩
    apply convexHull_min (s := Set.range (fun b : J → Bool => fun j => signValue (b j))) (t := {z | (fun p : I × J => signValue (a p.1) * z p.2) ∈ S}) _ _ (cube y hy)
    · rintro _ ⟨b,rfl⟩
      exact subset_convexHull ℝ _ ⟨(a,b),rfl⟩
    · intro u hu v hv c d hc hd he
      change (fun p : I × J => signValue (a p.1) * (c • u + d • v) p.2) ∈ S
      convert hs hu hv hc hd he using 1 <;> funext p <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul] <;> ring
  · intro u hu v hv c d hc hd he
    change (fun p : I × J => (c • u + d • v) p.1 * y p.2) ∈ S
    convert hs hu hv hc hd he using 1 <;> funext p <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  classical
  intro I J _ _ C
  constructor
  · rintro ⟨Ω,m,μ,hμ,X,Y,hX,hY,bX,bY,hC⟩
    let F := fun w (p : I × J) => X p.1 w * Y p.2 w
    have hi : Integrable F μ := integrable_pi_iff.mpr fun p =>
      (integrable_const (1 : ℝ)).mono' ((hX p.1).mul (hY p.2)).aestronglyMeasurable
        (ae_of_all μ fun w => by
          simpa [F, Real.norm_eq_abs, abs_mul] using
            mul_le_mul (bX p.1 w) (bY p.2 w) (abs_nonneg _) zero_le_one)
    have he : C = ∫ w, F w ∂μ := by
      funext p
      rw [hC p.1 p.2]
      exact (ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I × J => ℝ) p) hi)
    rw [he]
    exact (convex_convexHull ℝ _).integral_mem
      (Set.Finite.isCompact_convexHull ℝ (Set.finite_range _)).isClosed
      (ae_of_all μ fun w => outerMem _ _ (fun i => bX i w) (fun j => bY j w)) hi
  · intro h
    obtain ⟨T,hT,w,z,hw,h1,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose a ha using hz
    letI : MeasurableSpace T := ⊤
    let μ : Measure T := ∑ t, ENNReal.ofReal (w t) • Measure.dirac t
    have hm : IsProbabilityMeasure μ := by
      constructor
      simp [μ, Measure.finsetSum_apply, ← ENNReal.ofReal_sum_of_nonneg (fun t _ => hw t), h1]
    refine ⟨T,⊤,μ,hm,fun i t => signValue ((a t).1 i),fun j t => signValue ((a t).2 j),fun _ => measurable_from_top,fun _ => measurable_from_top,?_,?_,?_⟩
    · intro i t
      cases e : (a t).1 i <;> norm_num [signValue, e]
    · intro j t
      cases e : (a t).2 j <;> norm_num [signValue, e]
    · intro i j
      change C (i,j) = ∫ t, _ ∂∑ t, ENNReal.ofReal (w t) • Measure.dirac t
      rw [integral_finsetSum_measure]
      · rw [← hs]
        simp [Finset.sum_apply, integral_smul_measure, ENNReal.toReal_ofReal (hw _), ← ha]
      · intro t _
        exact (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
