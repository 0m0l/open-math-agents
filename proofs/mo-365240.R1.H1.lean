import OMAReductions.R_mo_365240_R1

-- Adapted from @bigdegenenergy’s finite_scalar_reconstruction in the landed parent reduction.
open ZeroAtInfty Filter Topology
open OMA.S_mo_365240 (IsLeftIdeal IsModularMaximalLeftIdeal IsPrimitiveIdeal IsModularIdeal)

open OMA.R_mo_365240_R1
open ZeroAtInftyContinuousMap
theorem OMA.solution : OMA.R_mo_365240_R1.H1 := by
  classical
  intro X _ _ _ _ A _ ⟨e⟩ I hI
  letI : Fintype X := Fintype.ofFinite X
  letI : DiscreteTopology X := discreteTopology_iff_forall_isClosed.mpr (fun s => s.toFinite.isClosed)
  let d (x : X) (a : A) : C₀(X, A) := ContinuousMap.liftZeroAtInfty
    ⟨fun y => if y = x then a else 0, continuous_of_discreteTopology⟩
  have hd (x y : X) (a : A) : d x a y = if y = x then a else 0 := rfl
  have hu (a : A) : e.symm 1 * a = a := by
    apply e.injective
    simp
  have hdI (x : X) (f : C₀(X, A)) (hf : f ∈ I) : d x (f x) ∈ I := by
    have he : d x (f x) = d x (e.symm 1) * f := by
      ext y
      rw [ZeroAtInftyContinuousMap.mul_apply, hd, hd]
      split_ifs with h
      · subst y; exact (hu _).symm
      · simp
    exact he ▸ I.mul_mem_left _ _ hf
  let Q (x : X) : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | d x a ∈ I}
    (by
      change d x 0 ∈ I
      have he : d x 0 = 0 := by ext y; simp [hd]
      rw [he]; exact I.zero_mem)
    (by
      intro a b ha hb
      change d x a ∈ I at ha
      change d x b ∈ I at hb
      change d x (a + b) ∈ I
      convert I.add_mem ha hb using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a ha
      change d x a ∈ I at ha
      change d x (-a) ∈ I
      convert I.neg_mem ha using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a b hb
      change d x b ∈ I at hb
      change d x (a * b) ∈ I
      convert I.mul_mem_left (d x a) _ hb using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a b ha
      change d x a ∈ I at ha
      change d x (a * b) ∈ I
      convert I.mul_mem_right (d x a) (d x b) ha using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
  have hQ (x : X) (a : A) : a ∈ Q x ↔ d x a ∈ I := TwoSidedIdeal.mem_mk' ..
  refine ⟨Q, ?_, ?_⟩
  · intro x
    have himage : (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)) = (Q x : Set A) := by
      ext a
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact (hQ x _).mpr (hdI x f hf)
      · intro ha
        exact ⟨d x a, (hQ x a).mp ha, by simp [hd]⟩
    have hc : IsClosed (Q x : Set A) := by
      have hcD : Continuous (d x) := by
        apply LipschitzWith.continuous (K := 1)
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        rw [← norm_toBCF_eq_norm]
        apply (BoundedContinuousFunction.norm_le (norm_nonneg (a - b))).mpr
        intro y
        change ‖d x a y - d x b y‖ ≤ ‖a - b‖
        by_cases h : y = x <;> simp [hd, h]
      convert hI.preimage hcD using 1
      ext a; exact hQ x a
    rw [himage, hc.closure_eq]
  · intro f
    refine ⟨fun hf x => (hQ x _).mpr (hdI x f hf), ?_⟩
    intro hf
    have he : (∑ x, d x (f x)) = f := by
      ext y
      let ev : C₀(X, A) →+ A := ⟨⟨fun g => g y, rfl⟩, fun _ _ => rfl⟩
      change ev (∑ x, d x (f x)) = f y
      rw [map_sum]
      change (∑ x, d x (f x) y) = f y
      simp [hd, eq_comm]
    rw [← he]
    exact sum_mem fun x _ => (hQ x _).mp (hf x)
