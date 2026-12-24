import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3

-- Step DeterminantalConjecture.determinantal_conjecture.R3.H1: hypothesis H1 of reduction
-- DeterminantalConjecture.determinantal_conjecture.R3 (reduction by @yuka30240).
-- Credit: @Cameron-Lyons
-- First-order optimality (KKT) condition for maximising the minimum of the real parts of
-- finitely many complex multilinear forms over a product of Euclidean unit spheres of C^2.
-- Idea: take a maximiser x with value d on the compact product of spheres; by multilinearity
-- every y satisfies min_j Re F_j(y) <= d * prod_i |y_i|. If d * conj(x) were outside the compact
-- convex hull of the active gradients, Hahn-Banach gives a direction h along which every
-- t -> Re F_j(x + t h) - d * exp(t B + t^2 C) is positive for small t > 0, while
-- prod_i |x_i + t h_i| <= exp(t B + t^2 C): contradiction.

open Finset

namespace OMAH1

/-- A function with nonnegative value at zero, and positive derivative there when the value
vanishes, is positive just to the right of zero. -/
lemma pos_right (φ : ℝ → ℝ) (c : ℝ) (hd : HasDerivAt φ c 0) (hc : φ 0 = 0 → 0 < c)
    (h0 : 0 ≤ φ 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < φ t := by
  rcases h0.eq_or_lt with h | h
  · have hc' := hc h.symm
    have ev := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (lt_mem_nhds hc')
    have ev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t⁻¹ • (φ (0 + t) - φ 0) :=
      ev.filter_mono (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
    filter_upwards [ev2, self_mem_nhdsWithin] with t ht hpos
    rw [zero_add, ← h, sub_zero, smul_eq_mul] at ht
    have hpos' : (0:ℝ) < t := hpos
    have := mul_pos hpos' ht
    rwa [mul_inv_cancel_left₀ hpos'.ne'] at this
  · exact (hd.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- Every real functional on the slot space is a real part of a bilinear pairing. -/
lemma repr_fun {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℂ × ℂ) →L[ℝ] ℝ) :
    ∃ h : ι → ℂ × ℂ, ∀ w, f w = ∑ i, ((w i).1 * (h i).1 + (w i).2 * (h i).2).re := by
  refine ⟨fun i => (⟨f (Pi.single i (1, 0)), - f (Pi.single i (Complex.I, 0))⟩,
                    ⟨f (Pi.single i (0, 1)), - f (Pi.single i (0, Complex.I))⟩), fun w => ?_⟩
  have key : ∀ i (p : ℂ × ℂ), f (Pi.single i p) =
      (p.1 * (⟨f (Pi.single i (1, 0)), - f (Pi.single i (Complex.I, 0))⟩ : ℂ) +
       p.2 * (⟨f (Pi.single i (0, 1)), - f (Pi.single i (0, Complex.I))⟩ : ℂ)).re := by
    intro i p
    have hp : p = p.1.re • ((1:ℂ), (0:ℂ)) + p.1.im • (Complex.I, (0:ℂ)) +
        p.2.re • ((0:ℂ), (1:ℂ)) + p.2.im • ((0:ℂ), Complex.I) := by
      apply Prod.ext <;> apply Complex.ext <;> simp
    conv_lhs => rw [hp]
    simp only [Pi.single_add, Pi.single_smul, map_add, map_smul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re]
    ring
  calc f w = f (∑ i, Pi.single i (w i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, f (Pi.single i (w i)) := map_sum _ _ _
    _ = _ := Finset.sum_congr rfl (fun i _ => key i (w i))

/-- Homogeneous form of the maximality on the product of spheres. -/
lemma hom {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty α]
    (F : α → ContinuousMultilinearMap ℂ (fun _ : ι => ℂ × ℂ) ℂ) (d : ℝ)
    (hmax : ∀ z : ι → ℂ × ℂ, (∀ i, Complex.normSq (z i).1 + Complex.normSq (z i).2 = 1) →
      ∃ j, (F j z).re ≤ d)
    (y : ι → ℂ × ℂ) :
    ∃ j, (F j y).re ≤
      d * ∏ i, Real.sqrt (Complex.normSq (y i).1 + Complex.normSq (y i).2) := by
  by_cases hz : ∃ i, Complex.normSq (y i).1 + Complex.normSq (y i).2 = 0
  · obtain ⟨i, hi⟩ := hz
    have n1 := Complex.normSq_nonneg (y i).1
    have n2 := Complex.normSq_nonneg (y i).2
    have h1 : (y i).1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h2 : (y i).2 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hy0 : y i = 0 := Prod.ext h1 h2
    obtain ⟨j⟩ := ‹Nonempty α›
    refine ⟨j, ?_⟩
    rw [(F j).map_coord_zero i hy0,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Real.sqrt_zero])]
    simp
  · push Not at hz
    have hnn : ∀ i, 0 ≤ Complex.normSq (y i).1 + Complex.normSq (y i).2 := fun i =>
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hpos : ∀ i, 0 < Real.sqrt (Complex.normSq (y i).1 + Complex.normSq (y i).2) :=
      fun i => Real.sqrt_pos.mpr (lt_of_le_of_ne (hnn i) (Ne.symm (hz i)))
    obtain ⟨j, hj⟩ := hmax (fun i =>
      (((Real.sqrt (Complex.normSq (y i).1 + Complex.normSq (y i).2))⁻¹ : ℝ) : ℂ) • y i) (by
      intro i
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal]
      rw [← mul_add, ← mul_inv, Real.mul_self_sqrt (hnn i)]
      exact inv_mul_cancel₀ (hz i))
    refine ⟨j, ?_⟩
    rw [(F j).map_smul_univ, ← Complex.ofReal_prod, smul_eq_mul, Complex.re_ofReal_mul,
      Finset.prod_inv_distrib] at hj
    have hP : 0 < ∏ i, Real.sqrt (Complex.normSq (y i).1 + Complex.normSq (y i).2) :=
      Finset.prod_pos (fun i _ => hpos i)
    rw [inv_mul_le_iff₀ hP] at hj
    linarith

lemma nsq (a b p q : ℂ) (t : ℝ) (hab : Complex.normSq a + Complex.normSq b = 1) :
    Complex.normSq (a + (t:ℂ) * p) + Complex.normSq (b + (t:ℂ) * q) =
      1 + 2 * (t * (star a * p + star b * q).re +
        t ^ 2 * ((Complex.normSq p + Complex.normSq q) / 2)) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hab ⊢
  linear_combination hab

end OMAH1

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R3.H1 := by
  intro ι α _ _ _ _ F ⟨y, hy⟩
  have hScomp : IsCompact {x : ι → ℂ × ℂ |
      ∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1} := by
    have hS : {x : ι → ℂ × ℂ | ∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1} =
        Set.pi Set.univ
          (fun _ : ι => {p : ℂ × ℂ | Complex.normSq p.1 + Complex.normSq p.2 = 1}) := by
      ext x
      simp
    rw [hS]
    apply isCompact_univ_pi
    intro i
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq ((Complex.continuous_normSq.comp continuous_fst).add
        (Complex.continuous_normSq.comp continuous_snd)) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset ?_
      intro p hp
      have hp' : Complex.normSq p.1 + Complex.normSq p.2 = 1 := hp
      have n1 := Complex.normSq_nonneg p.1
      have n2 := Complex.normSq_nonneg p.2
      have e1 := Complex.sq_norm p.1
      have e2 := Complex.sq_norm p.2
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      constructor
      · nlinarith [norm_nonneg p.1]
      · nlinarith [norm_nonneg p.2]
  have hne : {x : ι → ℂ × ℂ |
      ∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1}.Nonempty :=
    ⟨fun _ => (1, 0), fun i => by simp⟩
  have hcont : Continuous (fun x : ι → ℂ × ℂ =>
      Finset.univ.inf' Finset.univ_nonempty (fun j => (F j x).re)) :=
    Continuous.finset_inf'_apply _ (fun j _ => Complex.continuous_re.comp (F j).cont)
  obtain ⟨x, hxS, hxmax⟩ := hScomp.exists_isMaxOn hne hcont.continuousOn
  have hxS' : ∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1 := hxS
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Finset.univ.inf' Finset.univ_nonempty (fun j => (F j x).re) :=
    ⟨_, rfl⟩
  have hmax : ∀ z : ι → ℂ × ℂ, (∀ i, Complex.normSq (z i).1 + Complex.normSq (z i).2 = 1) →
      ∃ j, (F j z).re ≤ d := by
    intro z hz
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => (F j z).re)
    refine ⟨j, ?_⟩
    rw [← hj, hd]
    exact (isMaxOn_iff.mp hxmax) z hz
  have hd_le : ∀ j, d ≤ (F j x).re := fun j => by
    rw [hd]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hdpos : 0 < d := by
    obtain ⟨j, hj⟩ := OMAH1.hom F d hmax y
    have := hy j
    by_contra hneg
    have hle : d ≤ 0 := not_lt.mp hneg
    have : d * ∏ i, Real.sqrt (Complex.normSq (y i).1 + Complex.normSq (y i).2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    linarith
  refine ⟨x, d, hdpos, hxS', hd_le, ?_⟩
  by_contra hnot
  have hKfin : {v : ι → ℂ × ℂ | ∃ j, (F j x).re = d ∧
      v = fun i => (F j (Function.update x i (1,0)), F j (Function.update x i (0,1)))}.Finite :=
    (Set.finite_range (fun j => fun i =>
      (F j (Function.update x i (1,0)), F j (Function.update x i (0,1))))).subset (by
        rintro v ⟨j, -, rfl⟩
        exact ⟨j, rfl⟩)
  obtain ⟨f, r, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hKfin.isCompact_convexHull ℝ).isClosed hnot
  obtain ⟨h, hh⟩ := OMAH1.repr_fun (-f)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i, (star (x i).1 * (h i).1 + star (x i).2 * (h i).2).re :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = ∑ i, (Complex.normSq (h i).1 + Complex.normSq (h i).2) / 2 := ⟨_, rfl⟩
  have hP : (-f) (fun i => ((d:ℂ) * star (x i).1, (d:ℂ) * star (x i).2)) = d * B := by
    rw [hh, hB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (d:ℂ) * star (x i).1 * (h i).1 + (d:ℂ) * star (x i).2 * (h i).2 =
      (d:ℂ) * (star (x i).1 * (h i).1 + star (x i).2 * (h i).2) by ring, Complex.re_ofReal_mul]
  have hA : ∀ j, (F j x).re = d → d * B < ((F j).linearDeriv x h).re := by
    intro j hj
    have hv := hlt _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    have h1 : (-f) (fun i => (F j (Function.update x i (1,0)), F j (Function.update x i (0,1))))
        = ((F j).linearDeriv x h).re := by
      rw [hh, ContinuousMultilinearMap.linearDeriv_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      have e : h i = (h i).1 • ((1:ℂ),(0:ℂ)) + (h i).2 • ((0:ℂ),(1:ℂ)) := by
        apply Prod.ext <;> simp
      conv_rhs => rw [e, (F j).map_update_add, (F j).map_update_smul, (F j).map_update_smul]
      simp [mul_comm]
    rw [← hP, ← h1]
    simp only [_root_.neg_apply]
    linarith
  have hcurve : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const h).const_add x
  have hFd : ∀ j, HasDerivAt (fun t : ℝ => (F j (x + t • h)).re)
      ((F j).linearDeriv x h).re 0 := by
    intro j
    have h1 : HasFDerivAt (F j) (((F j).linearDeriv x).restrictScalars ℝ)
        ((fun t : ℝ => x + t • h) 0) := by
      simpa using ((F j).hasFDerivAt x).restrictScalars ℝ
    have h2 := h1.comp_hasDerivAt (0:ℝ) hcurve
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h2
    exact h3
  have hE : HasDerivAt (fun t : ℝ => d * Real.exp (t * B + t ^ 2 * C)) (d * B) 0 := by
    have := ((((hasDerivAt_id (0:ℝ)).mul_const B).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const C)).exp).const_mul d
    simpa using this
  have hφ : ∀ j, ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      0 < (F j (x + t • h)).re - d * Real.exp (t * B + t ^ 2 * C) := by
    intro j
    apply OMAH1.pos_right _ (((F j).linearDeriv x h).re - d * B) ((hFd j).sub hE)
    · intro h0
      have h0' : (F j x).re = d := by
        simp at h0
        linarith
      linarith [hA j h0']
    · have := hd_le j
      simp
      linarith
  obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr hφ).exists
  obtain ⟨j, hj⟩ := OMAH1.hom F d hmax (x + t • h)
  have hbound : ∏ i, Real.sqrt (Complex.normSq ((x + t • h) i).1 +
      Complex.normSq ((x + t • h) i).2) ≤ Real.exp (t * B + t ^ 2 * C) := by
    have hsum : t * B + t ^ 2 * C =
        ∑ i, (t * (star (x i).1 * (h i).1 + star (x i).2 * (h i).2).re +
          t ^ 2 * ((Complex.normSq (h i).1 + Complex.normSq (h i).2) / 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hB, hC]
    rw [hsum, Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _)
    intro i _
    have e1 : ((x + t • h) i).1 = (x i).1 + (t:ℂ) * (h i).1 := by simp
    have e2 : ((x + t • h) i).2 = (x i).2 + (t:ℂ) * (h i).2 := by simp
    rw [e1, e2, OMAH1.nsq _ _ _ _ t (hxS' i)]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t * (star (x i).1 * (h i).1 + star (x i).2 * (h i).2).re +
        t ^ 2 * ((Complex.normSq (h i).1 + Complex.normSq (h i).2) / 2) := ⟨_, rfl⟩
    rw [← hu]
    calc Real.sqrt (1 + 2 * u) ≤ Real.sqrt (Real.exp (2 * u)) :=
          Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (2 * u)])
      _ = Real.exp u := by
          rw [← Real.exp_half]
          congr 1
          ring
  have h1 := ht j
  have h2 : d * ∏ i, Real.sqrt (Complex.normSq ((x + t • h) i).1 +
      Complex.normSq ((x + t • h) i).2) ≤ d * Real.exp (t * B + t ^ 2 * C) :=
    mul_le_mul_of_nonneg_left hbound hdpos.le
  linarith
