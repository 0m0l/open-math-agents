import OMAStatements.S_mo_212470

open OMA.S_mo_212470

theorem mo212470_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (f' : E → E →L[ℝ] ℝ)
    (s : Set E) (hs : IsCompact s) (hne : s.Nonempty) (m M Λ : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlow : ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) + m * ‖y - x‖ ^ 2 ≤ f y)
    (hup : ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + f' x (y - x) + M * ‖y - x‖ ^ 2)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ Λ * ‖x - y‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset E) (hF : F.Nonempty),
      (∃ K : NNReal, LipschitzWith K (fun p => F.sup' hF (fun a => f a + f' a (p - a)))) ∧
      (∀ p ∈ s, f p - ε ≤ F.sup' hF (fun a => f a + f' a (p - a)) ∧
        F.sup' hF (fun a => f a + f' a (p - a)) ≤ f p) ∧
      (∀ p : E, ∀ L : E →L[ℝ] ℝ, HasFDerivAt (fun p => F.sup' hF (fun a => f a + f' a (p - a))) L p →
        ∃ a ∈ F, L = f' a ∧ (p ∈ s → ‖f' a - f' p‖ ≤ ε)) := by
  set ε' : ℝ := min ε (ε ^ 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  set c : ℝ := M + Λ ^ 2 * M / m + 1 with hc
  have hcpos : 0 < c := by
    have : 0 ≤ Λ ^ 2 * M / m := by positivity
    linarith
  set δ : ℝ := min 1 (ε' / c) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : δ * c ≤ ε' := by
    have : δ ≤ ε' / c := min_le_right _ _
    rwa [le_div_iff₀ hcpos] at this
  have hδ2 : δ ^ 2 * c ≤ ε' := by
    have : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  obtain ⟨t, hts, htfin, hcover⟩ := hs.finite_cover_balls hδpos
  set F : Finset E := htfin.toFinset with hFdef
  have hFmem : ∀ a, a ∈ F ↔ a ∈ t := fun a => by simp [hFdef]
  have hFs : ∀ a ∈ F, a ∈ s := fun a ha => hts ((hFmem a).1 ha)
  have hFne : F.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    have := hcover hp
    simp only [Set.mem_iUnion] at this
    obtain ⟨a, ha, _⟩ := this
    exact ⟨a, (hFmem a).2 ha⟩
  have hkey : ∀ p ∈ s, f p - M * δ ^ 2 ≤ F.sup' hFne (fun a => f a + f' a (p - a)) := by
    intro p hp
    have := hcover hp
    simp only [Set.mem_iUnion] at this
    obtain ⟨a, ha, hpa⟩ := this
    have hd : ‖p - a‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hpa
    have h1 := hup a (hts ha) p hp
    have h2 : ‖p - a‖ ^ 2 ≤ δ ^ 2 := by
      have := norm_nonneg (p - a)
      nlinarith
    have h3 : M * ‖p - a‖ ^ 2 ≤ M * δ ^ 2 := mul_le_mul_of_nonneg_left h2 hM
    have h6 := Finset.le_sup' (fun a => f a + f' a (p - a)) ((hFmem a).2 ha)
    linarith
  have hMδ : M * δ ^ 2 ≤ ε' := by
    have : M * δ ^ 2 ≤ δ ^ 2 * c := by
      have : 0 ≤ Λ ^ 2 * M / m := by positivity
      nlinarith [sq_nonneg δ]
    linarith
  have h5 : ε' ≤ ε := min_le_left _ _
  refine ⟨F, hFne, ?_, ?_, ?_⟩
  · refine ⟨F.sup (fun a => ‖f' a‖₊), ?_⟩
    apply LipschitzWith.of_le_add_mul
    intro p q
    apply Finset.sup'_le
    intro a ha
    have h1 : f a + f' a (p - a) = (f a + f' a (q - a)) + f' a (p - q) := by
      rw [← sub_add_sub_cancel p q a, map_add]; ring
    have h2 : f' a (p - q) ≤ ((F.sup (fun a => ‖f' a‖₊) : NNReal) : ℝ) * dist p q := by
      calc f' a (p - q) ≤ ‖f' a (p - q)‖ := Real.le_norm_self _
        _ ≤ ‖f' a‖ * ‖p - q‖ := (f' a).le_opNorm _
        _ ≤ ((F.sup (fun a => ‖f' a‖₊) : NNReal) : ℝ) * dist p q := by
          rw [dist_eq_norm]
          apply mul_le_mul _ le_rfl (norm_nonneg _) (NNReal.coe_nonneg _)
          have := Finset.le_sup (f := fun a => ‖f' a‖₊) ha
          exact_mod_cast this
    have h3 : f a + f' a (q - a) ≤ F.sup' hFne (fun a => f a + f' a (q - a)) :=
      Finset.le_sup' (fun a => f a + f' a (q - a)) ha
    linarith
  · intro p hp
    have hup' : ∀ a ∈ F, f a + f' a (p - a) ≤ f p := by
      intro a ha
      have := hlow a (hFs a ha) p hp
      nlinarith [sq_nonneg ‖p - a‖]
    have hlow' : f p - ε ≤ F.sup' hFne (fun a => f a + f' a (p - a)) := by
      have := hkey p hp
      linarith
    exact ⟨hlow', Finset.sup'_le _ _ hup'⟩
  · intro p L hL
    obtain ⟨a, haF, hva⟩ := Finset.exists_mem_eq_sup' hFne (fun a => f a + f' a (p - a))
    refine ⟨a, haF, ?_, ?_⟩
    · have hT : HasFDerivAt (fun q : E => f a + f' a (q - a)) (f' a) p := by
        have := (((f' a).hasFDerivAt (x := p)).sub_const (f' a a)).const_add (f a)
        have hfun : (fun q : E => f a + f' a (q - a)) = fun x => f a + (f' a x - f' a a) := by
          funext q; rw [map_sub]
        rw [hfun]; exact this
      have hmin : IsLocalMin (fun q => F.sup' hFne (fun b => f b + f' b (q - b)) -
          (f a + f' a (q - a))) p := by
        refine Filter.Eventually.of_forall (fun q => ?_)
        have h1 := Finset.le_sup' (fun b => f b + f' b (q - b)) haF
        dsimp only
        linarith
      have := hmin.hasFDerivAt_eq_zero (hL.sub hT)
      exact sub_eq_zero.1 this
    · intro hp
      have hv := hkey p hp
      have hlo := hlow a (hFs a haF) p hp
      have h1 : m * ‖p - a‖ ^ 2 ≤ M * δ ^ 2 := by linarith
      have h2 : (Λ * ‖p - a‖) ^ 2 ≤ ε ^ 2 := by
        have h3 : (Λ * ‖p - a‖) ^ 2 ≤ Λ ^ 2 * M * δ ^ 2 / m := by
          rw [le_div_iff₀ hm]
          nlinarith [sq_nonneg Λ, mul_le_mul_of_nonneg_left h1 (sq_nonneg Λ)]
        have h4 : Λ ^ 2 * M * δ ^ 2 / m ≤ δ ^ 2 * c := by
          have : Λ ^ 2 * M * δ ^ 2 / m = δ ^ 2 * (Λ ^ 2 * M / m) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
          rw [hc]; linarith
        have h6 : ε' ≤ ε ^ 2 := min_le_right _ _
        linarith
      have h7 : Λ * ‖p - a‖ ≤ ε := by
        by_contra hcon
        push Not at hcon
        nlinarith
      calc ‖f' a - f' p‖ ≤ Λ * ‖a - p‖ := hlip a (hFs a haF) p hp
        _ = Λ * ‖p - a‖ := by rw [norm_sub_rev]
        _ ≤ ε := h7


theorem mo212470_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E → ℝ)
    (hu : ContDiff ℝ 2 u) (s : Set E) (hs : Convex ℝ s) (K : NNReal)
    (hK : LipschitzOnWith K (fderiv ℝ u) s) :
    ∀ x ∈ s, ∀ y ∈ s, |u y - u x - fderiv ℝ u x (y - x)| ≤ K * ‖y - x‖ ^ 2 := by
  intro x hx y hy
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  set S : Set E := s ∩ Metric.closedBall x ‖y - x‖ with hS
  have hSc : Convex ℝ S := hs.inter (convex_closedBall _ _)
  have hxS : x ∈ S := ⟨hx, by simp⟩
  have hyS : y ∈ S := ⟨hy, by simp [dist_eq_norm, norm_sub_rev]⟩
  have key := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => u z - fderiv ℝ u x z) (f' := fun z => fderiv ℝ u z - fderiv ℝ u x)
    (C := K * ‖y - x‖) ?_ ?_ hxS hyS
  · have e : (u y - fderiv ℝ u x y) - (u x - fderiv ℝ u x x) = u y - u x - fderiv ℝ u x (y - x) := by
      rw [map_sub]; ring
    rw [e, Real.norm_eq_abs] at key
    calc _ ≤ _ := key
      _ = _ := by ring
  · intro z _
    exact (((hd z).hasFDerivAt).sub (fderiv ℝ u x).hasFDerivAt).hasFDerivWithinAt
  · intro z hz
    have h1 := hK.dist_le_mul z hz.1 x hx
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := by
      have := hz.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    calc ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ K * ‖z - x‖ := h1
      _ ≤ K * ‖y - x‖ := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)


theorem mo212470_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) (x : E) :
    HasFDerivAt (fun z : E => C * ‖z‖ ^ 2) (C • (2 • innerSL ℝ x)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul C

theorem mo212470_sq_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) (x y : E) :
    C * ‖y‖ ^ 2 = C * ‖x‖ ^ 2 + (C • (2 • innerSL ℝ x)) (y - x) + C * ‖y - x‖ ^ 2 := by
  have h : ‖y‖ ^ 2 = ‖x + (y - x)‖ ^ 2 := by rw [add_sub_cancel]
  rw [h, norm_add_sq_real]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul]
  push_cast
  ring

theorem mo212470_sq_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ)
    (hC : 0 ≤ C) (x y : E) :
    ‖(C • (2 • innerSL ℝ x)) - (C • (2 • innerSL ℝ y))‖ ≤ 2 * C * ‖x - y‖ := by
  have : (C • (2 • innerSL ℝ x)) - (C • (2 • innerSL ℝ y)) = (2 * C) • innerSL ℝ (x - y) := by
    ext z
    simp
    ring
  rw [this, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem mo212470_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v1 v2 : E → ℝ} {p : E}
    (h1 : DifferentiableAt ℝ v1 p) (h2 : DifferentiableAt ℝ v2 p) :
    fderiv ℝ (fun p => v1 p - v2 p) p = fderiv ℝ v1 p - fderiv ℝ v2 p := by
  have h : HasFDerivAt (fun p => v1 p - v2 p) (fderiv ℝ v1 p - fderiv ℝ v2 p) p :=
    h1.hasFDerivAt.sub h2.hasFDerivAt
  exact h.fderiv

theorem OMA.solution : type_of% @OMA.S_mo_212470.main := by
  classical
  intro u hu Ω hΩ ε hε
  obtain ⟨R0, hR0⟩ := hΩ.subset_closedBall 0
  set s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (max R0 0) with hs
  have hΩs : Ω ⊆ s := hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hscomp : IsCompact s := isCompact_closedBall _ _
  have hsconv : Convex ℝ s := convex_closedBall _ _
  have hsne : s.Nonempty := ⟨0, by simp [hs]⟩
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := hdu.contDiffOn.exists_lipschitzOnWith (s := s) one_ne_zero hsconv hscomp
  have hKt := mo212470_taylor u hu s hsconv K hK
  set Kr : ℝ := (K : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := NNReal.coe_nonneg _
  set C : ℝ := Kr + 1 with hC
  have hC0 : 0 < C := by linarith
  set q' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x => C • (2 • innerSL ℝ x) with hq'
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨F1, hF1, ⟨K1, hK1⟩, hb1, hd1⟩ := mo212470_net
    (fun x => u x + C * ‖x‖ ^ 2) (fun x => fderiv ℝ u x + q' x)
    s hscomp hsne 1 (2 * Kr + 1) (Kr + 2 * C)
    one_pos (by linarith)
    (by
      intro x hx y hy
      have h1 := hKt x hx y hy
      have h2 := mo212470_sq_id C x y
      have h3 := (abs_le.1 h1).1
      simp only [add_apply]
      rw [hq']
      nlinarith)
    (by
      intro x hx y hy
      have h1 := hKt x hx y hy
      have h2 := mo212470_sq_id C x y
      have h3 := (abs_le.1 h1).2
      simp only [add_apply]
      rw [hq']
      nlinarith)
    (by
      intro x hx y hy
      have h1 := hK.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 := mo212470_sq_lip C hC0.le x y
      have h3 : (fun x => fderiv ℝ u x + q' x) x - (fun x => fderiv ℝ u x + q' x) y =
          (fderiv ℝ u x - fderiv ℝ u y) + (q' x - q' y) := by
        simp only; abel
      rw [h3]
      calc _ ≤ ‖fderiv ℝ u x - fderiv ℝ u y‖ + ‖q' x - q' y‖ := norm_add_le _ _
        _ ≤ _ := by rw [hq']; nlinarith)
    (ε / 2) hε2
  obtain ⟨F2, hF2, ⟨K2, hK2⟩, hb2, hd2⟩ := mo212470_net
    (fun x => C * ‖x‖ ^ 2) q' s hscomp hsne C C (2 * C)
    hC0 hC0.le
    (by intro x hx y hy; have := mo212470_sq_id C x y; rw [hq']; linarith)
    (by intro x hx y hy; have := mo212470_sq_id C x y; rw [hq']; linarith)
    (by intro x hx y hy; have := mo212470_sq_lip C hC0.le x y; rw [hq']; linarith)
    (ε / 2) hε2
  obtain ⟨v1, hv1⟩ : ∃ v1 : EuclideanSpace ℝ (Fin 2) → ℝ, v1 = fun p => F1.sup' hF1
      (fun a => (u a + C * ‖a‖ ^ 2) + (fderiv ℝ u a + q' a) (p - a)) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v2 : EuclideanSpace ℝ (Fin 2) → ℝ, v2 = fun p => F2.sup' hF2
      (fun a => C * ‖a‖ ^ 2 + q' a (p - a)) := ⟨_, rfl⟩
  rw [← hv1] at hK1 hd1
  rw [← hv2] at hK2 hd2
  have hb1' : ∀ p ∈ s, u p + C * ‖p‖ ^ 2 - ε / 2 ≤ v1 p ∧ v1 p ≤ u p + C * ‖p‖ ^ 2 := by
    intro p hp; rw [hv1]; exact hb1 p hp
  have hb2' : ∀ p ∈ s, C * ‖p‖ ^ 2 - ε / 2 ≤ v2 p ∧ v2 p ≤ C * ‖p‖ ^ 2 := by
    intro p hp; rw [hv2]; exact hb2 p hp
  refine ⟨fun p => v1 p - v2 p, ⟨K1 + K2, hK1.sub hK2⟩,
    ⟨(F1 ×ˢ F2).image (fun ab => (fderiv ℝ u ab.1 + q' ab.1) - q' ab.2), ?_⟩, ?_, ?_⟩
  · filter_upwards [hK1.ae_differentiableAt (μ := MeasureTheory.volume),
      hK2.ae_differentiableAt (μ := MeasureTheory.volume)] with p h1 h2
    obtain ⟨a, ha, hLa, -⟩ := hd1 p _ h1.hasFDerivAt
    obtain ⟨b, hb, hLb, -⟩ := hd2 p _ h2.hasFDerivAt
    refine ⟨h1.sub h2, ?_⟩
    rw [mo212470_fd h1 h2, hLa, hLb]
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩
  · intro p hp
    have hps := hΩs hp
    have e1 := hb1' p hps
    have e2 := hb2' p hps
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · filter_upwards [hK1.ae_differentiableAt (μ := MeasureTheory.volume),
      hK2.ae_differentiableAt (μ := MeasureTheory.volume)] with p h1 h2 hp
    have hps := hΩs hp
    obtain ⟨a, ha, hLa, hna⟩ := hd1 p _ h1.hasFDerivAt
    obtain ⟨b, hb, hLb, hnb⟩ := hd2 p _ h2.hasFDerivAt
    have na := hna hps
    have nb := hnb hps
    rw [mo212470_fd h1 h2, hLa, hLb]
    have e : (fderiv ℝ u a + q' a) - q' b - fderiv ℝ u p =
        ((fderiv ℝ u a + q' a) - (fderiv ℝ u p + q' p)) - (q' b - q' p) := by abel
    rw [e]
    calc _ ≤ ‖(fderiv ℝ u a + q' a) - (fderiv ℝ u p + q' p)‖ + ‖q' b - q' p‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add na nb
      _ = ε := by ring
