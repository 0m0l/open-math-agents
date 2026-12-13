import OMAStatements.S_mo_240046

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Mo240046Proof

abbrev R3 := Fin 3 → ℝ

private abbrev proj3 (j : Fin 3) : R3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j

private lemma nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  change ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

private noncomputable def pdS (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

private lemma pd_eq_pdS (i j : Fin 3) (u : R3 → R3) (x : R3) (hu : DifferentiableAt ℝ u x) :
    OMA.S_mo_240046.pd i j u x = pdS i (fun y => u y j) x := by
  dsimp only [OMA.S_mo_240046.pd, pdS]
  have h1 : HasFDerivAt (fun y => u y j) ((proj3 j).comp (fderiv ℝ u x)) x :=
    (proj3 j).hasFDerivAt.comp x hu.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma pdS_eq_deriv (i : Fin 3) (f : R3 → ℝ) (x : R3) (hf : DifferentiableAt ℝ f x) :
    pdS i f x = deriv (fun t : ℝ => f (Function.update x i (x i + t))) 0 := by
  dsimp only [pdS]
  have hupd : ∀ t : ℝ, Function.update x i (x i + t) = x + t • Pi.single i (1 : ℝ) := by
    intro t; ext k
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, Pi.single_eq_same]
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  simp_rw [hupd]
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
  have h0 : x + (0 : ℝ) • Pi.single i (1 : ℝ) = x := by simp
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ)))
      (fderiv ℝ f x (Pi.single i (1 : ℝ))) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      rw [h0]; exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

private lemma pdS_comm (i j : Fin 3) (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R3) :
    pdS i (pdS j f) x = pdS j (pdS i f) x := by
  have h2le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt.of_le h2le).isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by
      change ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))).differentiable (by simp)).differentiableAt
  have h1 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
  have h1' : fderiv ℝ (pdS j f) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := h1.fderiv
  have h2' : fderiv ℝ (pdS i f) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := h2.fderiv
  dsimp only [pdS]
  rw [h1', h2']
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma pdS_sub {f g : R3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pdS i (fun y => f y - g y) x = pdS i f x - pdS i g x := by
  dsimp only [pdS]
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma pdS_neg {f : R3 → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pdS i (fun y => -f y) x = -pdS i f x := by
  dsimp only [pdS]
  have h : HasFDerivAt (fun y => -f y) (-fderiv ℝ f x) x := hf.hasFDerivAt.neg
  rw [h.fderiv]
  rfl

private lemma pdS_mul {f g : R3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pdS i (fun y => f y * g y) x = pdS i f x * g x + f x * pdS i g x := by
  dsimp only [pdS]
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv]
  change f x * fderiv ℝ g x (Pi.single i 1) + g x * fderiv ℝ f x (Pi.single i 1) =
    fderiv ℝ f x (Pi.single i 1) * g x + f x * fderiv ℝ g x (Pi.single i 1)
  ring

private lemma contDiff_pd (i j : Fin 3) {u : R3 → R3} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (OMA.S_mo_240046.pd i j u) := by
  unfold OMA.S_mo_240046.pd
  have h1 : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (Pi.single i (1 : ℝ))) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ R3 (Pi.single i (1 : ℝ))).contDiff.comp h1
  simpa [Function.comp_def] using (proj3 j).contDiff.comp h2

private lemma contDiff_fieldCurl {u : R3 → R3} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (OMA.S_mo_240046.fieldCurl u) := by
  rw [contDiff_pi]
  intro k
  fin_cases k
  · exact (contDiff_pd 1 2 hu).sub (contDiff_pd 2 1 hu)
  · exact (contDiff_pd 2 0 hu).sub (contDiff_pd 0 2 hu)
  · exact (contDiff_pd 0 1 hu).sub (contDiff_pd 1 0 hu)

private lemma hasCompactSupport_fieldCurl {u : R3 → R3} (hsupp : HasCompactSupport u) :
    HasCompactSupport (OMA.S_mo_240046.fieldCurl u) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
  intro x hx
  by_contra hnot
  have hzero : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ u x = 0 := by
    rw [hzero.fderiv_eq]
    simp
  have hcurl : OMA.S_mo_240046.fieldCurl u x = 0 := by
    ext k; fin_cases k <;> simp [OMA.S_mo_240046.fieldCurl, OMA.S_mo_240046.pd, hfd]
  exact hx hcurl

private lemma div_fieldCurl {u : R3 → R3} (hu : ContDiff ℝ ∞ u) (x : R3) :
    OMA.S_mo_240046.pd 0 0 (OMA.S_mo_240046.fieldCurl u) x +
    OMA.S_mo_240046.pd 1 1 (OMA.S_mo_240046.fieldCurl u) x +
    OMA.S_mo_240046.pd 2 2 (OMA.S_mo_240046.fieldCurl u) x = 0 := by
  have hcu : Differentiable ℝ (OMA.S_mo_240046.fieldCurl u) :=
    (contDiff_fieldCurl hu).differentiable (by simp)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hu_comp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => u y j) := fun j => by
    simpa [Function.comp_def] using (proj3 j).contDiff.comp hu
  have hpd_eq : ∀ i j, OMA.S_mo_240046.pd i j u = pdS i (fun y => u y j) := fun i j =>
    funext fun y => pd_eq_pdS i j u y (hu_diff y)
  have hpd_diff : ∀ i j, DifferentiableAt ℝ (pdS i (fun y => u y j)) x := fun i j => by
    rw [← hpd_eq i j]
    exact ((contDiff_pd i j hu).differentiable (by simp)) x
  rw [pd_eq_pdS 0 0 _ x (hcu x), pd_eq_pdS 1 1 _ x (hcu x), pd_eq_pdS 2 2 _ x (hcu x)]
  have hc0 : (fun y => OMA.S_mo_240046.fieldCurl u y 0) =
      fun y => pdS 1 (fun z => u z 2) y - pdS 2 (fun z => u z 1) y := by
    ext y; simp [OMA.S_mo_240046.fieldCurl, hpd_eq]
  have hc1 : (fun y => OMA.S_mo_240046.fieldCurl u y 1) =
      fun y => pdS 2 (fun z => u z 0) y - pdS 0 (fun z => u z 2) y := by
    ext y; simp [OMA.S_mo_240046.fieldCurl, hpd_eq]
  have hc2 : (fun y => OMA.S_mo_240046.fieldCurl u y 2) =
      fun y => pdS 0 (fun z => u z 1) y - pdS 1 (fun z => u z 0) y := by
    ext y; simp [OMA.S_mo_240046.fieldCurl, hpd_eq]
  rw [hc0, hc1, hc2,
      pdS_sub (hpd_diff 1 2) (hpd_diff 2 1) 0,
      pdS_sub (hpd_diff 2 0) (hpd_diff 0 2) 1,
      pdS_sub (hpd_diff 0 1) (hpd_diff 1 0) 2]
  have h01 := pdS_comm 0 1 (fun z => u z 2) (hu_comp 2) x
  have h02 := pdS_comm 0 2 (fun z => u z 1) (hu_comp 1) x
  have h12 := pdS_comm 1 2 (fun z => u z 0) (hu_comp 0) x
  linarith

-- Parametric interval integral differentiation and smoothness
private lemma hasFDerivAt_param_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} {F : R3 → ℝ → E}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (x₀ : R3) :
    HasFDerivAt (fun x => ∫ t in a..b, F x t)
      (∫ t in a..b, fderiv ℝ (fun y => F y t) x₀) x₀ := by
  let F' : R3 → ℝ → R3 →L[ℝ] E := fun x t =>
    (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ)
  have hF'_eq : ∀ x t, HasFDerivAt (fun y => F y t) (F' x t) x := fun x t => by
    have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
      (hF.differentiable (by norm_num) (x, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : R3 => (y, t)) (ContinuousLinearMap.inl ℝ R3 ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact h1.comp x h2
  have hF'_fderiv : ∀ t, fderiv ℝ (fun y => F y t) x₀ = F' x₀ t := fun t =>
    (hF'_eq x₀ t).fderiv
  simp_rw [hF'_fderiv]
  have hF'_cont : Continuous (Function.uncurry F') := by
    have h1 : Continuous (fun p : R3 × ℝ => fderiv ℝ (Function.uncurry F) p) :=
      hF.continuous_fderiv (by norm_num)
    exact (ContinuousLinearMap.compL ℝ R3 (R3 × ℝ) E |>.flip
      (ContinuousLinearMap.inl ℝ R3 ℝ)).continuous.comp h1
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'_cont.continuousOn)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    exact hC (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩
  · refine Filter.Eventually.of_forall fun t _ x _ => hF'_eq x t

private lemma contDiff_param_intervalIntegral {a b : ℝ} :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : R3 → ℝ → E),
      ContDiff ℝ n (Function.uncurry F) →
      ContDiff ℝ n (fun x => ∫ t in a..b, F x t)
  | 0, E, _, _, _, F, hF => by
    rw [Nat.cast_zero, contDiff_zero] at hF ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
  | n + 1, E, _, _, _, F, hF => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_cast; omega)
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F x t) := fun x =>
      (hasFDerivAt_param_intervalIntegral hF1 x).differentiableAt
    refine ⟨hdiff, ?_, ?_⟩
    · simp
    · have hfd_eq : fderiv ℝ (fun x => ∫ t in a..b, F x t) =
          fun x => ∫ t in a..b,
            (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ) := by
        ext x v
        have h1 := (hasFDerivAt_param_intervalIntegral (a := a) (b := b) hF1 x).fderiv
        rw [h1]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        have h2 : HasFDerivAt (fun y => F y t)
            ((fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ)) x := by
          have ha : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
            (hF1.differentiable (by norm_num) (x, t)).hasFDerivAt
          exact ha.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
        exact h2.fderiv
      rw [hfd_eq]
      have hF'_cd : ContDiff ℝ n (Function.uncurry (fun x t =>
          (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ))) := by
        have h1 : ContDiff ℝ n (fderiv ℝ (Function.uncurry F)) :=
          hF.fderiv_right (by norm_cast)
        exact (ContinuousLinearMap.compL ℝ R3 (R3 × ℝ) E |>.flip
          (ContinuousLinearMap.inl ℝ R3 ℝ)).contDiff.comp h1
      exact contDiff_param_intervalIntegral n _ hF'_cd

private lemma contDiff_infty_param_intervalIntegral {a b : ℝ} {F : R3 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F x t) :=
  contDiff_infty.mpr fun n => contDiff_param_intervalIntegral n F (hF.of_le (nat_le_infty n))

private lemma pdS_param_intervalIntegral {a b : ℝ} {F : R3 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (i : Fin 3) (x : R3) :
    pdS i (fun y => ∫ t in a..b, F y t) x = ∫ t in a..b, pdS i (fun y => F y t) x := by
  dsimp only [pdS]
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (nat_le_infty 1)
  rw [(hasFDerivAt_param_intervalIntegral hF1 x).fderiv]
  have hint : IntervalIntegrable (fun t => fderiv ℝ (fun y => F y t) x) volume a b := by
    have hcont : Continuous (fun t =>
        (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ)) := by
      have h1 : Continuous (fderiv ℝ (Function.uncurry F)) :=
        hF1.continuous_fderiv (by norm_num)
      exact (ContinuousLinearMap.compL ℝ R3 (R3 × ℝ) ℝ |>.flip
        (ContinuousLinearMap.inl ℝ R3 ℝ)).continuous.comp (h1.comp (continuous_const.prodMk continuous_id))
    refine (hcont.intervalIntegrable a b).congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
      (hF1.differentiable (by norm_num) (x, t)).hasFDerivAt
    exact (h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))).fderiv.symm
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).intervalIntegral_comp_comm hint).symm

private lemma contDiff_infty_var_upper {a : ℝ} {G : R3 → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (k : Fin 3) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..(x k), G x t) := by
  have heq : (fun x => ∫ t in a..(x k), G x t) =
      fun x => (x k - a) * ∫ s in (0 : ℝ)..1, G x (a + s * (x k - a)) := by
    ext x
    by_cases hxk : x k - a = 0
    · have hxa : x k = a := by linarith
      simp [hxa]
    · have h2 : ∫ s in (0 : ℝ)..1, G x (a + s * (x k - a)) =
          (x k - a)⁻¹ * ∫ t in a..(x k), G x t := by
        have h3 : (fun s => G x (a + s * (x k - a))) =
            fun s => G x ((x k - a) * s + a) := by ext s; ring_nf
        rw [h3]
        have h4 := intervalIntegral.integral_comp_mul_add (f := fun t => G x t)
          (a := (0 : ℝ)) (b := 1) (c := x k - a) (d := a) hxk
        simpa [smul_eq_mul] using h4
      rw [h2, mul_inv_cancel_left₀ hxk]
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun x : R3 => x k - a) := (proj3 k).contDiff.sub contDiff_const
  have h2 : ContDiff ℝ ∞ (Function.uncurry (fun x s => G x (a + s * (x k - a)))) := by
    have hproj : ContDiff ℝ ∞ (fun p : R3 × ℝ => p.1 k - a) :=
      ((proj3 k).contDiff.comp contDiff_fst).sub contDiff_const
    exact hG.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.mul hproj)))
  exact h1.mul (contDiff_infty_param_intervalIntegral h2)

end Mo240046Proof

open Mo240046Proof in
theorem OMA.solution : type_of% @OMA.S_mo_240046.main := by
  ext u
  constructor
  · rintro ⟨hu_cd, hu_supp, hu_div⟩
    -- Find R > 0 such that supp(u) ⊆ [-R, R]^3
    obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R3)).mp hu_supp.isBounded
    let R : ℝ := max R0 0 + 1
    have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R0 0]
    have hu_zero : ∀ x : R3, (R ≤ |x 0| ∨ R ≤ |x 1| ∨ R ≤ |x 2|) → u x = 0 := by
      intro x hx
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : R3) R0 := hR0 (subset_tsupport u hne)
      have hle : ∀ i : Fin 3, |x i| ≤ R0 := fun i => by
        have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h1
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith
      rcases hx with h | h | h
      · linarith [hle 0, le_max_left R0 0]
      · linarith [hle 1, le_max_left R0 0]
      · linarith [hle 2, le_max_left R0 0]
    let upd2 : R3 → ℝ → R3 := fun x t => ![x 0, x 1, t]
    let upd0 : R3 → ℝ → R3 := fun x s => ![s, x 1, x 2]
    have hupd2_cd : ContDiff ℝ ∞ (Function.uncurry upd2) := by
      rw [contDiff_pi]; intro j; fin_cases j
      · exact (proj3 0).contDiff.comp contDiff_fst
      · exact (proj3 1).contDiff.comp contDiff_fst
      · exact contDiff_snd
    have hu_comp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => u y j) := fun j => by
      simpa [Function.comp_def] using (proj3 j).contDiff.comp hu_cd
    have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by simp)
    have hu_pd : ∀ i j x, OMA.S_mo_240046.pd i j u x = pdS i (fun y => u y j) x :=
      fun i j x => pd_eq_pdS i j u x (hu_diff x)
    -- Define B1, B2, g1, g2, h, chi, and A
    let B1 : R3 → ℝ := fun x => ∫ t in (-R)..(x 2), u (upd2 x t) 1
    let B2 : R3 → ℝ := fun x => -∫ t in (-R)..(x 2), u (upd2 x t) 0
    let g1 : R3 → ℝ := fun x => ∫ t in (-R)..R, u (upd2 x t) 1
    let g2 : R3 → ℝ := fun x => -∫ t in (-R)..R, u (upd2 x t) 0
    let h : R3 → ℝ := fun x => ∫ s in (-R)..(x 0), g1 (upd0 x s)
    let χ : ℝ → ℝ := fun z => Real.smoothTransition (z - R)
    let A : R3 → R3 := fun x =>
      ![B1 x - χ (x 2) * g1 x, B2 x - χ (x 2) * g2 x, -deriv χ (x 2) * h x]
    -- Smoothness of all pieces
    have hu1_upd2 : ContDiff ℝ ∞ (Function.uncurry (fun x t => u (upd2 x t) 1)) :=
      (hu_comp 1).comp hupd2_cd
    have hu0_upd2 : ContDiff ℝ ∞ (Function.uncurry (fun x t => u (upd2 x t) 0)) :=
      (hu_comp 0).comp hupd2_cd
    have hB1_cd : ContDiff ℝ ∞ B1 := contDiff_infty_var_upper hu1_upd2 2
    have hB2_cd : ContDiff ℝ ∞ B2 := (contDiff_infty_var_upper hu0_upd2 2).neg
    have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_infty_param_intervalIntegral hu1_upd2
    have hg2_cd : ContDiff ℝ ∞ g2 := (contDiff_infty_param_intervalIntegral hu0_upd2).neg
    have hupd0_cd : ContDiff ℝ ∞ (Function.uncurry upd0) := by
      rw [contDiff_pi]; intro j; fin_cases j
      · exact contDiff_snd
      · exact (proj3 1).contDiff.comp contDiff_fst
      · exact (proj3 2).contDiff.comp contDiff_fst
    have hg1_upd0 : ContDiff ℝ ∞ (Function.uncurry (fun x s => g1 (upd0 x s))) :=
      hg1_cd.comp hupd0_cd
    have hh_cd : ContDiff ℝ ∞ h := contDiff_infty_var_upper hg1_upd0 0
    have hχ_cd : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have hχ'_cd : ContDiff ℝ ∞ (deriv χ) := by
      have h1 : ContDiffOn ℝ ∞ (deriv χ) Set.univ := hχ_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)
      exact contDiffOn_univ.mp h1
    have hχc_cd : ContDiff ℝ ∞ (fun y : R3 => χ (y 2)) := hχ_cd.comp (proj3 2).contDiff
    have hχ'c_cd : ContDiff ℝ ∞ (fun y : R3 => -deriv χ (y 2)) :=
      (hχ'_cd.comp (proj3 2).contDiff).neg
    have hA_cd : ContDiff ℝ ∞ A := by
      rw [contDiff_pi]; intro j; fin_cases j
      · exact hB1_cd.sub (hχc_cd.mul hg1_cd)
      · exact hB2_cd.sub (hχc_cd.mul hg2_cd)
      · exact hχ'c_cd.mul hh_cd
    -- Key partial derivative identities for B1, B2, g1, g2, h
    have hpd_upd2_0 : ∀ j x t, pdS 0 (fun y => u (upd2 y t) j) x = pdS 0 (fun y => u y j) (upd2 x t) := by
      intro j x t
      have hdiff1 : DifferentiableAt ℝ (fun y => u (upd2 y t) j) x :=
        ((hu_comp j).comp (hupd2_cd.comp (contDiff_id.prodMk contDiff_const))).differentiable (by simp) x
      rw [pdS_eq_deriv 0 _ x hdiff1,
          pdS_eq_deriv 0 _ (upd2 x t) ((hu_comp j).differentiable (by simp) (upd2 x t))]
      congr 1; ext s; congr 1; ext k; fin_cases k <;> simp [upd2]
    have hpd_upd2_1 : ∀ j x t, pdS 1 (fun y => u (upd2 y t) j) x = pdS 1 (fun y => u y j) (upd2 x t) := by
      intro j x t
      have hdiff1 : DifferentiableAt ℝ (fun y => u (upd2 y t) j) x :=
        ((hu_comp j).comp (hupd2_cd.comp (contDiff_id.prodMk contDiff_const))).differentiable (by simp) x
      rw [pdS_eq_deriv 1 _ x hdiff1,
          pdS_eq_deriv 1 _ (upd2 x t) ((hu_comp j).differentiable (by simp) (upd2 x t))]
      congr 1; ext s; congr 1; ext k; fin_cases k <;> simp [upd2]
    have hB1_pd2 : ∀ x, pdS 2 B1 x = u x 1 := fun x => by
      rw [pdS_eq_deriv 2 B1 x (hB1_cd.differentiable (by simp) x)]
      have heq : (fun t : ℝ => B1 (Function.update x 2 (x 2 + t))) =
          fun t : ℝ => ∫ s in (-R)..(x 2 + t), u (upd2 x s) 1 := by
        ext t; dsimp only [B1, upd2]; simp
      rw [heq]
      have hftc : HasDerivAt (fun z : ℝ => ∫ s in (-R)..z, u (upd2 x s) 1) (u (upd2 x (x 2)) 1) (x 2 + 0) := by
        rw [add_zero]
        exact intervalIntegral.integral_hasDerivAt_right
          (((hu_comp 1).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          (((hu_comp 1).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).stronglyMeasurableAtFilter _ _)
          (((hu_comp 1).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt)
      have hcomp := hftc.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2))
      have hup : upd2 x (x 2) = x := by ext k; fin_cases k <;> simp [upd2]
      rw [hup] at hcomp
      simpa [Function.comp_def] using hcomp.deriv
    have hB2_pd2 : ∀ x, pdS 2 B2 x = -u x 0 := fun x => by
      rw [pdS_eq_deriv 2 B2 x (hB2_cd.differentiable (by simp) x)]
      have heq : (fun t : ℝ => B2 (Function.update x 2 (x 2 + t))) =
          fun t : ℝ => -∫ s in (-R)..(x 2 + t), u (upd2 x s) 0 := by
        ext t; dsimp only [B2, upd2]; simp
      rw [heq]
      have hftc : HasDerivAt (fun z : ℝ => ∫ s in (-R)..z, u (upd2 x s) 0) (u (upd2 x (x 2)) 0) (x 2 + 0) := by
        rw [add_zero]
        exact intervalIntegral.integral_hasDerivAt_right
          (((hu_comp 0).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          (((hu_comp 0).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).stronglyMeasurableAtFilter _ _)
          (((hu_comp 0).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt)
      have hcomp := (hftc.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2))).neg
      have hup : upd2 x (x 2) = x := by ext k; fin_cases k <;> simp [upd2]
      rw [hup] at hcomp
      simpa [Function.comp_def] using hcomp.deriv
    have hB1_pd1 : ∀ x, pdS 1 B1 x = ∫ t in (-R)..(x 2), pdS 1 (fun y => u y 1) (upd2 x t) := fun x => by
      let F : R3 → ℝ → ℝ := fun y t => u (upd2 y t) 1
      have h1 : pdS 1 B1 x = pdS 1 (fun y => ∫ t in (-R)..(x 2), F y t) x := by
        rw [pdS_eq_deriv 1 B1 x (hB1_cd.differentiable (by simp) x),
            pdS_eq_deriv 1 _ x ((contDiff_infty_param_intervalIntegral hu1_upd2).differentiable (by simp) x)]
        congr 1
      rw [h1, pdS_param_intervalIntegral hu1_upd2 1 x]
      exact intervalIntegral.integral_congr fun t _ => hpd_upd2_1 1 x t
    have hB2_pd0 : ∀ x, pdS 0 B2 x = -∫ t in (-R)..(x 2), pdS 0 (fun y => u y 0) (upd2 x t) := fun x => by
      let F : R3 → ℝ → ℝ := fun y t => u (upd2 y t) 0
      have h1 : pdS 0 B2 x = -pdS 0 (fun y => ∫ t in (-R)..(x 2), F y t) x := by
        rw [pdS_eq_deriv 0 B2 x (hB2_cd.differentiable (by simp) x),
            pdS_eq_deriv 0 _ x ((contDiff_infty_param_intervalIntegral hu0_upd2).differentiable (by simp) x)]
        have heq : (fun s : ℝ => B2 (Function.update x 0 (x 0 + s))) =
            fun s : ℝ => -(∫ t in (-R)..(x 2), F (Function.update x 0 (x 0 + s)) t) := by
          ext s; dsimp only [B2, F]; simp
        rw [heq, deriv.fun_neg]
      rw [h1, pdS_param_intervalIntegral hu0_upd2 0 x]
      congr 1; exact intervalIntegral.integral_congr fun t _ => hpd_upd2_0 0 x t
    have hB_curl2 : ∀ x, pdS 0 B2 x - pdS 1 B1 x = u x 2 := fun x => by
      rw [hB2_pd0 x, hB1_pd1 x]
      have hdiv_t : ∀ t, -(pdS 0 (fun y => u y 0) (upd2 x t) + pdS 1 (fun y => u y 1) (upd2 x t)) =
          pdS 2 (fun y => u y 2) (upd2 x t) := fun t => by
        have hd := hu_div (upd2 x t)
        rw [hu_pd 0 0, hu_pd 1 1, hu_pd 2 2] at hd; linarith
      have hint0 : IntervalIntegrable (fun t => pdS 0 (fun y => u y 0) (upd2 x t)) volume (-R) (x 2) := by
        have hc : Continuous (fun y => pdS 0 (fun z => u z 0) y) := by
          have : (fun y => pdS 0 (fun z => u z 0) y) = OMA.S_mo_240046.pd 0 0 u := by ext y; exact (hu_pd 0 0 y).symm
          rw [this]; exact (contDiff_pd 0 0 hu_cd).continuous
        exact (hc.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have hint1 : IntervalIntegrable (fun t => pdS 1 (fun y => u y 1) (upd2 x t)) volume (-R) (x 2) := by
        have hc : Continuous (fun y => pdS 1 (fun z => u z 1) y) := by
          have : (fun y => pdS 1 (fun z => u z 1) y) = OMA.S_mo_240046.pd 1 1 u := by ext y; exact (hu_pd 1 1 y).symm
          rw [this]; exact (contDiff_pd 1 1 hu_cd).continuous
        exact (hc.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have hcomb : -(∫ t in (-R)..(x 2), pdS 0 (fun y => u y 0) (upd2 x t)) -
          ∫ t in (-R)..(x 2), pdS 1 (fun y => u y 1) (upd2 x t) =
          ∫ t in (-R)..(x 2), pdS 2 (fun y => u y 2) (upd2 x t) := by
        have hstep1 : -(∫ t in (-R)..(x 2), pdS 0 (fun y => u y 0) (upd2 x t)) -
            ∫ t in (-R)..(x 2), pdS 1 (fun y => u y 1) (upd2 x t) =
            -(∫ t in (-R)..(x 2), (pdS 0 (fun y => u y 0) (upd2 x t) +
              pdS 1 (fun y => u y 1) (upd2 x t))) := by
          rw [intervalIntegral.integral_add hint0 hint1]; ring
        rw [hstep1, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => hdiv_t t
      rw [hcomb]
      have hderiv : ∀ t, HasDerivAt (fun s => u (upd2 x s) 2) (pdS 2 (fun y => u y 2) (upd2 x t)) t := by
        intro t
        have h1 : HasDerivAt (fun s => upd2 x s) (Pi.single 2 (1 : ℝ)) t := by
          have : (fun s => upd2 x s) = fun s => upd2 x t + (s - t) • Pi.single 2 (1 : ℝ) := by
            ext s k; fin_cases k <;> simp [upd2]
          rw [this]
          simpa using ((hasDerivAt_id t).sub_const t).smul_const (Pi.single 2 (1 : ℝ)) |>.const_add (upd2 x t)
        have h2 := ((hu_comp 2).differentiable (by simp) (upd2 x t)).hasFDerivAt.comp_hasDerivAt t h1
        exact h2
      have hint2 : IntervalIntegrable (fun t => pdS 2 (fun y => u y 2) (upd2 x t)) volume (-R) (x 2) := by
        have hc : Continuous (fun y => pdS 2 (fun z => u z 2) y) := by
          have : (fun y => pdS 2 (fun z => u z 2) y) = OMA.S_mo_240046.pd 2 2 u := by ext y; exact (hu_pd 2 2 y).symm
          rw [this]; exact (contDiff_pd 2 2 hu_cd).continuous
        exact (hc.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint2]
      have hlow : u (upd2 x (-R)) 2 = 0 := by
        have := hu_zero (upd2 x (-R)) (Or.inr (Or.inr (by simp [upd2, abs_of_pos hR_pos])))
        exact congr_fun this 2
      have hhi : upd2 x (x 2) = x := by ext k; fin_cases k <;> simp [upd2]
      rw [hlow, hhi, sub_zero]
    have hg_curl : ∀ x, pdS 0 g2 x - pdS 1 g1 x = 0 := fun x => by
      have hg2_pd0 : pdS 0 g2 x = -∫ t in (-R)..R, pdS 0 (fun y => u y 0) (upd2 x t) := by
        dsimp only [g2]
        rw [pdS_neg ((contDiff_infty_param_intervalIntegral hu0_upd2).differentiable (by simp) x) 0,
            pdS_param_intervalIntegral hu0_upd2 0 x]
        congr 1; exact intervalIntegral.integral_congr fun t _ => hpd_upd2_0 0 x t
      have hg1_pd1 : pdS 1 g1 x = ∫ t in (-R)..R, pdS 1 (fun y => u y 1) (upd2 x t) := by
        dsimp only [g1]
        rw [pdS_param_intervalIntegral hu1_upd2 1 x]
        exact intervalIntegral.integral_congr fun t _ => hpd_upd2_1 1 x t
      have hsame : pdS 0 B2 (upd2 x R) - pdS 1 B1 (upd2 x R) = pdS 0 g2 x - pdS 1 g1 x := by
        rw [hB2_pd0 (upd2 x R), hB1_pd1 (upd2 x R), hg2_pd0, hg1_pd1]
        have hupd_eq : ∀ t, upd2 (upd2 x R) t = upd2 x t := fun t => by ext k; fin_cases k <;> simp [upd2]
        have hval2 : upd2 x R 2 = R := rfl
        simp_rw [hupd_eq, hval2]
      rw [← hsame, hB_curl2 (upd2 x R)]
      have := hu_zero (upd2 x R) (Or.inr (Or.inr (by simp [upd2, abs_of_pos hR_pos])))
      exact congr_fun this 2
    have hg1_indep2 : ∀ x z, g1 (upd2 x z) = g1 x := fun x z => by
      dsimp only [g1, upd2]; rfl
    have hg2_indep2 : ∀ x z, g2 (upd2 x z) = g2 x := fun x z => by
      dsimp only [g2, upd2]; rfl
    have hg1_pd2 : ∀ x, pdS 2 g1 x = 0 := fun x => by
      rw [pdS_eq_deriv 2 g1 x (hg1_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => g1 (Function.update x 2 (x 2 + t))) = fun _ => g1 x := by
        ext t
        have hup : Function.update x 2 (x 2 + t) = upd2 x (x 2 + t) := by ext k; fin_cases k <;> simp [upd2]
        rw [hup, hg1_indep2]
      rw [this, deriv_const]
    have hg2_pd2 : ∀ x, pdS 2 g2 x = 0 := fun x => by
      rw [pdS_eq_deriv 2 g2 x (hg2_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => g2 (Function.update x 2 (x 2 + t))) = fun _ => g2 x := by
        ext t
        have hup : Function.update x 2 (x 2 + t) = upd2 x (x 2 + t) := by ext k; fin_cases k <;> simp [upd2]
        rw [hup, hg2_indep2]
      rw [this, deriv_const]
    have hh_pd0 : ∀ x, pdS 0 h x = g1 x := fun x => by
      rw [pdS_eq_deriv 0 h x (hh_cd.differentiable (by simp) x)]
      have heq : (fun t : ℝ => h (Function.update x 0 (x 0 + t))) =
          fun t : ℝ => ∫ s in (-R)..(x 0 + t), g1 (upd0 x s) := by
        ext t; dsimp only [h, upd0]; simp
      rw [heq]
      have hftc : HasDerivAt (fun z : ℝ => ∫ s in (-R)..z, g1 (upd0 x s)) (g1 (upd0 x (x 0))) (x 0 + 0) := by
        rw [add_zero]
        exact intervalIntegral.integral_hasDerivAt_right
          ((hg1_cd.continuous.comp (hupd0_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((hg1_cd.continuous.comp (hupd0_cd.continuous.comp (continuous_const.prodMk continuous_id))).stronglyMeasurableAtFilter _ _)
          ((hg1_cd.continuous.comp (hupd0_cd.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt)
      have hcomp := hftc.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0))
      have hup : upd0 x (x 0) = x := by ext k; fin_cases k <;> simp [upd0]
      rw [hup] at hcomp
      simpa [Function.comp_def] using hcomp.deriv
    have hh_pd1 : ∀ x, pdS 1 h x = g2 x := fun x => by
      have h1 : pdS 1 h x = pdS 1 (fun y => ∫ s in (-R)..(x 0), g1 (upd0 y s)) x := by
        rw [pdS_eq_deriv 1 h x (hh_cd.differentiable (by simp) x),
            pdS_eq_deriv 1 _ x ((contDiff_infty_param_intervalIntegral hg1_upd0).differentiable (by simp) x)]
        congr 1
      rw [h1, pdS_param_intervalIntegral hg1_upd0 1 x]
      have hpd_s : ∀ s, pdS 1 (fun y => g1 (upd0 y s)) x = pdS 0 g2 (upd0 x s) := fun s => by
        have hstep : pdS 1 (fun y => g1 (upd0 y s)) x = pdS 1 g1 (upd0 x s) := by
          have hdiff1 : DifferentiableAt ℝ (fun y => g1 (upd0 y s)) x :=
            (hg1_cd.comp (hupd0_cd.comp (contDiff_id.prodMk contDiff_const))).differentiable (by simp) x
          rw [pdS_eq_deriv 1 _ x hdiff1,
              pdS_eq_deriv 1 _ (upd0 x s) (hg1_cd.differentiable (by simp) (upd0 x s))]
          congr 1
        rw [hstep]; linarith [hg_curl (upd0 x s)]
      rw [intervalIntegral.integral_congr fun s _ => hpd_s s]
      have hderiv : ∀ s, HasDerivAt (fun r => g2 (upd0 x r)) (pdS 0 g2 (upd0 x s)) s := fun s => by
        have h1 : HasDerivAt (fun r => upd0 x r) (Pi.single 0 (1 : ℝ)) s := by
          have : (fun r => upd0 x r) = fun r => upd0 x s + (r - s) • Pi.single 0 (1 : ℝ) := by
            ext r k; fin_cases k <;> simp [upd0]
          rw [this]
          simpa using ((hasDerivAt_id s).sub_const s).smul_const (Pi.single 0 (1 : ℝ)) |>.const_add (upd0 x s)
        exact (hg2_cd.differentiable (by simp) (upd0 x s)).hasFDerivAt.comp_hasDerivAt s h1
      have hint : IntervalIntegrable (fun s => pdS 0 g2 (upd0 x s)) volume (-R) (x 0) := by
        have hc : Continuous (fun y : R3 => fderiv ℝ g2 y (Pi.single 0 (1 : ℝ))) := by
          simpa [Function.comp_def] using
            ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 (1 : ℝ))).continuous).comp
              (hg2_cd.continuous_fderiv (by simp))
        exact (hc.comp (hupd0_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint]
      have hlow : g2 (upd0 x (-R)) = 0 := by
        dsimp only [g2]
        have hz : ∀ t, u (upd2 (upd0 x (-R)) t) 0 = 0 := fun t => by
          have := hu_zero (upd2 (upd0 x (-R)) t) (Or.inl (by simp [upd2, upd0, abs_of_pos hR_pos]))
          exact congr_fun this 0
        simp [hz]
      have hhi : upd0 x (x 0) = x := by ext k; fin_cases k <;> simp [upd0]
      rw [hlow, hhi, sub_zero]
    -- Derivatives of χ (x 2) and -deriv χ (x 2)
    have hχ_pd0 : ∀ x, pdS 0 (fun y => χ (y 2)) x = 0 := fun x => by
      rw [pdS_eq_deriv 0 _ x (hχc_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => χ (Function.update x 0 (x 0 + t) 2)) = fun _ => χ (x 2) := by ext t; simp
      rw [this, deriv_const]
    have hχ_pd1 : ∀ x, pdS 1 (fun y => χ (y 2)) x = 0 := fun x => by
      rw [pdS_eq_deriv 1 _ x (hχc_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => χ (Function.update x 1 (x 1 + t) 2)) = fun _ => χ (x 2) := by ext t; simp
      rw [this, deriv_const]
    have hχ_pd2 : ∀ x, pdS 2 (fun y => χ (y 2)) x = deriv χ (x 2) := fun x => by
      rw [pdS_eq_deriv 2 _ x (hχc_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => χ (Function.update x 2 (x 2 + t) 2)) = fun t => χ (x 2 + t) := by ext t; simp
      rw [this]
      have hχd : HasDerivAt χ (deriv χ (x 2)) (x 2 + 0) := by
        rw [add_zero]; exact (hχ_cd.differentiable (by simp) (x 2)).hasDerivAt
      have hcomp := hχd.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2))
      rw [mul_one] at hcomp; exact hcomp.deriv
    have hχ'_pd0 : ∀ x, pdS 0 (fun y => -deriv χ (y 2)) x = 0 := fun x => by
      rw [pdS_eq_deriv 0 _ x (hχ'c_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => -deriv χ (Function.update x 0 (x 0 + t) 2)) = fun _ => -deriv χ (x 2) := by ext t; simp
      rw [this, deriv_const]
    have hχ'_pd1 : ∀ x, pdS 1 (fun y => -deriv χ (y 2)) x = 0 := fun x => by
      rw [pdS_eq_deriv 1 _ x (hχ'c_cd.differentiable (by simp) x)]
      have : (fun t : ℝ => -deriv χ (Function.update x 1 (x 1 + t) 2)) = fun _ => -deriv χ (x 2) := by ext t; simp
      rw [this, deriv_const]
    -- Verify fieldCurl A = u
    have hcurl_A : OMA.S_mo_240046.fieldCurl A = u := by
      have hA_diff := hA_cd.differentiable (by simp)
      have hχc_diff := hχc_cd.differentiable (by simp)
      have hχ'c_diff := hχ'c_cd.differentiable (by simp)
      ext x k
      fin_cases k
      · change OMA.S_mo_240046.pd 1 2 A x - OMA.S_mo_240046.pd 2 1 A x = u x 0
        rw [pd_eq_pdS 1 2 A x (hA_diff x), pd_eq_pdS 2 1 A x (hA_diff x)]
        have hA2 : (fun y => A y 2) = fun y => (-deriv χ (y 2)) * h y := by ext y; simp [A]
        have hA1 : (fun y => A y 1) = fun y => B2 y - χ (y 2) * g2 y := by ext y; simp [A]
        rw [hA2, hA1,
            pdS_mul (hχ'c_diff x) (hh_cd.differentiable (by simp) x) 1,
            pdS_sub (hB2_cd.differentiable (by simp) x)
              ((hχc_diff x).fun_mul (hg2_cd.differentiable (by simp) x)) 2,
            pdS_mul (hχc_diff x) (hg2_cd.differentiable (by simp) x) 2,
            hχ'_pd1 x, hh_pd1 x, hB2_pd2 x, hχ_pd2 x, hg2_pd2 x]
        ring
      · change OMA.S_mo_240046.pd 2 0 A x - OMA.S_mo_240046.pd 0 2 A x = u x 1
        rw [pd_eq_pdS 2 0 A x (hA_diff x), pd_eq_pdS 0 2 A x (hA_diff x)]
        have hA0 : (fun y => A y 0) = fun y => B1 y - χ (y 2) * g1 y := by ext y; simp [A]
        have hA2 : (fun y => A y 2) = fun y => (-deriv χ (y 2)) * h y := by ext y; simp [A]
        rw [hA0, hA2,
            pdS_sub (hB1_cd.differentiable (by simp) x)
              ((hχc_diff x).fun_mul (hg1_cd.differentiable (by simp) x)) 2,
            pdS_mul (hχc_diff x) (hg1_cd.differentiable (by simp) x) 2,
            pdS_mul (hχ'c_diff x) (hh_cd.differentiable (by simp) x) 0,
            hB1_pd2 x, hχ_pd2 x, hg1_pd2 x, hχ'_pd0 x, hh_pd0 x]
        ring
      · change OMA.S_mo_240046.pd 0 1 A x - OMA.S_mo_240046.pd 1 0 A x = u x 2
        rw [pd_eq_pdS 0 1 A x (hA_diff x), pd_eq_pdS 1 0 A x (hA_diff x)]
        have hA1 : (fun y => A y 1) = fun y => B2 y - χ (y 2) * g2 y := by ext y; simp [A]
        have hA0 : (fun y => A y 0) = fun y => B1 y - χ (y 2) * g1 y := by ext y; simp [A]
        rw [hA1, hA0,
            pdS_sub (hB2_cd.differentiable (by simp) x)
              ((hχc_diff x).fun_mul (hg2_cd.differentiable (by simp) x)) 0,
            pdS_mul (hχc_diff x) (hg2_cd.differentiable (by simp) x) 0,
            pdS_sub (hB1_cd.differentiable (by simp) x)
              ((hχc_diff x).fun_mul (hg1_cd.differentiable (by simp) x)) 1,
            pdS_mul (hχc_diff x) (hg1_cd.differentiable (by simp) x) 1,
            hχ_pd0 x, hχ_pd1 x]
        have h1 := hB_curl2 x
        have h2 := hg_curl x
        linear_combination h1 - χ (x 2) * h2
    -- Compact support of A: supp(A) ⊆ closedBall 0 (R + 2)
    have hA_supp : HasCompactSupport A := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (R + 2)) ?_
      intro x hx
      by_contra hnot
      have hidx : R + 2 < |x 0| ∨ R + 2 < |x 1| ∨ R + 2 < |x 2| := by
        by_contra hall
        push Not at hall
        apply hnot
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
        intro j; fin_cases j <;> simp [Real.norm_eq_abs, hall.1, hall.2.1, hall.2.2]
      have hχ_zero : ∀ z, z < R → χ z = 0 ∧ deriv χ z = 0 := fun z hz => by
        have hev : χ =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [Iio_mem_nhds hz] with w hw
          exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hw])
        exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
      have hχ_one : ∀ z, R + 1 < z → χ z = 1 ∧ deriv χ z = 0 := fun z hz => by
        have hev : χ =ᶠ[𝓝 z] (fun _ => 1) := by
          filter_upwards [Ioi_mem_nhds hz] with w hw
          exact Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hw])
        exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
      have hA_zero : A x = 0 := by
        rcases hidx with hidx' | hidx' | hidx'
        · -- |x 0| > R + 2
          have hu_t : ∀ t, u (upd2 x t) = 0 := fun t =>
            hu_zero (upd2 x t) (Or.inl (by simp [upd2]; linarith))
          have hB1z : B1 x = 0 := by simp [B1, hu_t]
          have hB2z : B2 x = 0 := by simp [B2, hu_t]
          have hg1z : g1 x = 0 := by simp [g1, hu_t]
          have hg2z : g2 x = 0 := by simp [g2, hu_t]
          have hhz : h x = 0 := by
            rcases lt_or_ge (x 0) 0 with hx0 | hx0
            · have hx0_lt : x 0 < -R := by rw [abs_of_neg hx0] at hidx'; linarith
              dsimp only [h]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
                  intervalIntegral.integral_zero]
              rw [Set.uIcc_of_ge hx0_lt.le] at hs
              dsimp only [g1]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_,
                  intervalIntegral.integral_zero]
              have := hu_zero (upd2 (upd0 x s) t)
                (Or.inl (by simp [upd2, upd0]; rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]))
              exact congr_fun this 1
            · have hx0_gt : R < x 0 := by rw [abs_of_nonneg hx0] at hidx'; linarith
              have hconst : ∀ y1 : ℝ, HasDerivAt (fun r => h ![x 0, r, x 2]) 0 y1 := fun y1 => by
                have h1 : HasDerivAt (fun r => ![x 0, r, x 2]) (Pi.single 1 (1 : ℝ)) y1 := by
                  have : (fun r => ![x 0, r, x 2]) = fun r => ![x 0, y1, x 2] + (r - y1) • Pi.single 1 (1 : ℝ) := by
                    ext r k; fin_cases k <;> simp
                  rw [this]
                  simpa using ((hasDerivAt_id y1).sub_const y1).smul_const (Pi.single 1 (1 : ℝ)) |>.const_add ![x 0, y1, x 2]
                have h2 := (hh_cd.differentiable (by simp) ![x 0, y1, x 2]).hasFDerivAt.comp_hasDerivAt y1 h1
                have hg20 : pdS 1 h ![x 0, y1, x 2] = 0 := by
                  rw [hh_pd1]
                  dsimp only [g2]
                  have hz : ∀ t, u (upd2 ![x 0, y1, x 2] t) 0 = 0 := fun t => by
                    have := hu_zero (upd2 ![x 0, y1, x 2] t) (Or.inl (by simp [upd2, abs_of_nonneg hx0]; linarith))
                    exact congr_fun this 0
                  simp [hz]
                dsimp only [pdS] at hg20
                rwa [hg20] at h2
              have heq_y1 : h ![x 0, x 1, x 2] = h ![x 0, R + 1, x 2] :=
                is_const_of_deriv_eq_zero (fun y => (hconst y).differentiableAt)
                  (fun y => (hconst y).deriv) (x 1) (R + 1)
              have hxe : ![x 0, x 1, x 2] = x := by ext k; fin_cases k <;> simp
              rw [← hxe, heq_y1]
              dsimp only [h]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => ?_,
                  intervalIntegral.integral_zero]
              dsimp only [g1]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_,
                  intervalIntegral.integral_zero]
              have := hu_zero (upd2 (upd0 ![x 0, R + 1, x 2] s) t)
                (Or.inr (Or.inl (by simp [upd2, upd0, abs_of_pos (by linarith : 0 < R + 1)])))
              exact congr_fun this 1
          ext k; fin_cases k <;> simp [A, hB1z, hB2z, hg1z, hg2z, hhz]
        · -- |x 1| > R + 2
          have hu_t : ∀ s t, u (upd2 (upd0 x s) t) = 0 := fun s t =>
            hu_zero (upd2 (upd0 x s) t) (Or.inr (Or.inl (by simp [upd2, upd0]; linarith)))
          have hu_x : ∀ t, u (upd2 x t) = 0 := fun t =>
            hu_zero (upd2 x t) (Or.inr (Or.inl (by simp [upd2]; linarith)))
          have hB1z : B1 x = 0 := by simp [B1, hu_x]
          have hB2z : B2 x = 0 := by simp [B2, hu_x]
          have hg1z : g1 x = 0 := by simp [g1, hu_x]
          have hg2z : g2 x = 0 := by simp [g2, hu_x]
          have hhz : h x = 0 := by simp [h, g1, hu_t]
          ext k; fin_cases k <;> simp [A, hB1z, hB2z, hg1z, hg2z, hhz]
        · -- |x 2| > R + 2
          rcases lt_or_ge (x 2) 0 with hx2 | hx2
          · have hx2_lt : x 2 < -R := by rw [abs_of_neg hx2] at hidx'; linarith
            obtain ⟨hχ0, hχ'0⟩ := hχ_zero (x 2) (by linarith)
            have hB1z : B1 x = 0 := by
              dsimp only [B1]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                  intervalIntegral.integral_zero]
              rw [Set.uIcc_of_ge hx2_lt.le] at ht
              have := hu_zero (upd2 x t)
                (Or.inr (Or.inr (by simp [upd2]; rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])))
              exact congr_fun this 1
            have hB2z : B2 x = 0 := by
              dsimp only [B2]; rw [neg_eq_zero]
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                  intervalIntegral.integral_zero]
              rw [Set.uIcc_of_ge hx2_lt.le] at ht
              have := hu_zero (upd2 x t)
                (Or.inr (Or.inr (by simp [upd2]; rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])))
              exact congr_fun this 0
            ext k; fin_cases k <;> simp [A, hB1z, hB2z, hχ0, hχ'0]
          · have hx2_gt : R + 1 < x 2 := by rw [abs_of_nonneg hx2] at hidx'; linarith
            obtain ⟨hχ1, hχ'0⟩ := hχ_one (x 2) hx2_gt
            have hB1g : B1 x = g1 x := by
              dsimp only [B1, g1]
              have htail : ∫ t in R..(x 2), u (upd2 x t) 1 = 0 := by
                rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                    intervalIntegral.integral_zero]
                rw [Set.uIcc_of_le (by linarith)] at ht
                have := hu_zero (upd2 x t)
                  (Or.inr (Or.inr (by simp [upd2, abs_of_pos (by linarith [ht.1] : 0 < t)]; linarith [ht.1])))
                exact congr_fun this 1
              have hc1 : Continuous (fun t => u (upd2 x t) 1) :=
                (hu_comp 1).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                (hc1.intervalIntegrable (μ := volume) (-R) R) (hc1.intervalIntegrable (μ := volume) R (x 2))
              linarith
            have hB2g : B2 x = g2 x := by
              dsimp only [B2, g2]; congr 1
              have htail : ∫ t in R..(x 2), u (upd2 x t) 0 = 0 := by
                rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                    intervalIntegral.integral_zero]
                rw [Set.uIcc_of_le (by linarith)] at ht
                have := hu_zero (upd2 x t)
                  (Or.inr (Or.inr (by simp [upd2, abs_of_pos (by linarith [ht.1] : 0 < t)]; linarith [ht.1])))
                exact congr_fun this 0
              have hc0 : Continuous (fun t => u (upd2 x t) 0) :=
                (hu_comp 0).continuous.comp (hupd2_cd.continuous.comp (continuous_const.prodMk continuous_id))
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                (hc0.intervalIntegrable (μ := volume) (-R) R) (hc0.intervalIntegrable (μ := volume) R (x 2))
              linarith
            ext k; fin_cases k <;> simp [A, hB1g, hB2g, hχ1, hχ'0]
      exact hx hA_zero
    exact ⟨A, ⟨hA_cd, hA_supp⟩, hcurl_A⟩
  · rintro ⟨v, ⟨hv_cd, hv_supp⟩, rfl⟩
    exact ⟨contDiff_fieldCurl hv_cd, hasCompactSupport_fieldCurl hv_supp, div_fieldCurl hv_cd⟩
