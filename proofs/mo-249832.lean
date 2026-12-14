import OMAStatements.S_mo_249832

namespace OMA.S_mo_249832.Proof

open Filter MeasureTheory Set Metric
open scoped BigOperators Topology

private lemma strongConcave_grad_le {d : ℕ} {m : ℝ} {φ : Parameter d → ℝ} {g x : Parameter d}
    (hconc : StrongConcaveOn Set.univ m φ) (hgrad : HasGradientAt φ g x) (y : Parameter d) :
    φ y ≤ φ x + inner ℝ g (y - x) - m / 2 * ‖y - x‖ ^ 2 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      φ y - φ x + m / 2 * (1 - t) * ‖x - y‖ ^ 2 ≤
        t⁻¹ * (φ (x + t • (y - x)) - φ x) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hpt := hconc.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hpt
    dsimp only at hpt
    have hle : t * (φ y - φ x + m / 2 * (1 - t) * ‖x - y‖ ^ 2) ≤
        φ (x + t • (y - x)) - φ x := by
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀' ht.1]
    exact hle
  have htend_lhs : Tendsto (fun t : ℝ => φ y - φ x + m / 2 * (1 - t) * ‖x - y‖ ^ 2)
      (𝓝[>] 0) (𝓝 (φ y - φ x + m / 2 * ‖x - y‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ => φ y - φ x + m / 2 * (1 - t) * ‖x - y‖ ^ 2) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun t : ℝ => t⁻¹ * (φ (x + t • (y - x)) - φ x))
      (𝓝[>] 0) (𝓝 (inner ℝ g (y - x))) := by
    have hline : HasDerivAt (fun t : ℝ => φ (x + t • (y - x))) (inner ℝ g (y - x)) 0 := by
      have harg : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
      have hgrad' : HasFDerivAt φ (InnerProductSpace.toDual ℝ (Parameter d) g) (x + (0 : ℝ) • (y - x)) := by
        simpa using hgrad.hasFDerivAt
      have hcomp := hgrad'.comp_hasDerivAt 0 harg
      exact hcomp
    have hslope := hline.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hslope
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs h1
  rw [norm_sub_rev] at hlim
  linarith

private lemma strongConcave_sum {d n : ℕ} {κ : ℝ} {φ : Fin n → Parameter d → ℝ}
    (hconc : ∀ i, StrongConcaveOn Set.univ κ (φ i)) :
    StrongConcaveOn Set.univ ((n : ℝ) * κ) (fun η => ∑ i : Fin n, φ i η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hsum : ∑ i : Fin n, (a • φ i x + b • φ i y + a * b * (κ / 2 * ‖x - y‖ ^ 2)) ≤
      ∑ i : Fin n, φ i (a • x + b • y) :=
    Finset.sum_le_sum fun i _ => (hconc i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [Finset.sum_add_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
  linarith

private lemma exists_unique_global_max {d : ℕ} {m : ℝ} (hm : 0 < m)
    {φ : Parameter d → ℝ} {g0 : Parameter d}
    (hconc : StrongConcaveOn Set.univ m φ)
    (hgrad0 : HasGradientAt φ g0 0)
    (hcont : Continuous φ) :
    ∃! ηstar : Parameter d, ∀ η : Parameter d, φ η ≤ φ ηstar := by
  let R : ℝ := 2 * (‖g0‖ + 1) / m
  have hR_pos : 0 < R := by positivity
  have hbound : ∀ η : Parameter d, R < ‖η‖ → φ η < φ 0 := by
    intro η hη
    have hle := strongConcave_grad_le hconc hgrad0 η
    rw [sub_zero] at hle
    have hcs : inner ℝ g0 η ≤ ‖g0‖ * ‖η‖ := real_inner_le_norm g0 η
    have hη_pos : 0 < ‖η‖ := lt_trans hR_pos hη
    have h1 : ‖g0‖ * ‖η‖ < m / 2 * ‖η‖ ^ 2 := by
      have hmul : 2 * (‖g0‖ + 1) < ‖η‖ * m := (div_lt_iff₀ hm).mp hη
      nlinarith
    linarith
  have hne : (Metric.closedBall (0 : Parameter d) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨ηstar, _, hmax_ball⟩ :=
    (isCompact_closedBall (0 : Parameter d) R).exists_isMaxOn hne hcont.continuousOn
  have hmax : ∀ η : Parameter d, φ η ≤ φ ηstar := by
    intro η
    by_cases hη : ‖η‖ ≤ R
    · exact hmax_ball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hη)
    · push Not at hη
      exact (hbound η hη).le.trans (hmax_ball (Metric.mem_closedBall_self hR_pos.le))
  refine ⟨ηstar, hmax, fun η' hη' => ?_⟩
  by_contra hne_pt
  have hstrict := hconc.strictConcaveOn hm
  have hmid := hstrict.2 (Set.mem_univ ηstar) (Set.mem_univ η') (Ne.symm hne_pt)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : φ η' = φ ηstar := le_antisymm (hmax η') (hη' ηstar)
  have hle_mid := hmax ((1 / 2 : ℝ) • ηstar + (1 / 2 : ℝ) • η')
  simp only [smul_eq_mul, heq] at hmid
  linarith

private lemma ereal_coe_le_of_forall_sub_lt {a : ℝ} {b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ b) : (a : EReal) ≤ b := by
  induction b using EReal.rec with
  | bot =>
    exfalso
    have h1 := h 1 zero_lt_one
    exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
  | coe b =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hε : 0 < (a - b) / 2 := by linarith
    have hle := EReal.coe_le_coe_iff.mp (h ((a - b) / 2) hε)
    linarith
  | top => exact le_top

private lemma measurable_unique_argmax {d : ℕ} {S : Type*} [MeasurableSpace S]
    (L : S → Parameter d → ℝ)
    (hL_meas : ∀ η, Measurable (fun x => L x η))
    (hL_cont : ∀ x, Continuous (L x))
    (est : S → Parameter d)
    (hest_max : ∀ x η, L x η ≤ L x (est x))
    (hest_uniq : ∀ x η, (∀ η', L x η' ≤ L x η) → η = est x) :
    Measurable est := by
  obtain ⟨D_all, hD_all_cnt, hD_all_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Parameter d)
  have hball_meas : ∀ (y : Parameter d) (r : ℝ),
      MeasurableSet (est ⁻¹' Metric.closedBall y r) := by
    intro y r
    by_cases hr : r < 0
    · have hempty : Metric.closedBall y r = ∅ := Metric.closedBall_eq_empty.mpr hr
      rw [hempty, Set.preimage_empty]
      exact MeasurableSet.empty
    · push Not at hr
      let K : Set (Parameter d) := Metric.closedBall y r
      have hK_ne : K.Nonempty := ⟨y, Metric.mem_closedBall_self hr⟩
      have hK_comp : IsCompact K := isCompact_closedBall y r
      obtain ⟨D_K_sub, hDK_cnt, hDK_dense⟩ :=
        TopologicalSpace.exists_countable_dense K
      let D_K : Set (Parameter d) := Subtype.val '' D_K_sub
      have hDK_cnt' : D_K.Countable := hDK_cnt.image Subtype.val
      have hDK_sub : D_K ⊆ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
      let S_all : S → EReal := fun x => ⨆ q : D_all, (L x q.1 : EReal)
      let S_K : S → EReal := fun x => ⨆ q : D_K, (L x q.1 : EReal)
      have hS_all_meas : Measurable S_all := by
        have : Countable D_all := hD_all_cnt.to_subtype
        exact Measurable.iSup fun q => measurable_coe_real_ereal.comp (hL_meas q.1)
      have hS_K_meas : Measurable S_K := by
        have : Countable D_K := hDK_cnt'.to_subtype
        exact Measurable.iSup fun q => measurable_coe_real_ereal.comp (hL_meas q.1)
      have hS_all_eq : ∀ x, S_all x = (L x (est x) : EReal) := by
        intro x
        apply le_antisymm
        · exact iSup_le fun q => EReal.coe_le_coe_iff.mpr (hest_max x q.1)
        · apply ereal_coe_le_of_forall_sub_lt
          intro ε hε
          have hopen : IsOpen {η | L x (est x) - ε < L x η} :=
            isOpen_lt continuous_const (hL_cont x)
          have hne : ({η | L x (est x) - ε < L x η}).Nonempty :=
            ⟨est x, by change L x (est x) - ε < L x (est x); linarith⟩
          obtain ⟨q, hq_lt, hqD⟩ := hD_all_dense.inter_open_nonempty _ hopen hne
          exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_lt hq_lt))
            (le_iSup (fun p : D_all => (L x p.1 : EReal)) ⟨q, hqD⟩)
      have hS_K_eq : ∀ x (η₀ : Parameter d), η₀ ∈ K → (∀ η ∈ K, L x η ≤ L x η₀) →
          S_K x = (L x η₀ : EReal) := by
        intro x η₀ hη₀K hη₀_max
        apply le_antisymm
        · exact iSup_le fun q => EReal.coe_le_coe_iff.mpr (hη₀_max q.1 (hDK_sub q.2))
        · apply ereal_coe_le_of_forall_sub_lt
          intro ε hε
          have hopen : IsOpen {z : K | L x η₀ - ε < L x z.1} :=
            isOpen_lt continuous_const ((hL_cont x).comp continuous_subtype_val)
          have hne : ({z : K | L x η₀ - ε < L x z.1}).Nonempty :=
            ⟨⟨η₀, hη₀K⟩, by change L x η₀ - ε < L x η₀; linarith⟩
          obtain ⟨z, hz_lt, hzD⟩ := hDK_dense.inter_open_nonempty _ hopen hne
          exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_lt hz_lt))
            (le_iSup (fun p : D_K => (L x p.1 : EReal)) ⟨z.1, z, hzD, rfl⟩)
      have hpre_eq : est ⁻¹' K = {x | S_K x = S_all x} := by
        ext x
        obtain ⟨η₀, hη₀K, hη₀_max⟩ := hK_comp.exists_isMaxOn hK_ne (hL_cont x).continuousOn
        rw [Set.mem_preimage, Set.mem_ofPred_eq, hS_K_eq x η₀ hη₀K hη₀_max, hS_all_eq x,
          EReal.coe_eq_coe_iff]
        constructor
        · intro hxK
          exact le_antisymm (hest_max x η₀) (hη₀_max hxK)
        · intro heq
          have hglob : ∀ η', L x η' ≤ L x η₀ := fun η' => by
            rw [heq]
            exact hest_max x η'
          rw [← hest_uniq x η₀ hglob]
          exact hη₀K
      rw [hpre_eq]
      exact measurableSet_eq_fun hS_K_meas hS_all_meas
  apply measurable_of_isOpen
  intro U hU
  let idx : Set (Parameter d × ℚ) :=
    {p | p.1 ∈ D_all ∧ 0 < (p.2 : ℝ) ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ U}
  have hidx_cnt : idx.Countable :=
    (hD_all_cnt.prod Set.countable_univ).mono fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ p.2⟩
  have hU_eq : U = ⋃ p ∈ idx, Metric.closedBall p.1 (p.2 : ℝ) := by
    ext z
    constructor
    · intro hzU
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 3 by linarith)
      obtain ⟨y, hy_ball, hyD⟩ := hD_all_dense.inter_open_nonempty
        (Metric.ball z (q : ℝ)) isOpen_ball ⟨z, Metric.mem_ball_self hq_pos⟩
      refine Set.mem_biUnion (show (y, q) ∈ idx from ⟨hyD, hq_pos, ?_⟩) ?_
      · intro w hw
        apply hball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball] at hy_ball
        calc dist w z ≤ dist w y + dist y z := dist_triangle w y z
          _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hw hy_ball.le
          _ < δ := by linarith
      · rw [Metric.mem_closedBall]
        rw [Metric.mem_ball, dist_comm] at hy_ball
        exact hy_ball.le
    · intro hz
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
      exact hp.2.2 hzp
  rw [hU_eq, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion hidx_cnt fun p _ => hball_meas p.1 (p.2 : ℝ)

private lemma mle_norm_sub_le {d n : ℕ} {S : Type*} {κ : ℝ} (hn : 0 < n) (hκ : 0 < κ)
    {f : Parameter d → S → ℝ} {score : Parameter d → S → Parameter d}
    (hconc : ∀ x, StrongConcaveOn Set.univ κ (fun η => Real.log (f η x)))
    (hgrad : ∀ η x, HasGradientAt (fun u => Real.log (f u x)) (score η x) η)
    {θ ηhat : Parameter d} {xs : Fin n → S}
    (hmax : ∀ η, (∑ i, Real.log (f η (xs i))) ≤ ∑ i, Real.log (f ηhat (xs i))) :
    ‖ηhat - θ‖ ≤ ‖∑ i : Fin n, score θ (xs i)‖ / ((n : ℝ) * κ) := by
  let L : Parameter d → ℝ := fun η => ∑ i : Fin n, Real.log (f η (xs i))
  have hL_conc : StrongConcaveOn Set.univ ((n : ℝ) * κ) L :=
    strongConcave_sum fun i => hconc (xs i)
  have hL_grad_θ : HasGradientAt L (∑ i : Fin n, score θ (xs i)) θ := by
    have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun i _ => (hgrad θ (xs i)).hasFDerivAt)
    rw [HasGradientAt, HasGradientAtFilter, map_sum]
    exact h
  have hL_grad_hat : HasGradientAt L (∑ i : Fin n, score ηhat (xs i)) ηhat := by
    have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun i _ => (hgrad ηhat (xs i)).hasFDerivAt)
    rw [HasGradientAt, HasGradientAtFilter, map_sum]
    exact h
  have hgrad_zero : ∑ i : Fin n, score ηhat (xs i) = 0 := by
    have hloc : IsLocalMax L ηhat := Filter.Eventually.of_forall hmax
    have hf0 : fderiv ℝ L ηhat = 0 := hloc.fderiv_eq_zero
    have hf1 : fderiv ℝ L ηhat =
        InnerProductSpace.toDual ℝ (Parameter d) (∑ i : Fin n, score ηhat (xs i)) :=
      hL_grad_hat.hasFDerivAt.fderiv
    apply (InnerProductSpace.toDual ℝ (Parameter d)).injective
    rw [map_zero, ← hf1, hf0]
  have h1 := strongConcave_grad_le hL_conc hL_grad_θ ηhat
  have h2 := strongConcave_grad_le hL_conc (hgrad_zero ▸ hL_grad_hat) θ
  rw [inner_zero_left, add_zero, norm_sub_rev] at h2
  have hsum : (n : ℝ) * κ * ‖ηhat - θ‖ ^ 2 ≤ inner ℝ (∑ i : Fin n, score θ (xs i)) (ηhat - θ) := by
    linarith
  have hcs : inner ℝ (∑ i : Fin n, score θ (xs i)) (ηhat - θ) ≤
      ‖∑ i : Fin n, score θ (xs i)‖ * ‖ηhat - θ‖ :=
    real_inner_le_norm _ _
  have hnk : 0 < (n : ℝ) * κ := by positivity
  by_cases h0 : ‖ηhat - θ‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖ηhat - θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [le_div_iff₀' hnk]
    have hmul : ((n : ℝ) * κ * ‖ηhat - θ‖) * ‖ηhat - θ‖ ≤
        ‖∑ i : Fin n, score θ (xs i)‖ * ‖ηhat - θ‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hpos

private lemma rpow_avg_le_avg_rpow {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ((∑ i : Fin n, a i) / (n : ℝ)) ^ p ≤ (∑ i : Fin n, a i ^ p) / (n : ℝ) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) := convexOn_rpow hp
  have hsum_w : ∑ _i : Fin n, ((n : ℝ)⁻¹) = 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn_ne]
  have h := hconv.map_sum_le (t := Finset.univ) (w := fun _ => (n : ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity) hsum_w (fun i _ => ha i)
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at h
  exact h

private lemma integral_coord_pi {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : S → E} (hg : AEStronglyMeasurable g P) :
    ∫ xs, g (xs i) ∂(sampleLaw P n) = ∫ x, g x ∂P := by
  have hmp : MeasurePreserving (fun xs : Fin n → S => xs i) (sampleLaw P n) P :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i
  have hg' : AEStronglyMeasurable g (Measure.map (fun xs : Fin n → S => xs i) (sampleLaw P n)) :=
    hmp.map_eq.symm ▸ hg
  have h := MeasureTheory.integral_map
    (measurable_pi_apply (X := fun _ : Fin n => S) i).aemeasurable hg'
  rw [hmp.map_eq] at h
  exact h.symm

private lemma integrable_coord_pi {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : S → E} (hg : Integrable g P) :
    Integrable (fun xs : Fin n → S => g (xs i)) (sampleLaw P n) := by
  have hmp : MeasurePreserving (fun xs : Fin n → S => xs i) (sampleLaw P n) P :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i
  rw [← hmp.map_eq] at hg
  exact (MeasureTheory.integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply (X := fun _ : Fin n => S) i).aemeasurable).mp hg

private lemma integral_inner_coord_pi_eq_zero {d n : ℕ} {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P]
    {g : S → Parameter d} (hg_meas : Measurable g)
    (hg_sq : Integrable (fun x => ‖g x‖ ^ (2 : ℕ)) P)
    (hg_zero : ∫ x, g x ∂P = 0)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ xs, inner ℝ (g (xs i)) (g (xs j)) ∂(sampleLaw P n) = 0 := by
  have hind : ProbabilityTheory.iIndepFun (fun (m : Fin n) (xs : Fin n → S) => xs m)
      (sampleLaw P n) :=
    ProbabilityTheory.iIndepFun_pi fun _ => aemeasurable_id
  have hind_ij : ProbabilityTheory.IndepFun (fun xs : Fin n → S => xs i)
      (fun xs : Fin n → S => xs j) (sampleLaw P n) :=
    hind.indepFun hij
  have hg_int : Integrable g P := by
    have hdom : Integrable (fun x => 1 + ‖g x‖ ^ (2 : ℕ)) P :=
      (integrable_const (1 : ℝ)).add hg_sq
    refine hdom.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hsq : 0 ≤ (‖g x‖ - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hcoord_int : ∀ k : Fin d, Integrable (fun x => (g x).ofLp k) P := fun k => by
    have hcont : Continuous (fun v : Parameter d => v.ofLp k) := EuclideanSpace.proj k |>.continuous
    refine hg_int.norm.mono' (hcont.measurable.comp hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    exact PiLp.norm_apply_le (g x) k
  have hcoord_zero : ∀ k : Fin d, ∫ x, (g x).ofLp k ∂P = 0 := fun k => by
    have h := (EuclideanSpace.proj k : Parameter d →L[ℝ] ℝ).integral_comp_comm hg_int
    simpa [hg_zero] using h
  have hterm_int : ∀ k : Fin d,
      Integrable (fun xs : Fin n → S => (g (xs i)).ofLp k * (g (xs j)).ofLp k) (sampleLaw P n) := by
    intro k
    have h1 : Integrable (fun xs : Fin n → S => ‖g (xs i)‖ ^ (2 : ℕ)) (sampleLaw P n) :=
      integrable_coord_pi P i hg_sq
    have h2 : Integrable (fun xs : Fin n → S => ‖g (xs j)‖ ^ (2 : ℕ)) (sampleLaw P n) :=
      integrable_coord_pi P j hg_sq
    have hcont : Continuous (fun v : Parameter d => v.ofLp k) := EuclideanSpace.proj k |>.continuous
    have hm1 : Measurable (fun xs : Fin n → S => (g (xs i)).ofLp k) :=
      hcont.measurable.comp (hg_meas.comp (measurable_pi_apply i))
    have hm2 : Measurable (fun xs : Fin n → S => (g (xs j)).ofLp k) :=
      hcont.measurable.comp (hg_meas.comp (measurable_pi_apply j))
    refine (h1.add h2).mono' (hm1.mul hm2).aestronglyMeasurable (Filter.Eventually.of_forall fun xs => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have ha : |(g (xs i)).ofLp k| ≤ ‖g (xs i)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g (xs i)) k
    have hb : |(g (xs j)).ofLp k| ≤ ‖g (xs j)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g (xs j)) k
    have hsq : 0 ≤ (‖g (xs i)‖ - ‖g (xs j)‖) ^ 2 := sq_nonneg _
    change |(g (xs i)).ofLp k| * |(g (xs j)).ofLp k| ≤ ‖g (xs i)‖ ^ 2 + ‖g (xs j)‖ ^ 2
    nlinarith [abs_nonneg ((g (xs i)).ofLp k), abs_nonneg ((g (xs j)).ofLp k)]
  have hinner_eq : (fun xs : Fin n → S => inner ℝ (g (xs i)) (g (xs j))) =
      fun xs => ∑ k : Fin d, (g (xs i)).ofLp k * (g (xs j)).ofLp k := by
    ext xs
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hinner_eq, integral_finsetSum Finset.univ fun k _ => hterm_int k]
  apply Finset.sum_eq_zero
  intro k _
  have hcont : Continuous (fun v : Parameter d => v.ofLp k) := EuclideanSpace.proj k |>.continuous
  have hgk_meas : Measurable (fun x : S => (g x).ofLp k) := hcont.measurable.comp hg_meas
  have hind_k : ProbabilityTheory.IndepFun
      (fun xs : Fin n → S => (g (xs i)).ofLp k)
      (fun xs : Fin n → S => (g (xs j)).ofLp k) (sampleLaw P n) :=
    hind_ij.comp hgk_meas hgk_meas
  rw [hind_k.integral_fun_mul_eq_mul_integral
    (hgk_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hgk_meas.comp (measurable_pi_apply j)).aestronglyMeasurable,
    integral_coord_pi P i hgk_meas.aestronglyMeasurable,
    integral_coord_pi P j hgk_meas.aestronglyMeasurable,
    hcoord_zero k, mul_zero]

private lemma norm_add_rpow_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) := convexOn_rpow hp
  have h := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
    have heq1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
    have heq2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [heq1, heq2]
    exact h
  rw [Real.div_rpow (by linarith) (by norm_num)] at h1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hmul : (a + b) ^ p ≤ (a ^ p + b ^ p) / 2 * (2 : ℝ) ^ p := (div_le_iff₀ h2pos).mp h1
  have hpow : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  calc (a + b) ^ p ≤ (a ^ p + b ^ p) / 2 * (2 : ℝ) ^ p := hmul
    _ = (2 : ℝ) ^ p / 2 * (a ^ p + b ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]

end OMA.S_mo_249832.Proof

theorem OMA.solution : type_of% @OMA.S_mo_249832.main := by
  intro d S _ base f θ hf_pos hf_meas hprob
  set P := OMA.S_mo_249832.modelLaw base f θ
  have : MeasureTheory.IsProbabilityMeasure P := hprob θ
  have : ∀ n : ℕ, MeasureTheory.IsProbabilityMeasure (OMA.S_mo_249832.sampleLaw P n) :=
    fun n => by unfold OMA.S_mo_249832.sampleLaw; infer_instance
  constructor
  · -- Part 1: bounded parameter set
    intro Θ est hθΘ hΘ_bd hMLE
    obtain ⟨R, hR⟩ := hΘ_bd.subset_closedBall (0 : OMA.S_mo_249832.Parameter d)
    have hR_norm : ∀ η ∈ Θ, ‖η‖ ≤ max R 0 := fun η hη => by
      have h1 : dist η 0 ≤ R := hR hη
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    set M := max R 0
    have hM : 0 ≤ M := le_max_right R 0
    constructor
    · intro n hn p hp
      have hmeas := (hMLE n hn).1
      refine MeasureTheory.Integrable.of_bound
        ((hmeas.norm.pow_const p).aestronglyMeasurable) (M ^ p)
        (Filter.Eventually.of_forall fun xs => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hR_norm (est n xs) ((hMLE n hn).2 xs).1) hp.le
    · intro hconv_prob
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set B : ℝ := M + ‖θ‖ + 1
      have hB_pos : 0 < B := by positivity
      have hbound_diff : ∀ n : ℕ, 0 < n → ∀ xs : Fin n → S, ‖est n xs - θ‖ ≤ B := fun n hn xs => by
        calc ‖est n xs - θ‖ ≤ ‖est n xs‖ + ‖θ‖ := norm_sub_le _ _
          _ ≤ M + ‖θ‖ := by linarith [hR_norm _ ((hMLE n hn).2 xs).1]
          _ ≤ B := by linarith
      have hprob_small := hconv_prob (δ / 2) (by linarith)
      have hlt_prob : ∀ᶠ n : ℕ in Filter.atTop,
          (OMA.S_mo_249832.sampleLaw P n {xs | δ / 2 ≤ ‖est n xs - θ‖}) <
            ENNReal.ofReal (δ / (2 * B)) :=
        hprob_small.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
      filter_upwards [Filter.eventually_gt_atTop 0, hlt_prob] with n hn hpn
      have hmeas_n := (hMLE n hn).1
      have hnonneg : 0 ≤ OMA.S_mo_249832.meanError P θ est n :=
        MeasureTheory.integral_nonneg fun _ => norm_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      let A : Set (Fin n → S) := {xs | δ / 2 ≤ ‖est n xs - θ‖}
      have hA_meas : MeasurableSet A :=
        measurableSet_le measurable_const (hmeas_n.sub measurable_const).norm
      have hint_diff : MeasureTheory.Integrable (fun xs => ‖est n xs - θ‖)
          (OMA.S_mo_249832.sampleLaw P n) :=
        MeasureTheory.Integrable.of_bound
          (hmeas_n.sub measurable_const).norm.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun xs => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hbound_diff n hn xs)
      have hpt_le : ∀ xs : Fin n → S,
          ‖est n xs - θ‖ ≤ δ / 2 + A.indicator (fun _ => B) xs := by
        intro xs
        by_cases hxs : xs ∈ A
        · rw [Set.indicator_of_mem hxs]
          linarith [hbound_diff n hn xs]
        · rw [Set.indicator_of_notMem hxs, add_zero]
          have : ¬ (δ / 2 ≤ ‖est n xs - θ‖) := hxs
          linarith
      have hint_rhs : MeasureTheory.Integrable (fun xs => δ / 2 + A.indicator (fun _ => B) xs)
          (OMA.S_mo_249832.sampleLaw P n) :=
        (MeasureTheory.integrable_const (δ / 2)).add
          ((MeasureTheory.integrable_const B).indicator hA_meas)
      have hle_int : OMA.S_mo_249832.meanError P θ est n ≤
          ∫ xs, (δ / 2 + A.indicator (fun _ => B) xs) ∂(OMA.S_mo_249832.sampleLaw P n) :=
        MeasureTheory.integral_mono hint_diff hint_rhs hpt_le
      rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (δ / 2))
            ((MeasureTheory.integrable_const B).indicator hA_meas),
          MeasureTheory.integral_const, MeasureTheory.integral_indicator_const B hA_meas] at hle_int
      simp only [smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_mul] at hle_int
      have hA_toReal : (OMA.S_mo_249832.sampleLaw P n A).toReal < δ / (2 * B) := by
        have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hpn
        rwa [ENNReal.toReal_ofReal (by positivity)] at hlt
      have hmul_lt : (OMA.S_mo_249832.sampleLaw P n A).toReal * B < δ / 2 := by
        have h1 := mul_lt_mul_of_pos_right hA_toReal hB_pos
        have h2 : δ / (2 * B) * B = δ / 2 := by field_simp [hB_pos.ne']
        linarith
      linarith
  · -- Part 2: uniform strong concavity on Set.univ
    intro κ score hκ hconc hgrad hscore_meas
    constructor
    · -- (2a) Existence of a measurable MLE
      have hex_n : ∀ (n : ℕ), 0 < n → ∀ xs : Fin n → S,
          ∃! ηstar : OMA.S_mo_249832.Parameter d,
            ∀ η, (∑ i : Fin n, Real.log (f η (xs i))) ≤
              ∑ i : Fin n, Real.log (f ηstar (xs i)) := by
        intro n hn xs
        let L : OMA.S_mo_249832.Parameter d → ℝ := fun η => ∑ i : Fin n, Real.log (f η (xs i))
        have hL_conc : StrongConcaveOn Set.univ ((n : ℝ) * κ) L :=
          OMA.S_mo_249832.Proof.strongConcave_sum fun i => hconc (xs i)
        have hL_grad : ∀ η, HasGradientAt L (∑ i : Fin n, score η (xs i)) η := fun η => by
          have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
            (fun i _ => (hgrad η (xs i)).hasFDerivAt)
          rw [HasGradientAt, HasGradientAtFilter, map_sum]
          exact h
        have hL_cont : Continuous L :=
          continuous_iff_continuousAt.mpr fun η => (hL_grad η).hasFDerivAt.continuousAt
        exact OMA.S_mo_249832.Proof.exists_unique_global_max (by positivity) hL_conc (hL_grad 0) hL_cont
      let est : OMA.S_mo_249832.Estimator d S := fun n xs =>
        if hn : 0 < n then Classical.choose (hex_n n hn xs) else 0
      refine ⟨est, fun n hn => ⟨?_, fun xs => ⟨Set.mem_univ _, fun η _ => ?_⟩⟩⟩
      · have hest_eq : est n = fun xs => Classical.choose (hex_n n hn xs) := by
          ext xs; simp [est, hn]
        rw [hest_eq]
        let L : (Fin n → S) → OMA.S_mo_249832.Parameter d → ℝ :=
          fun xs η => ∑ i : Fin n, Real.log (f η (xs i))
        have hL_meas : ∀ η, Measurable (fun xs : Fin n → S => L xs η) := fun η =>
          Finset.measurable_sum Finset.univ fun i _ =>
            Real.measurable_log.comp ((hf_meas η).comp (measurable_pi_apply i))
        have hL_cont : ∀ xs, Continuous (L xs) := fun xs =>
          continuous_iff_continuousAt.mpr fun η =>
            (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
              (fun i _ => (hgrad η (xs i)).hasFDerivAt)).continuousAt
        exact OMA.S_mo_249832.Proof.measurable_unique_argmax L hL_meas hL_cont
          (fun xs => Classical.choose (hex_n n hn xs))
          (fun xs => (Classical.choose_spec (hex_n n hn xs)).1)
          (fun xs => (Classical.choose_spec (hex_n n hn xs)).2)
      · simp only [est, dif_pos hn]
        exact (Classical.choose_spec (hex_n n hn xs)).1 η
    · -- (2b) & (2c) Moment bounds and √n convergence for any MLE
      intro est hMLE
      have hdet : ∀ (n : ℕ), 0 < n → ∀ xs : Fin n → S,
          ‖est n xs - θ‖ ≤ ‖∑ i : Fin n, score θ (xs i)‖ / ((n : ℝ) * κ) :=
        fun n hn xs => OMA.S_mo_249832.Proof.mle_norm_sub_le hn hκ hconc hgrad
          (fun η => ((hMLE n hn).2 xs).2 η (Set.mem_univ η))
      constructor
      · -- (2b) L^p moment transfer
        intro p hp hscore_p n hn
        have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
        have hmeas_n := (hMLE n hn).1
        have hpt_p : ∀ xs : Fin n → S,
            ‖est n xs - θ‖ ^ p ≤
              (∑ i : Fin n, ‖score θ (xs i)‖ ^ p) / ((n : ℝ) * κ ^ p) := by
          intro xs
          have h1 : ‖est n xs - θ‖ ≤ ((∑ i : Fin n, ‖score θ (xs i)‖) / (n : ℝ)) / κ := by
            calc ‖est n xs - θ‖
                ≤ ‖∑ i : Fin n, score θ (xs i)‖ / ((n : ℝ) * κ) := hdet n hn xs
              _ ≤ (∑ i : Fin n, ‖score θ (xs i)‖) / ((n : ℝ) * κ) :=
                  div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
              _ = ((∑ i : Fin n, ‖score θ (xs i)‖) / (n : ℝ)) / κ := by rw [div_div]
          have h2 : ‖est n xs - θ‖ ^ p ≤
              (((∑ i : Fin n, ‖score θ (xs i)‖) / (n : ℝ)) / κ) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
          rw [Real.div_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg n))
              hκ.le] at h2
          have h3 := OMA.S_mo_249832.Proof.rpow_avg_le_avg_rpow hn hp
            (fun i => norm_nonneg (score θ (xs i)))
          have h4 : (((∑ i : Fin n, ‖score θ (xs i)‖) / (n : ℝ)) ^ p) / κ ^ p ≤
              ((∑ i : Fin n, ‖score θ (xs i)‖ ^ p) / (n : ℝ)) / κ ^ p :=
            div_le_div_of_nonneg_right h3 (by positivity)
          rw [div_div] at h4
          exact h2.trans h4
        have hrhs_int : MeasureTheory.Integrable
            (fun xs : Fin n → S => (∑ i : Fin n, ‖score θ (xs i)‖ ^ p) / ((n : ℝ) * κ ^ p))
            (OMA.S_mo_249832.sampleLaw P n) :=
          (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
            OMA.S_mo_249832.Proof.integrable_coord_pi P i hscore_p).div_const _
        have hdiff_int : MeasureTheory.Integrable
            (fun xs : Fin n → S => ‖est n xs - θ‖ ^ p) (OMA.S_mo_249832.sampleLaw P n) := by
          refine hrhs_int.mono' ((hmeas_n.sub measurable_const).norm.pow_const p).aestronglyMeasurable
            (Filter.Eventually.of_forall fun xs => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact hpt_p xs
        constructor
        · -- Integrable ‖est n xs‖ ^ p
          have hdom : MeasureTheory.Integrable
              (fun xs : Fin n → S => 2 ^ (p - 1) * (‖est n xs - θ‖ ^ p + ‖θ‖ ^ p))
              (OMA.S_mo_249832.sampleLaw P n) :=
            (hdiff_int.add (MeasureTheory.integrable_const _)).const_mul _
          refine hdom.mono' (hmeas_n.norm.pow_const p).aestronglyMeasurable
            (Filter.Eventually.of_forall fun xs => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          have htri : ‖est n xs‖ ≤ ‖est n xs - θ‖ + ‖θ‖ := by
            have := norm_add_le (est n xs - θ) θ
            simpa using this
          exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
            (OMA.S_mo_249832.Proof.norm_add_rpow_le hp (norm_nonneg _) (norm_nonneg _))
        · -- Integral bound
          have hmono := MeasureTheory.integral_mono hdiff_int hrhs_int hpt_p
          rw [MeasureTheory.integral_div,
            MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
              OMA.S_mo_249832.Proof.integrable_coord_pi P i hscore_p] at hmono
          have hsum_eq : ∑ i : Fin n, ∫ xs, ‖score θ (xs i)‖ ^ p ∂(OMA.S_mo_249832.sampleLaw P n) =
              (n : ℝ) * ∫ x, ‖score θ x‖ ^ p ∂P := by
            simp_rw [OMA.S_mo_249832.Proof.integral_coord_pi P _ hscore_p.aestronglyMeasurable]
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [hsum_eq] at hmono
          have hsimp : ((n : ℝ) * ∫ x, ‖score θ x‖ ^ p ∂P) / ((n : ℝ) * κ ^ p) =
              (∫ x, ‖score θ x‖ ^ p ∂P) / κ ^ p :=
            mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')
          linarith
      · -- (2c) Centered score with finite second moment -> O(n^{-1/2}) meanError
        intro hscore_sq hscore_zero
        have hbound_n : ∀ n : ℕ, 0 < n →
            OMA.S_mo_249832.meanError P θ est n ≤
              Real.sqrt ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / n) / κ := by
          intro n hn
          have hmeas_n := (hMLE n hn).1
          have hsum_sq_int : MeasureTheory.Integrable
              (fun xs : Fin n → S => ‖∑ i : Fin n, score θ (xs i)‖ ^ (2 : ℕ))
              (OMA.S_mo_249832.sampleLaw P n) := by
            have hdom : MeasureTheory.Integrable
                (fun xs : Fin n → S => (n : ℝ) * ∑ i : Fin n, ‖score θ (xs i)‖ ^ (2 : ℕ))
                (OMA.S_mo_249832.sampleLaw P n) :=
              (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
                OMA.S_mo_249832.Proof.integrable_coord_pi P i hscore_sq).const_mul _
            have hm_sum : Measurable (fun xs : Fin n → S => ∑ i : Fin n, score θ (xs i)) :=
              Finset.measurable_sum Finset.univ fun i _ =>
                hscore_meas.comp (measurable_pi_apply i)
            refine hdom.mono' (hm_sum.norm.pow_const 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun xs => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : ‖∑ i : Fin n, score θ (xs i)‖ ≤ ∑ i : Fin n, ‖score θ (xs i)‖ :=
              norm_sum_le _ _
            have h2 := OMA.S_mo_249832.Proof.rpow_avg_le_avg_rpow hn (by norm_num : (1 : ℝ) ≤ 2)
              (fun i => norm_nonneg (score θ (xs i)))
            simp only [Real.rpow_two] at h2
            have h3 : (∑ i : Fin n, ‖score θ (xs i)‖) ^ 2 ≤
                (n : ℝ) * ∑ i : Fin n, ‖score θ (xs i)‖ ^ 2 := by
              rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h2
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              nlinarith
            exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3
          have hsum_sq_eq :
              ∫ xs, ‖∑ i : Fin n, score θ (xs i)‖ ^ (2 : ℕ) ∂(OMA.S_mo_249832.sampleLaw P n) =
                (n : ℝ) * ∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P := by
            have hexpand : (fun xs : Fin n → S => ‖∑ i : Fin n, score θ (xs i)‖ ^ (2 : ℕ)) =
                fun xs => ∑ i : Fin n, ∑ j : Fin n, inner ℝ (score θ (xs i)) (score θ (xs j)) := by
              ext xs
              rw [← real_inner_self_eq_norm_sq, sum_inner]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [inner_sum]
            have hinner_int : ∀ i j : Fin n,
                MeasureTheory.Integrable
                  (fun xs : Fin n → S => inner ℝ (score θ (xs i)) (score θ (xs j)))
                  (OMA.S_mo_249832.sampleLaw P n) := by
              intro i j
              have h1 := OMA.S_mo_249832.Proof.integrable_coord_pi P i hscore_sq
              have h2 := OMA.S_mo_249832.Proof.integrable_coord_pi P j hscore_sq
              have hm1 : Measurable (fun xs : Fin n → S => score θ (xs i)) :=
                hscore_meas.comp (measurable_pi_apply i)
              have hm2 : Measurable (fun xs : Fin n → S => score θ (xs j)) :=
                hscore_meas.comp (measurable_pi_apply j)
              refine (h1.add h2).mono' (hm1.inner hm2).aestronglyMeasurable
                (Filter.Eventually.of_forall fun xs => ?_)
              have hcs : |inner ℝ (score θ (xs i)) (score θ (xs j))| ≤
                  ‖score θ (xs i)‖ * ‖score θ (xs j)‖ := abs_real_inner_le_norm _ _
              have hsq : 0 ≤ (‖score θ (xs i)‖ - ‖score θ (xs j)‖) ^ 2 := sq_nonneg _
              rw [Real.norm_eq_abs]
              change |inner ℝ (score θ (xs i)) (score θ (xs j))| ≤
                ‖score θ (xs i)‖ ^ 2 + ‖score θ (xs j)‖ ^ 2
              nlinarith
            rw [hexpand, MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
              MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hinner_int i j]
            have hrow : ∀ i : Fin n,
                ∫ xs, (∑ j : Fin n, inner ℝ (score θ (xs i)) (score θ (xs j)))
                  ∂(OMA.S_mo_249832.sampleLaw P n) =
                  ∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P := by
              intro i
              rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ => hinner_int i j]
              rw [Finset.sum_eq_single i]
              · simp_rw [real_inner_self_eq_norm_sq]
                exact OMA.S_mo_249832.Proof.integral_coord_pi P i hscore_sq.aestronglyMeasurable
              · intro j _ hji
                exact OMA.S_mo_249832.Proof.integral_inner_coord_pi_eq_zero P hscore_meas
                  hscore_sq hscore_zero hji.symm
              · intro hi; exact absurd (Finset.mem_univ i) hi
            simp_rw [hrow]
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          have hdiff_sq_int : MeasureTheory.Integrable
              (fun xs : Fin n → S => ‖est n xs - θ‖ ^ (2 : ℕ))
              (OMA.S_mo_249832.sampleLaw P n) := by
            have hdom := hsum_sq_int.div_const (((n : ℝ) * κ) ^ 2)
            refine hdom.mono' ((hmeas_n.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun xs => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have := pow_le_pow_left₀ (norm_nonneg _) (hdet n hn xs) 2
            rwa [div_pow] at this
          have hdiff_int : MeasureTheory.Integrable
              (fun xs : Fin n → S => ‖est n xs - θ‖)
              (OMA.S_mo_249832.sampleLaw P n) := by
            have hdom := (MeasureTheory.integrable_const (1 : ℝ)).add hdiff_sq_int
            refine hdom.mono' (hmeas_n.sub measurable_const).norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun xs => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            have hsq : 0 ≤ (‖est n xs - θ‖ - 1) ^ 2 := sq_nonneg _
            change ‖est n xs - θ‖ ≤ 1 + ‖est n xs - θ‖ ^ 2
            nlinarith
          have hjensen : (OMA.S_mo_249832.meanError P θ est n) ^ 2 ≤
              ∫ xs, ‖est n xs - θ‖ ^ (2 : ℕ) ∂(OMA.S_mo_249832.sampleLaw P n) := by
            have hnn : 0 ≤ ∫ xs, (‖est n xs - θ‖ - OMA.S_mo_249832.meanError P θ est n) ^ 2
                ∂(OMA.S_mo_249832.sampleLaw P n) :=
              MeasureTheory.integral_nonneg fun _ => sq_nonneg _
            set μ := OMA.S_mo_249832.meanError P θ est n
            have hexp : (fun xs : Fin n → S => (‖est n xs - θ‖ - μ) ^ 2) =
                fun xs => (‖est n xs - θ‖ ^ (2 : ℕ) - 2 * μ * ‖est n xs - θ‖) + μ ^ 2 := by
              ext xs; ring
            rw [hexp,
              MeasureTheory.integral_add
                (f := fun xs => ‖est n xs - θ‖ ^ (2 : ℕ) - 2 * μ * ‖est n xs - θ‖)
                (g := fun _ => μ ^ 2)
                (hdiff_sq_int.sub (hdiff_int.const_mul (2 * μ)))
                (MeasureTheory.integrable_const (μ ^ 2)),
              MeasureTheory.integral_sub hdiff_sq_int (hdiff_int.const_mul (2 * μ)),
              MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const] at hnn
            simp only [MeasureTheory.probReal_univ, one_smul] at hnn
            change 0 ≤ (∫ xs, ‖est n xs - θ‖ ^ (2 : ℕ) ∂(OMA.S_mo_249832.sampleLaw P n)) -
              2 * μ * μ + μ ^ 2 at hnn
            linarith
          have hsq_le : ∫ xs, ‖est n xs - θ‖ ^ (2 : ℕ) ∂(OMA.S_mo_249832.sampleLaw P n) ≤
              (∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / ((n : ℝ) * κ ^ 2) := by
            have hpt : ∀ xs : Fin n → S,
                ‖est n xs - θ‖ ^ (2 : ℕ) ≤
                  ‖∑ i : Fin n, score θ (xs i)‖ ^ (2 : ℕ) / (((n : ℝ) * κ) ^ 2) := fun xs => by
              have := pow_le_pow_left₀ (norm_nonneg _) (hdet n hn xs) 2
              rwa [div_pow] at this
            have hmono := MeasureTheory.integral_mono hdiff_sq_int
              (hsum_sq_int.div_const (((n : ℝ) * κ) ^ 2)) hpt
            rw [MeasureTheory.integral_div, hsum_sq_eq] at hmono
            have hsimp : ((n : ℝ) * ∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / (((n : ℝ) * κ) ^ 2) =
                (∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / ((n : ℝ) * κ ^ 2) := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
              field_simp [hn_ne, hκ.ne']
            linarith
          have hnonneg : 0 ≤ OMA.S_mo_249832.meanError P θ est n :=
            MeasureTheory.integral_nonneg fun _ => norm_nonneg _
          have hsqrt := Real.sqrt_le_sqrt (hjensen.trans hsq_le)
          rw [Real.sqrt_sq hnonneg] at hsqrt
          have hsimp_r : Real.sqrt ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / ((n : ℝ) * κ ^ 2)) =
              Real.sqrt ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / n) / κ := by
            rw [show (∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / ((n : ℝ) * κ ^ 2) =
                ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / (n : ℝ)) / (κ ^ 2) by rw [div_div],
              Real.sqrt_div (div_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
                (Nat.cast_nonneg n)),
              Real.sqrt_sq hκ.le]
          rwa [hsimp_r] at hsqrt
        refine ⟨hbound_n, ?_⟩
        apply squeeze_zero'
          (Filter.Eventually.of_forall fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (by filter_upwards [Filter.eventually_gt_atTop 0] with n hn; exact hbound_n n hn)
        have ht1 : Filter.Tendsto (fun n : ℕ => (∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / (n : ℝ))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have ht2 : Filter.Tendsto
            (fun n : ℕ => Real.sqrt ((∫ x, ‖score θ x‖ ^ (2 : ℕ) ∂P) / (n : ℝ)) / κ)
            Filter.atTop (nhds (Real.sqrt 0 / κ)) :=
          ((Real.continuous_sqrt.tendsto 0).comp ht1).div_const κ
        simpa using ht2
