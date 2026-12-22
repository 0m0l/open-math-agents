import OMAStatements.S_mo_499577

open OMA.S_mo_499577 MeasureTheory Metric

lemma sepCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A T : Set E) (r : ℝ) (hr : 0 < r) (hT : ∀ x ∈ A, ball x (r / 2) ⊆ T) (hTfin : μ T ≠ ⊤) :
    ∃ S : Finset E, (↑S : Set E) ⊆ A ∧ A ⊆ ⋃ s ∈ S, closedBall s r ∧
      (S.card : ENNReal) * μ (ball (0 : E) (r / 2)) ≤ μ T := by
  classical
  set P : Finset E → Prop :=
    fun S => (↑S : Set E) ⊆ A ∧ (↑S : Set E).Pairwise (fun s t => r ≤ dist s t) with hP
  have hBpos : 0 < μ (ball (0 : E) (r / 2)) := measure_ball_pos μ _ (by linarith)
  have hBfin : μ (ball (0 : E) (r / 2)) ≠ ⊤ := (measure_ball_lt_top).ne
  have key : ∀ S, P S → (S.card : ENNReal) * μ (ball (0 : E) (r / 2)) ≤ μ T := by
    intro S ⟨hSA, hSep⟩
    have hdisj : (↑S : Set E).PairwiseDisjoint (fun s => ball s (r / 2)) := by
      intro s hs t ht hst
      apply Metric.ball_disjoint_ball
      have := hSep hs ht hst
      linarith
    calc (S.card : ENNReal) * μ (ball (0 : E) (r / 2))
        = ∑ s ∈ S, μ (ball s (r / 2)) := by
          rw [Finset.sum_congr rfl (fun s _ => Measure.addHaar_ball_center μ s (r / 2))]
          simp
      _ = μ (⋃ s ∈ S, ball s (r / 2)) :=
          (measure_biUnion_finset hdisj (fun s _ => measurableSet_ball)).symm
      _ ≤ μ T := measure_mono (Set.iUnion₂_subset fun s hs => hT s (hSA hs))
  obtain ⟨S, hS, hmax⟩ : ∃ S, P S ∧ ∀ S', P S' → S'.card ≤ S.card := by
    let K : Set ℕ := {k | ∃ S, P S ∧ S.card = k}
    have hne : K.Nonempty := ⟨0, ∅, by simp [P], rfl⟩
    have hbdd : BddAbove K := by
      refine ⟨⌈(μ T).toReal / (μ (ball (0 : E) (r / 2))).toReal⌉₊, ?_⟩
      rintro k ⟨S, hS, rfl⟩
      have h1 := key S hS
      have h2 : ((S.card : ENNReal) * μ (ball (0 : E) (r / 2))).toReal ≤ (μ T).toReal :=
        ENNReal.toReal_mono hTfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
      have hpos : 0 < (μ (ball (0 : E) (r / 2))).toReal :=
        ENNReal.toReal_pos hBpos.ne' hBfin
      have h3 : (S.card : ℝ) ≤ (μ T).toReal / (μ (ball (0 : E) (r / 2))).toReal :=
        (le_div_iff₀ hpos).2 h2
      exact Nat.cast_le.1 (h3.trans (Nat.le_ceil _))
    obtain ⟨S, hS, hc⟩ := Nat.sSup_mem hne hbdd
    exact ⟨S, hS, fun S' hS' => hc ▸ le_csSup hbdd ⟨S', hS', rfl⟩⟩
  refine ⟨S, hS.1, ?_, key S hS⟩
  intro x hx
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, mem_closedBall, not_le] at hcon
  have hxS : x ∉ S := fun h => by have := hcon x h; rw [dist_self] at this; linarith
  have hP' : P (insert x S) := by
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 (by simpa using hy) with rfl | h
      · exact hx
      · exact hS.1 h
    · intro s hs t ht hst
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hs ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact absurd (hs.trans ht.symm) hst
      · rw [hs]; exact (hcon t ht).le
      · rw [ht, dist_comm]; exact (hcon s hs).le
      · exact hS.2 hs ht hst
  have := hmax _ hP'
  rw [Finset.card_insert_of_notMem hxS] at this
  omega


abbrev EU (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def diagLin {n : ℕ} (d : Fin n → ℝ) : EU n →ₗ[ℝ] EU n :=
  Matrix.toEuclideanLin (Matrix.diagonal d)

lemma diagLin_apply {n : ℕ} (d : Fin n → ℝ) (y : EU n) (i : Fin n) :
    diagLin d y i = d i * y i := by
  simp [diagLin, Matrix.mulVec_diagonal]

lemma det_diagLin {n : ℕ} (d : Fin n → ℝ) : LinearMap.det (diagLin d) = ∏ i, d i := by
  have : diagLin d = Matrix.toLin (PiLp.basisFun _ _ _) (PiLp.basisFun _ _ _) (Matrix.diagonal d) :=
    rfl
  rw [this, LinearMap.det_toLin, Matrix.det_diagonal]

lemma sq_norm_eu {n : ℕ} (y : EU n) : ‖y‖ ^ 2 = ∑ i, (y i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma vol_ell {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (R : ℝ) (hR : 0 ≤ R) :
    volume {y : EU n | ∑ i, (d i * y i) ^ 2 ≤ R ^ 2} =
      ENNReal.ofReal ((∏ i, d i)⁻¹ * R ^ n) * volume (closedBall (0 : EU n) 1) := by
  have hdet : LinearMap.det (diagLin d) ≠ 0 := by
    rw [det_diagLin]
    exact (Finset.prod_pos fun i _ => hd i).ne'
  have hset : {y : EU n | ∑ i, (d i * y i) ^ 2 ≤ R ^ 2} = (diagLin d) ⁻¹' closedBall 0 R := by
    ext y
    simp only [Set.mem_preimage, mem_closedBall, dist_zero_right]
    have h1 : ‖diagLin d y‖ ^ 2 = ∑ i, (d i * y i) ^ 2 := by
      rw [sq_norm_eu]; simp [diagLin_apply]
    rw [← sq_le_sq₀ (norm_nonneg _) hR, h1]
    exact Iff.rfl
  rw [hset, Measure.addHaar_preimage_linearMap volume hdet, Measure.addHaar_closedBall' volume _ hR,
    det_diagLin, ← mul_assoc, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  rw [abs_of_pos (inv_pos.2 (Finset.prod_pos fun i _ => hd i))]



abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma hasSum_sq (x : L2) : HasSum (fun i => (x i) ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by simp) x
  simpa [Real.norm_eq_abs, sq_abs] using this

noncomputable def trunc (n : ℕ) (x : L2) : EU n := WithLp.toLp 2 (fun i : Fin n => x i)

noncomputable def extn (n : ℕ) (y : EU n) : L2 :=
  ⟨fun j => if h : j < n then y ⟨j, h⟩ else 0, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := Finset.range n)
    intro j hj
    have : ¬ j < n := by simpa using hj
    simp [this]⟩

lemma extn_apply {n : ℕ} (y : EU n) (j : ℕ) :
    extn n y j = if h : j < n then y ⟨j, h⟩ else 0 := rfl

lemma norm_sub_extn_sq {n : ℕ} (x : L2) (y : EU n) :
    ‖x - extn n y‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 + ∑' k : ℕ, (x (k + n)) ^ 2 := by
  have h := hasSum_sq (x - extn n y)
  have hs := h.summable
  rw [← h.tsum_eq, ← Summable.sum_add_tsum_nat_add n hs, Finset.sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [extn_apply]
  · refine tsum_congr fun k => ?_
    have : ¬ (k + n < n) := by omega
    simp [extn_apply, this]

lemma sq_dist_trunc_le {n : ℕ} (x : L2) (y : EU n) : ‖y - trunc n x‖ ^ 2 ≤ ‖x - extn n y‖ ^ 2 := by
  rw [norm_sub_extn_sq, sq_norm_eu]
  have : ∑ i : Fin n, ((y - trunc n x) i) ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [trunc]
    ring
  rw [this]
  have h0 : 0 ≤ ∑' k : ℕ, (x (k + n)) ^ 2 := tsum_nonneg fun k => sq_nonneg _
  linarith

lemma extn_mem {n : ℕ} (a : ℕ → ℝ) (y : EU n) (hy : ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1) :
    extn n y ∈ ellipsoid a := by
  have hz : ∀ j ∉ Finset.range n, (a j * extn n y j) ^ 2 = 0 := by
    intro j hj
    have : ¬ j < n := by simpa using hj
    simp [extn_apply, this]
  have hsum : Summable (fun j => (a j * extn n y j) ^ 2) := summable_of_ne_finset_zero hz
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum hz, Finset.sum_range]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hy
  simp [extn_apply]

lemma trunc_mem {n : ℕ} (a : ℕ → ℝ) (x : L2) (hx : x ∈ ellipsoid a) :
    ∑ i : Fin n, (a i * trunc n x i) ^ 2 ≤ 1 := by
  obtain ⟨hs, hle⟩ := hx
  have h1 : ∑ i ∈ Finset.range n, (a i * x i) ^ 2 ≤ ∑' i, (a i * x i) ^ 2 :=
    hs.sum_le_tsum _ (fun i _ => sq_nonneg _)
  rw [Finset.sum_range] at h1
  refine le_trans (le_of_eq ?_) (h1.trans hle)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [trunc]

lemma tail_le (a : ℕ → ℝ) (hmono : Monotone a) (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (hn : 2 ≤ a n * ε) (x : L2) (hx : x ∈ ellipsoid a) :
    ∑' k : ℕ, (x (k + n)) ^ 2 ≤ ε ^ 2 / 4 := by
  obtain ⟨hs, hle⟩ := hx
  have hs' : Summable (fun k : ℕ => (a (k + n) * x (k + n)) ^ 2) :=
    (summable_nat_add_iff n).2 hs
  have hx' : Summable (fun k : ℕ => (x (k + n)) ^ 2) := (summable_nat_add_iff n).2 (hasSum_sq x).summable
  have h1 : ∀ k : ℕ, (x (k + n)) ^ 2 ≤ ε ^ 2 / 4 * (a (k + n) * x (k + n)) ^ 2 := by
    intro k
    have hk : 2 ≤ a (k + n) * ε :=
      hn.trans (mul_le_mul_of_nonneg_right (hmono (by omega)) hε.le)
    have hk2 : 4 ≤ (a (k + n) * ε) ^ 2 := by nlinarith
    have : 1 ≤ ε ^ 2 / 4 * a (k + n) ^ 2 := by
      have : 4 ≤ ε ^ 2 * a (k + n) ^ 2 := by nlinarith
      linarith
    nlinarith [sq_nonneg (x (k + n))]
  calc ∑' k : ℕ, (x (k + n)) ^ 2 ≤ ∑' k : ℕ, ε ^ 2 / 4 * (a (k + n) * x (k + n)) ^ 2 :=
        hx'.tsum_le_tsum h1 (hs'.mul_left _)
    _ = ε ^ 2 / 4 * ∑' k : ℕ, (a (k + n) * x (k + n)) ^ 2 := tsum_mul_left
    _ ≤ ε ^ 2 / 4 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := Summable.sum_add_tsum_nat_add n hs
        have h0 : 0 ≤ ∑ i ∈ Finset.range n, (a i * x i) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
    _ = ε ^ 2 / 4 := by ring


lemma coord_ineq (a ρ s v : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    (s + v) ^ 2 ≤ (1 / a + ρ) ^ 2 * ((a * s) ^ 2 + (v / ρ) ^ 2) := by
  set t := ρ * a with ht
  have htp : 0 < t := mul_pos hρ ha
  have h1 : (s + v) ^ 2 ≤ (1 + t) * s ^ 2 + (1 + 1 / t) * v ^ 2 := by
    have : 0 ≤ (t * s - v) ^ 2 / t := by positivity
    have e : (1 + t) * s ^ 2 + (1 + 1 / t) * v ^ 2 - (s + v) ^ 2 = (t * s - v) ^ 2 / t := by
      field_simp
      ring
    linarith
  have h2 : (1 + t) * s ^ 2 ≤ (1 + t) ^ 2 * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    nlinarith
  have h3 : (1 + 1 / t) * v ^ 2 ≤ (1 + 1 / t) ^ 2 * v ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    have : 0 ≤ 1 / t := by positivity
    nlinarith
  have e1 : (1 / a + ρ) ^ 2 * (a * s) ^ 2 = (1 + t) ^ 2 * s ^ 2 := by
    rw [ht]; field_simp
  have e2 : (1 / a + ρ) ^ 2 * (v / ρ) ^ 2 = (1 + 1 / t) ^ 2 * v ^ 2 := by
    rw [ht]; field_simp; ring
  calc (s + v) ^ 2 ≤ (1 + t) ^ 2 * s ^ 2 + (1 + 1 / t) ^ 2 * v ^ 2 := by linarith
    _ = _ := by rw [mul_add, e1, e2]

lemma thick_mem {n : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (ρ : ℝ) (hρ : 0 < ρ)
    (s : EU n) (hs : ∑ i : Fin n, (a i * s i) ^ 2 ≤ 1) (w : EU n) (hw : w ∈ ball s ρ) :
    ∑ i : Fin n, ((1 / a i + ρ)⁻¹ * w i) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
  rw [Real.sq_sqrt (by norm_num)]
  set v : EU n := w - s with hv
  have hvn : ‖v‖ ^ 2 ≤ ρ ^ 2 := by
    have : ‖v‖ < ρ := by simpa [hv, dist_eq_norm] using hw
    nlinarith [norm_nonneg v]
  have hvs : ∑ i : Fin n, (v i / ρ) ^ 2 ≤ 1 := by
    have : ∑ i : Fin n, (v i / ρ) ^ 2 = ‖v‖ ^ 2 / ρ ^ 2 := by
      rw [sq_norm_eu, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow]
    rw [this, div_le_one (by positivity)]
    exact hvn
  have key : ∀ i : Fin n, ((1 / a i + ρ)⁻¹ * w i) ^ 2 ≤ (a i * s i) ^ 2 + (v i / ρ) ^ 2 := by
    intro i
    have hpos : 0 < 1 / a i + ρ := by have := ha i; positivity
    have hwi : w i = s i + v i := by simp [hv]
    have := coord_ineq (a i) ρ (s i) (v i) (ha i) hρ
    rw [mul_pow, inv_pow, hwi, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith
  calc ∑ i : Fin n, ((1 / a i + ρ)⁻¹ * w i) ^ 2
      ≤ ∑ i : Fin n, ((a i * s i) ^ 2 + (v i / ρ) ^ 2) := Finset.sum_le_sum fun i _ => key i
    _ = ∑ i : Fin n, (a i * s i) ^ 2 + ∑ i : Fin n, (v i / ρ) ^ 2 := Finset.sum_add_distrib
    _ ≤ 2 := by linarith

lemma finite_cover {n : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ S : Finset (EU n), (↑S : Set (EU n)) ⊆ {y | ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1} ∧
      {y : EU n | ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1} ⊆ ⋃ s ∈ S, closedBall s (2 * ρ) ∧
      (S.card : ℝ) ≤ ∏ i : Fin n, (Real.sqrt 2 * (1 + 1 / (a i * ρ))) := by
  set d : Fin n → ℝ := fun i => (1 / a i + ρ)⁻¹ with hd
  have hdpos : ∀ i, 0 < d i := fun i => by have := ha i; simp only [hd]; positivity
  set T : Set (EU n) := {y | ∑ i : Fin n, (d i * y i) ^ 2 ≤ (Real.sqrt 2) ^ 2} with hT
  have hTvol := vol_ell d hdpos (Real.sqrt 2) (Real.sqrt_nonneg _)
  rw [← hT] at hTvol
  have hVtop : volume (closedBall (0 : EU n) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV0 : volume (closedBall (0 : EU n) 1) ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hTfin : volume T ≠ ⊤ := by
    rw [hTvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVtop
  obtain ⟨S, hS1, hS2, hS3⟩ := sepCover (volume : Measure (EU n))
    {y | ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1} T (2 * ρ) (by positivity)
    (fun s hs w hw => thick_mem a ha ρ hρ s hs w (by simpa [mul_div_cancel_left₀] using hw)) hTfin
  refine ⟨S, hS1, hS2, ?_⟩
  have e : 2 * ρ / 2 = ρ := by ring
  have hdprod : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hdpos i
  rw [e, Measure.addHaar_ball_of_pos volume (0 : EU n) hρ,
    hTvol, ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall, finrank_euclideanSpace_fin] at hS3
  have h4 : ENNReal.ofReal ((S.card : ℝ) * ρ ^ n) * volume (closedBall (0 : EU n) 1) ≤
      ENNReal.ofReal ((∏ i, d i)⁻¹ * Real.sqrt 2 ^ n) * volume (closedBall (0 : EU n) 1) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    exact hS3
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((ENNReal.mul_le_mul_iff_left hV0 hVtop).1 h4)
  have hprod : ∏ i : Fin n, (Real.sqrt 2 * (1 + 1 / (a i * ρ))) =
      (∏ i, d i)⁻¹ * Real.sqrt 2 ^ n / ρ ^ n := by
    have : ∀ i : Fin n, Real.sqrt 2 * (1 + 1 / (a i * ρ)) = Real.sqrt 2 * (d i)⁻¹ / ρ := by
      intro i
      have := ha i
      simp only [hd, inv_inv]
      field_simp
      ring
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    simp [Finset.prod_const]
    ring
  rw [hprod, le_div_iff₀ (by positivity)]
  exact h5

lemma sq_dist_trunc_eq {n : ℕ} (x : L2) (y : EU n) :
    ‖x - extn n y‖ ^ 2 = ‖y - trunc n x‖ ^ 2 + ∑' k : ℕ, (x (k + n)) ^ 2 := by
  rw [norm_sub_extn_sq, sq_norm_eu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [trunc]
  ring

lemma upper_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hmono : Monotone a) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 2 ≤ a n * ε) :
    ∃ m : ℕ, (∃ c : Fin m → L2, ellipsoid a ⊆ ⋃ j, closedBall (c j) ε) ∧
      (m : ℝ) ≤ ∏ i ∈ Finset.range n, (Real.sqrt 2 * (1 + 5 / (2 * (a i * ε)))) := by
  classical
  obtain ⟨S, hS1, hS2, hS3⟩ := finite_cover (n := n) a ha (2 * ε / 5) (by positivity)
  have hcov : ∀ x ∈ ellipsoid a, ∃ s ∈ S, x ∈ closedBall (extn n s) ε := by
    intro x hx
    have hy : trunc n x ∈ {y : EU n | ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1} := trunc_mem a x hx
    obtain ⟨s, hs, hds⟩ := Set.mem_iUnion₂.1 (hS2 hy)
    refine ⟨s, hs, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hds ⊢
    have h1 : ‖s - trunc n x‖ ≤ 4 * ε / 5 := by
      rw [norm_sub_rev]
      linarith
    have h2 := tail_le a hmono ε hε n hn x hx
    have h3 : ‖x - extn n s‖ ^ 2 ≤ ε ^ 2 := by
      rw [sq_dist_trunc_eq]
      have : ‖s - trunc n x‖ ^ 2 ≤ (4 * ε / 5) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) h1
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).1 h3
  have hle : ∃ c : Fin S.card → L2, ellipsoid a ⊆ ⋃ j, closedBall (c j) ε := by
    refine ⟨fun j => extn n (S.equivFin.symm j), ?_⟩
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hcov x hx
    refine Set.mem_iUnion.2 ⟨S.equivFin ⟨s, hs⟩, ?_⟩
    simpa using hxs
  have hprod : ∏ i : Fin n, (Real.sqrt 2 * (1 + 1 / (a i * (2 * ε / 5)))) =
      ∏ i ∈ Finset.range n, (Real.sqrt 2 * (1 + 5 / (2 * (a i * ε)))) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => Real.sqrt 2 * (1 + 5 / (2 * (a i * ε)))) n]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := ha i
    field_simp
  rw [← hprod]
  exact ⟨S.card, hle, hS3⟩

lemma lower_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (ε : ℝ) (hε : 0 < ε) (n : ℕ) (N : ℕ)
    (c : Fin N → L2) (hc : ellipsoid a ⊆ ⋃ j, closedBall (c j) ε) :
    ∏ i ∈ Finset.range n, (1 / (a i * ε)) ≤ (N : ℝ) := by
  classical
  set d : Fin n → ℝ := fun i => a i with hd
  have hdpos : ∀ i, 0 < d i := fun i => ha i
  have hVtop : volume (closedBall (0 : EU n) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV0 : volume (closedBall (0 : EU n) 1) ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hsub : {y : EU n | ∑ i : Fin n, (d i * y i) ^ 2 ≤ 1 ^ 2} ⊆
      ⋃ j, closedBall (trunc n (c j)) ε := by
    intro y hy
    have hy' : ∑ i : Fin n, (a i * y i) ^ 2 ≤ 1 := by simpa [hd] using hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hc (extn_mem a y hy'))
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hj ⊢
    have h1 := sq_dist_trunc_le (c j) y
    rw [norm_sub_rev] at hj
    have h2 : ‖c j - extn n y‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj 2
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).1 (h1.trans h2)
  have hvol := vol_ell d hdpos 1 zero_le_one
  have h1 : volume {y : EU n | ∑ i : Fin n, (d i * y i) ^ 2 ≤ 1 ^ 2} ≤
      ∑ j : Fin N, volume (closedBall (trunc n (c j)) ε) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
  simp only [Measure.addHaar_closedBall' volume _ hε.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, finrank_euclideanSpace_fin, nsmul_eq_mul] at h1
  rw [hvol, one_pow, mul_one, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_le_mul_iff_left hV0 hVtop,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hprod : ∏ i ∈ Finset.range n, (1 / (a i * ε)) = (∏ i, d i)⁻¹ / ε ^ n := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => 1 / (a i * ε)) n]
    simp only [hd, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, one_mul]
  rw [hprod, div_le_iff₀ (by positivity)]
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_499577.main := by
  intro a ha hmono hlim ε hε
  obtain ⟨n0, hn0⟩ : ∃ n, 2 ≤ a n * ε := by
    obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop (2 / ε)).exists
    exact ⟨n, by rwa [div_le_iff₀ hε] at hn⟩
  obtain ⟨m0, hm0, -⟩ := upper_card a ha hmono ε hε n0 hn0
  have hne : {m : ℕ | ∃ c : Fin m → L2, ellipsoid a ⊆ ⋃ j, closedBall (c j) ε}.Nonempty :=
    ⟨m0, hm0⟩
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    have h := lower_card a ha ε hε n _ c hc
    have hpos : ∀ i ∈ Finset.range n, 1 / (a i * ε) ≠ 0 := fun i _ => by
      have := ha i
      positivity
    unfold kolmogorovEntropy
    rw [← Real.log_prod hpos]
    exact Real.log_le_log (Finset.prod_pos fun i hi => lt_of_le_of_ne (by
      have := ha i
      positivity) (hpos i hi).symm) h
  · obtain ⟨m, hm, hmle⟩ := upper_card a ha hmono ε hε n hn
    have hle : coveringNumber (ellipsoid a) ε ≤ m := Nat.sInf_le hm
    have hf : ∀ i ∈ Finset.range n, Real.sqrt 2 * (1 + 5 / (2 * (a i * ε))) ≠ 0 := fun i _ => by
      have := ha i
      positivity
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    unfold kolmogorovEntropy
    rw [← Real.log_prod hf]
    rcases Nat.eq_zero_or_pos (coveringNumber (ellipsoid a) ε) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      apply Real.log_nonneg
      have := Finset.prod_le_prod (s := Finset.range n) (f := fun _ => (1 : ℝ))
        (g := fun i => Real.sqrt 2 * (1 + 5 / (2 * (a i * ε)))) (fun _ _ => zero_le_one)
        (fun i _ => by
          have hi := ha i
          have : 0 ≤ 5 / (2 * (a i * ε)) := by positivity
          nlinarith)
      simpa using this
    · exact Real.log_le_log (by exact_mod_cast h0) ((Nat.cast_le.2 hle).trans hmle)
