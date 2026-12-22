import OMAStatements.S_mo_130629

namespace OMA.S_mo_130629.Aux

open Complex Metric Filter Topology

def Good (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball 0 1) ∧
    Summable (fun m : ℕ => ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m φ 0‖)

lemma norm_one_sub (u w : ℂ) (hu : ‖u‖ = 1) : ‖1 - starRingEnd ℂ u * w‖ = ‖w - u‖ := by
  have h1 : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', hu]; norm_num
  have h2 : 1 - starRingEnd ℂ u * w = starRingEnd ℂ u * (u - w) := by
    rw [mul_sub, h1]
  rw [h2, norm_mul, Complex.norm_conj, hu, one_mul, norm_sub_rev]

lemma re_pos (a z : ℂ) (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) : 0 < (1 - a * z).re := by
  have h1 : (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
  have h2 : ‖a * z‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hz
  simp only [sub_re, one_re]
  linarith

lemma slit_of_norm_lt (a z : ℂ) (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) : 1 - a * z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (re_pos a z ha hz))

lemma slit_near (u z w : ℂ) (hu : ‖u‖ = 1) (hz : ‖z‖ < 1) (hw : ‖w - z‖ < ‖z - u‖) :
    1 - starRingEnd ℂ u * w ∈ slitPlane := by
  have hpre : 0 < (1 - starRingEnd ℂ u * z).re :=
    re_pos _ z (by rw [Complex.norm_conj, hu]) hz
  have hpn : ‖1 - starRingEnd ℂ u * z‖ = ‖z - u‖ := norm_one_sub u z hu
  have hen : ‖starRingEnd ℂ u * (w - z)‖ = ‖w - z‖ := by
    rw [norm_mul, Complex.norm_conj, hu, one_mul]
  have hsplit : 1 - starRingEnd ℂ u * w
      = (1 - starRingEnd ℂ u * z) - starRingEnd ℂ u * (w - z) := by ring
  rw [hsplit]
  generalize 1 - starRingEnd ℂ u * z = p at hpre hpn
  generalize starRingEnd ℂ u * (w - z) = e at hen
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [sub_re, sub_im] at h1 h2
  have hp2 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have he2 : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : ‖e‖ < ‖p‖ := by rw [hen, hpn]; exact hw
  have hlt2 : ‖e‖ ^ 2 < ‖p‖ ^ 2 := by
    have := norm_nonneg e
    nlinarith
  have h3 : p.re ≤ e.re := by linarith
  have h4 : e.im = p.im := by linarith
  have h5 : p.re ^ 2 ≤ e.re ^ 2 := by nlinarith
  rw [h4] at he2
  linarith

lemma slit_circle (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ u) :
    1 - starRingEnd ℂ u * v ∈ slitPlane := by
  have hn : ‖1 - starRingEnd ℂ u * v‖ = ‖v - u‖ := norm_one_sub u v hu
  have hx : ‖starRingEnd ℂ u * v‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hu, hv, one_mul]
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  rw [mem_slitPlane_iff]
  left
  generalize starRingEnd ℂ u * v = x at hn hx
  have h1 : ‖1 - x‖ ^ 2 = (1 - x).re ^ 2 + (1 - x).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [sub_re, one_re, sub_im, one_im] at h1 ⊢
  rw [hx] at h2
  rw [hn] at h1
  nlinarith [sq_pos_of_pos hpos]

lemma hasDerivAt_T (a β w : ℂ) (hw : 1 - a * w ∈ slitPlane) :
    HasDerivAt (fun w => (1 - a * w) ^ β) (β * (1 - a * w) ^ (β - 1) * (-a)) w := by
  have hd : HasDerivAt (fun w => 1 - a * w) (-a) w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_sub 1
  exact hd.cpow_const hw

lemma iter_pow (a : ℂ) (ha : ‖a‖ ≤ 1) (α : ℝ) (m : ℕ) : ∀ z ∈ ball (0:ℂ) 1,
    iteratedDeriv m (fun w => (1 - a * w) ^ (α : ℂ)) z
      = (∏ i ∈ Finset.range m, ((i:ℂ) - α)) * a ^ m * (1 - a * z) ^ ((α:ℂ) - m) := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun w => (1 - a * w) ^ (α : ℂ)) =ᶠ[𝓝 z]
        fun w => (∏ i ∈ Finset.range m, ((i:ℂ) - α)) * a ^ m * (1 - a * w) ^ ((α:ℂ) - m) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) ih
    rw [heq.deriv_eq]
    have h := (hasDerivAt_T a ((α:ℂ) - m) z (slit_of_norm_lt a z ha hz')).const_mul
      ((∏ i ∈ Finset.range m, ((i:ℂ) - α)) * a ^ m)
    rw [h.deriv, Finset.prod_range_succ]
    have hexp : (α:ℂ) - (m:ℂ) - 1 = (α:ℂ) - ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hexp]
    ring

lemma seq_summable (α : ℝ) (hα : 0 ≤ α) (d : ℕ → ℝ) (hd0 : ∀ m, 0 ≤ d m)
    (hrec : ∀ m : ℕ, ((m:ℝ) + 1) * d (m + 1) = |(m:ℝ) - α| * d m) : Summable d := by
  rcases hα.eq_or_lt with h | h
  · have hz : ∀ m, d (m + 1) = 0 := by
      intro m
      induction m with
      | zero =>
        have := hrec 0
        rw [← h] at this
        simp at this
        exact this
      | succ m ih =>
        have := hrec (m + 1)
        rw [ih, mul_zero] at this
        have hpos : (0:ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    refine (summable_nat_add_iff 1).1 ?_
    simp only [hz]
    exact summable_zero
  · set N := ⌈α⌉₊ with hN
    set S : ℕ → ℝ := fun M => α * ∑ i ∈ Finset.range M, d i + M * d M with hS
    have hstep : ∀ M, N ≤ M → S (M + 1) = S M := by
      intro M hM
      have h1 : α ≤ (M:ℝ) := le_trans (Nat.le_ceil α) (by exact_mod_cast hM)
      have h2 := hrec M
      rw [abs_of_nonneg (by linarith)] at h2
      simp only [hS, Finset.sum_range_succ]
      push_cast
      linear_combination h2
    have hconst : ∀ M, N ≤ M → S M = S N := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih => rw [hstep M hM, ih]
    have hsumN : 0 ≤ ∑ i ∈ Finset.range N, d i :=
      Finset.sum_nonneg (fun i _ => hd0 i)
    have hSN : 0 ≤ S N / α := by
      apply div_nonneg _ h.le
      simp only [hS]
      exact add_nonneg (mul_nonneg h.le hsumN) (mul_nonneg (Nat.cast_nonneg _) (hd0 N))
    have hbound : ∀ M, ∑ i ∈ Finset.range M, d i ≤ ∑ i ∈ Finset.range N, d i + S N / α := by
      intro M
      rcases le_total M N with hMN | hMN
      · have : ∑ i ∈ Finset.range M, d i ≤ ∑ i ∈ Finset.range N, d i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) (fun i _ _ => hd0 i)
        linarith
      · have h1 := hconst M hMN
        have h2 : α * ∑ i ∈ Finset.range M, d i ≤ S M := by
          simp only [hS]
          have : (0:ℝ) ≤ M * d M := mul_nonneg (Nat.cast_nonneg _) (hd0 M)
          linarith
        have h3 : ∑ i ∈ Finset.range M, d i ≤ S N / α := by
          rw [le_div_iff₀ h, mul_comm]
          linarith
        linarith
    exact summable_of_sum_range_le hd0 hbound

lemma cda {φ : ℂ → ℂ} (h : DifferentiableOn ℂ φ (ball 0 1)) (m : ℕ) : ContDiffAt ℂ m φ 0 :=
  (h.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)

lemma good_add {φ ψ : ℂ → ℂ} (h1 : Good φ) (h2 : Good ψ) : Good (fun z => φ z + ψ z) := by
  refine ⟨h1.1.add h2.1, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h1.2.add h2.2)
  rw [iteratedDeriv_fun_add (cda h1.1 m) (cda h2.1 m), mul_add]
  exact norm_add_le _ _

lemma good_const_mul {φ : ℂ → ℂ} (c : ℂ) (h : Good φ) : Good (fun z => c * φ z) := by
  refine ⟨h.1.const_mul c, ?_⟩
  refine (h.2.mul_left ‖c‖).congr (fun m => ?_)
  rw [iteratedDeriv_const_mul_field]
  simp only [norm_mul]
  ring

lemma good_sum {ι : Type*} (s : Finset ι) (φ : ι → ℂ → ℂ) (h : ∀ i ∈ s, Good (φ i)) :
    Good (fun z => ∑ i ∈ s, φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨differentiableOn_const 0, ?_⟩
    have h0 : ∀ m : ℕ, iteratedDeriv m (fun _ : ℂ => (0:ℂ)) 0 = 0 := fun m => by
      simp
    simp only [h0, mul_zero, norm_zero]
    exact summable_zero
  | @insert a s ha ih =>
    have hg : Good (fun z => φ a z + ∑ i ∈ s, φ i z) :=
      good_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp only [Finset.sum_insert ha]
    exact hg

lemma good_pow (a : ℂ) (ha : ‖a‖ ≤ 1) (α : ℝ) (hα : 0 ≤ α) :
    Good (fun w => (1 - a * w) ^ (α : ℂ)) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz' : ‖z‖ < 1 := by simpa using hz
    exact (hasDerivAt_T a α z (slit_of_norm_lt a z ha hz')).differentiableAt.differentiableWithinAt
  · set d : ℕ → ℝ := fun m => (∏ i ∈ Finset.range m, |(i:ℝ) - α|) / (m.factorial : ℝ) with hd
    have hd0 : ∀ m, 0 ≤ d m := fun m => by
      simp only [hd]; positivity
    have hrec : ∀ m : ℕ, ((m:ℝ) + 1) * d (m + 1) = |(m:ℝ) - α| * d m := by
      intro m
      simp only [hd, Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      field_simp
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (seq_summable α hα d hd0 hrec)
    rw [iter_pow a ha α m 0 (mem_ball_self one_pos)]
    simp only [mul_zero, sub_zero, one_cpow, mul_one]
    have hnorm : ∀ i : ℕ, ‖(i:ℂ) - (α:ℂ)‖ = |(i:ℝ) - α| := fun i => by
      rw [show (i:ℂ) - (α:ℂ) = (((i:ℝ) - α : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    simp only [norm_mul, norm_inv, norm_prod, norm_pow, Complex.norm_natCast, hnorm, hd]
    have hp : 0 ≤ ∏ i ∈ Finset.range m, |(i:ℝ) - α| := by positivity
    have ham : ‖a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
    have hf : 0 ≤ ((m.factorial : ℝ))⁻¹ := by positivity
    rw [div_eq_inv_mul]
    calc (m.factorial : ℝ)⁻¹ * ((∏ i ∈ Finset.range m, |(i:ℝ) - α|) * ‖a‖ ^ m)
        ≤ (m.factorial : ℝ)⁻¹ * ((∏ i ∈ Finset.range m, |(i:ℝ) - α|) * 1) := by gcongr
      _ = _ := by ring

lemma good_Tk (a : ℂ) (ha : ‖a‖ ≤ 1) (n k : ℕ) :
    Good (fun w => ((1 - a * w) ^ ((1:ℂ) / n)) ^ k) := by
  have hfun : (fun w => ((1 - a * w) ^ ((1:ℂ) / n)) ^ k)
      = fun w => (1 - a * w) ^ ((((k:ℝ) / n : ℝ)) : ℂ) := by
    funext w
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  rw [hfun]
  exact good_pow a ha _ (by positivity)

lemma good_P (u : ℂ) (hu : ‖u‖ = 1) (n : ℕ) (c : ℕ → ℂ) :
    Good (fun w => ∑ k ∈ Finset.range (2 * n),
      c k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k) :=
  good_sum (Finset.range (2 * n)) (fun k w => c k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k)
    (fun k _ => good_const_mul (c k) (good_Tk _ (by rw [Complex.norm_conj, hu]) n k))

lemma P_diffAt (u : ℂ) (n : ℕ) (c : ℕ → ℂ) (w : ℂ) (hw : 1 - starRingEnd ℂ u * w ∈ slitPlane) :
    DifferentiableAt ℂ (fun w => ∑ k ∈ Finset.range (2 * n),
      c k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k) w := by
  have hT := (hasDerivAt_T (starRingEnd ℂ u) ((1:ℂ) / n) w hw).differentiableAt
  exact DifferentiableAt.fun_sum (fun k _ => (differentiableAt_const (c k)).mul (hT.pow k))

lemma hol_iter (φ : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k φ) U := by
  intro k
  induction k with
  | zero => simpa using hφ
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

lemma loc_bdd (φ : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (v : ℂ)
    (hv : v ∈ U) : ∃ N ∈ 𝓝 v, ∃ B : ℝ, ∀ z ∈ N, ‖iteratedDeriv 2 φ z‖ ≤ B := by
  have hc : ContinuousAt (iteratedDeriv 2 φ) v :=
    ((hol_iter φ U hU hφ 2).differentiableAt (hU.mem_nhds hv)).continuousAt
  refine ⟨{z | ‖iteratedDeriv 2 φ z‖ < ‖iteratedDeriv 2 φ v‖ + 1}, ?_, _,
    fun z hz => le_of_lt hz⟩
  exact hc.norm.eventually_lt continuousAt_const (lt_add_one _)

lemma coeff_summable (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (M : ℝ)
    (hM : ∀ z ∈ ball (0:ℂ) 1, ‖iteratedDeriv 2 g z‖ ≤ M) :
    Summable (fun m : ℕ => ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self one_pos))
  have hψ := hol_iter g (ball 0 1) isOpen_ball hg 2
  have hk : ∀ k : ℕ, ‖iteratedDeriv k (iteratedDeriv 2 g) 0‖ ≤ k.factorial * M := by
    intro k
    have hr : ∀ r ∈ Set.Ioo (0:ℝ) 1,
        ‖iteratedDeriv k (iteratedDeriv 2 g) 0‖ ≤ k.factorial * M / r ^ k := by
      intro r hr
      apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr.1
        (hψ.diffContOnCl_ball (closedBall_subset_ball hr.2))
      intro z hz
      apply hM
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, hz]
      exact hr.2
    have ht : Tendsto (fun r : ℝ => (k.factorial : ℝ) * M / r ^ k) (𝓝[<] 1)
        (𝓝 ((k.factorial : ℝ) * M / 1 ^ k)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact (continuousAt_const.div (continuousAt_id.pow k) (by simp)).tendsto
    rw [one_pow, div_one] at ht
    exact ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) hr)
  have hsum2 : Summable (fun k : ℕ => M / ((k:ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h1.mul_left M).congr (fun k => ?_)
    push_cast
    ring
  refine (summable_nat_add_iff 2).1 ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum2
  have hit : iteratedDeriv (k + 2) g = iteratedDeriv k (iteratedDeriv 2 g) := by
    simp only [iteratedDeriv_eq_iterate]
    exact Function.iterate_add_apply _ _ _ _
  rw [hit, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hfac]
  have hkf : (0:ℝ) < k.factorial := by positivity
  calc ((k + 2 : ℝ) * (k + 1) * k.factorial)⁻¹ * ‖iteratedDeriv k (iteratedDeriv 2 g) 0‖
      ≤ ((k + 2 : ℝ) * (k + 1) * k.factorial)⁻¹ * (k.factorial * M) :=
        mul_le_mul_of_nonneg_left (hk k) (by positivity)
    _ = M / ((k + 2) * (k + 1)) := by field_simp
    _ ≤ M / ((k:ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_left hM0 (by positivity)
      nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma local_bound (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1) (n : ℕ) (hn : 0 < n) (ρ : ℝ) (hρ : 0 < ρ)
    (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H (ball 0 ρ))
    (heq : ∀ z ∈ ball (0:ℂ) 1, ‖z - u‖ < ρ ^ n →
      f z = H ((1 - starRingEnd ℂ u * z) ^ ((1:ℂ) / n))) :
    ∃ c : ℕ → ℂ, ∃ δ > (0:ℝ), ∃ M : ℝ, ∀ z ∈ ball (0:ℂ) 1, ‖z - u‖ < δ →
      ‖iteratedDeriv 2 (fun w => f w - ∑ k ∈ Finset.range (2 * n),
        c k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k) z‖ ≤ M := by
  obtain ⟨p, hp⟩ := hH.analyticAt (ball_mem_nhds 0 hρ)
  obtain ⟨C, hCpos, hC⟩ := (hp.isBigO_sub_partialSum_pow (2 * n)).exists_pos
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hC.bound
  set r0 := min ρ ε with hr0
  have hr0pos : 0 < r0 := lt_min hρ hε
  have hr0n : 0 < r0 ^ n := pow_pos hr0pos n
  have hρn : r0 ^ n ≤ ρ ^ n := pow_le_pow_left₀ hr0pos.le (min_le_left _ _) n
  refine ⟨p.coeff, r0 ^ n / 2, div_pos hr0n two_pos, 18 * C, ?_⟩
  intro z hz hzu
  set T : ℂ → ℂ := fun w => (1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n) with hT
  set E : ℂ → ℂ := fun w => H (T w) - ∑ k ∈ Finset.range (2 * n), p.coeff k * T w ^ k with hE
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hloc : (fun w => f w - ∑ k ∈ Finset.range (2 * n),
      p.coeff k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k) =ᶠ[𝓝 z] E := by
    have hmem : ball (0:ℂ) 1 ∩ ball u (ρ ^ n) ∈ 𝓝 z := by
      apply (isOpen_ball.inter isOpen_ball).mem_nhds
      refine ⟨hz, ?_⟩
      rw [mem_ball, dist_eq_norm]
      linarith
    filter_upwards [hmem] with w hw
    have hwu : ‖w - u‖ < ρ ^ n := by rw [← dist_eq_norm]; exact hw.2
    rw [heq w hw.1 hwu]
  rw [(hloc.iteratedDeriv 2).eq_of_nhds]
  have hzu0 : 0 < ‖z - u‖ := by
    have hne : z ≠ u := by
      intro h
      rw [h, hu] at hz1
      exact lt_irrefl _ hz1
    exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  set R := ‖z - u‖ / 2 with hR
  have hRpos : 0 < R := by positivity
  have hprop : ∀ w ∈ closedBall z R, 1 - starRingEnd ℂ u * w ∈ slitPlane ∧
      ‖w - u‖ ≤ 3 * R ∧ ‖T w‖ < r0 ∧ ‖T w‖ ^ n = ‖w - u‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : ‖w - z‖ < ‖z - u‖ := by linarith
    have h2 : ‖w - u‖ ≤ 3 * R := by
      calc ‖w - u‖ = ‖(w - z) + (z - u)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - z‖ + ‖z - u‖ := norm_add_le _ _
        _ ≤ 3 * R := by linarith
    have h3 : ‖T w‖ ^ n = ‖w - u‖ := by
      rw [← norm_pow]
      show ‖((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ n‖ = ‖w - u‖
      rw [one_div, Complex.cpow_nat_inv_pow _ hn.ne', norm_one_sub u w hu]
    have h4 : ‖T w‖ ^ n < r0 ^ n := by rw [h3]; linarith
    exact ⟨slit_near u z w hu hz1 h1, h2, lt_of_pow_lt_pow_left₀ n hr0pos.le h4, h3⟩
  have hEdiff : DifferentiableOn ℂ E (closedBall z R) := by
    intro w hw
    obtain ⟨hs, _, ht, _⟩ := hprop w hw
    have hTd : DifferentiableAt ℂ T w :=
      (hasDerivAt_T (starRingEnd ℂ u) ((1:ℂ) / n) w hs).differentiableAt
    have hHd : DifferentiableAt ℂ H (T w) :=
      hH.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; exact lt_of_lt_of_le ht (min_le_left _ _)))
    apply DifferentiableAt.differentiableWithinAt
    exact (hHd.comp w hTd).sub
      (DifferentiableAt.fun_sum (fun k _ => (differentiableAt_const _).mul (hTd.pow k)))
  have hbound : ∀ w ∈ sphere z R, ‖E w‖ ≤ C * (3 * R) ^ 2 := by
    intro w hw
    obtain ⟨_, h2, ht, h3⟩ := hprop w (sphere_subset_closedBall hw)
    have hb := hεb (y := T w)
      (by rw [dist_zero_right]; exact lt_of_lt_of_le ht (min_le_right _ _))
    simp only [zero_add, norm_pow, norm_norm] at hb
    have hps : p.partialSum (2 * n) (T w)
        = ∑ k ∈ Finset.range (2 * n), p.coeff k * T w ^ k := by
      simp only [FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hps] at hb
    have h4 : ‖T w‖ ^ (2 * n) = ‖w - u‖ ^ 2 := by rw [mul_comm, pow_mul, h3]
    rw [h4] at hb
    calc ‖E w‖ ≤ C * ‖w - u‖ ^ 2 := hb
      _ ≤ C * (3 * R) ^ 2 := by gcongr
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRpos
    (hEdiff.diffContOnCl_ball subset_rfl) hbound
  calc ‖iteratedDeriv 2 E z‖ ≤ (Nat.factorial 2 : ℝ) * (C * (3 * R) ^ 2) / R ^ 2 := hc
    _ = 18 * C := by
      rw [Nat.factorial_two]
      field_simp
      ring

lemma key (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hloc : ∀ u : ℂ, ‖u‖ = 1 → ∃ (n : ℕ) (ρ : ℝ) (H : ℂ → ℂ), 0 < n ∧ 0 < ρ ∧
        DifferentiableOn ℂ H (ball 0 ρ) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖z - u‖ < ρ ^ n →
          f z = H ((1 - starRingEnd ℂ u * z) ^ ((1 : ℂ) / n))) :
    Good f := by
  have hloc2 : ∀ u : ℂ, ‖u‖ = 1 → ∃ n : ℕ, ∃ c : ℕ → ℂ, ∃ δ > (0:ℝ), ∃ M : ℝ,
      ∀ z ∈ ball (0:ℂ) 1, ‖z - u‖ < δ →
        ‖iteratedDeriv 2 (fun w => f w - ∑ k ∈ Finset.range (2 * n),
          c k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n)) ^ k) z‖ ≤ M := by
    intro u hu
    obtain ⟨n, ρ, H, hn, hρ, hH, heq⟩ := hloc u hu
    exact ⟨n, local_bound f u hu n hn ρ hρ H hH heq⟩
  choose! n c δ hδ M hM using hloc2
  obtain ⟨S, hST, hcov⟩ := (isCompact_sphere (0:ℂ) 1).elim_nhds_subcover
    (fun u => ball u (δ u)) (fun u hu => ball_mem_nhds u (hδ u (mem_sphere_zero_iff_norm.1 hu)))
  have hS1 : ∀ u ∈ S, ‖u‖ = 1 := fun u hu => mem_sphere_zero_iff_norm.1 (hST u hu)
  set P : ℂ → ℂ → ℂ := fun u w => ∑ k ∈ Finset.range (2 * n u),
    c u k * ((1 - starRingEnd ℂ u * w) ^ ((1:ℂ) / n u)) ^ k with hP
  have hPgood : ∀ u ∈ S, Good (P u) := fun u hu => good_P u (hS1 u hu) (n u) (c u)
  have hΦ : Good (fun w => ∑ u ∈ S, P u w) := good_sum S P hPgood
  set g : ℂ → ℂ := fun w => f w - ∑ u ∈ S, P u w with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hf.sub hΦ.1
  have hlocal : ∀ v ∈ closedBall (0:ℂ) 1, ∃ N ∈ 𝓝 v, ∃ B : ℝ, ∀ z ∈ N, z ∈ ball (0:ℂ) 1 →
      ‖iteratedDeriv 2 g z‖ ≤ B := by
    intro v hv
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with hv1 | hv1
    · obtain ⟨N, hN, B, hB⟩ := loc_bdd g (ball 0 1) isOpen_ball hgd v (mem_ball_zero_iff.2 hv1)
      exact ⟨N, hN, B, fun z hz _ => hB z hz⟩
    · obtain ⟨i, hiS, hvi, hiv⟩ : ∃ i ∈ S, v ∈ ball i (δ i) ∧ (v ∈ S → i = v) := by
        by_cases hvS : v ∈ S
        · exact ⟨v, hvS, mem_ball_self (hδ v hv1), fun _ => rfl⟩
        · have hmem := hcov (mem_sphere_zero_iff_norm.2 hv1)
          simp only [Set.mem_iUnion] at hmem
          obtain ⟨i, hi, hvi⟩ := hmem
          exact ⟨i, hi, hvi, fun h => absurd h hvS⟩
      set W : Set ℂ := ⋂ u ∈ S.erase i, (fun w => 1 - starRingEnd ℂ u * w) ⁻¹' slitPlane
        with hW
      have hWo : IsOpen W :=
        isOpen_biInter_finset (fun u _ => isOpen_slitPlane.preimage (by fun_prop))
      have hvW : v ∈ W := by
        simp only [hW, Set.mem_iInter, Set.mem_preimage]
        intro u hu
        have huS := Finset.mem_of_mem_erase hu
        have hui := Finset.ne_of_mem_erase hu
        have hvu : v ≠ u := by
          rintro rfl
          exact hui (hiv huS).symm
        exact slit_circle u v (hS1 u huS) hv1 hvu
      have hQd : DifferentiableOn ℂ (fun w => ∑ u ∈ S.erase i, P u w) W := by
        intro w hw
        simp only [hW, Set.mem_iInter, Set.mem_preimage] at hw
        apply DifferentiableAt.differentiableWithinAt
        exact DifferentiableAt.fun_sum (fun u hu => P_diffAt u (n u) (c u) w (hw u hu))
      obtain ⟨N1, hN1, B1, hB1⟩ := loc_bdd _ W hWo hQd v hvW
      refine ⟨N1 ∩ ball i (δ i), inter_mem hN1 (isOpen_ball.mem_nhds hvi), M i + B1, ?_⟩
      intro z hz hz1
      have hgeq : g = fun w => (f w - P i w) - ∑ u ∈ S.erase i, P u w := by
        funext w
        have hadd := Finset.add_sum_erase S (fun u => P u w) hiS
        simp only [hg]
        rw [← hadd]
        ring
      have hPi : DifferentiableOn ℂ (fun w => f w - P i w) (ball 0 1) := hf.sub (hPgood i hiS).1
      have hQ1 : DifferentiableOn ℂ (fun w => ∑ u ∈ S.erase i, P u w) (ball 0 1) :=
        (good_sum (S.erase i) P (fun u hu => hPgood u (Finset.mem_of_mem_erase hu))).1
      rw [hgeq, iteratedDeriv_fun_sub
        ((hPi.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz1))
        ((hQ1.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz1))]
      have h1 : ‖iteratedDeriv 2 (fun w => f w - P i w) z‖ ≤ M i :=
        hM i (hS1 i hiS) z hz1 (by rw [← dist_eq_norm]; exact hz.2)
      have h2 := hB1 z hz.1
      calc _ ≤ ‖iteratedDeriv 2 (fun w => f w - P i w) z‖
            + ‖iteratedDeriv 2 (fun w => ∑ u ∈ S.erase i, P u w) z‖ := norm_sub_le _ _
        _ ≤ M i + B1 := add_le_add h1 h2
  choose! N hN B hB using hlocal
  obtain ⟨S2, hS2, hcov2⟩ := (isCompact_closedBall (0:ℂ) 1).elim_nhds_subcover N hN
  have hgM : ∀ z ∈ ball (0:ℂ) 1, ‖iteratedDeriv 2 g z‖ ≤ ∑ v ∈ S2, |B v| := by
    intro z hz
    have hmem := hcov2 (ball_subset_closedBall hz)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨v, hv, hzv⟩ := hmem
    calc ‖iteratedDeriv 2 g z‖ ≤ B v := hB v (hS2 v hv) z hzv hz
      _ ≤ |B v| := le_abs_self _
      _ ≤ ∑ v ∈ S2, |B v| :=
        Finset.single_le_sum (f := fun v => |B v|) (fun v _ => abs_nonneg _) hv
  have hgG : Good g := ⟨hgd, coeff_summable g hgd _ hgM⟩
  have hsum : Good (fun z => g z + ∑ u ∈ S, P u z) := good_add hgG hΦ
  have hfe : (fun z => g z + ∑ u ∈ S, P u z) = f := by
    funext z
    simp only [hg]
    ring
  rw [hfe] at hsum
  exact hsum

end OMA.S_mo_130629.Aux

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_130629.main := by
  intro f hf hloc
  have hG := OMA.S_mo_130629.Aux.key f hf hloc
  have hsum := hG.2
  have hb : ∀ (m : ℕ) (z : ℂ), z ∈ closedBall (0:ℂ) 1 →
      ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 * z ^ m‖
        ≤ ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0‖ := by
    intro m z hz
    rw [norm_mul, norm_pow]
    have hz1 : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
    calc _ ≤ ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0‖ * 1 := by gcongr
      _ = _ := mul_one _
  have hU := tendstoUniformlyOn_tsum_nat hsum hb
  refine ⟨fun z => ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 * z ^ m, ?_, ?_, hsum, hU⟩
  · refine hU.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun N => ?_)))
    exact (continuous_finsetSum _
      (fun m _ => continuous_const.mul (continuous_pow m))).continuousOn
  · intro z hz
    have h := Complex.taylorSeries_eq_on_ball' hz hf
    simp only [sub_zero] at h
    exact h
