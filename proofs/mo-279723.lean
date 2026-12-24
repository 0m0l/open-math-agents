import OMAStatements.S_mo_279723
import Mathlib
-- Credit: @pankajarm
namespace OMA.P279723
open scoped ContDiff Topology
open Filter Set


theorem line_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : ℝ × ℝ → F) (hφ : Continuous φ)
    (h0 : ∀ x : ℝ × ℝ, x.1 * x.2 < 0 → φ x = 0) (v : ℝ) : φ (0, v) = 0 := by
  have hs : IsClosed {x : ℝ × ℝ | φ x = 0} := isClosed_eq hφ continuous_const
  rcases le_or_gt 0 v with hv | hv
  · have ht : Tendsto (fun e : ℝ => ((-e, v + e) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, v)) := by
      have hc : Continuous (fun e : ℝ => ((-e, v + e) : ℝ × ℝ)) := by fun_prop
      have := hc.tendsto 0
      simp only [neg_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hs.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun e he => h0 _ (by
      simp only [Set.mem_Ioi] at he; simp only; nlinarith))
  · have ht : Tendsto (fun e : ℝ => ((e, v) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, v)) := by
      have hc : Continuous (fun e : ℝ => ((e, v) : ℝ × ℝ)) := by fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hs.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun e he => h0 _ (by
      simp only [Set.mem_Ioi] at he; simp only; nlinarith))

theorem isOpen_W : IsOpen {x : ℝ × ℝ | x.1 * x.2 < 0} :=
  isOpen_lt (continuous_fst.mul continuous_snd) continuous_const

theorem fderiv_W {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F) (h0 : ∀ x : ℝ × ℝ, x.1 * x.2 < 0 → g x = 0) :
    ∀ x : ℝ × ℝ, x.1 * x.2 < 0 → fderiv ℝ g x = 0 := by
  intro x hx
  have he : g =ᶠ[𝓝 x] fun _ => (0 : F) :=
    Filter.eventuallyEq_of_mem (isOpen_W.mem_nhds hx) (fun y hy => h0 y hy)
  rw [he.fderiv_eq]; simp

noncomputable def cut {F : Type*} [NormedAddCommGroup F] (g : ℝ × ℝ → F) (x : ℝ × ℝ) : F := if 0 < x.1 then g x else 0

theorem hasFDerivAt_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F) (hg : Differentiable ℝ g)
    (hgc : Continuous (fderiv ℝ g)) (h0 : ∀ x : ℝ × ℝ, x.1 * x.2 < 0 → g x = 0) (x : ℝ × ℝ) :
    HasFDerivAt (cut g) (cut (fderiv ℝ g) x) x := by
  rcases lt_trichotomy x.1 0 with hx | hx | hx
  · have he : cut g =ᶠ[𝓝 x] fun _ => (0 : F) := by
      refine Filter.eventuallyEq_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hx) ?_
      intro y hy; simp only [Set.mem_setOf_eq] at hy; simp [cut, not_lt.mpr hy.le]
    have : cut (fderiv ℝ g) x = 0 := by simp [cut, not_lt.mpr hx.le]
    rw [this]; exact (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq he
  · obtain ⟨x1, x2⟩ := x
    simp only at hx; subst hx
    have hg0 : g (0, x2) = 0 := line_zero g hg.continuous h0 x2
    have hd0 : fderiv ℝ g (0, x2) = 0 := line_zero _ hgc (fderiv_W g h0) x2
    have : cut (fderiv ℝ g) (0, x2) = 0 := by simp [cut]
    rw [this]
    have hgx : HasFDerivAt g (0 : ℝ × ℝ →L[ℝ] F) (0, x2) := by
      rw [← hd0]; exact (hg _).hasFDerivAt
    refine HasFDerivAt.of_isLittleO ?_
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hgx.isLittleO
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
    have hc0 : cut g (0, x2) = 0 := by simp [cut]
    simp only [hc0, hg0, ContinuousLinearMap.zero_apply, sub_zero, one_mul]
    unfold cut; split_ifs <;> simp
  · have he : cut g =ᶠ[𝓝 x] g := by
      refine Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hx) ?_
      intro y hy; simp only [Set.mem_setOf_eq] at hy; simp [cut, hy]
    have : cut (fderiv ℝ g) x = fderiv ℝ g x := by simp [cut, hx]
    rw [this]; exact (hg x).hasFDerivAt.congr_of_eventuallyEq he

theorem contDiff_cut_nat : ∀ n : ℕ, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F), ContDiff ℝ ∞ g → (∀ x : ℝ × ℝ, x.1 * x.2 < 0 → g x = 0) →
    ContDiff ℝ n (cut g) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ g hg h0
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    have hd : ∀ x, HasFDerivAt (cut g) (cut (fderiv ℝ g) x) x :=
      hasFDerivAt_cut g (hg.differentiable (by simp)) (hg.continuous_fderiv (by simp)) h0
    exact continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  | succ n ih =>
    intro F _ _ g hg h0
    have hd : ∀ x, HasFDerivAt (cut g) (cut (fderiv ℝ g) x) x :=
      hasFDerivAt_cut g (hg.differentiable (by simp)) (hg.continuous_fderiv (by simp)) h0
    have hfd : fderiv ℝ (cut g) = cut (fderiv ℝ g) := funext fun x => (hd x).fderiv
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [hfd]
    exact ih _ (hg.fderiv_right (by simp)) (fderiv_W g h0)

theorem contDiff_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x : ℝ × ℝ, x.1 * x.2 < 0 → g x = 0) :
    ContDiff ℝ ∞ (cut g) :=
  contDiff_infty.mpr fun n => contDiff_cut_nat n g hg h0

end OMA.P279723
namespace OMA.P279723
open scoped ContDiff Topology
open Filter Set OMA.S_mo_279723

theorem zero_axis (f : V → ℝ) (hf : invariant f) : ∀ a : ℝ, f (a, 0) = f (0, 0) := by
  obtain ⟨hs, hsc, hsw⟩ := hf
  have hpos : ∀ a : ℝ, 0 < a → f (a, 0) = f (1, 0) := by
    intro a ha; have := hsc a ha 1 0; simpa using this
  have hneg : ∀ a : ℝ, 0 < a → f (-a, 0) = f (-1, 0) := by
    intro a ha; have := hsc a ha (-1) 0; simpa using this
  have hc : Continuous fun a : ℝ => f (a, 0) := hs.continuous.comp (by fun_prop)
  have h1 : f (0, 0) = f (1, 0) := by
    have t1 : Tendsto (fun a : ℝ => f (a, 0)) (𝓝[>] 0) (𝓝 (f (0, 0))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun a ha => (hpos a ha).symm
  have h2 : f (0, 0) = f (-1, 0) := by
    have hc' : Continuous fun a : ℝ => f (-a, 0) := hs.continuous.comp (by fun_prop)
    have t1 : Tendsto (fun a : ℝ => f (-a, 0)) (𝓝[>] 0) (𝓝 (f (0, 0))) := by
      have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun a ha => (hneg a ha).symm
  intro a
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have := hneg (-a) (by linarith); simp only [neg_neg] at this; rw [this, h2]
  · rw [ha]
  · rw [hpos a ha, h1]

theorem K1 (f : V → ℝ) (hf : invariant f) (x1 x2 : ℝ) (h : 0 < x1) :
    f (x1, x2) = f (1, x1 * x2) := by
  have := hf.2.1 x1 h 1 (x1 * x2)
  rw [← this]; congr 1; ext <;> simp; field_simp

theorem K2 (f : V → ℝ) (hf : invariant f) (x1 x2 : ℝ) (h : x1 < 0) :
    f (x1, x2) = f (-1, -(x1 * x2)) := by
  have := hf.2.1 (-x1) (by linarith) (-1) (-(x1 * x2))
  have hx : x1 ≠ 0 := h.ne
  rw [← this]; congr 1; ext <;> simp; field_simp

theorem part1 (f : V → ℝ) (hf : invariant f) :
    compatible (branches f) ∧ joinSheets (branches f) = f := by
  have Z := zero_axis f hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact hf.1.comp (by fun_prop)
  · exact hf.1.comp (by fun_prop)
  · intro s hs
    simp only [branches]
    rcases hs.lt_or_eq with hs | hs
    · rw [hf.2.2 s 1, K2 f hf s 1 hs]; simp
    · subst hs; simp [Z]
  · funext x
    obtain ⟨x1, x2⟩ := x
    simp only [joinSheets, branches]
    rcases lt_trichotomy x1 0 with h | h | h
    · rw [if_neg (by linarith), K2 f hf x1 x2 h]
    · subst h; simp only [lt_irrefl, if_false, zero_mul, neg_zero]
      rw [Z, hf.2.2 x2 0, Z x2]
    · rw [if_pos h, K1 f hf x1 x2 h]

theorem part2 (p : (ℝ → ℝ) × (ℝ → ℝ)) (hp : compatible p) :
    invariant (joinSheets p) ∧ branches (joinSheets p) = p := by
  obtain ⟨h1, h2, h12⟩ := hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have e : joinSheets p = fun x => p.2 (x.1 * x.2) +
        cut (fun x : ℝ × ℝ => p.1 (x.1 * x.2) - p.2 (x.1 * x.2)) x := by
      funext x; unfold joinSheets cut; split_ifs <;> ring
    rw [e]
    refine (h2.comp (by fun_prop)).add (contDiff_cut _ ?_ ?_)
    · exact (h1.comp (by fun_prop)).sub (h2.comp (by fun_prop))
    · intro x hx; simp [h12 _ hx.le]
  · intro a ha u v
    simp only [joinSheets]
    have e : a * u * (v / a) = u * v := by field_simp
    rw [e]
    by_cases hu : 0 < u
    · rw [if_pos (mul_pos ha hu), if_pos hu]
    · rw [if_neg (by nlinarith), if_neg hu]
  · intro u v
    simp only [joinSheets]
    rw [mul_comm v u]
    by_cases hu : 0 < u <;> by_cases hv : 0 < v <;> simp only [hu, hv, if_true, if_false]
    · exact (h12 _ (by nlinarith)).symm
    · exact h12 _ (by nlinarith)
  · ext s <;> simp [branches, joinSheets]

theorem part3 (f : V → ℝ) (hf : invariant f) : ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ x : V, f x ^ 2 - a (x.1 * x.2) * f x + b (x.1 * x.2) = 0 := by
  obtain ⟨⟨c1, c2, _⟩, hj⟩ := part1 f hf
  refine ⟨fun t => (branches f).1 t + (branches f).2 t, fun t => (branches f).1 t * (branches f).2 t,
    c1.add c2, c1.mul c2, ?_⟩
  intro x
  have := congrFun hj x
  rw [← this]; unfold joinSheets; split_ifs <;> ring

end OMA.P279723
namespace OMA.P279723
open scoped ContDiff Topology
open Filter Set

theorem flat_bound : ∀ m : ℕ, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t ≤ 0, g t = 0) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 2, |g t| ≤ K * t ^ m := by
  intro m
  induction m with
  | zero =>
    intro g hg _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuous.continuousOn (s := Icc (0 : ℝ) 2))
    refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
    have := hC t ht
    rw [Real.norm_eq_abs] at this
    simp only [pow_zero, mul_one]; exact this.trans (le_max_left _ _)
  | succ m ih =>
    intro g hg h0
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have hd0 : ∀ t ≤ 0, deriv g t = 0 := by
      have hsub : Iio (0 : ℝ) ⊆ {t | deriv g t = 0} := by
        intro t ht
        have he : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) (fun y hy => h0 y (le_of_lt hy))
        simp only [Set.mem_setOf_eq]
        rw [he.deriv_eq]; simp
      have hcl : IsClosed {t | deriv g t = 0} := isClosed_eq hd.continuous continuous_const
      intro t ht
      have := closure_minimal hsub hcl
      rw [closure_Iio] at this
      exact this ht
    obtain ⟨K, hK0, hK⟩ := ih (deriv g) hd hd0
    refine ⟨K, hK0, fun t ht => ?_⟩
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := t)
      (f' := deriv g) (C := K * t ^ m)
      (fun x _ => (hdiff x).hasDerivAt.hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]
        refine (hK x ⟨hx.1, by linarith [hx.2, ht.2]⟩).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le m) hK0) t
      ⟨ht.1, le_rfl⟩
    rw [h0 0 le_rfl, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    rw [pow_succ, ← mul_assoc]; exact hmv

noncomputable def psi (x : ℝ) : ℝ := expNegInvGlue ((x - 1) * (3 - x))

theorem psi_smooth : ContDiff ℝ ∞ psi :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (by fun_prop)

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := expNegInvGlue.nonneg _

theorem psi_le_one (x : ℝ) (hx : x ≤ 1) : psi x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

theorem psi_two : 0 < psi 2 := expNegInvGlue.pos_of_pos (by norm_num)

theorem psi_support : HasCompactSupport psi := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 3)) fun x hx => ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  refine expNegInvGlue.zero_of_nonpos ?_
  rcases hx with hx | hx <;> nlinarith

theorem psi_bound (m : ℕ) : ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ m psi y‖ ≤ B :=
  (psi_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (psi_support.iteratedFDeriv m)

theorem iter_scaled (m : ℕ) (c a x : ℝ) :
    iteratedDeriv m (fun t => c * psi (a * t)) x = c * (a ^ m * iteratedDeriv m psi (a * x)) := by
  rw [iteratedDeriv_const_mul_field c (fun t => psi (a * t))]
  rw [iteratedDeriv_comp_const_mul (psi_smooth.of_le (by exact_mod_cast le_top)) a]

theorem quarter (k m : ℕ) :
    (2 / (2 : ℝ) ^ k) ^ (m + 2) * ((2 : ℝ) ^ k) ^ m = 2 ^ (m + 2) * (1 / 4) ^ k := by
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : ((1 : ℝ) / 4) ^ k * ((2 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
  rw [div_pow, pow_add ((2 : ℝ) ^ k) m 2]
  field_simp
  linarith [h4, mul_comm (((1 : ℝ) / 4) ^ k) (((2 : ℝ) ^ k) ^ 2)]

end OMA.P279723
namespace OMA.P279723
open scoped ContDiff Topology
open Filter Set

theorem part4 : ¬ ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (g i) ∧ ∀ t ≤ 0, g i t = 0) ∧
    ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t ≤ 0, h t = 0) →
      ∃ a : Fin n → ℝ → ℝ, (∀ i, Continuous (a i)) ∧
        ∀ t, h t = ∑ i, a i t * g i t := by
  rintro ⟨n, g, hg, hrep⟩
  set S : ℝ → ℝ := fun t => ∑ i, |g i t| + expNegInvGlue t with hS
  have Spos : ∀ t, 0 < t → 0 < S t := fun t ht => by
    simp only [hS]
    have := expNegInvGlue.pos_of_pos ht
    have : 0 ≤ ∑ i, |g i t| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have Sflat : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 2, S t ≤ K * t ^ m := by
    intro m
    have hi : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 2, |g i t| ≤ K * t ^ m :=
      fun i => flat_bound m (g i) (hg i).1 (hg i).2
    choose Ki hKi0 hKi using hi
    obtain ⟨KE, hKE0, hKE⟩ := flat_bound m expNegInvGlue (expNegInvGlue.contDiff (n := ⊤))
      (fun t ht => expNegInvGlue.zero_of_nonpos ht)
    refine ⟨∑ i, Ki i + KE, add_nonneg (Finset.sum_nonneg fun i _ => hKi0 i) hKE0, fun t ht => ?_⟩
    simp only [hS]
    have h1 : ∑ i, |g i t| ≤ ∑ i, Ki i * t ^ m := Finset.sum_le_sum fun i _ => hKi i t ht
    have h2 := hKE t ht
    rw [abs_of_nonneg (expNegInvGlue.nonneg t)] at h2
    rw [add_mul, Finset.sum_mul]; linarith
  set p : ℕ → ℝ := fun k => 2 / 2 ^ k with hp
  have ppos : ∀ k, 0 < p k := fun k => by simp only [hp]; positivity
  have ple : ∀ k, p k ≤ 2 := fun k => by
    simp only [hp]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  set c : ℕ → ℝ := fun k => k * S (p k) with hc
  have cnn : ∀ k, 0 ≤ c k := fun k => mul_nonneg (Nat.cast_nonneg k) (Spos _ (ppos k)).le
  clear_value p c
  set fk : ℕ → ℝ → ℝ := fun k t => c k * psi ((2 : ℝ) ^ k * t) with hfk
  have fk_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fk k) := fun k =>
    contDiff_const.mul (psi_smooth.comp (contDiff_const.mul contDiff_id))
  have hB : ∀ m : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ m psi y‖ ≤ B := psi_bound
  choose B hBb using hB
  have hK : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 2, S t ≤ K * t ^ (m + 2) :=
    fun m => Sflat (m + 2)
  choose K hK0 hKb using hK
  set v : ℕ → ℕ → ℝ := fun m k => B m * K m * 2 ^ (m + 2) * ((k : ℝ) ^ 1 * (1 / 4) ^ k) with hv
  have Bnn : ∀ m, 0 ≤ B m := fun m => (norm_nonneg _).trans (hBb m 0)
  have hbound : ∀ (m k : ℕ) (x : ℝ), (m : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ m (fk k) x‖ ≤ v m k := by
    intro m k x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [hfk]
    rw [iter_scaled, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cnn k),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ k) ^ m)]
    have h1 : |iteratedDeriv m psi (2 ^ k * x)| ≤ B m := by
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hBb m _
    have h2 : c k ≤ k * (K m * p k ^ (m + 2)) := by
      simp only [hc]
      exact mul_le_mul_of_nonneg_left (hKb m (p k) ⟨(ppos k).le, ple k⟩) (Nat.cast_nonneg k)
    have h3 : c k * ((2 : ℝ) ^ k) ^ m ≤ k * K m * 2 ^ (m + 2) * (1 / 4) ^ k := by
      calc c k * ((2 : ℝ) ^ k) ^ m ≤ k * (K m * p k ^ (m + 2)) * ((2 : ℝ) ^ k) ^ m :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = k * K m * (p k ^ (m + 2) * ((2 : ℝ) ^ k) ^ m) := by ring
        _ = k * K m * 2 ^ (m + 2) * (1 / 4) ^ k := by
            simp only [hp]; rw [quarter]; ring
    calc c k * (((2 : ℝ) ^ k) ^ m * |iteratedDeriv m psi (2 ^ k * x)|)
        = (c k * ((2 : ℝ) ^ k) ^ m) * |iteratedDeriv m psi (2 ^ k * x)| := by ring
      _ ≤ (k * K m * 2 ^ (m + 2) * (1 / 4) ^ k) * B m :=
          mul_le_mul h3 h1 (abs_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hK0 m)) (by positivity)) (by positivity))
      _ = v m k := by simp only [hv]; ring
  have hsum : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ → Summable (v m) := by
    intro m _
    have := (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 4 : ℝ)) (by norm_num)).mul_left (B m * K m * 2 ^ (m + 2))
    simpa only [hv] using this
  set h : ℝ → ℝ := fun t => ∑' k, fk k t with hh
  have h_smooth : ContDiff ℝ ∞ h := contDiff_tsum fk_smooth hsum hbound
  have h_zero : ∀ t ≤ 0, h t = 0 := by
    intro t ht
    simp only [hh, hfk]
    have : ∀ k, c k * psi ((2 : ℝ) ^ k * t) = 0 := fun k => by
      rw [psi_le_one _ (by nlinarith [(by positivity : (0 : ℝ) < 2 ^ k)]), mul_zero]
    simp [this]
  obtain ⟨a, ha, hrepr⟩ := hrep h h_smooth h_zero
  have hFc : Continuous fun t => ∑ i, |a i t| :=
    continuous_finset_sum _ fun i _ => (ha i).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFc.continuousOn (s := Icc (0 : ℝ) 2))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩)
  have hupper : ∀ t ∈ Icc (0 : ℝ) 2, h t ≤ C * S t := by
    intro t ht
    have hai : ∀ i, |a i t| ≤ C := by
      intro i
      have h1 := hC t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h1
      exact (Finset.single_le_sum (f := fun i => |a i t|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans h1
    rw [hrepr t]
    calc ∑ i, a i t * g i t ≤ ∑ i, C * |g i t| := Finset.sum_le_sum fun i _ => by
          calc a i t * g i t ≤ |a i t * g i t| := le_abs_self _
            _ = |a i t| * |g i t| := abs_mul _ _
            _ ≤ C * |g i t| := mul_le_mul_of_nonneg_right (hai i) (abs_nonneg _)
      _ = C * ∑ i, |g i t| := by rw [Finset.mul_sum]
      _ ≤ C * S t := by
          simp only [hS]
          exact mul_le_mul_of_nonneg_left (by linarith [expNegInvGlue.nonneg t]) hC0
  have hlower : ∀ k, c k * psi 2 ≤ h (p k) := by
    intro k
    have hnn : ∀ j, 0 ≤ fk j (p k) := fun j => mul_nonneg (cnn j) (psi_nonneg _)
    have hs : Summable fun j => fk j (p k) := by
      refine Summable.of_nonneg_of_le hnn (fun j => ?_) (hsum 0 le_top)
      have := hbound 0 j (p k) le_top
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hnn j)] at this
      exact this
    have e : fk k (p k) = c k * psi 2 := by
      simp only [hfk, hp]
      congr 2; field_simp
    rw [← e]
    exact hs.le_tsum k (fun j _ => hnn j)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / psi 2)
  have h1 := (hlower k).trans (hupper (p k) ⟨(ppos k).le, ple k⟩)
  simp only [hc] at h1
  have hSp := Spos _ (ppos k)
  have h2 : (k : ℝ) * psi 2 ≤ C := by
    have : (k * psi 2) * S (p k) ≤ C * S (p k) := by linarith
    exact le_of_mul_le_mul_right this hSp
  rw [div_lt_iff₀ psi_two] at hk
  linarith

end OMA.P279723

theorem OMA.solution : type_of% @OMA.S_mo_279723.main :=
  ⟨OMA.P279723.part1, OMA.P279723.part2, OMA.P279723.part3, OMA.P279723.part4⟩
