import OMAStatements.S_mo_222716

open Complex Set Filter Function Metric
open scoped Topology BigOperators Real ContDiff ComplexConjugate

namespace OMA.S_mo_222716

private noncomputable def rotationLinear (a : ℝ) : Domain →L[ℝ] Domain :=
  ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    ((ContinuousLinearMap.mul ℝ ℂ ((a : ℂ) * Complex.I)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private theorem rotationGrowth (a : ℝ) : HasTemperateGrowth (rotationField a) :=
  (rotationLinear a).hasTemperateGrowth

private noncomputable def operator (a : ℝ) : Schwartz →L[ℝ] Schwartz :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ ℂ).flip (rotationGrowth a)).comp
    (SchwartzMap.fderivCLM ℝ Domain ℂ)

private theorem operator_apply (a : ℝ) (f : Schwartz) (z : Domain) :
    operator a f z = fderiv ℝ (f : Domain → ℂ) z (rotationField a z) := by
  simp [operator]

private noncomputable def radius (n : ℕ) : ℝ := n + 1

private noncomputable def center (n : ℕ) : ℝ := 2 * radius n ^ 2

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_ge_one (n : ℕ) : 1 ≤ radius n := by
  unfold radius
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem center_gap {n m : ℕ} (h : n < m) : center n + 4 ≤ center m := by
  have hr : radius n + 1 ≤ radius m := by
    unfold radius
    have hn : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith
  have hpow : (radius n + 1) ^ 2 ≤ radius m ^ 2 := by gcongr; exact (radius_pos n).le.trans (by linarith)
  unfold center
  nlinarith [radius_ge_one n]

private noncomputable def energy (z : Domain) : ℝ := normSq z.1 + normSq z.2

private theorem energy_smooth : ContDiff ℝ ∞ energy := by
  have hre : ContDiff ℝ ∞ (re : ℂ → ℝ) := reCLM.contDiff
  have him : ContDiff ℝ ∞ (im : ℂ → ℝ) := imCLM.contDiff
  have hnorm : ContDiff ℝ ∞ normSq := (hre.mul hre).add (him.mul him)
  exact (hnorm.comp contDiff_fst).add (hnorm.comp contDiff_snd)

private theorem norm_sq_le_energy (z : Domain) : ‖z‖ ^ 2 ≤ energy z := by
  rw [energy, normSq_eq_norm_sq, normSq_eq_norm_sq, Prod.norm_def]
  obtain h | h := le_total ‖z.1‖ ‖z.2‖
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖z.2‖]

private noncomputable def cutoff (n : ℕ) : ContDiffBump (center n) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def modeFn (n p q : ℕ) (z : Domain) : ℂ :=
  (cutoff n (energy z) : ℂ) * (z.1 ^ p * (conj z.2) ^ q)

private theorem modeFn_smooth (n p q : ℕ) : ContDiff ℝ ∞ (modeFn n p q) := by
  have hc : ContDiff ℝ ∞ (fun z => cutoff n (energy z)) := (cutoff n).contDiff.comp energy_smooth
  have hconj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := conjCLE.contDiff
  have hofReal : ContDiff ℝ ∞ (ofReal : ℝ → ℂ) := ofRealCLM.contDiff
  exact (hofReal.comp hc).mul (contDiff_fst.pow p |>.mul ((hconj.comp contDiff_snd).pow q))

private theorem modeFn_zero (n p q : ℕ) (z : Domain)
    (hz : 1 / 2 ≤ dist (energy z) (center n)) : modeFn n p q z = 0 := by
  have hc : cutoff n (energy z) = 0 := by
    by_contra hc
    have hm : energy z ∈ support (cutoff n : ℝ → ℝ) := hc
    rw [(cutoff n).support_eq] at hm
    exact not_lt_of_ge hz hm
  simp [modeFn, hc]

private theorem modeFn_compact (n p q : ℕ) : HasCompactSupport (modeFn n p q) := by
  apply (isCompact_closedBall (0 : Domain) (center n + 2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hd : dist (energy z) (center n) < 1 / 2 := by
    by_contra! h
    exact hz (modeFn_zero n p q z h)
  rw [Real.dist_eq] at hd
  have henergy : energy z < center n + 1 / 2 := by linarith [le_abs_self (energy z - center n)]
  rw [mem_closedBall, dist_zero_right]
  nlinarith [(norm_sq_le_energy z), sq_nonneg (‖z‖ - 1 / 2)]

private noncomputable def mode (n p q : ℕ) : Schwartz :=
  (modeFn_compact n p q).toSchwartzMap (modeFn_smooth n p q)

private noncomputable def phase (v t : ℝ) : ℂ := exp ((v * t : ℝ) * I)

private theorem phase_norm (v t : ℝ) : ‖phase v t‖ = 1 := norm_exp_ofReal_mul_I _

private theorem phase_deriv (v t : ℝ) :
    HasDerivAt (phase v) (((v : ℂ) * I) * phase v t) t := by
  have hreal := (hasDerivAt_id t).const_mul v
  have hcomplex := hreal.ofReal_comp.mul_const I
  change HasDerivAt (fun s : ℝ => exp ((↑(v * s) : ℂ) * I)) _ t
  simpa [id, phase, mul_comm] using hcomplex.cexp

private noncomputable def flow (a : ℝ) (z : Domain) (t : ℝ) : Domain :=
  (phase 1 t * z.1, phase a t * z.2)

private theorem flow_zero (a : ℝ) (z : Domain) : flow a z 0 = z := by simp [flow, phase]

private theorem flow_deriv (a : ℝ) (z : Domain) (t : ℝ) :
    HasDerivAt (flow a z) (rotationField a (flow a z t)) t := by
  change HasDerivAt (fun s => (phase 1 s * z.1, phase a s * z.2)) _ t
  simpa only [rotationField, flow, ofReal_one, one_mul, mul_assoc] using
    ((phase_deriv 1 t).mul_const z.1).prodMk ((phase_deriv a t).mul_const z.2)

private theorem flow_norm (a : ℝ) (z : Domain) (t : ℝ) : ‖flow a z t‖ = ‖z‖ := by
  simp [Prod.norm_def, flow, phase_norm]

private theorem flow_energy (a : ℝ) (z : Domain) (t : ℝ) : energy (flow a z t) = energy z := by
  simp [energy, flow, normSq_eq_norm_sq, phase_norm]

private noncomputable def frequency (a : ℝ) (p q : ℕ) : ℝ := (p : ℝ) - a * (q : ℝ)

private theorem phase_add (v w t : ℝ) : phase (v + w) t = phase v t * phase w t := by
  unfold phase
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem phase_pow (v t : ℝ) (n : ℕ) : phase v t ^ n = phase ((n : ℝ) * v) t := by
  unfold phase
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_conj (v t : ℝ) : conj (phase v t) = phase (-v) t := by
  unfold phase
  rw [← exp_conj]
  simp

private theorem mode_flow (a : ℝ) (n p q : ℕ) (z : Domain) (t : ℝ) :
    mode n p q (flow a z t) = phase (frequency a p q) t * mode n p q z := by
  change modeFn n p q (flow a z t) = phase (frequency a p q) t * modeFn n p q z
  simp only [modeFn, flow_energy]
  simp only [flow, mul_pow, map_mul, phase_conj, phase_pow]
  have heq : (p : ℝ) * 1 + (q : ℝ) * -a = frequency a p q := by unfold frequency; ring
  rw [← heq, phase_add]
  ac_rfl

private theorem derivative_along (a : ℝ) (f : Schwartz) (z : Domain) (t : ℝ) :
    HasDerivAt (fun s => f (flow a z s)) (operator a f (flow a z t)) t := by
  rw [operator_apply]
  exact (f.hasFDerivAt _).comp_hasDerivAt t (flow_deriv a z t)

private theorem operator_mode (a : ℝ) (n p q : ℕ) :
    operator a (mode n p q) = (((frequency a p q : ℝ) : ℂ) * I) • mode n p q := by
  ext z
  have h := derivative_along a (mode n p q) z 0
  have h' := (phase_deriv (frequency a p q) 0).mul_const (mode n p q z)
  simp only [phase, mul_zero, ofReal_zero, zero_mul, exp_zero, mul_one] at h'
  have heq : (fun t => mode n p q (flow a z t)) = fun t => phase (frequency a p q) t * mode n p q z :=
    funext (mode_flow a n p q z)
  rw [heq, flow_zero] at h
  exact h.unique h'

private theorem operator_mode_zero (a : ℝ) (n p q : ℕ) (x : Domain)
    (hx : 1 / 2 ≤ dist (energy x) (center n)) : operator a (mode n p q) x = 0 := by
  rw [operator_mode]
  change (_ : ℂ) * modeFn n p q x = 0
  rw [modeFn_zero n p q x hx, mul_zero]

private def indices (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).product (Finset.range (n + 1))

private noncomputable def size (n p q : ℕ) : ℝ :=
  1 + ∑ ij ∈ indices n, SchwartzMap.seminorm ℂ ij.1 ij.2 (mode n p q)

private theorem seminorm_mode_le_size {n p q k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) :
    SchwartzMap.seminorm ℂ k j (mode n p q) ≤ size n p q := by
  have hm : (k, j) ∈ indices n := by simp [indices, hk, hj]
  have hs := Finset.single_le_sum (f := fun ij : ℕ × ℕ => SchwartzMap.seminorm ℂ ij.1 ij.2 (mode n p q))
    (fun _ _ => apply_nonneg _ _) hm
  unfold size
  linarith

private noncomputable def tolerance (n : ℕ) : ℝ := (radius n)⁻¹

private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := inv_pos.mpr (radius_pos n)

private noncomputable def goodAt (n p q : ℕ) : Set ℝ :=
  {a | frequency a p q ≠ 0 ∧ |frequency a p q| * size n p q < tolerance n}

private theorem frequency_continuous (p q : ℕ) : Continuous fun a => frequency a p q := by
  unfold frequency
  fun_prop

private theorem goodAt_open (n p q : ℕ) : IsOpen (goodAt n p q) := by
  have hf := frequency_continuous p q
  exact (isOpen_ne_fun hf continuous_const).inter (isOpen_lt (hf.abs.mul continuous_const) continuous_const)

private noncomputable def good (n : ℕ) : Set ℝ := Iio 0 ∪ ⋃ p : ℕ, ⋃ q : ℕ, goodAt n p q

private theorem good_open (n : ℕ) : IsOpen (good n) :=
  isOpen_Iio.union (isOpen_iUnion fun p => isOpen_iUnion fun q => goodAt_open n p q)

private theorem goodAt_center_mem_closure (n p q : ℕ) (hq : q ≠ 0) {r : ℝ}
    (hr : frequency r p q = 0) : r ∈ closure (goodAt n p q) := by
  have hb : |frequency r p q| * size n p q < tolerance n := by simpa [hr] using tolerance_pos n
  have hn : ∀ᶠ a in 𝓝 r, |frequency a p q| * size n p q < tolerance n :=
    ((frequency_continuous p q).abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const hb
  have he : ∀ᶠ a in 𝓝[≠] r, a ∈ goodAt n p q := by
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha har
    refine ⟨fun hf => har ?_, ha⟩
    apply mem_singleton_iff.mpr
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    apply mul_right_cancel₀ hq'
    dsimp [frequency] at hr hf
    linarith
  exact mem_closure_iff_frequently.mpr ((frequently_nhdsWithin_iff.mp he.frequently).mono fun _ h => h.1)

private theorem good_dense (n : ℕ) : Dense (good n) := by
  suffices hd : Dense (closure (good n)) from fun x => by simpa only [closure_closure] using hd x
  apply (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).mono
  rintro _ ⟨r, rfl⟩
  by_cases hr : (r : ℝ) < 0
  · exact subset_closure (Or.inl hr)
  · have hr₀ : 0 ≤ r := by exact_mod_cast le_of_not_gt hr
    have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr₀
    have hnumcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt r.den_pos)
    have hfreq : frequency (r : ℝ) r.num.toNat r.den = 0 := by
      rw [frequency, hnumcast, Rat.cast_def, div_mul_cancel₀ _ hden, sub_self]
    refine closure_mono ?_ (goodAt_center_mem_closure n _ _ (Nat.ne_of_gt r.den_pos) hfreq)
    intro a ha
    exact Or.inr (mem_iUnion.2 ⟨r.num.toNat, mem_iUnion.2 ⟨r.den, ha⟩⟩)

private theorem exists_speed : ∃ a : ℝ, 0 < a ∧ Irrational a ∧ ∀ n, ∃ p q, a ∈ goodAt n p q := by
  let G : Option ℕ → Set ℝ := fun
    | none => {a | Irrational a}
    | some n => good n
  have hGδ : ∀ i, IsGδ (G i) := by
    rintro (_ | n)
    · exact IsGδ.setOfPred_irrational
    · exact (good_open n).isGδ
  have hGdense : ∀ i, Dense (G i) := by
    rintro (_ | n)
    · exact dense_irrational
    · exact good_dense n
  obtain ⟨a, ha, ha₀⟩ := (dense_iInter_of_Gδ hGδ hGdense).exists_mem_open (U := Ioi (0 : ℝ)) isOpen_Ioi
    ⟨1, mem_Ioi.mpr zero_lt_one⟩
  refine ⟨a, ha₀, mem_iInter.mp ha none, ?_⟩
  intro n
  have hn : a ∈ good n := mem_iInter.mp ha (some n)
  rcases hn with (hn | hn)
  · exact (not_lt_of_ge (mem_Ioi.mp ha₀).le (mem_Iio.mp hn)).elim
  · simpa only [mem_iUnion] using hn

private theorem goodAt_seminorm {a : ℝ} {n p q k j : ℕ} (h : a ∈ goodAt n p q)
    (hk : k ≤ n) (hj : j ≤ n) :
    SchwartzMap.seminorm ℂ k j (operator a (mode n p q)) ≤ tolerance n := by
  rw [operator_mode, map_smul_eq_mul]
  simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (seminorm_mode_le_size hk hj) (abs_nonneg _)).trans h.2.le

private theorem distinct_centers {i j : ℕ} (h : i ≠ j) : 4 ≤ dist (center i) (center j) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [center_gap hlt])]
    linarith [center_gap hlt]
  · rw [Real.dist_eq, abs_of_nonneg (by linarith [center_gap hgt])]
    linarith [center_gap hgt]

private theorem near_one_shell (x : Domain) :
    ∃ i : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≠ i, 1 / 2 ≤ dist (energy y) (center j) := by
  have ht : ∀ᶠ y in 𝓝 x, dist (energy y) (energy x) < 1 :=
    energy_smooth.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  have hindex : ∃ i : ℕ, ∀ j ≠ i, 2 ≤ dist (energy x) (center j) := by
    by_cases h : ∃ i : ℕ, dist (energy x) (center i) < 2
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji => ?_⟩
      by_contra! hj
      have hd := dist_triangle (center j) (energy x) (center i)
      rw [dist_comm (center j) (energy x)] at hd
      linarith [distinct_centers hji]
    · exact ⟨0, fun j _ => le_of_not_gt (fun hj => h ⟨j, hj⟩)⟩
  obtain ⟨i, hi⟩ := hindex
  refine ⟨i, ht.mono fun y hy j hji => ?_⟩
  have hd := dist_triangle (energy x) (energy y) (center j)
  rw [dist_comm (energy x) (energy y)] at hd
  linarith [hi j hji]

private noncomputable def sumFn (g : ℕ → Schwartz) (x : Domain) : ℂ := ∑' i, g i x

private noncomputable def finiteSum (g : ℕ → Schwartz) (N : ℕ) : Schwartz :=
  ∑ i ∈ Finset.range N, g i

private theorem sumFn_local (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (energy x) (center i) → g i x = 0) (x : Domain) :
    ∃ i, sumFn g =ᶠ[𝓝 x] (g i : Domain → ℂ) ∧
      ∀ N, (finiteSum g N : Domain → ℂ) =ᶠ[𝓝 x]
        fun y => if i < N then g i y else 0 := by
  obtain ⟨i, hi⟩ := near_one_shell x
  refine ⟨i, hi.mono fun y hy => tsum_eq_single i (fun j hji => hzero j y (hy j hji)), ?_⟩
  intro N
  refine hi.mono fun y hy => ?_
  change (∑ j ∈ Finset.range N, g j) y = _
  rw [sum_apply]
  change _ = if i < N then g i y else 0
  by_cases h : i < N
  · rw [if_pos h]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h) (fun j _ hji => hzero j y (hy j hji))
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j hj => hzero j y (hy j (fun e => h (e ▸ Finset.mem_range.mp hj))))

private theorem bound_of_good_small (n : ℕ) : tolerance n ≤ 1 := by
  unfold tolerance
  exact inv_le_one_of_one_le₀ (radius_ge_one n)

private noncomputable def sumSchwartz (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (energy x) (center i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ tolerance i) : Schwartz where
  toFun := sumFn g
  smooth' := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨i, hi, _⟩ := sumFn_local g hzero x
    exact (g i).smooth'.contDiffAt.congr_of_eventuallyEq hi
  decay' k j := by
    let B := 1 + ∑ i ∈ Finset.range (max k j), SchwartzMap.seminorm ℂ k j (g i)
    refine ⟨B, fun x => ?_⟩
    obtain ⟨i, hi, _⟩ := sumFn_local g hzero x
    rw [(hi.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (SchwartzMap.le_seminorm ℂ k j (g i) x).trans ?_
    by_cases hm : i < max k j
    · have hb := Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℂ k j (g i))
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr hm)
      dsimp [B]
      linarith
    · have hle := le_of_not_gt hm
      have h₁ := hsmall i k j ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle)
      have h₂ := bound_of_good_small i
      have hB : 1 ≤ B := by
        dsimp [B]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => apply_nonneg _ _))
      exact h₁.trans (h₂.trans hB)

private theorem tolerance_antitone : Antitone tolerance := by
  intro n m h
  unfold tolerance
  have hnm : radius n ≤ radius m := by
    unfold radius
    gcongr
  exact inv_anti₀ (radius_pos n) hnm

private theorem seminorm_partial_sub (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (energy x) (center i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ tolerance i)
    {N k j : ℕ} (hk : k ≤ N) (hj : j ≤ N) :
    SchwartzMap.seminorm ℂ k j (finiteSum g N - sumSchwartz g hzero hsmall) ≤ tolerance N := by
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (tolerance_pos N).le
  intro x
  obtain ⟨i, hi, hp⟩ := sumFn_local g hzero x
  have he : ((finiteSum g N - sumSchwartz g hzero hsmall : Schwartz) : Domain → ℂ) =ᶠ[𝓝 x]
      fun y => (if i < N then g i y else 0) - g i y := by
    filter_upwards [hi, hp N] with y hy hy'
    change finiteSum g N y - sumFn g y = _
    rw [hy, hy']
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases h : i < N
  · simpa only [if_pos h, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      using (tolerance_pos N).le
  · simp only [if_neg h, zero_sub]
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (-(g i : Domain → ℂ)) x‖ ≤ tolerance N
    rw [iteratedFDeriv_neg_apply, norm_neg]
    have hNi := le_of_not_gt h
    exact (SchwartzMap.le_seminorm ℂ k j (g i) x).trans
      ((hsmall i k j (hk.trans hNi) (hj.trans hNi)).trans (tolerance_antitone hNi))

private theorem partial_tendsto (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (energy x) (center i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ tolerance i) :
    Tendsto (finiteSum g) atTop (𝓝 (sumSchwartz g hzero hsmall)) := by
  apply ((schwartz_withSeminorms ℂ Domain ℂ).tendsto_nhds _ _).2
  rintro ⟨k, j⟩ ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (ε⁻¹)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop j, eventually_ge_atTop L] with N hk hj hLN
  change SchwartzMap.seminorm ℂ k j (finiteSum g N - sumSchwartz g hzero hsmall) < ε
  refine (seminorm_partial_sub g hzero hsmall hk hj).trans_lt ?_
  have hNR : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
  unfold tolerance radius
  exact (inv_lt_comm₀ (by positivity) hε).2 (by linarith)

private noncomputable def base (n : ℕ) : Domain := ((radius n : ℂ), (radius n : ℂ))

private theorem norm_radius (n : ℕ) : ‖(radius n : ℂ)‖ = radius n := by
  simp [abs_of_pos (radius_pos n)]

private theorem norm_base (n : ℕ) : ‖base n‖ = radius n := by
  change max ‖(radius n : ℂ)‖ ‖(radius n : ℂ)‖ = radius n
  rw [norm_radius, max_self]

private theorem energy_base (n : ℕ) : energy (base n) = center n := by
  simp only [energy, base, normSq_eq_norm_sq, norm_radius, center]
  ring

private theorem norm_mode_base (n p q : ℕ) : 1 ≤ ‖mode n p q (base n)‖ := by
  have hb : cutoff n (center n) = 1 := (cutoff n).one_of_mem_closedBall
    (by simp [mem_closedBall, cutoff])
  change 1 ≤ ‖modeFn n p q (base n)‖
  unfold modeFn
  rw [energy_base, hb, ofReal_one, one_mul]
  simp only [base, conj_ofReal, norm_mul, norm_pow, norm_radius]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (radius_ge_one n)) (one_le_pow₀ (radius_ge_one n))

private theorem sumFn_at_center (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (energy x) (center i) → g i x = 0)
    {n : ℕ} {x : Domain} (hx : energy x = center n) : sumFn g x = g n x := by
  refine tsum_eq_single n (fun j hj => hzero j x ?_)
  rw [hx, dist_comm]
  linarith [distinct_centers hj]

private theorem phase_halfTurn {v : ℝ} (hv : v ≠ 0) : phase v (Real.pi / v) = -1 := by
  unfold phase
  rw [mul_div_cancel₀ _ hv, exp_pi_mul_I]

private theorem no_preimage (a : ℝ) (p q : ℕ → ℕ) (hf : ∀ n, a ∈ goodAt n (p n) (q n))
    (u : Schwartz) (hu : ∀ x, operator a u x = sumFn (fun n => operator a (mode n (p n) (q n))) x) :
    False := by
  let g : ℕ → Schwartz := fun n => operator a (mode n (p n) (q n))
  have hzero (n : ℕ) (x : Domain) (hx : 1 / 2 ≤ dist (energy x) (center n)) : g n x = 0 :=
    operator_mode_zero a n (p n) (q n) x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (SchwartzMap.seminorm ℂ 1 0 u)
  have hn' : SchwartzMap.seminorm ℂ 1 0 u < radius n := by dsimp [radius]; linarith
  let w := mode n (p n) (q n)
  let γ := flow a (base n)
  have hg (t : ℝ) : operator a u (γ t) = operator a w (γ t) := by
    exact (hu (γ t)).trans (sumFn_at_center g hzero ((flow_energy a (base n) t).trans (energy_base n)))
  have hd (t : ℝ) : HasDerivAt (fun s => u (γ s) - w (γ s)) 0 t := by
    change HasDerivAt ((fun s => u (γ s)) - fun s => w (γ s)) 0 t
    have h := (derivative_along a u (base n) t).sub (derivative_along a w (base n) t)
    change HasDerivAt _ (operator a u (γ t) - operator a w (γ t)) t at h
    rwa [hg t, sub_self] at h
  let T := Real.pi / frequency a (p n) (q n)
  have hconst : u (γ T) - w (γ T) = u (γ 0) - w (γ 0) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) T 0
  have hwT : w (γ T) = -w (base n) := by
    dsimp [w, γ, T]
    rw [mode_flow, phase_halfTurn (hf n).1, neg_one_mul]
  have hz₀ : γ 0 = base n := flow_zero a (base n)
  have hdifference : u (γ T) - u (γ 0) = -(w (base n) + w (base n)) := by
    rw [hwT, hz₀] at hconst
    rw [hz₀]
    linear_combination hconst
  have hnorm (t : ℝ) : ‖u (γ t)‖ < 1 := by
    have hb := SchwartzMap.norm_pow_mul_le_seminorm ℂ u 1 (γ t)
    have hr : ‖γ t‖ = radius n := (flow_norm a (base n) t).trans (norm_base n)
    rw [pow_one, hr] at hb
    by_contra! h
    have hbound := mul_le_mul_of_nonneg_left h (radius_pos n).le
    rw [mul_one] at hbound
    exact (not_le_of_gt hn') (hbound.trans hb)
  have hlarge : 2 ≤ ‖u (γ T) - u (γ 0)‖ := by
    have hbase : 1 ≤ ‖w (base n)‖ := norm_mode_base n (p n) (q n)
    rw [hdifference, norm_neg, ← two_mul, norm_mul]
    norm_num
    linarith
  linarith [norm_sub_le (u (γ T)) (u (γ 0)), hnorm T, hnorm 0]

private theorem operator_not_closed (a : ℝ) (p q : ℕ → ℕ) (hf : ∀ n, a ∈ goodAt n (p n) (q n)) :
    ¬ IsClosed (range (operator a)) := by
  let g : ℕ → Schwartz := fun n => operator a (mode n (p n) (q n))
  have hzero (n : ℕ) (x : Domain) (hx : 1 / 2 ≤ dist (energy x) (center n)) : g n x = 0 :=
    operator_mode_zero a n (p n) (q n) x hx
  have hsmall : ∀ n k j, k ≤ n → j ≤ n → SchwartzMap.seminorm ℂ k j (g n) ≤ tolerance n :=
    fun n k j hk hj => goodAt_seminorm (hf n) hk hj
  have hm : ∀ N, finiteSum g N ∈ range (operator a) := by
    intro N
    refine ⟨∑ n ∈ Finset.range N, mode n (p n) (q n), ?_⟩
    rw [map_sum]
    rfl
  have hclosure : sumSchwartz g hzero hsmall ∈ closure (range (operator a)) :=
    mem_closure_of_tendsto (partial_tendsto g hzero hsmall) (Eventually.of_forall hm)
  intro hclosed
  rw [hclosed.closure_eq] at hclosure
  obtain ⟨u, hu⟩ := hclosure
  exact no_preimage a p q hf u (fun x => DFunLike.congr_fun hu x)

end OMA.S_mo_222716

open OMA.S_mo_222716

theorem OMA.solution : type_of% @OMA.S_mo_222716.main := by
  obtain ⟨a, ha, hairr, hgood⟩ := exists_speed
  choose p q hpq using hgood
  exact ⟨a, ha, hairr, operator a, operator_apply a, operator_not_closed a p q hpq⟩
