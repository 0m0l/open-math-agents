import OMAStatements.S_mo_87541

namespace OMA.Mo87541

open OMA.S_mo_87541 MeasureTheory Set Filter Real
open scoped SchwartzMap FourierTransform Topology ENNReal

private def latticeMap (s b : ℝ) (n : ℤ) : ℝ := s * (n : ℝ) + b

private theorem lattice_injective {s b : ℝ} (hs : s ≠ 0) :
    Function.Injective (latticeMap s b) := by
  intro a c h
  unfold latticeMap at h
  exact Int.cast_injective (mul_left_cancel₀ hs (add_right_cancel h))

private theorem preimage_lattice_Icc {s b R : ℝ} (hs : 0 < s) :
    latticeMap s b ⁻¹' Icc (-R) R = Icc ⌈(-R - b) / s⌉ ⌊(R - b) / s⌋ := by
  ext n
  simp only [mem_preimage, mem_Icc, Int.ceil_le, Int.le_floor, latticeMap]
  rw [div_le_iff₀ hs, le_div_iff₀ hs]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem lattice_finite {s b : ℝ} (hs : 0 < s) (R : ℝ) :
    (range (latticeMap s b) ∩ Icc (-R) R).Finite := by
  rw [inter_comm, ← image_preimage_eq_inter_range, preimage_lattice_Icc hs]
  exact (finite_Icc _ _).image _

private theorem lattice_density {s b : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => ((range (latticeMap s b) ∩ Icc (-R) R).ncard : ℝ) / (2 * R))
      atTop (𝓝 (1 / s)) := by
  have hnorm : Tendsto (fun R : ℝ => 1 / (2 * R)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
      Tendsto.const_mul_atTop (two_pos : (0 : ℝ) < 2) tendsto_id
    rw [show (fun R : ℝ => 1 / (2 * R)) =
        (fun u : ℝ => u⁻¹) ∘ (fun R : ℝ => 2 * R) by
      funext R
      exact one_div _]
    exact tendsto_inv_atTop_zero.comp ht
  have hcount : ∀ᶠ R : ℝ in atTop,
      |((range (latticeMap s b) ∩ Icc (-R) R).ncard : ℝ) - 2 * R / s| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max s 1)] with R hR
    let a := (-R - b) / s
    let c := (R - b) / s
    have hwidth : c - a = 2 * R / s := by dsimp [a, c]; ring
    have hw : 2 ≤ c - a := by
      rw [hwidth, le_div_iff₀ hs]
      linarith [le_trans (le_max_left s 1) hR]
    have hb : ⌈a⌉ ≤ ⌊c⌋ + 1 := by
      exact_mod_cast (show (⌈a⌉ : ℝ) ≤ (⌊c⌋ : ℝ) + 1 by
        linarith [Int.ceil_lt_add_one a, Int.sub_one_lt_floor c])
    have hcard : ((Icc ⌈a⌉ ⌊c⌋).ncard : ℝ) = (⌊c⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      rw [← Finset.coe_Icc, ncard_coe_finset]
      exact_mod_cast Int.card_Icc_of_le _ _ hb
    have hi : (range (latticeMap s b) ∩ Icc (-R) R).ncard = (Icc ⌈a⌉ ⌊c⌋).ncard := by
      rw [inter_comm, ← image_preimage_eq_inter_range, preimage_lattice_Icc hs,
        ncard_image_of_injective _ (lattice_injective hs.ne')]
    rw [hi, hcard, ← hwidth, abs_le]
    constructor <;> linarith [Int.floor_le c, Int.sub_one_lt_floor c,
      Int.le_ceil a, Int.ceil_lt_add_one a]
  have hsmall : Tendsto (fun R : ℝ =>
      ((range (latticeMap s b) ∩ Icc (-R) R).ncard : ℝ) / (2 * R) - 1 / s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with R hR hp
    rw [Real.norm_eq_abs, show (1 / s : ℝ) = (2 * R / s) / (2 * R) from by field_simp [hs.ne', hp.ne'],
      ← sub_div, abs_div, abs_of_pos (mul_pos two_pos hp)]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have h := hsmall.add (tendsto_const_nhds (x := (1 / s : ℝ)))
  simpa only [sub_add_cancel, zero_add] using h

private theorem sqrt_two_pos : 0 < sqrt 2 := by positivity

private theorem lattices_disjoint : Disjoint (range (latticeMap 2 1))
    (range (latticeMap (sqrt 2) 0)) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨m, hm⟩ ⟨n, hn⟩
  have he : (2 : ℝ) * m + 1 = sqrt 2 * n := by
    simpa [latticeMap] using hm.trans hn.symm
  by_cases hz : n = 0
  · have he' : (2 : ℤ) * m + 1 = 0 := by
      exact_mod_cast (show (2 : ℝ) * m + 1 = 0 by simpa [hz] using he)
    omega
  · apply irrational_sqrt_two
    refine ⟨((2 : ℚ) * m + 1) / n, ?_⟩
    push_cast
    exact (div_eq_iff (Int.cast_ne_zero.mpr hz)).mpr he

private theorem lattice_union_finite (R : ℝ) :
    ((range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)) ∩ Icc (-R) R).Finite := by
  rw [union_inter_distrib_right]
  exact (lattice_finite two_pos R).union (lattice_finite sqrt_two_pos R)

private theorem lattice_union_density :
    Tendsto (fun R : ℝ =>
      (((range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)) ∩ Icc (-R) R).ncard : ℝ) /
        (2 * R)) atTop (𝓝 (1 / 2 + 1 / sqrt 2)) := by
  have h := (lattice_density (b := 1) two_pos).add (lattice_density (b := 0) sqrt_two_pos)
  refine h.congr fun R => ?_
  rw [union_inter_distrib_right, ncard_union_eq
    (lattices_disjoint.mono inter_subset_left inter_subset_left)
    (lattice_finite two_pos R) (lattice_finite sqrt_two_pos R), Nat.cast_add, add_div]

private theorem small_pairs {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ (range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)),
      ∃ y ∈ (range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)),
        x < y ∧ y - x < ε := by
  have hirr : Irrational (sqrt 2 / 2) := irrational_sqrt_two.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  have hd := dense_addSubgroupClosure_pair_iff.mpr hirr
  obtain ⟨u, huI, hu⟩ := hd.inter_open_nonempty (Ioo 1 (1 + ε)) isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith))
  have hspan (u : ℝ)
      (hu : u ∈ AddSubgroup.closure ({sqrt 2, (2 : ℝ)} : Set ℝ)) :
      ∃ m n : ℤ, u = sqrt 2 * n + 2 * m := by
    induction hu using AddSubgroup.closure_induction with
    | mem z hz =>
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, 1, by norm_num⟩
      · exact ⟨1, 0, by norm_num⟩
    | zero => exact ⟨0, 0, by norm_num⟩
    | add x y hx hy hx' hy' =>
      obtain ⟨m, n, hm⟩ := hx'
      obtain ⟨m', n', hm'⟩ := hy'
      refine ⟨m + m', n + n', ?_⟩
      rw [hm, hm']
      push_cast
      ring
    | neg x hx hx' =>
      obtain ⟨m, n, hm⟩ := hx'
      refine ⟨-m, -n, ?_⟩
      rw [hm]
      push_cast
      ring
  obtain ⟨m, n, hm⟩ := hspan u hu
  refine ⟨latticeMap 2 1 (-m), Or.inl (mem_range_self _),
    latticeMap (sqrt 2) 0 n, Or.inr (mem_range_self _), ?_, ?_⟩
  · dsimp [latticeMap]
    push_cast
    linarith [huI.1]
  · dsimp [latticeMap]
    push_cast
    linarith [huI.2]

private theorem infinitely_many_spacings {Λ : Set ℝ}
    (hΛ : ∀ R : ℝ, (Λ ∩ Icc (-R) R).Finite)
    (hp : ∀ ε > (0 : ℝ), ∃ x ∈ Λ, ∃ y ∈ Λ, x < y ∧ y - x < ε) :
    (spacings Λ).Infinite := by
  classical
  have hsmall : ∀ ε > (0 : ℝ), ∃ d ∈ spacings Λ, d < ε := by
    intro ε hε
    obtain ⟨x, hx, y, hy, hxy, hε'⟩ := hp ε hε
    have hfin : (Λ ∩ Ioc x y).Finite := by
      refine (hΛ (max |x| |y|)).subset ?_
      intro z hz
      refine ⟨hz.1, ?_⟩
      exact ⟨((neg_le_neg (le_max_left |x| |y|)).trans (neg_abs_le x)).trans hz.2.1.le,
        hz.2.2.trans ((le_abs_self y).trans (le_max_right _ _))⟩
    obtain ⟨z, hz, hmin⟩ := hfin.exists_minimal ⟨y, hy, hxy, le_rfl⟩
    refine ⟨z - x, ⟨x, hx, z, hz.1, hz.2.1, rfl, Set.disjoint_left.mpr ?_⟩, ?_⟩
    · intro w hw hzw
      have hm := hmin ⟨hw, hzw.1, hzw.2.le.trans hz.2.2⟩ hzw.2.le
      exact hzw.2.not_ge hm
    · linarith [hz.2.2]
  intro hfin
  obtain ⟨d, hd, hmin⟩ := hfin.exists_minimal (by
    obtain ⟨d, hd, _⟩ := hsmall 1 one_pos
    exact ⟨d, hd⟩)
  have hdpos : 0 < d := by
    obtain ⟨x, hx, y, hy, hxy, rfl, _⟩ := hd
    exact sub_pos.mpr hxy
  obtain ⟨z, hz, hz'⟩ := hsmall d hdpos
  exact hz'.not_ge (hmin hz hz'.le)


private noncomputable def latticeMeasure (s b : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ => Measure.dirac (latticeMap s b n)

private theorem lattice_weight_integrable {s b : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) (latticeMeasure s b) := by
  unfold latticeMeasure
  apply integrable_sum_measure
  · intro n
    exact integrable_dirac (by simp)
  · simp only [integral_dirac, Real.norm_eq_abs]
    let c : ℝ := s / (1 + |b|)
    have hc : 0 < c := div_pos hs (by positivity)
    have hE : ∀ᶠ n : ℤ in cofinite, ‖(1 + |latticeMap s b n|) ^ (-(2 : ℝ))‖ ≤
        c ^ (-(2 : ℝ)) * |(n : ℝ)| ^ (-(2 : ℝ)) := by
      have hco : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
      filter_upwards [hco] with n hn
      have hn' : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      have htri : s * |(n : ℝ)| ≤ |latticeMap s b n| + |b| := by
        have h := abs_sub (latticeMap s b n) b
        rwa [show latticeMap s b n - b = s * n by simp [latticeMap], abs_mul,
          abs_of_pos hs] at h
      have hcmp : c * |(n : ℝ)| ≤ 1 + |latticeMap s b n| := by
        dsimp [c]
        rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 1 + |b| by positivity)]
        nlinarith [mul_nonneg (abs_nonneg (latticeMap s b n)) (abs_nonneg b)]
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by positivity) _),
        ← mul_rpow hc.le hn'.le]
      exact rpow_le_rpow_of_nonpos (mul_pos hc hn') hcmp (by norm_num)
    exact Summable.of_norm_bounded_eventually
      ((summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)).mul_left _)
      (by simpa only [Real.norm_eq_abs, abs_abs] using hE)

private theorem comb_union_eq :
    comb (range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)) =
      latticeMeasure 2 1 + latticeMeasure (sqrt 2) 0 := by
  let Λ := range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)
  let point : ℤ ⊕ ℤ → Λ := fun x => Sum.rec
    (fun n => ⟨latticeMap 2 1 n, Or.inl (mem_range_self n)⟩)
    (fun n => ⟨latticeMap (sqrt 2) 0 n, Or.inr (mem_range_self n)⟩) x
  have hi : Function.Injective point := by
    intro u v huv
    have h := congrArg Subtype.val huv
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg Sum.inl (lattice_injective two_ne_zero h)
      | inr v =>
        change latticeMap 2 1 u = latticeMap (sqrt 2) 0 v at h
        exact (Set.disjoint_left.mp lattices_disjoint (mem_range_self u) ⟨v, h.symm⟩).elim
    | inr u =>
      cases v with
      | inl v =>
        change latticeMap (sqrt 2) 0 u = latticeMap 2 1 v at h
        exact (Set.disjoint_left.mp lattices_disjoint ⟨v, h.symm⟩ (mem_range_self u)).elim
      | inr v => exact congrArg Sum.inr (lattice_injective sqrt_two_pos.ne' h)
  have hsurj : Function.Surjective point := by
    rintro ⟨x, ⟨n, rfl⟩ | ⟨n, rfl⟩⟩
    · exact ⟨Sum.inl n, rfl⟩
    · exact ⟨Sum.inr n, rfl⟩
  let e : ℤ ⊕ ℤ ≃ Λ := Equiv.ofBijective point ⟨hi, hsurj⟩
  ext B hB
  rw [comb, Measure.sum_apply _ hB, Measure.add_apply, latticeMeasure, latticeMeasure,
    Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  rw [← e.tsum_eq (fun x => Measure.dirac (x : ℝ) B)]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

private theorem union_temperate :
    (comb (range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0))).HasTemperateGrowth := by
  refine ⟨⟨2, ?_⟩⟩
  rw [comb_union_eq]
  simpa only [Nat.cast_ofNat] using
    (lattice_weight_integrable (b := 1) two_pos).add_measure
      (lattice_weight_integrable (b := 0) sqrt_two_pos)

private theorem fourier_scale (g : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    𝓕 (fun v : ℝ => g (s * v)) w = s⁻¹ • 𝓕 g (w / s) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← abs_of_pos (inv_pos.mpr hs), ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with v
  have he : -2 * π * v * w = -2 * π * (s * v) * (w / s) := by
    field_simp [hs.ne']
  rw [he]

private theorem lattice_annihilates {s : ℝ} (hs : 0 < s) (hs' : s ≤ 2) (b : ℝ)
    (f : 𝓢(ℝ, ℂ)) (hf : Function.support (f : ℝ → ℂ) ⊆ Ioo 0 (1 / 2)) :
    (∫ x : ℝ, (𝓕 f) x ∂latticeMeasure s b) = 0 := by
  have : (latticeMeasure s b).HasTemperateGrowth := ⟨⟨2, by
    simpa only [Nat.cast_ofNat] using lattice_weight_integrable (b := b) hs⟩⟩
  have hi : Integrable (fun x => (𝓕 f) x) (latticeMeasure s b) := (𝓕 f).integrable
  rw [latticeMeasure, integral_sum_measure hi]
  simp only [integral_dirac]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 s hs.ne')
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 f)
  have hg (v : ℝ) : g v = (𝓕 f) (s * v) := by
    simp [g, e, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  have hzero (n : ℤ) : f (-(n : ℝ) / s) = 0 := by
    by_contra hn
    have hi := hf (show -(n : ℝ) / s ∈ Function.support (f : ℝ → ℂ) from hn)
    by_cases hp : n < 0
    · have hl : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hab : 1 / 2 ≤ -(n : ℝ) / s := (le_div_iff₀ hs).mpr (by linarith)
      exact hi.2.not_ge hab
    · have hl : (0 : ℝ) ≤ n := by exact_mod_cast (le_of_not_gt hp)
      exact hi.1.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hs.le)
  have hff (w : ℝ) : (𝓕 (𝓕 f)) w = f (-w) := by
    have he := congrArg (fun h : 𝓢(ℝ, ℂ) => h (-w))
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f)
    change (𝓕 (𝓕 f)) (-(-w)) = f (-w) at he
    simpa only [neg_neg] using he
  have hg0 (n : ℤ) : (𝓕 g) n = 0 := by
    have hfun : (g : ℝ → ℂ) = fun v => (𝓕 f) (s * v) := funext hg
    rw [SchwartzMap.fourier_coe, hfun, fourier_scale _ hs, ← SchwartzMap.fourier_coe, hff,
      ← neg_div, hzero, smul_zero]
  have hp := SchwartzMap.tsum_eq_tsum_fourier g (b / s)
  have hterm (n : ℤ) : g (b / s + n) = (𝓕 f) (latticeMap s b n) := by
    rw [hg, latticeMap]
    congr 1
    field_simp [hs.ne']
    ring
  simp only [hg0, zero_mul, tsum_zero, hterm] at hp
  exact hp

end OMA.Mo87541

open Set Real MeasureTheory in
open scoped SchwartzMap FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_87541.main := by
  open OMA.Mo87541 OMA.S_mo_87541 in
  let Λ := range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0)
  have h : (comb Λ).HasTemperateGrowth := union_temperate
  let := h
  refine ⟨Λ, (infinite_range_of_injective (lattice_injective two_ne_zero)).mono
      subset_union_left, lattice_union_finite, ⟨1 / 2 + 1 / sqrt 2, by positivity,
      lattice_union_density⟩, infinitely_many_spacings lattice_union_finite
      (fun _ hε => small_pairs hε), h, ?_⟩
  refine ⟨1 / 2, by norm_num, fun f hf => ?_⟩
  rw [TemperedDistribution.fourier_apply]
  change (∫ x, (𝓕 f) x ∂comb (range (latticeMap 2 1) ∪ range (latticeMap (sqrt 2) 0))) = 0
  rw [comb_union_eq, integral_add_measure, lattice_annihilates two_pos le_rfl 1 f hf,
    lattice_annihilates sqrt_two_pos (by norm_num : sqrt 2 ≤ 2) 0 f hf, add_zero]
  · have : (latticeMeasure 2 1).HasTemperateGrowth := ⟨⟨2, by
      simpa only [Nat.cast_ofNat] using lattice_weight_integrable (b := 1) two_pos⟩⟩
    exact (𝓕 f).integrable
  · have : (latticeMeasure (sqrt 2) 0).HasTemperateGrowth := ⟨⟨2, by
      simpa only [Nat.cast_ofNat] using lattice_weight_integrable (b := 0) sqrt_two_pos⟩⟩
    exact (𝓕 f).integrable
