import OMAStatements.S_mo_467201
import Mathlib

open MeasureTheory Complex Real

private lemma fourierCoeffOn_two_pi_eq (ϕ : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos ϕ m =
      ((1 / (2 * Real.pi)) : ℝ) •
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma fourierCoeffOn_two_pi_zero (ϕ : ℝ → ℂ) :
    fourierCoeffOn Real.two_pi_pos ϕ 0 =
      ((1 / (2 * Real.pi)) : ℝ) • ∫ x in (0 : ℝ)..(2 * Real.pi), ϕ x := by
  rw [fourierCoeffOn_two_pi_eq]
  simp

private lemma fourierCoeffOn_two_pi_neg_of_even {ϕ : ℝ → ℂ}
    (hper : Function.Periodic ϕ (2 * Real.pi))
    (heven : ∀ t, ϕ (-t) = ϕ t) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos ϕ (-m) = fourierCoeffOn Real.two_pi_pos ϕ m := by
  rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x => Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ x) (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hphi : ϕ (2 * Real.pi - x) = ϕ x := by
    have : 2 * Real.pi - x = -x + 2 * Real.pi := by ring
    rw [this, hper (-x), heven x]
  have hexp : Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    push_cast
    ring
  rw [hphi, hexp]

private lemma fourierCoeffOn_two_pi_neg_of_odd {ϕ : ℝ → ℂ}
    (hper : Function.Periodic ϕ (2 * Real.pi))
    (hodd : ∀ t, ϕ (-t) = -ϕ t) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos ϕ (-m) = -fourierCoeffOn Real.two_pi_pos ϕ m := by
  rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq, ← smul_neg]
  congr 1
  rw [← intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x => -(Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ x)) (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hphi : ϕ (2 * Real.pi - x) = -ϕ x := by
    have : 2 * Real.pi - x = -x + 2 * Real.pi := by ring
    rw [this, hper (-x), hodd x]
  have hexp : Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    push_cast
    ring
  rw [hphi, hexp]
  ring

private lemma fourierCoeffOn_two_pi_dilate {ϕ : ℝ → ℂ}
    (hcont : Continuous ϕ) (hper : Function.Periodic ϕ (2 * Real.pi))
    {n : ℕ} (hn : 0 < n) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t => ϕ (n * t)) m =
      if (n : ℤ) ∣ m then fourierCoeffOn Real.two_pi_pos ϕ (m / n) else 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fourierCoeffOn_two_pi_eq]
  let g : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (m : ℂ) * (u : ℂ) / (n : ℂ)) * ϕ u
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ hcont
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const _)
  have hcomp :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ (n * x)) =
        ((n : ℝ)⁻¹) • ∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), g u := by
    have h1 := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ))
      (b := 2 * Real.pi) hnR
    simp only [mul_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [g]
    congr 2
    push_cast
    field_simp [hnC]
  have hsplit :
      (∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), g u) =
        ∑ k ∈ Finset.range n,
          ∫ u in ((k : ℝ) * (2 * Real.pi))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)), g u := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * (2 * Real.pi)) (n := n) (f := g) (μ := volume)
      (fun k _ => hg_cont.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at hsum
    exact hsum.symm
  let ζ : ℂ := Complex.exp (-Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) / (n : ℂ))
  have hpiece : ∀ k : ℕ,
      (∫ u in ((k : ℝ) * (2 * Real.pi))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)), g u) =
        ζ ^ k * ∫ v in (0 : ℝ)..(2 * Real.pi), g v := by
    intro k
    have hshift := intervalIntegral.integral_comp_add_right g ((k : ℝ) * (2 * Real.pi))
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [zero_add] at hshift
    have hend : 2 * Real.pi + (k : ℝ) * (2 * Real.pi) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hend] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [g, ζ]
    have hphi : ϕ (v + (k : ℝ) * (2 * Real.pi)) = ϕ v := by
      have hk := hper.nat_mul k v
      simpa [nsmul_eq_mul] using hk
    rw [hphi, ← Complex.exp_nat_mul]
    rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have htotal :
      (∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), g u) =
        (∑ k ∈ Finset.range n, ζ ^ k) * ∫ v in (0 : ℝ)..(2 * Real.pi), g v := by
    rw [hsplit, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hpiece k
  rw [hcomp, htotal]
  split_ifs with hdvd
  · rcases hdvd with ⟨d, rfl⟩
    have hdiv : ((n : ℤ) * d) / (n : ℤ) = d :=
      Int.mul_ediv_cancel_left d (Int.natCast_ne_zero.mpr hn.ne')
    rw [hdiv, fourierCoeffOn_two_pi_eq]
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      rw [Complex.exp_eq_one_iff]
      refine ⟨-d, ?_⟩
      push_cast
      field_simp [hnC]
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
    have hg_eq : (∫ v in (0 : ℝ)..(2 * Real.pi), g v) =
        ∫ v in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (d : ℂ) * (v : ℂ)) * ϕ v := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [g]
      congr 2
      push_cast
      field_simp [hnC]
    rw [hg_eq]
    push_cast
    field_simp [hnC]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpiI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (-Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ))) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) :=
        (div_eq_iff hnC).mp hk
      have hC : (-(m : ℂ)) = (k : ℂ) * (n : ℂ) := by
        apply mul_right_cancel₀ hpiI
        linear_combination hmul
      have hZ : -m = k * (n : ℤ) := by
        exact_mod_cast hC
      exact hdvd ⟨-k, by linarith⟩
    have hζn : ζ ^ n = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨-m, ?_⟩
      push_cast
      field_simp [hnC]
    have hgeom : (ζ - 1) * (∑ k ∈ Finset.range n, ζ ^ k) = 0 := by
      rw [mul_comm, geom_sum_mul, hζn, sub_self]
    have hsum0 : (∑ k ∈ Finset.range n, ζ ^ k) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, zero_mul, smul_zero, smul_zero]

private lemma exists_pos_fourierCoeff_ne_zero {ϕ : ℝ → ℂ}
    (hcont : Continuous ϕ) (hper : Function.Periodic ϕ (2 * Real.pi))
    (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), ϕ t) = 0)
    (hneq : ∃ t : ℝ, ϕ t ≠ 0)
    (hsym : (∀ t, ϕ (-t) = ϕ t) ∨ (∀ t, ϕ (-t) = -ϕ t)) :
    ∃ d : ℕ, 0 < d ∧ fourierCoeffOn Real.two_pi_pos ϕ (d : ℤ) ≠ 0 := by
  have hexZ : ∃ k : ℤ, fourierCoeffOn Real.two_pi_pos ϕ k ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hL2 : MemLp ϕ 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      MemLp.of_bound hcont.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          hC x (Set.Ioc_subset_Icc_self hx))
    have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hL2
    have htsum0 : (∑' i : ℤ, ‖fourierCoeffOn Real.two_pi_pos ϕ i‖ ^ 2) = 0 := by
      simp [hall]
    rw [htsum0, sub_zero] at hparseval
    have hint0 : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖ϕ x‖ ^ 2) = 0 := by
      have hpos : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero Real.two_pi_pos.ne'
      exact (smul_eq_zero.mp hparseval.symm).resolve_left hpos
    rcases hneq with ⟨t₀, ht₀⟩
    let k : ℤ := ⌊t₀ / (2 * Real.pi)⌋
    let x₀ : ℝ := t₀ - (k : ℝ) * (2 * Real.pi)
    have hx₀_mem : x₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 : (k : ℝ) ≤ t₀ / (2 * Real.pi) := Int.floor_le _
      have h2 : t₀ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      constructor
      · have : (k : ℝ) * (2 * Real.pi) ≤ t₀ := (le_div_iff₀ hpi).mp h1
        linarith
      · have : t₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp h2
        linarith
    have hx₀_ne : ϕ x₀ ≠ 0 := by
      have hper_k : ϕ (x₀ + (k : ℝ) * (2 * Real.pi)) = ϕ x₀ := by
        simpa [zsmul_eq_mul] using hper.int_mul k x₀
      have : x₀ + (k : ℝ) * (2 * Real.pi) = t₀ := by simp [x₀]
      rw [← hper_k, this]
      exact ht₀
    have hopen : IsOpen {x : ℝ | 0 < ‖ϕ x‖ ^ 2} :=
      isOpen_lt continuous_const (hcont.norm.pow 2)
    have hx₀_in : x₀ ∈ {x : ℝ | 0 < ‖ϕ x‖ ^ 2} :=
      sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀_in
    let x₁ : ℝ := x₀ + min (δ / 2) ((2 * Real.pi - x₀) / 2)
    have hx₁_Ioo : x₁ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      have hmin_pos : 0 < min (δ / 2) ((2 * Real.pi - x₀) / 2) :=
        lt_min (by linarith) (by linarith [hx₀_mem.2])
      have hmin_le : min (δ / 2) ((2 * Real.pi - x₀) / 2) ≤ (2 * Real.pi - x₀) / 2 :=
        min_le_right _ _
      constructor <;> linarith [hx₀_mem.1, hx₀_mem.2]
    have hx₁_ball : x₁ ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hmin_pos : 0 < min (δ / 2) ((2 * Real.pi - x₀) / 2) :=
        lt_min (by linarith) (by linarith [hx₀_mem.2])
      have hmin_le : min (δ / 2) ((2 * Real.pi - x₀) / 2) ≤ δ / 2 := min_le_left _ _
      simp only [x₁, add_sub_cancel_left]
      rw [abs_of_pos hmin_pos]
      linarith
    have hU_open : IsOpen ({x : ℝ | 0 < ‖ϕ x‖ ^ 2} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
      hopen.inter isOpen_Ioo
    have hU_nonempty : ({x : ℝ | 0 < ‖ϕ x‖ ^ 2} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨x₁, hball hx₁_ball, hx₁_Ioo⟩
    have hU_pos : 0 < volume ({x : ℝ | 0 < ‖ϕ x‖ ^ 2} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
      hU_open.measure_pos volume hU_nonempty
    have hsub : {x : ℝ | 0 < ‖ϕ x‖ ^ 2} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆
        Function.support (fun x => ‖ϕ x‖ ^ 2) ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun x hx =>
      ⟨Function.mem_support.mpr hx.1.ne', Set.Ioo_subset_Ioc_self hx.2⟩
    have hsupp_pos :
        0 < volume (Function.support (fun x => ‖ϕ x‖ ^ 2) ∩ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
      lt_of_lt_of_le hU_pos (measure_mono hsub)
    have hint_pos : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), ‖ϕ x‖ ^ 2 := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
        ((hcont.norm.pow 2).intervalIntegrable _ _)]
      exact ⟨Real.two_pi_pos, hsupp_pos⟩
    linarith
  rcases hexZ with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    rw [fourierCoeffOn_two_pi_zero, hmean, smul_zero] at hk
    exact hk rfl
  refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_⟩
  rcases le_or_gt 0 k with hpos | hneg
  · have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hpos
    rw [this]
    exact hk
  · have : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [this]
    rcases hsym with heven | hodd
    · rw [fourierCoeffOn_two_pi_neg_of_even hper heven k]
      exact hk
    · rw [fourierCoeffOn_two_pi_neg_of_odd hper hodd k]
      exact neg_ne_zero.mpr hk

private lemma pos_dilations_linear_indep {ϕ : ℝ → ℂ}
    (hcont : Continuous ϕ) (hper : Function.Periodic ϕ (2 * Real.pi))
    (hex : ∃ d : ℕ, 0 < d ∧ fourierCoeffOn Real.two_pi_pos ϕ (d : ℤ) ≠ 0)
    (N : ℕ) (c : ℕ → ℂ)
    (hsum : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * t) = 0) :
    ∀ n ∈ Finset.Icc 1 N, c n = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  let s' : Finset ℕ := (Finset.Icc 1 N).filter (fun n => c n ≠ 0)
  have hs' : s'.Nonempty := by
    rcases hnot with ⟨n, hn, hcn⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hcn⟩⟩
  let n₀ : ℕ := s'.min' hs'
  have hn₀_mem : n₀ ∈ s' := Finset.min'_mem s' hs'
  have hn₀_Icc : n₀ ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn₀_mem).1
  have hcn₀ : c n₀ ≠ 0 := (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_pos : 0 < n₀ := (Finset.mem_Icc.mp hn₀_Icc).1
  have hn₀_min : ∀ n ∈ Finset.Icc 1 N, n < n₀ → c n = 0 := by
    intro n hn hlt
    by_contra hcn
    have hmem : n ∈ s' := Finset.mem_filter.mpr ⟨hn, hcn⟩
    exact Nat.not_le_of_gt hlt (Finset.min'_le s' n hmem)
  let d₀ : ℕ := Nat.find hex
  have hd₀_spec : 0 < d₀ ∧ fourierCoeffOn Real.two_pi_pos ϕ (d₀ : ℤ) ≠ 0 := Nat.find_spec hex
  have hd₀_min : ∀ d : ℕ, 0 < d → d < d₀ → fourierCoeffOn Real.two_pi_pos ϕ (d : ℤ) = 0 := by
    intro d hd hlt
    by_contra hne
    exact Nat.find_min hex hlt ⟨hd, hne⟩
  let m : ℤ := (d₀ * n₀ : ℕ)
  have hcoeff0 :
      (∑ n ∈ Finset.Icc 1 N, c n * fourierCoeffOn Real.two_pi_pos (fun t => ϕ (n * t)) m) = 0 := by
    have hfc0 :
        fourierCoeffOn Real.two_pi_pos (fun t => ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * t)) m = 0 := by
      rw [fourierCoeffOn_two_pi_eq]
      have : (fun x : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * x)) = fun _ => 0 := by
        ext x; rw [hsum x, mul_zero]
      rw [this, intervalIntegral.integral_zero, smul_zero]
    rw [fourierCoeffOn_two_pi_eq] at hfc0
    have hpi : ((1 / (2 * Real.pi)) : ℝ) ≠ 0 := one_div_ne_zero Real.two_pi_pos.ne'
    have hint0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * x)) = 0 :=
      (smul_eq_zero.mp hfc0).resolve_left hpi
    have hlin : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * x)) =
        ∑ n ∈ Finset.Icc 1 N, c n *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ (n * x) := by
      have h1 : (fun x : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, c n * ϕ (n * x)) =
          fun x : ℝ => ∑ n ∈ Finset.Icc 1 N,
            c n * (Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * ϕ ((n : ℝ) * x)) := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
      · intro n _
        refine Continuous.intervalIntegrable ?_ _ _
        refine continuous_const.mul
          (Continuous.mul ?_ (hcont.comp (continuous_const.mul continuous_id)))
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [hlin] at hint0
    have hsmul := congrArg (((1 / (2 * Real.pi)) : ℝ) • ·) hint0
    rw [smul_zero, Finset.smul_sum] at hsmul
    rw [← hsmul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourierCoeffOn_two_pi_eq, mul_smul_comm]
  have hsingle :
      (∑ n ∈ Finset.Icc 1 N, c n * fourierCoeffOn Real.two_pi_pos (fun t => ϕ (n * t)) m) =
        c n₀ * fourierCoeffOn Real.two_pi_pos ϕ (d₀ : ℤ) := by
    rw [Finset.sum_eq_single n₀]
    · rw [fourierCoeffOn_two_pi_dilate hcont hper hn₀_pos m]
      have hdvd : (n₀ : ℤ) ∣ m := ⟨(d₀ : ℤ), by simp [m, mul_comm]⟩
      rw [if_pos hdvd]
      have hdiv : m / (n₀ : ℤ) = (d₀ : ℤ) := by
        simp only [m, Nat.cast_mul]
        exact Int.mul_ediv_cancel (d₀ : ℤ) (Int.natCast_ne_zero.mpr hn₀_pos.ne')
      rw [hdiv]
    · intro n hn hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hn₀_min n hn hlt, zero_mul]
      · have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        rw [fourierCoeffOn_two_pi_dilate hcont hper hn_pos m]
        split_ifs with hdvd
        · rcases hdvd with ⟨dZ, hdZ⟩
          have hdZ_pos : 0 < dZ := by
            have hd₀_pos : 0 < d₀ := hd₀_spec.1
            have hm_pos : (0 : ℤ) < m := by
              simp only [m, Nat.cast_mul]
              positivity
            have hnZ_pos : (0 : ℤ) < (n : ℤ) := by positivity
            nlinarith
          let d : ℕ := dZ.toNat
          have hd_eq : (d : ℤ) = dZ := Int.toNat_of_nonneg hdZ_pos.le
          have hd_pos : 0 < d := by omega
          have hdiv : m / (n : ℤ) = (d : ℤ) := by
            rw [hdZ, Int.mul_ediv_cancel_left dZ (Int.natCast_ne_zero.mpr hn_pos.ne'), hd_eq]
          have hd_lt : d < d₀ := by
            have hmul : n * d = d₀ * n₀ := by
              have : (n : ℤ) * (d : ℤ) = (d₀ : ℤ) * (n₀ : ℤ) := by
                rw [hd_eq, ← hdZ]; simp [m]
              exact_mod_cast this
            nlinarith
          rw [hdiv, hd₀_min d hd_pos hd_lt, mul_zero]
        · rw [mul_zero]
    · intro hnotmem
      exact (hnotmem hn₀_Icc).elim
  rw [hsingle] at hcoeff0
  exact (mul_ne_zero hcn₀ hd₀_spec.2) hcoeff0

theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  classical
  intro f hcont hper hne0 hinj hmean
  rw [linearIndependent_iff']
  intro s c hsum
  have hsum_pt : ∀ t : ℝ, ∑ n ∈ s, c n * f (n * t) = 0 := by
    intro t
    have ht := congrFun hsum t
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht
  let N : ℕ := s.sup Int.natAbs
  let a : ℤ → ℂ := fun n => if n ∈ s then c n else 0
  have ha_eq : ∀ t : ℝ,
      a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t)) = 0 := by
    intro t
    let T : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hs_sub : s ⊆ T := by
      intro z hz
      have hle : z.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hz
      rw [Finset.mem_Icc]
      omega
    have hT0 : ∑ z ∈ T, a z * f (z * t) = 0 := by
      have : ∑ z ∈ T, a z * f (z * t) = ∑ z ∈ s, c z * f (z * t) := by
        rw [← Finset.sum_subset hs_sub]
        · refine Finset.sum_congr rfl fun z hz => by simp [a, hz]
        · intro z _ hzs; simp [a, hzs]
      rw [this, hsum_pt t]
    have hdecomp : ∑ z ∈ T, a z * f (z * t) =
        a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t)) := by
      have h0mem : (0 : ℤ) ∈ T := by rw [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hterm0 : a 0 * f ((0 : ℤ) * t) = a 0 * f 0 := by simp
      rw [hterm0]
      congr 1
      have hsplit : T.erase 0 =
          ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))) ∪
          ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
        ext z
        simp only [Finset.mem_erase, T, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hz0, hlo, hhi⟩
          rcases lt_or_gt_of_ne hz0 with hneg | hpos
          · right
            refine ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
          · left
            refine ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;>
            refine ⟨by omega, by omega, by omega⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)))
          ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨n1, hn1, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨n2, hn2, h⟩
        rw [Finset.mem_Icc] at hn1 hn2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image,
        ← Finset.sum_add_distrib]
      · refine Finset.sum_congr rfl fun n _ => by simp
      · intro x _ y _ h; exact Int.ofNat.inj (neg_inj.mp h)
      · intro x _ y _ h; exact Int.ofNat.inj h
    rw [← hdecomp, hT0]
  let g : ℝ → ℂ := fun t => (f t + f (-t)) / 2
  let h : ℝ → ℂ := fun t => (f t - f (-t)) / 2
  have hg_cont : Continuous g := (hcont.add (hcont.comp continuous_neg)).div_const 2
  have hh_cont : Continuous h := (hcont.sub (hcont.comp continuous_neg)).div_const 2
  have hneg_per : ∀ t : ℝ, f (-(t + 2 * Real.pi)) = f (-t) := fun t => by
    have h1 := hper (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    exact h1.symm
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t => by
    simp only [g, hper t, hneg_per t]
  have hh_per : Function.Periodic h (2 * Real.pi) := fun t => by
    simp only [h, hper t, hneg_per t]
  have hg_even : ∀ t, g (-t) = g t := fun t => by simp [g, add_comm]
  have hh_odd : ∀ t, h (-t) = -h t := fun t => by simp [h]; ring
  have hneg_mean : (∫ t in (0 : ℝ)..(2 * Real.pi), f (-t)) = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left f (2 * Real.pi)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at hsub
    have heq : (∫ t in (0 : ℝ)..(2 * Real.pi), f (-t)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have := hper (-t)
      rw [show -t + 2 * Real.pi = 2 * Real.pi - t by ring] at this
      exact this.symm
    rw [heq, hsub, hmean]
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
  have hfneg_int : IntervalIntegrable (fun t => f (-t)) volume 0 (2 * Real.pi) :=
    (hcont.comp continuous_neg).intervalIntegrable _ _
  have hg_mean : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0 := by
    have : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
        (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (f t + f (-t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by simp [g, div_eq_inv_mul]
    rw [this, intervalIntegral.integral_add hf_int hfneg_int, hmean, hneg_mean, add_zero, mul_zero]
  have hh_mean : (∫ t in (0 : ℝ)..(2 * Real.pi), h t) = 0 := by
    have : (∫ t in (0 : ℝ)..(2 * Real.pi), h t) =
        (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (f t - f (-t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by simp [h, div_eq_inv_mul]
    rw [this, intervalIntegral.integral_sub hf_int hfneg_int, hmean, hneg_mean, sub_self, mul_zero]
  have hh_rel : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 N, (a n - a (-n)) * h (n * t) = 0 := by
    intro t
    have hplus := ha_eq t
    have hminus := ha_eq (-t)
    have hdiff : (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) -
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) = 0 := by
      rw [hplus, hminus, sub_self]
    have hrew : (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) -
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) =
        2 * ∑ n ∈ Finset.Icc 1 N, (a n - a (-n)) * h (n * t) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg1 : (n : ℝ) * (-t) = -((n : ℝ) * t) := by ring
      have harg2 : -(n : ℝ) * (-t) = (n : ℝ) * t := by ring
      have harg3 : -(n : ℝ) * t = -((n : ℝ) * t) := by ring
      rw [harg1, harg2, harg3]
      simp only [h]
      ring
    rw [hrew] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left two_ne_zero
  have hg_rel0 : ∀ t : ℝ,
      a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t) = 0 := by
    intro t
    have hplus := ha_eq t
    have hminus := ha_eq (-t)
    have hadd : (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) +
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) = 0 := by
      rw [hplus, hminus, add_zero]
    have hrew : (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) +
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) =
        2 * (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t)) := by
      calc
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) +
            (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t))))
            = 2 * (a 0 * f 0) +
              ((∑ n ∈ Finset.Icc 1 N, (a n * f (n * t) + a (-n) * f (-(n : ℝ) * t))) +
                (∑ n ∈ Finset.Icc 1 N, (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t))))) := by
              ring
        _ = 2 * (a 0 * f 0) +
              ∑ n ∈ Finset.Icc 1 N,
                ((a n * f (n * t) + a (-n) * f (-(n : ℝ) * t)) +
                  (a n * f (n * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) := by
              rw [← Finset.sum_add_distrib]
        _ = 2 * (a 0 * f 0) + 2 * ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              have harg1 : (n : ℝ) * (-t) = -((n : ℝ) * t) := by ring
              have harg2 : -(n : ℝ) * (-t) = (n : ℝ) * t := by ring
              have harg3 : -(n : ℝ) * t = -((n : ℝ) * t) := by ring
              rw [harg1, harg2, harg3]
              simp only [g]
              ring
        _ = 2 * (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t)) := by ring
    rw [hrew] at hadd
    exact (mul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hh_neq : ∃ t : ℝ, h t ≠ 0 := by
    refine ⟨Real.pi / 2, ?_⟩
    simp only [h]
    have hper_pi : f (-(Real.pi / 2)) = f (3 * Real.pi / 2) := by
      have := hper (-(Real.pi / 2))
      rw [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] at this
      exact this.symm
    rw [hper_pi]
    have hne : f (Real.pi / 2) ≠ f (3 * Real.pi / 2) := by
      intro heq
      have h1 : Real.pi / 2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h2 : 3 * Real.pi / 2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have := hinj h1 h2 heq
      linarith [Real.pi_pos]
    exact div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
  have hg_neq : ∃ t : ℝ, g t ≠ 0 := by
    refine ⟨0, ?_⟩
    simp only [g, neg_zero]
    rw [show (f 0 + f 0) / 2 = f 0 by ring]
    exact hne0 0
  have hh_zero : ∀ n ∈ Finset.Icc 1 N, a n - a (-n) = 0 :=
    pos_dilations_linear_indep hh_cont hh_per
      (exists_pos_fourierCoeff_ne_zero hh_cont hh_per hh_mean hh_neq (Or.inr hh_odd))
      N (fun n => a n - a (-n)) hh_rel
  have ha0 : a 0 = 0 := by
    have hint : (∫ t in (0 : ℝ)..(2 * Real.pi),
        (a 0 * f 0 + ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t))) = 0 := by
      simp_rw [hg_rel0]
      exact intervalIntegral.integral_zero
    have hsum_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t)) = 0 := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun n hn => ?_
        rw [intervalIntegral.integral_const_mul]
        have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hfc := fourierCoeffOn_two_pi_dilate hg_cont hg_per hn_pos 0
        simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, fourierCoeffOn_two_pi_zero,
          hg_mean, smul_zero] at hfc
        have hpi : ((1 / (2 * Real.pi)) : ℝ) ≠ 0 := one_div_ne_zero Real.two_pi_pos.ne'
        have hgn0 : (∫ t in (0 : ℝ)..(2 * Real.pi), g (n * t)) = 0 :=
          (smul_eq_zero.mp hfc).resolve_left hpi
        rw [hgn0, mul_zero]
      · intro n _
        exact (continuous_const.mul
          (hg_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hsum_cont : Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t)) :=
      continuous_finsetSum _ fun n _ =>
        continuous_const.mul (hg_cont.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_add intervalIntegrable_const (hsum_cont.intervalIntegrable _ _),
      hsum_int, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hint
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have hmul0 : a 0 * f 0 = 0 := (mul_eq_zero.mp hint).resolve_left hpiC
    exact (mul_eq_zero.mp hmul0).resolve_right (hne0 0)
  have hg_rel : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g (n * t) = 0 := by
    intro t
    have := hg_rel0 t
    rw [ha0, zero_mul, zero_add] at this
    exact this
  have hg_zero : ∀ n ∈ Finset.Icc 1 N, a n + a (-n) = 0 :=
    pos_dilations_linear_indep hg_cont hg_per
      (exists_pos_fourierCoeff_ne_zero hg_cont hg_per hg_mean hg_neq (Or.inl hg_even))
      N (fun n => a n + a (-n)) hg_rel
  intro z hz
  have hz_eq : c z = a z := by simp [a, hz]
  rw [hz_eq]
  by_cases hz0 : z = 0
  · subst hz0; exact ha0
  · have hnat : z.natAbs ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      exact ⟨Int.natAbs_pos.mpr hz0, Finset.le_sup (f := Int.natAbs) hz⟩
    have hsub0 := hh_zero z.natAbs hnat
    have hadd0 := hg_zero z.natAbs hnat
    have hpos0 : a (z.natAbs : ℤ) = 0 := by
      have : 2 * a (z.natAbs : ℤ) = 0 := by linear_combination hadd0 + hsub0
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hneg0 : a (-(z.natAbs : ℤ)) = 0 := by
      linear_combination hadd0 - hpos0
    rcases lt_or_gt_of_ne hz0 with hneg | hpos
    · have : z = -(z.natAbs : ℤ) := by omega
      rw [this]; exact hneg0
    · have : z = (z.natAbs : ℤ) := by omega
      rw [this]; exact hpos0
