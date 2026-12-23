import OMAStatements.S_mo_467201
import Mathlib

namespace OMA467

open Complex MeasureTheory

noncomputable def cf (φ : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((m : ℂ) * (x : ℂ) * I)) * φ x

lemma exp_two_pi_int (k : ℤ) : Complex.exp ((k : ℂ) * (2 * Real.pi * I)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, rfl⟩

lemma integrand_cont (φ : ℝ → ℂ) (hφ : Continuous φ) (m : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (-((m : ℂ) * (x : ℂ) * I)) * φ x) :=
  (Complex.continuous_exp.comp (by fun_prop)).mul hφ

lemma cf_sum (s : Finset ℤ) (a : ℤ → ℂ) (v : ℤ → ℝ → ℂ) (hv : ∀ n, Continuous (v n)) (m : ℤ) :
    cf (fun x => ∑ n ∈ s, a n * v n x) m = ∑ n ∈ s, a n * cf (v n) m := by
  unfold cf
  have hint : ∀ n ∈ s, IntervalIntegrable
      (fun x : ℝ => Complex.exp (-((m : ℂ) * (x : ℂ) * I)) * (a n * v n x))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    fun n _ => ((Complex.continuous_exp.comp (by fun_prop)).mul
      (continuous_const.mul (hv n))).intervalIntegrable _ _
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum hint]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

lemma coef_pos (φ : ℝ → ℂ) (hφ : Continuous φ) (hper : Function.Periodic φ (2 * Real.pi))
    (n : ℕ) (hn : 0 < n) (m : ℤ) :
    cf (fun x => φ ((n : ℝ) * x)) m = if (n : ℤ) ∣ m then cf φ (m / n) else 0 := by
  set ψ : ℝ → ℂ := fun u => Complex.exp (-((m : ℂ) * (u : ℂ) / (n : ℂ) * I)) * φ u with hψ
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hψc : Continuous ψ := (Complex.continuous_exp.comp (by fun_prop)).mul hφ
  have h1 : cf (fun x => φ ((n : ℝ) * x)) m
      = (n : ℝ)⁻¹ • ∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), ψ u := by
    unfold cf
    have hc := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * Real.pi) ψ hnR
    rw [mul_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hψ]
    congr 2
    push_cast
    field_simp
  set ζ : ℂ := Complex.exp (-(2 * Real.pi * (m : ℂ) / (n : ℂ) * I)) with hζdef
  have hshift : ∀ j : ℕ, ∀ u : ℝ, ψ (u + j * (2 * Real.pi)) = ζ ^ j * ψ u := by
    intro j u
    simp only [hψ, hζdef]
    rw [hper.nat_mul j u, ← Complex.exp_nat_mul]
    rw [show ∀ (A B c : ℂ), Complex.exp A * (Complex.exp B * c) = Complex.exp (A + B) * c from
      fun A B c => by rw [Complex.exp_add]; ring]
    congr 2
    push_cast
    ring
  have h2 : ∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), ψ u
      = (∑ j ∈ Finset.range n, ζ ^ j) * ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u := by
    have := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ) * (2 * Real.pi)) (f := ψ) (μ := volume) (n := n)
      (fun k _ => hψc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) ψ
      ((j : ℝ) * (2 * Real.pi))
    rw [zero_add] at hj
    rw [show ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi + j * (2 * Real.pi) by push_cast; ring,
      ← hj]
    simp_rw [hshift]
    rw [intervalIntegral.integral_const_mul]
  rw [h1, h2]
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      rw [hζdef, show -(2 * Real.pi * (((n : ℤ) * k : ℤ) : ℂ) / (n : ℂ) * I)
          = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; field_simp]
      exact exp_two_pi_int _
    rw [hζ]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hn.ne')]
    unfold cf
    have e : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u)
        = ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((k : ℂ) * (x : ℂ) * I)) * φ x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hψ]
      congr 3
      push_cast
      field_simp
    rw [e, Complex.real_smul]
    push_cast
    field_simp
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring_nf
  · have hζ1 : ζ ≠ 1 := by
      intro h
      rw [hζdef, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      apply hdiv
      refine ⟨-k, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have e : -(2 * (Real.pi : ℂ) * (m : ℂ) / (n : ℂ) * I)
          = (-(m : ℂ) / (n : ℂ)) * (2 * Real.pi * I) := by ring
      rw [e] at hk
      have h3 := mul_right_cancel₀ hpi hk
      have h4 : (m : ℂ) = (n : ℂ) * ((-k : ℤ) : ℂ) := by
        push_cast
        field_simp at h3
        linear_combination -h3
      exact_mod_cast h4
    have hζn : ζ ^ n = 1 := by
      rw [hζdef, ← Complex.exp_nat_mul, show (n : ℂ) * -(2 * Real.pi * (m : ℂ) / (n : ℂ) * I)
          = ((-m : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; field_simp]
      exact exp_two_pi_int _
    rw [geom_sum_eq hζ1, hζn, sub_self, zero_div, zero_mul, smul_zero]

lemma coef_neg (φ : ℝ → ℂ) (hper : Function.Periodic φ (2 * Real.pi)) (n : ℕ) (m : ℤ) :
    cf (fun x => φ (-(n : ℝ) * x)) m = cf (fun x => φ ((n : ℝ) * x)) (-m) := by
  set χ : ℝ → ℂ := fun x => Complex.exp (-(((-m : ℤ) : ℂ) * (x : ℂ) * I)) * φ ((n : ℝ) * x)
    with hχ
  have hχp : Function.Periodic χ (2 * Real.pi) := by
    intro x
    simp only [hχ]
    rw [show (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + n * (2 * Real.pi) by ring,
      hper.nat_mul n]
    congr 1
    rw [show -(((-m : ℤ) : ℂ) * (((x + 2 * Real.pi : ℝ)) : ℂ) * I)
        = -(((-m : ℤ) : ℂ) * (x : ℂ) * I) + (m : ℂ) * (2 * Real.pi * I) by push_cast; ring]
    rw [Complex.exp_add, exp_two_pi_int, mul_one]
  unfold cf
  have e1 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((m : ℂ) * (x : ℂ) * I)) * φ (-(n : ℝ) * x))
      = ∫ x in (0 : ℝ)..(2 * Real.pi), χ (-x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hχ]
    congr 2
    · push_cast; ring
    · ring
  rw [e1, intervalIntegral.integral_comp_neg]
  have := hχp.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add, neg_zero] at this ⊢
  rw [this]

lemma coef_zero (φ : ℝ → ℂ) (m : ℤ) (hm : m ≠ 0) : cf (fun x => φ ((0 : ℝ) * x)) m = 0 := by
  unfold cf
  simp only [zero_mul]
  rw [intervalIntegral.integral_mul_const]
  have hc : (-((m : ℂ) * I)) ≠ 0 := by simp [hm, I_ne_zero]
  have h0 := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
  have e : (fun x : ℝ => Complex.exp (-((m : ℂ) * (x : ℂ) * I)))
      = fun x : ℝ => Complex.exp (-((m : ℂ) * I) * x) := by
    funext x; ring_nf
  have h1 : Complex.exp (-((m : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -((m : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring]
    exact exp_two_pi_int _
  rw [e, h0, h1]
  simp

lemma coef_zero_zero (φ : ℝ → ℂ) : cf (fun x => φ ((0 : ℝ) * x)) 0 = 2 * Real.pi * φ 0 := by
  unfold cf
  simp

lemma complete (φ : ℝ → ℂ) (hφ : Continuous φ) (h : ∀ m : ℤ, cf φ m = 0) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), φ x = 0 := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hL2 : MemLp φ 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound hφ.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
  have hs := tsum_sq_fourierCoeffOn hab hL2
  have hc : ∀ n, fourierCoeffOn hab φ n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have : (∫ x in (0 : ℝ)..2 * Real.pi,
        fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • φ x) = cf φ n := by
      unfold cf
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      field_simp
      ring
    rw [this, h n, smul_zero]
  simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero, sub_zero] at hs
  have hint : ∫ x in (0 : ℝ)..2 * Real.pi, ‖φ x‖ ^ 2 = 0 := by
    have hne : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have := hs.symm
    rw [smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  have hcont : Continuous fun x => ‖φ x‖ ^ 2 := by fun_prop
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Filter.Eventually.of_forall fun x => by positivity) (hcont.intervalIntegrable _ _)).mp hint
  have heq := Measure.eqOn_Ioc_of_ae_eq volume hae hcont.continuousOn continuousOn_const
  intro x hx
  have := heq hx
  simpa using this

lemma reindex (a : ℤ → ℂ) (w : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n * w n
      = a 0 * w 0 + ∑ d ∈ Finset.Icc 1 N, (a d * w d + a (-d) * w (-d)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
        = insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_Icc_succ_top (by omega)]
    · push_cast
      ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

lemma dirichlet_zero (u : ℕ → ℂ) (G : ℕ → ℂ) (N : ℕ) (hu : ∀ d, N < d → u d = 0)
    (hrel : ∀ m : ℕ, 0 < m → ∑ d ∈ Finset.Icc 1 N, u d * (if d ∣ m then G (m / d) else 0) = 0)
    (hG : ∃ k, 0 < k ∧ G k ≠ 0) : ∀ d, 0 < d → u d = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let n0 := Nat.find hcon
  have hn0 : 0 < n0 ∧ u n0 ≠ 0 := Nat.find_spec hcon
  have hn0min : ∀ d, d < n0 → ¬ (0 < d ∧ u d ≠ 0) := fun d hd => Nat.find_min hcon hd
  let k0 := Nat.find hG
  have hk0 : 0 < k0 ∧ G k0 ≠ 0 := Nat.find_spec hG
  have hk0min : ∀ k, k < k0 → ¬ (0 < k ∧ G k ≠ 0) := fun k hk => Nat.find_min hG hk
  have hn0N : n0 ≤ N := by
    by_contra h
    exact hn0.2 (hu n0 (by omega))
  have := hrel (k0 * n0) (Nat.mul_pos hk0.1 hn0.1)
  rw [Finset.sum_eq_single n0] at this
  · rw [if_pos (dvd_mul_left n0 k0), Nat.mul_div_cancel _ hn0.1] at this
    exact mul_ne_zero hn0.2 hk0.2 this
  · intro d hd hne
    rw [Finset.mem_Icc] at hd
    rcases lt_or_gt_of_ne hne with h | h
    · have := hn0min d h
      have hud : u d = 0 := by
        by_contra h'
        exact this ⟨by omega, h'⟩
      rw [hud, zero_mul]
    · split_ifs with hdv
      · obtain ⟨e, he⟩ := hdv
        have hdpos : 0 < d := by omega
        have hq : k0 * n0 / d = e := by rw [he, Nat.mul_div_cancel_left _ hdpos]
        rw [hq]
        have he_lt : e < k0 := by
          by_contra hge
          push Not at hge
          have : d * e > n0 * k0 := by
            calc d * e ≥ d * k0 := Nat.mul_le_mul_left _ hge
              _ > n0 * k0 := Nat.mul_lt_mul_of_pos_right h hk0.1
          rw [← he] at this
          rw [mul_comm] at this
          omega
        have he_pos : 0 < e := by
          rcases Nat.eq_zero_or_pos e with h0 | h0
          · rw [h0, mul_zero] at he
            have := Nat.mul_pos hk0.1 hn0.1
            omega
          · exact h0
        have := hk0min e he_lt
        have hGe : G e = 0 := by
          by_contra h'
          exact this ⟨he_pos, h'⟩
        rw [hGe, mul_zero]
      · rw [mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨hn0.1, hn0N⟩) h

end OMA467

open OMA467 in
theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  classical
  intro f hf hper hne hinj hmean
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let a : ℤ → ℂ := fun n => if n ∈ s then g n else 0
  let C : ℤ → ℂ := fun k => cf f k
  -- coefficient of f (n x)
  let coef : ℤ → ℤ → ℂ := fun n m => cf (fun x => f ((n : ℝ) * x)) m
  have hcont : ∀ n : ℤ, Continuous fun x : ℝ => f ((n : ℝ) * x) := fun n => hf.comp (by fun_prop)
  have hC0 : C 0 = 0 := by
    simp only [C, cf, Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    exact hmean
  have hcoefd : ∀ d : ℕ, 0 < d → ∀ m : ℤ, coef d m = if (d : ℤ) ∣ m then C (m / d) else 0 := by
    intro d hd m
    simp only [coef, C, Int.cast_natCast]
    exact coef_pos f hf hper d hd m
  have hcoefnd : ∀ d : ℕ, ∀ m : ℤ, coef (-(d : ℤ)) m = coef d (-m) := by
    intro d m
    simp only [coef, Int.cast_neg, Int.cast_natCast]
    exact coef_neg f hper d m
  -- the relation, coefficientwise
  have hE : ∀ m : ℤ, ∑ n ∈ s, g n * coef n m = 0 := by
    intro m
    have hfun : (fun x => ∑ n ∈ s, g n * f ((n : ℝ) * x)) = fun _ => 0 := by
      funext x
      have := congrFun hsum x
      simpa [Finset.sum_apply] using this
    have := cf_sum s g (fun n x => f ((n : ℝ) * x)) hcont m
    rw [hfun] at this
    simp only [cf, mul_zero, intervalIntegral.integral_zero] at this
    exact this.symm
  let N : ℕ := s.sup Int.natAbs
  have hsN : ∀ n ∈ s, n.natAbs ≤ N := fun n hn => Finset.le_sup (f := Int.natAbs) hn
  have hsIcc : s ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro n hn
    have := hsN n hn
    rw [Finset.mem_Icc]
    omega
  have hE' : ∀ m : ℤ, a 0 * coef 0 m + ∑ d ∈ Finset.Icc 1 N,
      (a d * coef d m + a (-d) * coef d (-m)) = 0 := by
    intro m
    rw [← hE m]
    have h1 : ∑ n ∈ s, g n * coef n m = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n * coef n m := by
      rw [← Finset.sum_subset hsIcc]
      · exact Finset.sum_congr rfl fun n hn => by simp [a, hn]
      · intro n _ hn
        simp [a, hn]
    rw [h1, reindex]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hcoefnd d m]
  have hau : ∀ d : ℕ, N < d → a d = 0 ∧ a (-(d : ℤ)) = 0 := by
    intro d hd
    constructor
    · simp only [a]
      rw [if_neg]
      intro h
      have := hsN _ h
      simp at this
      omega
    · simp only [a]
      rw [if_neg]
      intro h
      have := hsN _ h
      simp at this
      omega
  have hm0 : ∀ m : ℕ, 0 < m → coef 0 (m : ℤ) = 0 ∧ coef 0 (-(m : ℤ)) = 0 := by
    intro m hm
    constructor
    · simpa [coef] using coef_zero f (m : ℤ) (by omega)
    · simpa [coef] using coef_zero f (-(m : ℤ)) (by omega)
  have hsplit : ∀ d : ℕ, 0 < d → ∀ m : ℕ, 0 < m →
      coef d (m : ℤ) = (if d ∣ m then C ((m / d : ℕ) : ℤ) else 0) ∧
      coef d (-(m : ℤ)) = (if d ∣ m then C (-((m / d : ℕ) : ℤ)) else 0) := by
    intro d hd m hm
    rw [hcoefd d hd, hcoefd d hd]
    constructor
    · by_cases hdm : d ∣ m
      · rw [if_pos (Int.natCast_dvd_natCast.mpr hdm), if_pos hdm]
        congr 1
      · rw [if_neg (by rwa [Int.natCast_dvd_natCast]), if_neg hdm]
    · by_cases hdm : d ∣ m
      · rw [if_pos (by rw [dvd_neg]; exact Int.natCast_dvd_natCast.mpr hdm), if_pos hdm]
        congr 1
        rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hdm)]
        push_cast
        try rfl
      · rw [if_neg (by rw [dvd_neg, Int.natCast_dvd_natCast]; exact hdm), if_neg hdm]
  -- even part
  have hU : ∀ d : ℕ, 0 < d → a d + a (-(d : ℤ)) = 0 := by
    refine dirichlet_zero (fun d => a d + a (-(d : ℤ))) (fun k => C k + C (-(k : ℤ))) N
      (fun d hd => by simp [(hau d hd).1, (hau d hd).2]) ?_ ?_
    · intro m hm
      have h1 := hE' m
      have h2 := hE' (-(m : ℤ))
      rw [(hm0 m hm).1] at h1
      rw [(hm0 m hm).2] at h2
      have h3 : ∑ d ∈ Finset.Icc 1 N, (a d + a (-(d : ℤ))) *
          (if d ∣ m then C ((m / d : ℕ) : ℤ) + C (-((m / d : ℕ) : ℤ)) else 0) = 0 := by
        have : ∑ d ∈ Finset.Icc 1 N, (a d + a (-(d : ℤ))) *
            (if d ∣ m then C ((m / d : ℕ) : ℤ) + C (-((m / d : ℕ) : ℤ)) else 0)
            = (a 0 * 0 + ∑ d ∈ Finset.Icc 1 N, (a d * coef d m + a (-d) * coef d (-m)))
              + (a 0 * 0 + ∑ d ∈ Finset.Icc 1 N,
                  (a d * coef d (-(m : ℤ)) + a (-d) * coef d (-(-(m : ℤ))))) := by
          simp only [mul_zero, zero_add, neg_neg]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          obtain ⟨e1, e2⟩ := hsplit d (by omega) m hm
          rw [e1, e2]
          split_ifs <;> ring
        rw [this, h1, h2, add_zero]
      exact h3
    · by_contra hG
      push Not at hG
      apply hne 0
      have hall : ∀ m : ℤ, cf (fun x => f x + f (-1 * x)) m = 0 := by
        intro m
        have e : (fun x => f x + f (-1 * x)) = fun x => ∑ n ∈ ({1, -1} : Finset ℤ), (1 : ℂ) * f ((n : ℝ) * x) := by
          funext x
          simp
        rw [e, cf_sum _ _ _ hcont, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
        simp only [one_mul]
        have h1 : coef 1 m = C m := by
          have := hcoefd 1 one_pos m
          simpa using this
        have h2 : coef (-1) m = C (-m) := by
          have := hcoefnd 1 m
          have h1' := hcoefd 1 one_pos (-m)
          simp only [Nat.cast_one] at this h1'
          rw [this, h1']
          simp
        change coef 1 m + coef (-1) m = 0
        rw [h1, h2]
        rcases lt_trichotomy m 0 with hm | hm | hm
        · have := hG (-m).toNat (by omega)
          rw [show (((-m).toNat : ℕ) : ℤ) = -m by omega, neg_neg] at this
          rw [add_comm]
          exact this
        · rw [hm, neg_zero, hC0, add_zero]
        · have := hG m.toNat (by omega)
          rw [show ((m.toNat : ℕ) : ℤ) = m by omega] at this
          exact this
      have := complete _ (hf.add (hf.comp (by fun_prop))) hall (2 * Real.pi)
        ⟨by positivity, le_rfl⟩
      have h2pi : f (2 * Real.pi) = f 0 := by simpa using hper 0
      have h2pi' : f (-1 * (2 * Real.pi)) = f 0 := by
        have := hper (-(2 * Real.pi))
        simp only [neg_add_cancel] at this
        rw [show -1 * (2 * Real.pi) = -(2 * Real.pi) by ring, ← this]
      simp only [Pi.add_apply, Function.comp_apply] at this
      rw [h2pi, h2pi'] at this
      have h2 : (2 : ℂ) * f 0 = 0 := by rw [two_mul]; exact this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- odd part
  have hV : ∀ d : ℕ, 0 < d → a d - a (-(d : ℤ)) = 0 := by
    refine dirichlet_zero (fun d => a d - a (-(d : ℤ))) (fun k => C k - C (-(k : ℤ))) N
      (fun d hd => by simp [(hau d hd).1, (hau d hd).2]) ?_ ?_
    · intro m hm
      have h1 := hE' m
      have h2 := hE' (-(m : ℤ))
      rw [(hm0 m hm).1] at h1
      rw [(hm0 m hm).2] at h2
      have : ∑ d ∈ Finset.Icc 1 N, (a d - a (-(d : ℤ))) *
          (if d ∣ m then C ((m / d : ℕ) : ℤ) - C (-((m / d : ℕ) : ℤ)) else 0)
          = (a 0 * 0 + ∑ d ∈ Finset.Icc 1 N, (a d * coef d m + a (-d) * coef d (-m)))
            - (a 0 * 0 + ∑ d ∈ Finset.Icc 1 N,
                (a d * coef d (-(m : ℤ)) + a (-d) * coef d (-(-(m : ℤ))))) := by
        simp only [mul_zero, zero_add, neg_neg]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        obtain ⟨e1, e2⟩ := hsplit d (by omega) m hm
        rw [e1, e2]
        split_ifs <;> ring
      rw [this, h1, h2, sub_zero]
    · by_contra hG
      push Not at hG
      have hall : ∀ m : ℤ, cf (fun x => f x - f (-1 * x)) m = 0 := by
        intro m
        have e : (fun x => f x - f (-1 * x)) = fun x => ∑ n ∈ ({1, -1} : Finset ℤ),
            (if n = 1 then (1 : ℂ) else -1) * f ((n : ℝ) * x) := by
          funext x
          rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), if_pos rfl, if_neg (by decide)]
          push_cast
          ring
        rw [e, cf_sum _ _ _ hcont, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
        have h1 : coef 1 m = C m := by
          have := hcoefd 1 one_pos m
          simpa using this
        have h2 : coef (-1) m = C (-m) := by
          have := hcoefnd 1 m
          have h1' := hcoefd 1 one_pos (-m)
          simp only [Nat.cast_one] at this h1'
          rw [this, h1']
          simp
        change (if (1 : ℤ) = 1 then (1 : ℂ) else -1) * coef 1 m
          + (if (-1 : ℤ) = 1 then (1 : ℂ) else -1) * coef (-1) m = 0
        rw [h1, h2, if_pos rfl, if_neg (by decide)]
        rcases lt_trichotomy m 0 with hm | hm | hm
        · have := hG (-m).toNat (by omega)
          rw [show (((-m).toNat : ℕ) : ℤ) = -m by omega, neg_neg] at this
          linear_combination -this
        · rw [hm, neg_zero]
          ring
        · have := hG m.toNat (by omega)
          rw [show ((m.toNat : ℕ) : ℤ) = m by omega] at this
          linear_combination this
      have hpi2 : Real.pi / 2 ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      have := complete _ (hf.sub (hf.comp (by fun_prop))) hall (Real.pi / 2) hpi2
      have h3 : f (-1 * (Real.pi / 2)) = f (3 * Real.pi / 2) := by
        have := hper (-1 * (Real.pi / 2))
        rw [← this]
        congr 1
        ring
      simp only [Pi.sub_apply, Function.comp_apply] at this
      rw [h3, sub_eq_zero] at this
      have := hinj ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ this
      linarith [Real.pi_pos]
  -- conclude
  have had : ∀ d : ℕ, 0 < d → a d = 0 ∧ a (-(d : ℤ)) = 0 := by
    intro d hd
    have h1 := hU d hd
    have h2 := hV d hd
    constructor
    · linear_combination (h1 + h2) / 2
    · linear_combination (h1 - h2) / 2
  have ha0 : a 0 = 0 := by
    have := hE' 0
    have hz : ∀ d ∈ Finset.Icc 1 N, a d * coef d 0 + a (-d) * coef d (-0) = 0 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [(had d (by omega)).1, (had d (by omega)).2]
      ring
    rw [Finset.sum_eq_zero hz, add_zero] at this
    have hc00 : coef 0 0 = 2 * Real.pi * f 0 := by
      simpa [coef] using coef_zero_zero f
    rw [hc00] at this
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact hpi h'
      · exact hne 0 h'
  have hai : a i = 0 := by
    rcases lt_trichotomy i 0 with h | h | h
    · have := (had i.natAbs (by omega)).2
      rwa [show -((i.natAbs : ℕ) : ℤ) = i by omega] at this
    · rw [h]; exact ha0
    · have := (had i.natAbs (by omega)).1
      rwa [show ((i.natAbs : ℕ) : ℤ) = i by omega] at this
  simpa [a, hi] using hai
