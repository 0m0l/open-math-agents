import OMAStatements.S_mo_267200
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_267200

private lemma cpow_eq_cexp (u : ℝ) (hu : 0 < u) (t : ℝ) :
    (u : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      Complex.exp ((-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (Real.log u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, mul_comm]

private lemma norm_cpow_eq_inv_sqrt (u : ℝ) (hu : 0 < u) (t : ℝ) :
    ‖(u : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ = (Real.sqrt u)⁻¹ := by
  rw [cpow_eq_cexp u hu t, Complex.norm_exp]
  have hre : ((-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (Real.log u : ℂ)).re = -(1 / 2) * Real.log u := by
    simp
  rw [hre, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le, Real.rpow_def_of_pos hu]
  congr 1
  ring

private lemma norm_cpow_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) -
      (b : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
      (1 + 2 * |t|) * ((Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [norm_sub_rev, cpow_eq_cexp a ha t, cpow_eq_cexp b hb t]
  let s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  let f : ℝ → ℂ := fun u => Complex.exp (-s * (Real.log u : ℂ))
  let f' : ℝ → ℂ := fun u => -s * ((u⁻¹ : ℝ) : ℂ) * f u
  have hf_eq : ∀ u : ℝ, Complex.exp ((-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) * (Real.log u : ℂ)) = f u := by
    intro u; dsimp only [f, s]; congr 1; ring
  rw [hf_eq b, hf_eq a]
  have hderiv_f : ∀ u ∈ Set.uIcc a b, HasDerivAt f (f' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have hlogC : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      hlog.ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => -s * (Real.log x : ℂ)) (-s * ((u⁻¹ : ℝ) : ℂ)) u :=
      hlogC.const_mul (-s)
    exact (hmul.cexp).congr_deriv (by dsimp only [f, f']; ring)
  have hcont_f' : ContinuousOn f' (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : ContinuousAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hu_pos.ne')
    have h2 : ContinuousAt f u :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')))
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  have hftc_f : ∫ u in a..b, f' u = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_f (hcont_f'.intervalIntegrable)
  let g : ℝ → ℝ := fun u => -2 * u ^ (-(1 / 2 : ℝ))
  let g' : ℝ → ℝ := fun u => u ^ (-(3 / 2 : ℝ))
  have hderiv_g : ∀ u ∈ Set.uIcc a b, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hr := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hu_pos.ne')
    refine (hr.const_mul (-2)).congr_deriv ?_
    dsimp only [g']
    norm_num
    ring
  have hcont_g' : ContinuousOn g' (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const u (-(3 / 2 : ℝ)) (Or.inl hu_pos.ne')).continuousWithinAt
  have hftc_g : ∫ u in a..b, g' u = 2 * ((Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g (hcont_g'.intervalIntegrable)]
    dsimp only [g]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le]
    ring
  have hs_le : ‖s‖ ≤ 1 / 2 + |t| := by
    dsimp only [s]
    calc ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖
        ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ u ∈ Set.Icc a b, ‖f' u‖ ≤ (1 / 2 + |t|) * g' u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    dsimp only [f', g']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hu_pos)]
    have hfu : ‖f u‖ = (Real.sqrt u)⁻¹ := by
      rw [← hf_eq u, ← cpow_eq_cexp u hu_pos t, norm_cpow_eq_inv_sqrt u hu_pos t]
    rw [hfu]
    have hpow : u⁻¹ * (Real.sqrt u)⁻¹ = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hu_pos.le, ← Real.rpow_add hu_pos]
      congr 1
      norm_num
    rw [mul_assoc, hpow]
    exact mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hu_pos.le _)
  have hint_norm : ‖∫ u in a..b, f' u‖ ≤ ∫ u in a..b, (1 / 2 + |t|) * g' u :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun u hu => hbound u ⟨hu.1.le, hu.2⟩)
      ((hcont_g'.const_mul (1 / 2 + |t|)).intervalIntegrable)
  rw [hftc_f, intervalIntegral.integral_const_mul, hftc_g] at hint_norm
  linarith

private lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      have hk : (0 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        nlinarith
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by linarith
      have hinv : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))⁻¹ :=
        eq_inv_of_mul_eq_one_left hdiff_sq
      have h2inv : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hk1]
        have hmul : 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))⁻¹ *
            Real.sqrt ((k + 1 : ℕ) : ℝ) =
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) /
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
          field_simp
        rw [hmul, one_le_div hsum_pos]
        linarith
      linarith
    linarith

private lemma abel_summation (χ w : ℕ → ℂ) (K N : ℕ) (hKN : K < N) :
    ∑ n ∈ Finset.Icc (K + 1) N, χ n * w n =
      (∑ m ∈ Finset.Icc (K + 1) N, χ m) * w N +
      ∑ n ∈ Finset.Ico (K + 1) N, (∑ m ∈ Finset.Icc (K + 1) n, χ m) * (w n - w (n + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hKN) with rfl | hlt
    · simp
    · have hIcc : Finset.Icc (K + 1) (N + 1) = insert (N + 1) (Finset.Icc (K + 1) N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotIcc : N + 1 ∉ Finset.Icc (K + 1) N := by simp
      have hIco : Finset.Ico (K + 1) (N + 1) = insert N (Finset.Ico (K + 1) N) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotIco : N ∉ Finset.Ico (K + 1) N := by simp
      rw [hIcc, Finset.sum_insert hnotIcc, ih hlt, Finset.sum_insert hnotIcc,
        hIco, Finset.sum_insert hnotIco]
      ring

private lemma abel_tail_bound (χ : ℕ → ℂ) (t B : ℝ) (hB : 0 ≤ B) (K N : ℕ)
    (hT : ∀ m : ℕ, K + 1 ≤ m → m ≤ N → ‖∑ n ∈ Finset.Icc (K + 1) m, χ n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (K + 1) N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
      B * (1 + 2 * |t|) * (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ := by
  let w : ℕ → ℂ := fun n => (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  by_cases hKN : K < N
  · rw [abel_summation χ w K N hKN]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le K) hKN
    have hnorm1 : ‖(∑ m ∈ Finset.Icc (K + 1) N, χ m) * w N‖ ≤ B * (Real.sqrt (N : ℝ))⁻¹ := by
      have hwN : ‖w N‖ = (Real.sqrt (N : ℝ))⁻¹ := by
        simpa [w] using norm_cpow_eq_inv_sqrt (N : ℝ) hNpos t
      rw [norm_mul, hwN]
      exact mul_le_mul_of_nonneg_right (hT N hKN le_rfl) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hnorm2 : ‖∑ n ∈ Finset.Ico (K + 1) N,
        (∑ m ∈ Finset.Icc (K + 1) n, χ m) * (w n - w (n + 1))‖ ≤
        B * (1 + 2 * |t|) * ((Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (N : ℝ))⁻¹) := by
      calc ‖∑ n ∈ Finset.Ico (K + 1) N, (∑ m ∈ Finset.Icc (K + 1) n, χ m) * (w n - w (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico (K + 1) N,
              ‖(∑ m ∈ Finset.Icc (K + 1) n, χ m) * (w n - w (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (K + 1) N,
              B * (1 + 2 * |t|) * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Ico] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos K) hn.1
            have hwn : ‖w n - w (n + 1)‖ ≤
                (1 + 2 * |t|) * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
              have := norm_cpow_sub_le t hn_pos (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
              simpa [w, Nat.cast_add, Nat.cast_one] using this
            rw [norm_mul, mul_assoc]
            exact mul_le_mul (hT n hn.1 hn.2.le) hwn (norm_nonneg _) hB
        _ = B * (1 + 2 * |t|) *
              ∑ n ∈ Finset.Ico (K + 1) N, ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
            rw [Finset.mul_sum]
        _ = B * (1 + 2 * |t|) * ((Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (N : ℝ))⁻¹) := by
            congr 1
            have htele : ∀ M : ℕ, K + 1 ≤ M →
                ∑ n ∈ Finset.Ico (K + 1) M, ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) =
                  (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (M : ℝ))⁻¹ := by
              intro M hKM
              induction M with
              | zero => omega
              | succ m ihm =>
                rcases eq_or_lt_of_le hKM with hEq | hlt'
                · have hM : m + 1 = K + 1 := hEq.symm
                  rw [hM, Finset.Ico_self, Finset.sum_empty, sub_self]
                · have hIco : Finset.Ico (K + 1) (m + 1) = insert m (Finset.Ico (K + 1) m) := by
                    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hIco, Finset.sum_insert (by simp), ihm (by omega)]
                  ring
            exact htele N hKN
    have htri : ‖(∑ m ∈ Finset.Icc (K + 1) N, χ m) * w N +
        ∑ n ∈ Finset.Ico (K + 1) N, (∑ m ∈ Finset.Icc (K + 1) n, χ m) * (w n - w (n + 1))‖ ≤
        B * (Real.sqrt (N : ℝ))⁻¹ +
        B * (1 + 2 * |t|) * ((Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (N : ℝ))⁻¹) :=
      le_trans (norm_add_le _ _) (add_le_add hnorm1 hnorm2)
    have hrem : 0 ≤ B * (2 * |t|) * (Real.sqrt (N : ℝ))⁻¹ := by positivity
    linarith
  · have hempty : Finset.Icc (K + 1) N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

end OMA.P_mo_267200

theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro χ M t N hM hχ hS
  have htriv : ∀ L : ℕ,
      ‖∑ n ∈ Finset.Icc 1 L, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
        2 * Real.sqrt (L : ℝ) := by
    intro L
    calc ‖∑ n ∈ Finset.Icc 1 L, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc 1 L, ‖χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 L, (Real.sqrt (n : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hn.1
          have hwn : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ = (Real.sqrt (n : ℝ))⁻¹ := by
            simpa using OMA.P_mo_267200.norm_cpow_eq_inv_sqrt (n : ℝ) hn_pos t
          rw [norm_mul, hwn]
          calc ‖χ n‖ * (Real.sqrt (n : ℝ))⁻¹
              ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right (hχ n) (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = (Real.sqrt (n : ℝ))⁻¹ := one_mul _
      _ ≤ 2 * Real.sqrt (L : ℝ) := OMA.P_mo_267200.sum_inv_sqrt_le L
  have habel0 :
      ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
        M * (1 + 2 * |t|) := by
    have h := OMA.P_mo_267200.abel_tail_bound χ t M hM 0 N (fun m _ _ => hS m)
    simpa using h
  have hsplit_bound :
      ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
        4 * Real.sqrt (M * (1 + 2 * |t|)) := by
    let A : ℝ := M * (1 + 2 * |t|)
    have hA : 0 ≤ A := by positivity
    let K : ℕ := Nat.floor A
    by_cases hNK : N ≤ K
    · calc ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖
          ≤ 2 * Real.sqrt (N : ℝ) := htriv N
        _ ≤ 2 * Real.sqrt (K : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hNK)) (by norm_num)
        _ ≤ 2 * Real.sqrt A :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hA)) (by norm_num)
        _ ≤ 4 * Real.sqrt A := by linarith [Real.sqrt_nonneg A]
    · push_neg at hNK
      have hunion : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
      have hhead := htriv K
      have hT2 : ∀ m : ℕ, K + 1 ≤ m → m ≤ N → ‖∑ n ∈ Finset.Icc (K + 1) m, χ n‖ ≤ 2 * M := by
        intro m hKm _
        have hpart : Finset.Icc 1 m = Finset.Icc 1 K ∪ Finset.Icc (K + 1) m := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj' : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) m) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsub : ∑ n ∈ Finset.Icc (K + 1) m, χ n =
            (∑ n ∈ Finset.Icc 1 m, χ n) - (∑ n ∈ Finset.Icc 1 K, χ n) := by
          rw [hpart, Finset.sum_union hdisj']; abel
        rw [hsub]
        calc ‖(∑ n ∈ Finset.Icc 1 m, χ n) - (∑ n ∈ Finset.Icc 1 K, χ n)‖
            ≤ ‖∑ n ∈ Finset.Icc 1 m, χ n‖ + ‖∑ n ∈ Finset.Icc 1 K, χ n‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hS m) (hS K)
          _ = 2 * M := by ring
      have htail := OMA.P_mo_267200.abel_tail_bound χ t (2 * M) (by positivity) K N hT2
      have hK1 : A ≤ ((K + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one A
        exact_mod_cast this.le
      have h1 : 2 * Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt A :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hA)) (by norm_num)
      have h2 : 2 * M * (1 + 2 * |t|) * (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt A := by
        rcases eq_or_lt_of_le hA with hA0 | hApos
        · have : 2 * M * (1 + 2 * |t|) = 2 * A := by dsimp only [A]; ring
          rw [this, ← hA0]
          simp
        · have hA_sqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
          have hinv_le : (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.sqrt A)⁻¹ :=
            inv_anti₀ hA_sqrt_pos (Real.sqrt_le_sqrt hK1)
          calc 2 * M * (1 + 2 * |t|) * (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹
              = 2 * A * (Real.sqrt ((K + 1 : ℕ) : ℝ))⁻¹ := by dsimp only [A]; ring
            _ ≤ 2 * A * (Real.sqrt A)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = 2 * Real.sqrt A := by
                have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
                field_simp [hA_sqrt_pos.ne']
                linarith
      have htri := le_trans (norm_add_le _ _) (add_le_add hhead htail)
      linarith
  exact le_min (htriv N) (le_min habel0 hsplit_bound)
