import OMAStatements.S_mo_380801
import Mathlib

open MeasureTheory Filter Topology

namespace MO380801

open OMA.S_mo_380801

lemma char_add' (m n : ℤ) (t : ℝ) : char (m + n) t = char m t * char n t := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_char (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  unfold char
  have h : -(2 * (Real.pi : ℂ) * n * t) * Complex.I = ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma continuous_char (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

lemma char_zero' (t : ℝ) : char 0 t = 1 := by
  unfold char
  simp

lemma integral_char (n : ℤ) : ∫ t in (0 : ℝ)..1, char n t = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [char_zero']
  · have hc : (-(2 * (Real.pi : ℂ) * n) * Complex.I) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast h
      simp [h1, h2, Complex.I_ne_zero]
    have e : ∀ t : ℝ, char n t = Complex.exp ((-(2 * (Real.pi : ℂ) * n) * Complex.I) * t) := by
      intro t; unfold char; congr 1; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h3 : Complex.exp (-(2 * (Real.pi : ℂ) * n) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-n)
      rw [← this]; congr 1; push_cast; ring
    rw [h3]
    simp

/-- The basic integral. -/
noncomputable def J (j : ℤ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, char j t / (1 - char 1 t * z)

lemma den_bound (z : ℂ) (t : ℝ) : |1 - ‖z‖| ≤ ‖1 - char 1 t * z‖ := by
  have h := abs_norm_sub_norm_le (1 : ℂ) (char 1 t * z)
  rw [norm_mul, norm_char, one_mul, norm_one] at h
  exact h

lemma den_ne (z : ℂ) (hz : ‖z‖ ≠ 1) (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
  intro h
  have h1 := den_bound z t
  rw [h, norm_zero] at h1
  have : |1 - ‖z‖| = 0 := le_antisymm h1 (abs_nonneg _)
  rw [abs_eq_zero] at this
  exact hz (by linarith)

lemma cont_integrand (j : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    Continuous (fun t : ℝ => char j t / (1 - char 1 t * z)) := by
  apply Continuous.div (continuous_char j)
  · exact continuous_const.sub ((continuous_char 1).mul continuous_const)
  · exact den_ne z hz

lemma J_rec (j : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    J j z = z * J (j + 1) z + (if j = 0 then 1 else 0) := by
  unfold J
  rw [← integral_char j, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro t _
    have hd := den_ne z hz t
    simp only [char_add']
    field_simp
    ring
  · exact ((cont_integrand (j + 1) z hz).const_mul z |>.intervalIntegrable 0 1)
  · exact (continuous_char j).intervalIntegrable 0 1

lemma J_bound (j : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) : ‖J j z‖ ≤ 1 / |1 - ‖z‖| := by
  unfold J
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := 1 / |1 - ‖z‖|) (f := fun t : ℝ => char j t / (1 - char 1 t * z)) ?_
  · simpa using h
  · intro t _
    rw [norm_div, norm_char]
    have hpos : 0 < |1 - ‖z‖| := by
      rw [abs_pos]; intro h0; exact hz (by linarith)
    exact one_div_le_one_div_of_le hpos (den_bound z t)

lemma J_inside (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : J ((j : ℤ) + 1) z = 0 := by
  have hz1 : ‖z‖ ≠ 1 := ne_of_lt hz
  have key : ∀ n : ℕ, J ((j : ℤ) + 1) z = z ^ n * J ((j : ℤ) + 1 + n) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, J_rec ((j : ℤ) + 1 + n) z hz1]
      have : ((j : ℤ) + 1 + n) ≠ 0 := by positivity
      simp only [this, if_false, add_zero]
      push_cast
      ring_nf
  by_contra hne
  have hpos : 0 < ‖J ((j : ℤ) + 1) z‖ := norm_pos_iff.mpr hne
  have h1 : 0 < 1 - ‖z‖ := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hpos h1) hz
  have hb := J_bound ((j : ℤ) + 1 + n) z hz1
  rw [abs_of_pos h1] at hb
  have h2 : ‖J ((j : ℤ) + 1) z‖ ≤ ‖z‖ ^ n * (1 / (1 - ‖z‖)) := by
    conv_lhs => rw [key n]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : ‖z‖ ^ n * (1 / (1 - ‖z‖)) < ‖J ((j : ℤ) + 1) z‖ := by
    rw [mul_one_div, div_lt_iff₀ h1]
    exact hn
  linarith

lemma J_outside (j : ℕ) (z : ℂ) (r : ℝ) (hr : 1 < r) (hz : r ≤ ‖z‖) :
    ‖J ((j : ℤ) + 1) z‖ ≤ 1 / (r - 1) * (1 / r) ^ j := by
  have hz1 : ‖z‖ ≠ 1 := by intro h; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have key : ∀ n : ℕ, ‖J ((n : ℤ) + 1) z‖ ≤ 1 / (‖z‖ - 1) * (1 / ‖z‖) ^ n := by
    intro n
    induction n with
    | zero =>
      have hb := J_bound ((0 : ℕ) + 1 : ℤ) z hz1
      rw [abs_sub_comm, abs_of_pos (by linarith)] at hb
      simpa using hb
    | succ n ih =>
      have hrec := J_rec ((n : ℤ) + 1) z hz1
      have : ((n : ℤ) + 1) ≠ 0 := by positivity
      simp only [this, if_false, add_zero] at hrec
      have e : J (((n + 1 : ℕ) : ℤ) + 1) z = J ((n : ℤ) + 1) z / z := by
        push_cast
        rw [hrec]
        field_simp
      rw [e, norm_div, pow_succ]
      have hzp : 0 < ‖z‖ := by linarith
      rw [div_le_iff₀ hzp]
      calc ‖J ((n : ℤ) + 1) z‖ ≤ 1 / (‖z‖ - 1) * (1 / ‖z‖) ^ n := ih
        _ = 1 / (‖z‖ - 1) * ((1 / ‖z‖) ^ n * (1 / ‖z‖)) * ‖z‖ := by field_simp
  refine (key j).trans ?_
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < ‖z‖ - 1 := by linarith
  have h3 : 1 / (‖z‖ - 1) ≤ 1 / (r - 1) := one_div_le_one_div_of_le h1 (by linarith)
  have h4 : 1 / ‖z‖ ≤ 1 / r := one_div_le_one_div_of_le (by linarith) hz
  have h5 : (1 / ‖z‖) ^ j ≤ (1 / r) ^ j := pow_le_pow_left₀ (by positivity) h4 j
  exact mul_le_mul h3 h5 (by positivity) (by positivity)

/-- Rudin-Shapiro coefficient pairs. -/
noncomputable def rs : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 => (fun i => if i < 2 ^ k then (rs k).1 i else (rs k).2 (i - 2 ^ k),
              fun i => if i < 2 ^ k then (rs k).1 i else -(rs k).2 (i - 2 ^ k))

lemma rs_sq (k : ℕ) : ∀ i, (rs k).1 i ^ 2 = 1 ∧ (rs k).2 i ^ 2 = 1 := by
  induction k with
  | zero => intro i; simp [rs]
  | succ k ih =>
    intro i
    simp only [rs]
    split_ifs
    · exact ⟨(ih i).1, (ih i).1⟩
    · exact ⟨(ih _).2, by rw [neg_sq]; exact (ih _).2⟩

noncomputable def rsP (k : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (2 ^ k), ((rs k).1 i : ℂ) * x ^ i

noncomputable def rsQ (k : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (2 ^ k), ((rs k).2 i : ℂ) * x ^ i

lemma rsP_succ (k : ℕ) (x : ℂ) : rsP (k + 1) x = rsP k x + x ^ (2 ^ k) * rsQ k x := by
  unfold rsP rsQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [rs, hi]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [rs, pow_add]
    ring

lemma rsQ_succ (k : ℕ) (x : ℂ) : rsQ (k + 1) x = rsP k x - x ^ (2 ^ k) * rsQ k x := by
  unfold rsP rsQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [rs, hi]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [rs, pow_add]
    ring

lemma rs_norm (k : ℕ) (x : ℂ) (hx : ‖x‖ = 1) :
    ‖rsP k x‖ ^ 2 + ‖rsQ k x‖ ^ 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [rsP, rsQ, rs]; norm_num
  | succ k ih =>
    rw [rsP_succ, rsQ_succ, parallelogram_law_with_norm ℂ, norm_mul, norm_pow, hx, one_pow,
      one_mul, ih]
    ring

noncomputable def gam (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (Nat.log 2 j / 4) * (rs (Nat.log 2 j)).1 (j - 2 ^ Nat.log 2 j)

lemma abs_gam (j : ℕ) : |gam j| = (1 / 2 : ℝ) ^ (Nat.log 2 j / 4) := by
  unfold gam
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 := (rs_sq (Nat.log 2 j) (j - 2 ^ Nat.log 2 j)).1
  have h : |(rs (Nat.log 2 j)).1 (j - 2 ^ Nat.log 2 j)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h1, one_pow]
  rw [h, mul_one]

lemma gam_block (k i : ℕ) (hi : i < 2 ^ k) :
    gam (2 ^ k + i) = (1 / 2 : ℝ) ^ (k / 4) * (rs k).1 i := by
  have h : Nat.log 2 (2 ^ k + i) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  unfold gam
  rw [h, Nat.add_sub_cancel_left]

lemma gam_le_one (j : ℕ) : |gam j| ≤ 1 := by
  rw [abs_gam]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma gam_small (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ j ≥ M, |gam j| ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 ^ (4 * N), fun j hj => ?_⟩
  rw [abs_gam]
  have h1 : 4 * N ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  have h2 : N ≤ Nat.log 2 j / 4 := by omega
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2).trans hN.le

noncomputable def phi (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, (gam (j + 1) : ℂ) * char ((j : ℤ) + 1) t

noncomputable def cc (n : ℤ) : ℂ := if n < 0 then (gam n.natAbs : ℂ) else 0

noncomputable def gg (z : ℂ) : ℂ := ∑' j : ℕ, (gam (j + 1) : ℂ) * J ((j : ℤ) + 1) z

lemma cauchyT_phi (m : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (phi m) z = ∑ j ∈ Finset.range m, (gam (j + 1) : ℂ) * J ((j : ℤ) + 1) z := by
  unfold cauchyT phi J
  simp only [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div, mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul]
  · intro j _
    exact ((cont_integrand _ z hz).const_mul _).intervalIntegrable 0 1

lemma coeff_phi (m : ℕ) (n : ℤ) :
    coeff (phi m) n
      = ∑ j ∈ Finset.range m, (gam (j + 1) : ℂ) * (if n + ((j : ℤ) + 1) = 0 then 1 else 0) := by
  unfold coeff phi
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← integral_char, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [char_add']
    ring
  · intro j _
    exact ((continuous_char n).mul
      (continuous_const.mul (continuous_char _))).intervalIntegrable 0 1

lemma coeff_conv : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖cc n - coeff (phi m) n‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := gam_small ε hε
  refine ⟨M, fun m hm n => ?_⟩
  rw [coeff_phi]
  by_cases hn : n < 0
  · obtain ⟨j₀, rfl⟩ : ∃ j₀ : ℕ, n = -((j₀ : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have h1 : ∀ j : ℕ, (-((j₀ : ℤ) + 1) + ((j : ℤ) + 1) = 0) ↔ j₀ = j := by intro j; omega
    have h2 : (-((j₀ : ℤ) + 1)).natAbs = j₀ + 1 := by omega
    unfold cc
    rw [if_pos hn, h2]
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · simpa using hε.le
    · rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
      exact hM _ (by omega)
  · have h1 : ∀ j : ℕ, ¬ (n + ((j : ℤ) + 1) = 0) := by intro j; omega
    unfold cc
    simp only [h1, if_neg hn, if_false, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
    exact hε.le

lemma continuous_phi (m : ℕ) : Continuous (phi m) := by
  unfold phi
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_char _))

lemma memLp_phi (m : ℕ) :
    MemLp (phi m) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  apply MemLp.of_bound (continuous_phi m).aestronglyMeasurable (m : ℝ)
  apply Filter.Eventually.of_forall
  intro t
  unfold phi
  calc ‖∑ j ∈ Finset.range m, (gam (j + 1) : ℂ) * char ((j : ℤ) + 1) t‖
      ≤ ∑ j ∈ Finset.range m, ‖(gam (j + 1) : ℂ) * char ((j : ℤ) + 1) t‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
        rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact gam_le_one _)
    _ = m := by simp

lemma conv_inside (K : Set ℂ) (hK : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z) 0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply Filter.Eventually.of_forall
  intro m z hz
  have hz' : ‖z‖ < 1 := by simpa using hK hz
  rw [cauchyT_phi m z (ne_of_lt hz')]
  simp [J_inside _ z hz', hε]

lemma conv_outside (K : Set ℂ) (hKc : IsCompact K) (hK : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z) gg atTop K := by
  obtain ⟨r, hr, hrK⟩ : ∃ r : ℝ, 1 < r ∧ ∀ z ∈ K, r ≤ ‖z‖ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨2, by norm_num, by simp [h]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn h continuous_norm.continuousOn
      exact ⟨‖z₀‖, hK hz₀, fun z hz => hmin hz⟩
  have hs : Summable (fun j : ℕ => 1 / (r - 1) * (1 / r) ^ j) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    rw [div_lt_one (by linarith)]
    exact hr
  have h := tendstoUniformlyOn_tsum_nat
    (f := fun (j : ℕ) (z : ℂ) => (gam (j + 1) : ℂ) * J ((j : ℤ) + 1) z) hs (s := K) ?_
  · change TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z)
      (fun z => ∑' j : ℕ, (gam (j + 1) : ℂ) * J ((j : ℤ) + 1) z) atTop K
    apply h.congr
    apply Filter.Eventually.of_forall
    intro m z hz
    have h1 : 1 < ‖z‖ := hK hz
    exact (cauchyT_phi m z (ne_of_gt h1)).symm
  · intro j z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |gam (j + 1)| * ‖J ((j : ℤ) + 1) z‖
        ≤ 1 * (1 / (r - 1) * (1 / r) ^ j) :=
          mul_le_mul (gam_le_one _) (J_outside j z r hr (hrK z hz)) (norm_nonneg _) zero_le_one
      _ = 1 / (r - 1) * (1 / r) ^ j := one_mul _

lemma char_neg_nat (i : ℕ) (t : ℝ) : char (-(i : ℤ)) t = (char (-1) t) ^ i := by
  induction i with
  | zero => simp [char_zero']
  | succ i ih =>
    have h : (-((i + 1 : ℕ) : ℤ)) = -(i : ℤ) + (-1) := by push_cast; ring
    rw [h, char_add', ih, pow_succ]

lemma not_FS (ν : Measure ℝ) (h : ℝ → ℂ) (hh : Integrable h ν)
    (hc : ∀ n : ℤ, cc n = ∫ t, char n t * h t ∂ν) : False := by
  have hint : ∀ n : ℤ, Integrable (fun t => char n t * h t) ν := fun n =>
    hh.bdd_mul (continuous_char n).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => (norm_char n t).le))
  have key : ∀ m : ℕ, (2 : ℝ) ^ m ≤ 2 * ∫ t, ‖h t‖ ∂ν := by
    intro m
    have e0 : ∀ t, (char (-((2 ^ (4 * m) : ℕ) : ℤ)) t * rsP (4 * m) (char (-1) t)) * h t
        = ∑ i ∈ Finset.range (2 ^ (4 * m)), ((rs (4 * m)).1 i : ℂ)
            * (char (-((2 ^ (4 * m) + i : ℕ) : ℤ)) t * h t) := by
      intro t
      unfold rsP
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : (-((2 ^ (4 * m) + i : ℕ) : ℤ)) = -((2 ^ (4 * m) : ℕ) : ℤ) + -(i : ℤ) := by
        push_cast; ring
      rw [h1, char_add', char_neg_nat i]
      ring
    have e1 : ∑ i ∈ Finset.range (2 ^ (4 * m)),
          ((rs (4 * m)).1 i : ℂ) * cc (-((2 ^ (4 * m) + i : ℕ) : ℤ))
        = ∫ t, (char (-((2 ^ (4 * m) : ℕ) : ℤ)) t * rsP (4 * m) (char (-1) t)) * h t ∂ν := by
      simp_rw [e0]
      rw [integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, hc]
    have e2 : ∑ i ∈ Finset.range (2 ^ (4 * m)),
          ((rs (4 * m)).1 i : ℂ) * cc (-((2 ^ (4 * m) + i : ℕ) : ℤ))
        = (((2 : ℝ) ^ m * 4 ^ m : ℝ) : ℂ) := by
      have h1 : ∀ i ∈ Finset.range (2 ^ (4 * m)),
          ((rs (4 * m)).1 i : ℂ) * cc (-((2 ^ (4 * m) + i : ℕ) : ℤ))
            = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hneg : (-((2 ^ (4 * m) + i : ℕ) : ℤ)) < 0 := by
          have : 0 < 2 ^ (4 * m) := by positivity
          omega
        unfold cc
        rw [if_pos hneg, Int.natAbs_neg, Int.natAbs_natCast, gam_block (4 * m) i hi]
        have hkm : 4 * m / 4 = m := by omega
        rw [hkm]
        have h2 := (rs_sq (4 * m) i).1
        rw [← Complex.ofReal_mul]
        congr 1
        calc (rs (4 * m)).1 i * ((1 / 2 : ℝ) ^ m * (rs (4 * m)).1 i)
            = (1 / 2 : ℝ) ^ m * ((rs (4 * m)).1 i ^ 2) := by ring
          _ = (1 / 2 : ℝ) ^ m := by rw [h2, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h3 : ((2 ^ (4 * m) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ m * 4 ^ m := by
        have h4 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
          rw [← mul_pow]; norm_num
        push_cast
        rw [show (2 : ℝ) ^ (4 * m) = 2 ^ m * 4 ^ m * 2 ^ m by
          rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num]
        linear_combination ((2 : ℝ) ^ m * 4 ^ m) * h4
      rw [← h3]
      push_cast
      ring
    have e3 : ‖∫ t, (char (-((2 ^ (4 * m) : ℕ) : ℤ)) t * rsP (4 * m) (char (-1) t)) * h t ∂ν‖
        ≤ 2 ^ (2 * m + 1) * ∫ t, ‖h t‖ ∂ν := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hh.norm.const_mul _)
      apply Filter.Eventually.of_forall
      intro t
      rw [norm_mul, norm_mul, norm_char, one_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h1 := rs_norm (4 * m) (char (-1) t) (norm_char _ _)
      have h2 : ‖rsP (4 * m) (char (-1) t)‖ ^ 2 ≤ ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
        have h3 : (2 : ℝ) ^ (4 * m + 1) ≤ ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [sq_nonneg ‖rsQ (4 * m) (char (-1) t)‖]
      exact le_of_sq_le_sq h2 (by positivity)
    rw [← e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at e3
    have h4 : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4] at e3
    have h5 : (0 : ℝ) < 4 ^ m := by positivity
    have h6 : (2 : ℝ) ^ m * 4 ^ m ≤ (2 * ∫ t, ‖h t‖ ∂ν) * 4 ^ m := by linarith
    exact le_of_mul_le_mul_right h6 h5
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ∫ t, ‖h t‖ ∂ν) (by norm_num : (1 : ℝ) < 2)
  linarith [key n]

end MO380801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro H
  obtain ⟨ν, h, _, hh, hc⟩ := H 1 2 MO380801.phi MO380801.cc 0 MO380801.gg one_pos one_lt_two
    MO380801.memLp_phi (fun K _ hK => MO380801.conv_inside K hK) MO380801.conv_outside
    MO380801.coeff_conv
  exact MO380801.not_FS ν h hh hc
