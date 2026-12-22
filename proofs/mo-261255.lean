import OMAStatements.S_mo_261255
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_261255
open intervalIntegral

private noncomputable def wave (n : ℤ) (t : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * (2 * Real.pi) * t)

private theorem wave_cont (n : ℤ) : Continuous (wave n) := by
  unfold wave
  fun_prop

private theorem wave_int {n : ℤ} (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..1, wave n t) = 0 := by
  have h : (n : ℝ) * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)
  unfold wave
  rw [integral_comp_mul_left Real.cos h, integral_cos]
  have hz : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    convert Real.sin_int_mul_pi (2 * n) using 2 <;> push_cast <;> ring
  simp [hz]

private theorem wave_mul {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hne : m ≠ n) :
    (∫ t in (0 : ℝ)..1, wave m t * wave n t) = 0 := by
  have h (t : ℝ) : wave m t * wave n t = (wave (m - n) t + wave (m + n) t) / 2 := by
    unfold wave
    push_cast
    rw [add_mul, add_mul, sub_mul, sub_mul]
    linarith [Real.two_mul_cos_mul_cos ((m : ℝ) * (2 * Real.pi) * t)
      ((n : ℝ) * (2 * Real.pi) * t)]
  simp_rw [h]
  rw [integral_div, integral_add ((wave_cont _).intervalIntegrable 0 1) ((wave_cont _).intervalIntegrable 0 1),
    wave_int (sub_ne_zero.mpr hne), wave_int (show m + n ≠ 0 by omega)]
  norm_num

private theorem wave_sum_sq (s : Finset ℕ) (f : ℕ → ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i, 0 ≤ f i) :
    (∫ t in (0 : ℝ)..1, (∑ i ∈ s, wave (f i) t) ^ 2) ≤ s.card := by
  classical
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hc i j : Continuous (fun t => wave (f i) t * wave (f j) t) :=
    (wave_cont _).mul (wave_cont _)
  rw [integral_finset_sum (fun i _ => (continuous_finset_sum _ fun j _ => hc i j).intervalIntegrable 0 1)]
  simp_rw [integral_finset_sum (fun j _ => (hc _ j).intervalIntegrable 0 1)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, if i = j then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with h
      · subst j
        simpa using integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
          ((hc i i).intervalIntegrable 0 1) ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1)
          (fun t _ => show wave (f i) t * wave (f i) t ≤ 1 from by
            unfold wave
            nlinarith [Real.sin_sq_add_cos_sq ((f i : ℝ) * (2 * Real.pi) * t),
              sq_nonneg (Real.sin ((f i : ℝ) * (2 * Real.pi) * t))])
      · rw [wave_mul (hf₀ i) (hf₀ j) (fun he => h (hf he))]
    _ = _ := by simp [Finset.sum_ite_eq', *]

private theorem factor_bound (n : ℕ) (t : ℝ) :
    ‖(1 : ℂ) + Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ /
      Real.sqrt 2 ≤ Real.exp ((16 * wave n t - wave (2 * (n : ℤ)) t - 1) / 32) := by
  let u := 2 * Real.pi * (n : ℝ) * t
  let x := Real.cos u
  let z := Complex.exp ((u : ℂ) * Complex.I)
  let q := ‖(1 : ℂ) + z‖ / Real.sqrt 2
  have hz : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : q ^ 2 = 1 + x := by
    dsimp [q]
    rw [div_pow, hs, Complex.sq_norm, Complex.normSq_add, hz]
    simp [z, x, Complex.exp_ofReal_mul_I_re]
    ring
  have hx₁ : x ≤ 1 := Real.cos_le_one _
  have hx₂ : -1 ≤ x := Real.neg_one_le_cos _
  have hx₃ : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (show 0 ≤ 1 + x by linarith)]
  have hq' : q ≤ 1 + x / 2 - x ^ 2 / 16 := by
    have hpoly : q ^ 2 ≤ (1 + x / 2 - x ^ 2 / 16) ^ 2 := by
      rw [hq]
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁), sq_nonneg (x ^ 2)]
    nlinarith [sq_nonneg (q - (1 + x / 2 - x ^ 2 / 16))]
  change q ≤ _
  have h₁ : wave n t = x := by
    unfold wave x u
    push_cast
    rw [mul_comm (n : ℝ)]
  have h₂ : wave (2 * (n : ℤ)) t = 2 * x ^ 2 - 1 := by
    unfold wave x
    push_cast
    rw [show 2 * (n : ℝ) * (2 * Real.pi) * t = 2 * u by dsimp [u]; ring, Real.cos_two_mul]
  rw [h₁, h₂]
  exact hq'.trans (by linarith [Real.add_one_le_exp ((16 * x - (2 * x ^ 2 - 1) - 1) / 32)])

theorem OMA.solution : type_of% @OMA.S_mo_261255.main := by
  intro C hC ε hε
  let c := Real.sqrt C
  have hc : 0 < c := Real.sqrt_pos.2 hC
  obtain ⟨K, hK⟩ := exists_nat_gt (max (128 / (ε * c)) (8224 / ε ^ 2))
  refine ⟨K, ?_⟩
  intro N s δ _ _ _ _ _ hcard hmoment
  let k : ℝ := s.card
  have hk₁ : 128 / (ε * c) < k := (le_max_left ..).trans_lt (hK.trans_le (Nat.cast_le.mpr hcard))
  have hk₂ : 8224 / ε ^ 2 < k := (le_max_right ..).trans_lt (hK.trans_le (Nat.cast_le.mpr hcard))
  have hk : 0 < k := (by positivity : 0 < 128 / (ε * c)).trans hk₁
  let S := (Real.sqrt 2) ^ s.card
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₂ : S ^ 2 = (2 : ℝ) ^ s.card := by
    dsimp [S]
    rw [← pow_mul, mul_comm s.card, pow_mul, Real.sq_sqrt (by norm_num)]
  let M := Real.sqrt (C * (2 : ℝ) ^ s.card)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₂ : M ^ 2 = C * (2 : ℝ) ^ s.card := Real.sq_sqrt (by positivity)
  have hMS : M = c * S := by
    apply (sq_eq_sq₀ hM.le (mul_nonneg hc.le hS.le)).mp
    rw [mul_pow, hS₂, hM₂, show c ^ 2 = C from Real.sq_sqrt hC.le]
  let F := fun t => fourierProduct s t / M
  let A := fun t => ∑ n ∈ s, wave n t
  let B := fun t => ∑ n ∈ s, wave (2 * (n : ℤ)) t
  have hF : Continuous F := by unfold F fourierProduct; fun_prop
  have hA : Continuous A := continuous_finset_sum _ (fun _ _ => wave_cont _)
  have hB : Continuous B := continuous_finset_sum _ (fun _ _ => wave_cont _)
  have hA₂ : (∫ t in (0 : ℝ)..1, A t ^ 2) ≤ k :=
    wave_sum_sq s (fun n => n) (by intro a b h; dsimp at h; exact_mod_cast h) (by intro i; positivity)
  have hB₂ : (∫ t in (0 : ℝ)..1, B t ^ 2) ≤ k :=
    wave_sum_sq s (fun n => 2 * (n : ℤ)) (by intro a b h; dsimp at h; omega) (by intro i; positivity)
  have hF₂ : (∫ t in (0 : ℝ)..1, F t ^ 2) ≤ 1 := by
    simp only [F, div_pow, integral_div]
    rw [show (∫ t in (0 : ℝ)..1, fourierProduct s t ^ 2) = secondMoment s from rfl]
    rw [div_le_one (by positivity), hM₂]
    exact hmoment
  have hcoef : 1028 / (ε * k ^ 2) * (k + k) ≤ ε / 4 := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hk₂
    have heq : 1028 / (ε * k ^ 2) * (k + k) = 2056 / (ε * k) := by field_simp; ring
    rw [heq, div_le_iff₀ (mul_pos hε hk)]
    nlinarith
  have hpoint (t : ℝ) : F t ≤ ε / 2 + ε / 4 * F t ^ 2 +
      1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2) := by
    by_cases ht : 16 * A t - B t ≤ k / 2
    · have hp : fourierProduct s t / S ≤ Real.exp ((16 * A t - B t - k) / 32) := by
        unfold fourierProduct S
        rw [← Finset.prod_const, ← Finset.prod_div_distrib]
        refine (Finset.prod_le_prod (fun _ _ => by positivity) (fun n _ => factor_bound n t)).trans_eq ?_
        rw [← Real.exp_sum]
        congr 1
        simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, A, B, k]
      have he : Real.exp (-k / 64) ≤ 64 / k := by
        rw [show -k / 64 = -(k / 64) by ring, Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) hk]
        linarith [Real.add_one_le_exp (k / 64)]
      have hsmall : F t ≤ ε / 2 := by
        have hh := (div_lt_iff₀ (mul_pos hε hc)).mp hk₁
        dsimp [F]
        rw [hMS, mul_comm c S, ← div_div]
        apply (div_le_iff₀ hc).2
        refine hp.trans ((Real.exp_le_exp.mpr (by linarith)).trans (he.trans ?_))
        rw [div_le_iff₀ hk]
        nlinarith
      have hnn : 0 ≤ ε / 4 * F t ^ 2 + 1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2) := by positivity
      linarith
    · have hq : k ^ 2 ≤ 1028 * (A t ^ 2 + B t ^ 2) := by
        have ht' : k / 2 < 16 * A t - B t := lt_of_not_ge ht
        have hh := mul_nonneg (sub_nonneg.mpr ht'.le)
          (show 0 ≤ 16 * A t - B t + k / 2 by linarith)
        nlinarith [sq_nonneg (A t + 16 * B t)]
      have hy : F t ≤ ε / 4 * F t ^ 2 + 1 / ε := by
        have hh : 0 ≤ ε * (F t - 2 / ε) ^ 2 := by positivity
        field_simp at hh ⊢
        nlinarith
      have hz := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1028 / (ε * k ^ 2) / 1028 by positivity)
      have hh : 1 / ε ≤ 1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2) := by
        calc 1 / ε = (1028 / (ε * k ^ 2) / 1028) * k ^ 2 := by field_simp
          _ ≤ (1028 / (ε * k ^ 2) / 1028) * (1028 * (A t ^ 2 + B t ^ 2)) := hz
          _ = 1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2) := by ring
      linarith
  have hsum := (hA.pow 2).add (hB.pow 2)
  have hright : Continuous (fun t => ε / 2 + ε / 4 * F t ^ 2 +
      1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2)) := by fun_prop
  have h := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1) (hF.intervalIntegrable 0 1)
    (hright.intervalIntegrable 0 1) (fun t _ => hpoint t)
  rw [integral_add ((by fun_prop : Continuous fun t => ε / 2 + ε / 4 * F t ^ 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t => 1028 / (ε * k ^ 2) * (A t ^ 2 + B t ^ 2)).intervalIntegrable 0 1),
    integral_add ((by fun_prop : Continuous fun _ : ℝ => ε / 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t => ε / 4 * F t ^ 2).intervalIntegrable 0 1),
    integral_const_mul, integral_const_mul,
    integral_add ((by fun_prop : Continuous fun t => A t ^ 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t => B t ^ 2).intervalIntegrable 0 1)] at h
  simp only [integral_const, sub_zero, one_smul] at h
  have hw := mul_le_mul_of_nonneg_left (add_le_add hA₂ hB₂)
    (show 0 ≤ 1028 / (ε * k ^ 2) by positivity)
  have hfinal : (∫ t in (0 : ℝ)..1, F t) ≤ ε := by
    nlinarith [hw.trans hcoef, mul_le_mul_of_nonneg_left hF₂ (show 0 ≤ ε / 4 by positivity)]
  simp only [F, integral_div] at hfinal
  rw [show (∫ t in (0 : ℝ)..1, fourierProduct s t) = firstMoment s from rfl] at hfinal
  exact (div_le_iff₀ hM).mp hfinal
