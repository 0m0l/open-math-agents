import OMAStatements.S_mo_504287

open OMA.S_mo_504287
open MeasureTheory Finset Filter Asymptotics

namespace OMA.P_mo_504287

noncomputable def ch : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma ch_ne : ch ≠ 1 := by
  intro h
  have e := congrArg (fun c : DirichletCharacter ℂ 4 => c (3 : ZMod 4)) h
  have h3 : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply h3] at e
  have h' : ch (3 : ZMod 4) = -1 := by
    change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = _
    norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
  rw [h'] at e
  norm_num at e

lemma phase (n : ℕ) (s : ℝ) :
    (ch (n : ZMod 4) * Complex.exp ((2 * Real.pi * (n : ℝ) * (1/4+s) : ℝ) * Complex.I)).im =
      if n % 2 = 0 then 0 else Real.cos (2 * Real.pi * n * s) := by
  have hp : Complex.exp ((2 * Real.pi * (n : ℝ) * (1/4+s) : ℝ) * Complex.I) =
      Complex.I ^ n * Complex.exp ((2 * Real.pi * (n : ℝ) * s : ℝ) * Complex.I) := by
    have he : ((2 * Real.pi * (n : ℝ) * (1/4+s) : ℝ) * Complex.I : ℂ) =
        (n : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) +
          ((2 * Real.pi * (n : ℝ) * s : ℝ) * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [hp, Complex.I_pow_eq_pow_mod]
  change (((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * _).im = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 4 <;>
    have h2 : n % 2 = (n % 4) % 2 := by omega
  all_goals rw [h] at h2
  all_goals simp [h, h2, Complex.I_pow_three, Complex.mul_im]
  all_goals simpa using Complex.exp_ofReal_mul_I_re (2 * Real.pi * n * s)

lemma lower (t s : ℝ) (ht : 2 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ 1/(16*t)) :
    (Chebyshev.theta t - Real.log 2)/2 ≤ ‖twistedSum ch (2*t) (1/4+s)‖ := by
  classical
  let P := (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime
  have h2 : 2 ∈ P := by
    simp [P, Nat.prime_two, (Nat.le_floor_iff (by linarith : 0 ≤ t)).2 ht]
  have hsum : ∑ p ∈ P.erase 2, Real.log p = Chebyshev.theta t - Real.log 2 := by
    have h := Finset.sum_erase_add P (fun p : ℕ => Real.log p) h2
    change _ + Real.log 2 = Chebyshev.theta t at h
    linarith
  let f := fun n : ℕ => if n % 2 = 0 then 0 else ArithmeticFunction.vonMangoldt n *
          Real.cos (2 * Real.pi * n * s)
  have hcos (n : ℕ) (hn : n ∈ Finset.range ⌈2*t⌉₊) :
      1/2 ≤ Real.cos (2 * Real.pi * n * s) := by
    have hn' : (n : ℝ) < 2*t := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
    have harg : 2 * Real.pi * n * s ≤ Real.pi / 3 := by
      have hst : (16*t)*s ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hs'; linarith
      have hns : (n : ℝ)*s ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right hn'.le hs]
      calc
        2 * Real.pi * n * s = 2 * Real.pi * (n*s) := by ring
        _ ≤ 2 * Real.pi * (1/8) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) harg
  have hf (n : ℕ) (hn : n ∈ Finset.range ⌈2*t⌉₊) : 0 ≤ f n := by
    unfold f
    split
    · rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith [hcos n hn])
  have hsub : P.erase 2 ⊆ Finset.range ⌈2*t⌉₊ := by
    intro n hn
    have hh := (Finset.mem_filter.mp (Finset.mem_erase.mp hn).2).1
    have hn' : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith : 0 ≤ t)).1 (Finset.mem_Ioc.mp hh).2
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (by linarith))
  calc
    (Chebyshev.theta t - Real.log 2)/2 = ∑ p ∈ P.erase 2, Real.log p / 2 := by rw [← Finset.sum_div, hsum]
    _ ≤ ∑ n ∈ P.erase 2, f n := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
      have hne := (Finset.mem_erase.mp hp).1
      have hodd : p % 2 ≠ 0 := by
        intro he
        have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
        rcases (Nat.dvd_prime hprime).1 hd with h | h
        · omega
        · exact hne h.symm
      simp only [f, if_neg hodd, ArithmeticFunction.vonMangoldt_apply_prime hprime]
      nlinarith [mul_le_mul_of_nonneg_left (hcos p (hsub hp)) (Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hprime.one_le))]
    _ ≤ ∑ n ∈ Finset.range ⌈2*t⌉₊, f n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hf n hn)
    _ = (twistedSum ch (2*t) (1/4+s)).im := by
      unfold twistedSum
      rw [Complex.im_sum]
      apply Finset.sum_congr rfl
      intro n _
      change f n = (_ : ℂ).im
      rw [mul_assoc]
      have haux (a : ℝ) (z : ℂ) : ((a : ℂ) * z).im = a * z.im := by
        simp [Complex.mul_im]
      rw [haux, phase]
      unfold f
      split <;> simp_all
    _ ≤ _ := Complex.im_le_norm _

lemma integralLower (t : ℝ) (ht : 2 ≤ t) (hθ : t * Real.log 2 / 2 ≤ Chebyshev.theta t - Real.log 2) :
    t * (Real.log 2)^2 / 256 ≤
       ∫ β in Set.Icc (1/4 - 1/(2*t)) (1/4 + 1/(2*t)), ‖twistedSum ch (2*t) β‖^2 := by
  let a : ℝ := 1/4
  let d : ℝ := 1/(16*t)
  let g := fun β => ‖twistedSum ch (2*t) β‖^2
  have hg : Continuous g := by
    unfold g twistedSum
    fun_prop
  have hd : 0 < d := by unfold d; positivity
  have hs : Set.Icc a (a+d) ⊆ Set.Icc (1/4 - 1/(2*t)) (1/4 + 1/(2*t)) := by
    apply Set.Icc_subset_Icc
    · dsimp [a]; linarith [show 0 < 1/(2*t) by positivity]
    · dsimp [a,d]; gcongr <;> norm_num
  have hM : ∫ β in Set.Icc a (a+d), (t * Real.log 2 / 4)^2 ≤ ∫ β in Set.Icc a (a+d), g β := by
    apply setIntegral_mono_on (continuous_const.integrableOn_Icc) (hg.integrableOn_Icc) measurableSet_Icc
    intro β hβ
    have h := lower t (β-a) ht (by linarith [hβ.1]) (by change β-a ≤ d; linarith [hβ.2])
    have he : 1/4 + (β-a) = β := by dsimp [a]; ring
    rw [he] at h
    dsimp [g]
    have hh : 0 ≤ t * Real.log 2 / 4 := by positivity
    nlinarith [sq_nonneg (‖twistedSum ch (2*t) β‖ - t * Real.log 2 / 4)]
  have hsmall : (∫ β in Set.Icc a (a+d), (t * Real.log 2 / 4)^2) = t * (Real.log 2)^2 / 256 := by
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp [d]
    simp only [smul_eq_mul, add_sub_cancel_left]
    field_simp
    ring
  rw [← hsmall]
  exact hM.trans (setIntegral_mono_set (hg.integrableOn_Icc) (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hs))

end OMA.P_mo_504287

open OMA.P_mo_504287

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504287.main) := by
  rintro ⟨C, hC, h⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound (show 0 < Real.log 2 / 16 by positivity)
  have hP := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (show 0 < (Real.log 2)^2 / (4096*C) by positivity)
  have hT : Tendsto (fun t : ℝ => 8*t) atTop atTop := by
    simpa using (tendsto_id.const_mul_atTop (show (0 : ℝ) < 8 by norm_num))
  have hex := (eventually_ge_atTop (16 : ℝ)).and (hL.and (hT.eventually hP))
  obtain ⟨t, ht, hl', hp'⟩ := hex.exists
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hl'
  change ‖Real.log (8*t)^4‖ ≤ _ * ‖8*t‖ at hp'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hp'
  have ht0 : 0 < t := by linarith
  have hs := Real.sq_sqrt ht0.le
  have hst : Real.sqrt t ≤ t := by nlinarith [Real.sqrt_nonneg t]
  have hlog : Real.log (t+2) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num) ht0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hθ := Chebyshev.theta_ge' (show 1 ≤ t by linarith)
  have hθ' : t * Real.log 2 / 2 ≤ Chebyshev.theta t - Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg t)
    have hh' := mul_le_mul_of_nonneg_left hst hl.le
    rw [← mul_assoc, mul_comm (Real.sqrt t) (Real.log 2 / 16), mul_assoc, ← pow_two, hs] at hh
    nlinarith [mul_le_mul_of_nonneg_left (show 16 ≤ t from ht) hl.le]
  have hu := h 4 (by decide) ch ch_ne (2*t) (by linarith) (1/4) (1/(2*t)) le_rfl (by rw [div_le_iff₀ (by positivity)]; linarith)
  norm_num only [Nat.cast_ofNat] at hu
  have he : (4:ℝ) * (2*t) = 8*t := by ring
  rw [he] at hu
  have hc : C * (1 / (2*t)) * (2*t) = C := by field_simp
  rw [hc] at hu
  have hlower := integralLower t (by linarith) hθ'
  have hp'' := mul_le_mul_of_nonneg_left hp' hC.le
  have hcancel : C * ((Real.log 2)^2 / (4096*C) * (8*t)) = t*(Real.log 2)^2/512 := by field_simp; ring
  rw [hcancel] at hp''
  nlinarith [show 0 < t * (Real.log 2)^2 by positivity]
