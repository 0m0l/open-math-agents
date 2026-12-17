import OMAStatements.S_mo_137865
import Mathlib

open Finset

namespace Mo137865

noncomputable def gf (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ) ^ (-s), by simp⟩

lemma gf_apply (s : ℝ) {d : ℕ} (hd : d ≠ 0) : gf s d = (d : ℝ) ^ (-s) := by
  simp [gf, hd]

lemma gf_mult (s : ℝ) : (gf s).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [gf_apply], fun {m n} hm hn _ => ?_⟩
  rw [gf_apply s hm, gf_apply s hn, gf_apply s (mul_ne_zero hm hn)]
  push_cast
  exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma ratio_eq (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    OMA.S_mo_137865.ratio s n = ∑ d ∈ n.divisors, (d : ℝ) ^ (-s) := by
  unfold OMA.S_mo_137865.ratio
  rw [Finset.sum_div]
  rw [← Nat.sum_div_divisors n (fun e => (e : ℝ) ^ (-s))]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hdn (by exact_mod_cast hd0)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd0' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
    Real.div_rpow hd0'.le hn0.le]

lemma ratio_primorial (s : ℝ) (m : ℕ) :
    OMA.S_mo_137865.ratio s (primorial m) =
      ∏ p ∈ (primorial m).primeFactors, (1 + (p : ℝ) ^ (-s)) := by
  rw [ratio_eq s (primorial_pos m).ne']
  have := (gf_mult s).prodPrimeFactors_one_add_of_squarefree (squarefree_primorial m)
  rw [Finset.prod_congr rfl (fun p hp => by
    rw [gf_apply s (Nat.prime_of_mem_primeFactors hp).ne_zero])] at this
  rw [Finset.sum_congr rfl (fun d hd => by
    rw [gf_apply s (Nat.pos_of_mem_divisors hd).ne'])] at this
  exact this.symm

lemma exp_half_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (x / 2) ≤ 1 + x := by
  have h1' : x / 2 ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
    have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [h2] at this
    have h3 : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left h0 (by linarith : 0 < 1 + x) (by linarith : 1 + x ≤ 2)
    linarith
  calc Real.exp (x / 2) ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr h1'
    _ = 1 + x := Real.exp_log (by linarith)

lemma ratio_lower (s : ℝ) (hs0 : 0 ≤ s) (m : ℕ) :
    Real.exp ((Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2) ≤
      OMA.S_mo_137865.ratio s (primorial m) := by
  rw [ratio_primorial, primeFactors_primorial]
  have hcard : ((Nat.primesLE m).card : ℝ) = (Nat.primeCounting m : ℝ) := by
    rw [Nat.primesLE_card_eq_primeCounting]
  have hterm : ∀ p ∈ Nat.primesLE m, (m : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-s) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hpm : p ≤ m := Nat.le_of_mem_primesLE hp
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp'.pos)
      (by exact_mod_cast hpm) (by linarith)
  have h1 : (Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2 ≤
      ∑ p ∈ Nat.primesLE m, ((p : ℝ) ^ (-s) / 2) := by
    rw [← Finset.sum_div, ← hcard, ← nsmul_eq_mul]
    have := Finset.card_nsmul_le_sum (Nat.primesLE m) (fun p => (p : ℝ) ^ (-s)) ((m : ℝ) ^ (-s)) hterm
    exact div_le_div_of_nonneg_right this (by norm_num)
  calc Real.exp ((Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2)
      ≤ Real.exp (∑ p ∈ Nat.primesLE m, ((p : ℝ) ^ (-s) / 2)) := Real.exp_le_exp.mpr h1
    _ = ∏ p ∈ Nat.primesLE m, Real.exp ((p : ℝ) ^ (-s) / 2) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ Nat.primesLE m, (1 + (p : ℝ) ^ (-s)) := by
      apply Finset.prod_le_prod
      · intro p _; exact (Real.exp_pos _).le
      · intro p hp
        have hp' := Nat.prime_of_mem_primesLE hp
        apply exp_half_le
        · positivity
        · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_le) (by linarith)

lemma pi_lower (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1)) / Real.log m ≤ (Nat.primeCounting m : ℝ) := by
  have hl : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  rw [div_le_iff₀ hl]
  have h1 := Chebyshev.psi_ge m
  have h2 := Chebyshev.psi_le_primeCounting_mul_log m
  linarith

lemma analysis (s β c1 : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hβ : 0 < β) :
    ∀ᶠ m : ℕ in Filter.atTop,
      c1 + β * Real.log m < (Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2 := by
  set T : ℝ := (4 / Real.log 2) * (|c1| + β + 1) + 1 with hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : 0 < T := by positivity
  have E1 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ (2 : ℝ) ≤ (1 / T) * x ^ (1 - s) := by
    have := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 - s by linarith)).def
      (show 0 < 1 / T by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx hx1
    have hx0 : 0 ≤ x := by linarith
    have h1 : 0 ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact hx
  have E2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log (x + 1) ≤ x * Real.log 2 / 2 := by
    have := Real.isLittleO_log_id_atTop.def (show 0 < Real.log 2 / 4 by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop 4] with x hx hx4
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), id, Real.norm_of_nonneg hx0] at hx
    have h2 : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    nlinarith
  have E3 : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x := Filter.eventually_ge_atTop 3
  have E := (E1.and (E2.and E3))
  have E' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually E
  filter_upwards [E'] with m ⟨h1, h2, h3⟩
  have hm3 : (3 : ℝ) ≤ m := h3
  have hm2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hL1 : 1 ≤ Real.log (m : ℝ) := by
    have : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log (m : ℝ) with hL
  have hLpos : 0 < L := by linarith
  have hpi := pi_lower m hm2
  have hnum : (m : ℝ) * Real.log 2 / 2 ≤ (m : ℝ) * Real.log 2 - Real.log ((m : ℝ) + 1) := by
    linarith
  have hpi2 : (m : ℝ) * Real.log 2 / 2 / L ≤ (Nat.primeCounting m : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hnum hLpos.le) hpi
  have hms : (0 : ℝ) < (m : ℝ) ^ (-s) := Real.rpow_pos_of_pos hm0 _
  have hstep : (m : ℝ) * Real.log 2 / 2 / L * (m : ℝ) ^ (-s) / 2 ≤
      (Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2 := by
    have := mul_le_mul_of_nonneg_right hpi2 hms.le
    linarith
  refine lt_of_lt_of_le ?_ hstep
  -- main inequality
  have hmpow : (m : ℝ) * (m : ℝ) ^ (-s) = (m : ℝ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_one]
  have hL2 : L ^ (2 : ℝ) = L ^ 2 := by rw [Real.rpow_two]
  rw [hL2] at h1
  have key : T * L ^ 2 ≤ (m : ℝ) ^ (1 - s) := by
    have := mul_le_mul_of_nonneg_left h1 hTpos.le
    rw [← mul_assoc, mul_one_div_cancel hTpos.ne', one_mul] at this
    exact this
  have h4 : (|c1| + β + 1) * L ≤ (Real.log 2 / 4) * (m : ℝ) ^ (1 - s) / L := by
    rw [le_div_iff₀ hLpos]
    have : (4 / Real.log 2) * (|c1| + β + 1) * L ^ 2 ≤ (m : ℝ) ^ (1 - s) := by
      have : (4 / Real.log 2) * (|c1| + β + 1) * L ^ 2 ≤ T * L ^ 2 := by
        rw [hT]; nlinarith [sq_nonneg L]
      linarith
    have h5 : (4 / Real.log 2) * (|c1| + β + 1) * L ^ 2 * (Real.log 2 / 4) =
        (|c1| + β + 1) * L * L := by
      field_simp
    calc (|c1| + β + 1) * L * L = (4 / Real.log 2) * (|c1| + β + 1) * L ^ 2 * (Real.log 2 / 4) := h5.symm
      _ ≤ (m : ℝ) ^ (1 - s) * (Real.log 2 / 4) := by
        exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = Real.log 2 / 4 * (m : ℝ) ^ (1 - s) := by ring
  have h6 : (m : ℝ) * Real.log 2 / 2 / L * (m : ℝ) ^ (-s) / 2 =
      (Real.log 2 / 4) * (m : ℝ) ^ (1 - s) / L := by
    rw [← hmpow]; field_simp; ring
  rw [h6]
  have h7 : c1 + β * L ≤ (|c1| + β) * L := by
    have : c1 ≤ |c1| * L := by nlinarith [le_abs_self c1, abs_nonneg c1]
    nlinarith
  have h9 : (|c1| + β) * L < (|c1| + β + 1) * L := by nlinarith
  linarith

end Mo137865

open Mo137865 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137865.main) := by
  rintro ⟨a, b, ha, hab, hb, h⟩
  have hs : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨β, hβ, hΘ⟩ := h _ hs
  set s : ℝ := (a + b) / 2 with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hΘ.isBigO
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨p0, hp0N, hp0⟩ := Nat.exists_infinite_primes N0
  set C' : ℝ := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set c1 : ℝ := Real.log C' + β * Real.log (Real.log 4) with hc1
  obtain ⟨m, ⟨hm1, hm2⟩⟩ := ((analysis s β c1 hs0 hs1 hβ).and
    (Filter.eventually_ge_atTop p0)).exists
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le hp0.pos hm2
    exact_mod_cast this
  set N := primorial m with hN
  have hNp0 : p0 ≤ N := by
    have h1 : p0 ∣ primorial p0 := by
      exact hp0.dvd_primorial
    exact le_trans (Nat.le_of_dvd (primorial_pos p0) h1) (primorial_mono hm2)
  have hNN0 : N0 ≤ N := le_trans hp0N hNp0
  have hbound := hN0 N hNN0
  -- lower bound on maxOrder
  have hmax : OMA.S_mo_137865.ratio s N ≤ OMA.S_mo_137865.maxOrder s N := by
    unfold OMA.S_mo_137865.maxOrder
    exact Finset.le_sup' (OMA.S_mo_137865.ratio s) (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl))
  have hrat := ratio_lower s hs0.le m
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast primorial_pos m
  have hlogN : Real.log N ≤ m * Real.log 4 := by
    have : (N : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
    calc Real.log N ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by linarith) this
      _ = m * Real.log 4 := by rw [Real.log_pow]
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hpow : Real.log N ^ β ≤ ((m : ℝ) * Real.log 4) ^ β :=
    Real.rpow_le_rpow hlogN0 hlogN hβ.le
  have hexp : Real.exp (c1 + β * Real.log m) = C' * ((m : ℝ) * Real.log 4) ^ β := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hmpos.ne' hlog4.ne']
    calc Real.exp (c1 + β * Real.log m)
        = Real.exp (Real.log C' + (Real.log m + Real.log (Real.log 4)) * β) := by
          congr 1; rw [hc1]; ring
      _ = Real.exp (Real.log C') * Real.exp ((Real.log m + Real.log (Real.log 4)) * β) :=
          Real.exp_add _ _
      _ = _ := by rw [Real.exp_log hC'pos]
  have hCle : C ≤ C' := le_max_left _ _
  have hpow0 : 0 ≤ Real.log N ^ β := Real.rpow_nonneg hlogN0 _
  have h1 : Real.exp (c1 + β * Real.log m) <
      Real.exp ((Nat.primeCounting m : ℝ) * (m : ℝ) ^ (-s) / 2) :=
    Real.exp_lt_exp.mpr hm1
  rw [hexp] at h1
  have h2 : ‖OMA.S_mo_137865.maxOrder s N‖ ≤ C * ‖Real.log N ^ β‖ := hbound
  rw [Real.norm_of_nonneg hpow0] at h2
  have h3 : OMA.S_mo_137865.maxOrder s N ≤ ‖OMA.S_mo_137865.maxOrder s N‖ := le_abs_self _
  have h4 : C * Real.log N ^ β ≤ C' * Real.log N ^ β := mul_le_mul_of_nonneg_right hCle hpow0
  have h5 : C' * Real.log N ^ β ≤ C' * ((m : ℝ) * Real.log 4) ^ β :=
    mul_le_mul_of_nonneg_left hpow hC'pos.le
  linarith
