import OMAStatements.S_mo_137865
import Mathlib

/-!
Disproof. Credit: the MO answer to question 137865 (reporting Jean-Louis Nicolas) states that,
unconditionally, for fixed `0 < s < 1` the ratio `σ_s(n)/n^s` grows faster than any power of
`log n`, so no such subinterval exists.

Here: fix `0 ≤ s < 1` and suppose `maxOrder s N ≤ c (log N)^β` eventually. Take `N = n#`
(primorial). Then `log N ≤ n log 4`, and by multiplicativity
`σ_s(N)/N^s = ∏_{p ≤ n} (1 + p^{-s}) ≥ exp(π(n) n^{-s} / 2)`. Chebyshev's bound
`π(n) log n ≥ n log 2 - log (n+1)` then gives `n log 2 ≤ log 2 + log n + 2 n^s log n (K + β log n)`,
which fails for large `n` because the right side is `o(n)`.
-/

open OMA.S_mo_137865 Real Filter Asymptotics ArithmeticFunction

namespace OMA.P_mo_137865

/-- `d ↦ d^s` as an arithmetic function. -/
noncomputable def powF (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ) ^ s, by simp⟩

theorem powF_apply (s : ℝ) (d : ℕ) : powF s d = if d = 0 then 0 else (d : ℝ) ^ s := rfl

theorem powF_mult (s : ℝ) : (powF s).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [powF_apply], ?_⟩
  intro m n hm hn _
  rw [powF_apply, powF_apply, powF_apply, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

theorem sum_divisors_eq (s : ℝ) (n : ℕ) :
    (powF s * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) n =
      ∑ d ∈ n.divisors, (d : ℝ) ^ s := by
  rw [coe_mul_zeta_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [powF_apply, if_neg (Nat.pos_of_mem_divisors hd).ne']

theorem G_prime (s : ℝ) (p : ℕ) (hp : p.Prime) :
    (powF s * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) p =
      1 + (p : ℝ) ^ s := by
  rw [sum_divisors_eq, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, Nat.cast_one,
    Real.one_rpow]

theorem mem_primesLE' {p n : ℕ} (h : p ∈ Nat.primesLE n) : p.Prime ∧ p ≤ n := by
  rw [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2, by omega⟩

theorem sum_primorial (s : ℝ) (n : ℕ) :
    ∑ d ∈ (primorial n).divisors, (d : ℝ) ^ s = ∏ p ∈ Nat.primesLE n, (1 + (p : ℝ) ^ s) := by
  rw [← sum_divisors_eq s (primorial n), primorial_eq_prod_primesLE,
    IsMultiplicative.map_prod_of_prime ((powF_mult s).mul isMultiplicative_zeta.natCast) _
      (fun p hp => (mem_primesLE' hp).1)]
  exact Finset.prod_congr rfl fun p hp => G_prime s p (mem_primesLE' hp).1

theorem exp_half_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (t / 2) ≤ 1 + t := by
  have hpos : 0 < 1 + t := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 + t)⁻¹ ≤ 1 - t / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  calc Real.exp (t / 2) ≤ Real.exp (Real.log (1 + t)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 + t := Real.exp_log hpos

theorem ratio_primorial_ge (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp ((Nat.primeCounting n : ℝ) * ((n : ℝ) ^ s)⁻¹ / 2) ≤ ratio s (primorial n) := by
  have hcast : ((primorial n : ℕ) : ℝ) ^ s = ∏ p ∈ Nat.primesLE n, (p : ℝ) ^ s := by
    rw [primorial_eq_prod_primesLE, Nat.cast_prod]
    exact (Real.finsetProd_rpow (Nat.primesLE n) (fun p : ℕ => (p : ℝ))
      (fun i _ => Nat.cast_nonneg i) s).symm
  unfold ratio
  rw [sum_primorial, hcast, ← Finset.prod_div_distrib]
  have hfac : ∀ p ∈ Nat.primesLE n,
      Real.exp (((n : ℝ) ^ s)⁻¹ / 2) ≤ (1 + (p : ℝ) ^ s) / (p : ℝ) ^ s := by
    intro p hp
    obtain ⟨hpp, hpn⟩ := mem_primesLE' hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hps : 1 ≤ (p : ℝ) ^ s := Real.one_le_rpow hp1 hs
    have hps0 : 0 < (p : ℝ) ^ s := by linarith
    have hle : (p : ℝ) ^ s ≤ (n : ℝ) ^ s :=
      Real.rpow_le_rpow (by linarith) (by exact_mod_cast hpn) hs
    have ht0 : 0 ≤ ((p : ℝ) ^ s)⁻¹ := inv_nonneg.mpr hps0.le
    have ht1 : ((p : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hps
    have hnt : ((n : ℝ) ^ s)⁻¹ ≤ ((p : ℝ) ^ s)⁻¹ := inv_anti₀ hps0 hle
    have heq : (1 + (p : ℝ) ^ s) / (p : ℝ) ^ s = 1 + ((p : ℝ) ^ s)⁻¹ := by
      rw [add_div, div_self hps0.ne', one_div, add_comm]
    rw [heq]
    calc Real.exp (((n : ℝ) ^ s)⁻¹ / 2) ≤ Real.exp (((p : ℝ) ^ s)⁻¹ / 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + ((p : ℝ) ^ s)⁻¹ := exp_half_le _ ht0 ht1
  calc Real.exp ((Nat.primeCounting n : ℝ) * ((n : ℝ) ^ s)⁻¹ / 2)
      = ∏ p ∈ Nat.primesLE n, Real.exp (((n : ℝ) ^ s)⁻¹ / 2) := by
        rw [← Real.exp_sum, Finset.sum_const, Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul,
          mul_div_assoc]
    _ ≤ ∏ p ∈ Nat.primesLE n, (1 + (p : ℝ) ^ s) / (p : ℝ) ^ s :=
        Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hfac

theorem le_maxOrder (s : ℝ) (N : ℕ) : ratio s N ≤ maxOrder s N := by
  unfold maxOrder
  exact Finset.le_sup' (f := ratio s) (Finset.mem_range.mpr (Nat.lt_succ_self N))

theorem primorial_large (N0 : ℕ) : ∃ n0, ∀ n ≥ n0, N0 ≤ primorial n := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes N0
  refine ⟨p, fun n hn => ?_⟩
  have hmem : p ∈ Nat.primesLE n := by
    rw [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp2⟩
  have hdvd : p ∣ primorial n := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ hmem
  exact hp1.trans (Nat.le_of_dvd (primorial_pos n) hdvd)

theorem key (s K β : ℝ) (hs : s < 1) :
    (fun x : ℝ => Real.log 2 + Real.log x + 2 * x ^ s * (Real.log x * (K + β * Real.log x)))
      =o[atTop] id := by
  have hr : 0 < (1 - s) / 2 := by linarith
  have h1 : Real.log =o[atTop] fun x : ℝ => x ^ ((1 - s) / 2) := isLittleO_log_rpow_atTop hr
  have hK : (fun _x : ℝ => K) =o[atTop] fun x : ℝ => x ^ ((1 - s) / 2) :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)))
  have h2 : (fun x : ℝ => K + β * Real.log x) =o[atTop] fun x : ℝ => x ^ ((1 - s) / 2) :=
    hK.add (h1.const_mul_left β)
  have h3 := h1.mul h2
  have h4 : (fun x : ℝ => 2 * x ^ s) =O[atTop] fun x : ℝ => x ^ s := isBigO_const_mul_self 2 _ _
  have h5 := h4.mul_isLittleO h3
  have h6 : (fun x : ℝ => 2 * x ^ s * (Real.log x * (K + β * Real.log x))) =o[atTop] id := by
    refine h5.congr' (Filter.Eventually.of_forall fun x => rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    show x ^ s * (x ^ ((1 - s) / 2) * x ^ ((1 - s) / 2)) = x
    rw [← Real.rpow_add hx, ← Real.rpow_add hx,
      show s + ((1 - s) / 2 + (1 - s) / 2) = 1 by ring, Real.rpow_one]
  exact ((isLittleO_const_id_atTop (Real.log 2)).add isLittleO_log_id_atTop).add h6

theorem no_theta (s β : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 < β)
    (h : maxOrder s =Θ[atTop] fun N : ℕ => Real.log N ^ β) : False := by
  obtain ⟨c, hc⟩ := h.1.bound
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hc
  obtain ⟨n0, hn0⟩ := primorial_large N0
  have hev := (key s (Real.log c + β * Real.log (Real.log 4)) β hs1).def
    (show (0 : ℝ) < Real.log 2 / 2 by positivity)
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  obtain ⟨n, hnn0, hnn1, hn2⟩ : ∃ n : ℕ, n0 ≤ n ∧ n1 ≤ n ∧ 2 ≤ n :=
    ⟨n0 + n1 + 2, by omega, by omega, by omega⟩
  have hbig : ‖maxOrder s (primorial n)‖ ≤ c * ‖Real.log ((primorial n : ℕ) : ℝ) ^ β‖ :=
    hN0 _ (hn0 n hnn0)
  have hf : ‖Real.log 2 + Real.log (n : ℝ) + 2 * (n : ℝ) ^ s *
      (Real.log n * ((Real.log c + β * Real.log (Real.log 4)) + β * Real.log n))‖ ≤
      Real.log 2 / 2 * ‖(n : ℝ)‖ := hn1 n hnn1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0R : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hq : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn0R s
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) ≤ ((primorial n : ℕ) : ℝ) := by exact_mod_cast primorial_pos n
  have hlogN0 : 0 ≤ Real.log ((primorial n : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogN : Real.log ((primorial n : ℕ) : ℝ) ≤ n * Real.log 4 := by
    calc Real.log ((primorial n : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ n) :=
          Real.log_le_log (by linarith) (by exact_mod_cast primorial_le_four_pow n)
      _ = n * Real.log 4 := by rw [Real.log_pow]
  have hlow := ratio_primorial_ge s hs0 n (by omega)
  have hmo := le_maxOrder s (primorial n)
  have hX0 : 0 ≤ Real.log ((primorial n : ℕ) : ℝ) ^ β := Real.rpow_nonneg hlogN0 β
  rw [Real.norm_of_nonneg hX0] at hbig
  have hmn : maxOrder s (primorial n) ≤ ‖maxOrder s (primorial n)‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  set E := Real.exp ((Nat.primeCounting n : ℝ) * ((n : ℝ) ^ s)⁻¹ / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : E ≤ c * Real.log ((primorial n : ℕ) : ℝ) ^ β := by linarith
  have hcpos : 0 < c := by
    by_contra hcn
    push_neg at hcn
    nlinarith [mul_nonneg (neg_nonneg.mpr hcn) hX0]
  have hnl4 : 0 < (n : ℝ) * Real.log 4 := by positivity
  have hrp : Real.log ((primorial n : ℕ) : ℝ) ^ β ≤ ((n : ℝ) * Real.log 4) ^ β :=
    Real.rpow_le_rpow hlogN0 hlogN hβ.le
  have hE2 : E ≤ c * ((n : ℝ) * Real.log 4) ^ β :=
    hE1.trans (mul_le_mul_of_nonneg_left hrp hcpos.le)
  have hlog := Real.log_le_log hEpos hE2
  rw [hE, Real.log_exp, Real.log_mul hcpos.ne' (Real.rpow_pos_of_pos hnl4 β).ne',
    Real.log_rpow hnl4, Real.log_mul hn0R.ne' hl4.ne', mul_add] at hlog
  -- hlog : π n * (n^s)⁻¹ / 2 ≤ log c + (β * log n + β * log (log 4))
  have hpi := Chebyshev.pi_ge n
  rw [div_le_iff₀ hL] at hpi
  have hstar : (Nat.primeCounting n : ℝ) * Real.log n ≤
      ((Real.log c + β * Real.log (Real.log 4)) + β * Real.log n) * (2 * (n : ℝ) ^ s * Real.log n) := by
    have h2qL : 0 ≤ 2 * (n : ℝ) ^ s * Real.log n := by positivity
    have := mul_le_mul_of_nonneg_right hlog h2qL
    calc (Nat.primeCounting n : ℝ) * Real.log n
        = (Nat.primeCounting n : ℝ) * Real.log n * (((n : ℝ) ^ s)⁻¹ * (n : ℝ) ^ s) := by
          rw [inv_mul_cancel₀ hq.ne', mul_one]
      _ = (Nat.primeCounting n : ℝ) * ((n : ℝ) ^ s)⁻¹ / 2 * (2 * (n : ℝ) ^ s * Real.log n) := by
          ring
      _ ≤ _ := this
      _ = _ := by ring
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul two_ne_zero hn0R.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hfa : Real.log 2 + Real.log (n : ℝ) + 2 * (n : ℝ) ^ s *
      (Real.log n * ((Real.log c + β * Real.log (Real.log 4)) + β * Real.log n)) ≤
      Real.log 2 / 2 * (n : ℝ) := by
    rw [Real.norm_of_nonneg hn0R.le] at hf
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hf)
  have hring : ((Real.log c + β * Real.log (Real.log 4)) + β * Real.log n) *
      (2 * (n : ℝ) ^ s * Real.log n) = 2 * (n : ℝ) ^ s *
      (Real.log n * ((Real.log c + β * Real.log (Real.log 4)) + β * Real.log n)) := by ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [mul_pos hn0R hl2]

end OMA.P_mo_137865

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137865.main) := by
  rintro ⟨a, b, ha, hab, hb, hmain⟩
  obtain ⟨β, hβ, hθ⟩ := hmain ((a + b) / 2) ⟨by linarith, by linarith⟩
  exact OMA.P_mo_137865.no_theta ((a + b) / 2) β (by linarith) (by linarith) hβ hθ
