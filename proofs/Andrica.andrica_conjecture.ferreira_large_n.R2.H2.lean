import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Step Andrica.andrica_conjecture.ferreira_large_n.R2.H2
-- Credit: @babababalllla

/-!
Upper bound on the von Mangoldt sum over non-prime integers in `(p, p + 2 * √p]`:
for each exponent `e ≥ 2`, consecutive `e`-th powers exceed the interval length, so
at most `Nat.log 2 (3 * p)` terms contribute, each at most `Real.log (3 * p)`.
-/

open Filter
open scoped BigOperators

-- Consecutive powers of a fixed degree at least two are too far apart.
private theorem power_gap {p q r e : ℕ} (hq : 1 ≤ q) (hqr : q < r)
    (he : 2 ≤ e) (hp : p < q ^ e) : p + 2 * p.sqrt < r ^ e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  have ha : 1 ≤ q ^ t := pow_pos (by omega : 0 < q) t
  rw [pow_add] at hp ⊢
  have hs : p.sqrt ≤ q * q ^ t := by
    have hc : p ≤ (q * q ^ t) ^ 2 := calc
      p ≤ q ^ 2 * q ^ t := hp.le
      _ ≤ (q ^ 2 * q ^ t) * q ^ t := by simpa using Nat.mul_le_mul_left (q ^ 2 * q ^ t) ha
      _ = _ := by ring
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hc
  have hstep : (q + 1) ^ 2 * q ^ t ≤ r ^ 2 * r ^ t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hqr _) (Nat.pow_le_pow_left (by omega) _)
  nlinarith

private theorem mass_bound (p : ℕ) (hp : 1 ≤ p) :
    (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime,
      ArithmeticFunction.vonMangoldt k) ≤
      (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) := by
  classical
  let S := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime)
  let T := S.filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0)
  let P := fun (k e : ℕ) => 2 ≤ e ∧ ∃ q : ℕ, q.Prime ∧ q ^ e = k
  let degree := fun k => if h : ∃ e, P k e then h.choose else 0
  have spec (k : ℕ) (hk : k ∈ T) : P k (degree k) := by
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hk
    have hc := (Finset.mem_filter.mp hs).2
    change ¬ k.Prime at hc
    have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn
    obtain ⟨q, e, hprime, he, hpow⟩ := (isPrimePow_nat_iff k).mp hpp
    have htwo : 2 ≤ e := by
      by_contra! h
      have : e = 1 := by omega
      subst e
      rw [pow_one] at hpow
      exact hc (hpow ▸ hprime)
    have hex : ∃ j, P k j := ⟨e, htwo, q, hprime, hpow⟩
    simpa only [degree, dif_pos hex] using hex.choose_spec
  have memI (k : ℕ) (hk : k ∈ T) : p < k ∧ k ≤ p + 2 * p.sqrt :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  have upper : p + 2 * p.sqrt ≤ 3 * p := by linarith [Nat.sqrt_le_self p]
  have hc : T.card ≤ Nat.log 2 (3 * p) := by
    have hcard : T.card ≤ (Finset.Ioc 0 (Nat.log 2 (3 * p))).card := by
      apply Finset.card_le_card_of_injOn degree
      · intro k hk
        obtain ⟨he, q, hq, hpow⟩ := spec k hk
        apply Finset.mem_Ioc.mpr
        refine ⟨by omega, Nat.le_log_of_pow_le (by decide) ?_⟩
        exact (Nat.pow_le_pow_left hq.two_le _).trans
          (by rw [hpow]; exact (memI k hk).2.trans upper)
      · intro k hk l hl h
        obtain ⟨he, q, hq, hpow⟩ := spec k hk
        obtain ⟨_, r, hr, hrpow⟩ := spec l hl
        rw [← h] at hrpow
        have hkI := memI k hk
        have hlI := memI l hl
        rcases lt_trichotomy q r with hlt | rfl | hgt
        · have := power_gap (p := p) hq.pos hlt he (by simpa only [hpow] using hkI.1)
          omega
        · exact hpow.symm.trans hrpow
        · have := power_gap (p := p) hr.pos hgt he (by simpa only [hrpow] using hlI.1)
          omega
    simpa using hcard
  change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ _
  have hsum : (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_filter_of_ne fun _ _ h => h
  rw [← hsum]
  calc
    _ ≤ ∑ _k ∈ T, Real.log (3 * (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply Real.log_le_log
      · exact_mod_cast ((show 0 < k from lt_of_le_of_lt (Nat.zero_le p) (memI k hk).1))
      · exact_mod_cast (memI k hk).2.trans upper
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      linarith

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 2) (by norm_num)).bound
    (show 0 < Real.log 2 / 4 by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hsmall
  have ht := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 ⌈A⌉₊)] with n hn
  let p := n.nth Nat.Prime
  change (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime,
    ArithmeticFunction.vonMangoldt k) ≤ Real.sqrt p / 2
  change max 1 ⌈A⌉₊ ≤ p at hn
  have hp := (le_max_left 1 ⌈A⌉₊).trans hn
  apply (mass_bound p hp).trans
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : A ≤ 3 * (p : ℝ) := by
    have : (⌈A⌉₊ : ℝ) ≤ p := by exact_mod_cast (le_max_right 1 ⌈A⌉₊).trans hn
    linarith [Nat.le_ceil A]
  have hs := hA _ hx
  change ‖Real.log (3 * (p : ℝ)) ^ (2 : ℝ)‖ ≤
    Real.log 2 / 4 * ‖(3 * (p : ℝ)) ^ (1 / 2 : ℝ)‖ at hs
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (3 * (p : ℝ)))),
    abs_of_nonneg (Real.sqrt_nonneg (3 * (p : ℝ)))] at hs
  have hpow : (2 : ℝ) ^ Nat.log 2 (3 * p) ≤ 3 * (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (x := 3 * p) (by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hl' := mul_le_mul_of_nonneg_right hl
    (Real.log_nonneg (show 1 ≤ 3 * (p : ℝ) by linarith))
  rw [← sq] at hl'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hs
  have hroot : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hcomb : (Nat.log 2 (3 * p) : ℝ) * Real.log 2 * Real.log (3 * (p : ℝ)) ≤
      Real.log 2 / 4 * (Real.sqrt 3 * Real.sqrt (p : ℝ)) := hl'.trans hs
  have hfin : (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) * Real.log 2 ≤
      Real.sqrt (p : ℝ) / 2 * Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot)
      (mul_nonneg hlog.le (Real.sqrt_nonneg (p : ℝ)))]
  exact le_of_mul_le_mul_right hfin hlog
