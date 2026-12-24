import OMAReductions.R_arxiv_1911_00168_R1
import Mathlib

namespace OMA.P_arxiv_1911_00168_R1_H1

open Polynomial Filter Finset Asymptotics Real Chebyshev
open scoped Classical
open OMA.S_arxiv_1911_00168 (lcmValues)

noncomputable section

private def prodValues (f : ℤ[X]) (N : ℕ) : ℕ :=
  ∏ n ∈ Finset.Icc 1 N, (f.eval (n : ℤ)).natAbs

private def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

/-! ### Section 1: Quadratic helpers and log of product -/

private lemma eval_eq_quad (f : ℤ[X]) (hd : f.natDegree = 2) (x : ℤ) :
    f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, mul_one, pow_one, zero_add]
  ring

private lemma eval_natAbs_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (n : ℕ) :
    (f.eval (n : ℤ)).natAbs ≠ 0 := by
  intro h
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective
      (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)), hd]
    omega
  apply hf.not_isRoot_of_natDegree_ne_one hdeg (x := (n : ℚ))
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  have he : f.eval (n : ℤ) = 0 := Int.natAbs_eq_zero.mp h
  simpa [Polynomial.eval₂_at_intCast] using congrArg (Int.castRingHom ℚ) he

private lemma coeff_two_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2) :
    f.coeff 2 ≠ 0 := by
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
  have h := Polynomial.leadingCoeff_ne_zero.mpr hf0
  rwa [Polynomial.leadingCoeff, hd] at h

private lemma disc_not_sq (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (t : ℤ) :
    t ^ 2 ≠ (f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0 := by
  intro ht
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  have ha : a ≠ 0 := coeff_two_ne_zero f hd
  have h2a : (2 * (a : ℚ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha)
  let x : ℚ := ((t : ℚ) - (b : ℚ)) / (2 * (a : ℚ))
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective
      (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)), hd]
    omega
  apply hf.not_isRoot_of_natDegree_ne_one hdeg (x := x)
  rw [Polynomial.IsRoot.def]
  have hmap_eval : (f.map (Int.castRingHom ℚ)).eval x =
      (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ) := by
    rw [Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective
        (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)), hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, mul_one, pow_one,
      zero_add, Polynomial.coeff_map, Int.coe_castRingHom]
    ring
  rw [hmap_eval]
  have h4a : (4 * (a : ℚ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr ha)
  apply mul_left_cancel₀ h4a
  rw [mul_zero]
  have hident : 4 * (a : ℚ) * ((a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ)) =
      (2 * (a : ℚ) * x + (b : ℚ)) ^ 2 - ((b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ)) := by ring
  rw [hident]
  have h2ax : 2 * (a : ℚ) * x + (b : ℚ) = (t : ℚ) := by
    dsimp [x]
    field_simp [h2a]
    ring
  rw [h2ax]
  have htq : (t : ℚ) ^ 2 = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by
    exact_mod_cast ht
  linarith

private lemma disc_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    (f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0 ≠ 0 := by
  intro h
  exact disc_not_sq f hd hf 0 (by simpa using h.symm)

private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]

private lemma abs_log_factorial_sub_mul_log_le (N : ℕ) (hN : 1 ≤ N) :
    |Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ)| ≤ (N : ℝ) := by
  rw [abs_le]
  constructor
  · have hexp : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) := by
      calc (N : ℝ) ^ N / (N.factorial : ℝ)
          ≤ ∑ k ∈ Finset.range (N + 1), (N : ℝ) ^ k / (k.factorial : ℝ) := by
            exact Finset.single_le_sum (f := fun k => (N : ℝ) ^ k / (k.factorial : ℝ))
              (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
        _ ≤ Real.exp (N : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
    have hmul : (N : ℝ) ^ N ≤ Real.exp (N : ℝ) * (N.factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hexp
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog := Real.log_le_log (pow_pos hN_pos N) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne'
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), Real.log_exp] at hlog
    linarith
  · rw [log_factorial_eq_sum]
    have hle : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.2)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle
    linarith

private lemma eval_natAbs_le_mul_sq (f : ℤ[X]) (hd : f.natDegree = 2) {n : ℕ} (hn : 1 ≤ n) :
    (f.eval (n : ℤ)).natAbs ≤
      ((f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs) * n ^ 2 := by
  rw [eval_eq_quad f hd]
  have h1 : (f.coeff 2 * (n : ℤ) ^ 2 + f.coeff 1 * (n : ℤ) + f.coeff 0).natAbs ≤
      (f.coeff 2 * (n : ℤ) ^ 2).natAbs + (f.coeff 1 * (n : ℤ)).natAbs + (f.coeff 0).natAbs := by
    calc _ ≤ (f.coeff 2 * (n : ℤ) ^ 2 + f.coeff 1 * (n : ℤ)).natAbs + (f.coeff 0).natAbs :=
            Int.natAbs_add_le _ _
      _ ≤ (f.coeff 2 * (n : ℤ) ^ 2).natAbs + (f.coeff 1 * (n : ℤ)).natAbs + (f.coeff 0).natAbs :=
            Nat.add_le_add_right (Int.natAbs_add_le _ _) _
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
  have hn1 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have hn0 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  calc (f.coeff 2 * (n : ℤ) ^ 2 + f.coeff 1 * (n : ℤ) + f.coeff 0).natAbs
      ≤ (f.coeff 2).natAbs * n ^ 2 + (f.coeff 1).natAbs * n + (f.coeff 0).natAbs := h1
    _ ≤ (f.coeff 2).natAbs * n ^ 2 + (f.coeff 1).natAbs * n ^ 2 + (f.coeff 0).natAbs * n ^ 2 := by
        gcongr
        exact Nat.le_mul_of_pos_right _ (by omega)
    _ = ((f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs) * n ^ 2 := by ring

private lemma prodValues_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N : ℕ) :
    prodValues f N ≠ 0 := by
  unfold prodValues
  rw [Finset.prod_ne_zero_iff]
  intro n _
  exact eval_natAbs_ne_zero f hd hf n

private lemma log_prodValues_sub_two_mul_log (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (ha_pos : 0 < f.coeff 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |Real.log (prodValues f N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ)| ≤ C * (N : ℝ) := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set M : ℕ := a.natAbs + b.natAbs + c.natAbs
  have hM_pos : 1 ≤ M := by
    have : 0 < a.natAbs := Int.natAbs_pos.mpr ha_pos.ne'
    omega
  set n0 : ℕ := 2 * (b.natAbs + c.natAbs) + 1
  set C0 : ℝ := max (Real.log (M : ℝ)) (max (Real.log 2) (2 * Real.log (n0 : ℝ)))
  have hC0_nn : 0 ≤ C0 := le_trans (Real.log_nonneg (by exact_mod_cast hM_pos)) (le_max_left _ _)
  have hpoint : ∀ n : ℕ, 1 ≤ n →
      |Real.log ((f.eval (n : ℤ)).natAbs : ℝ) - 2 * Real.log (n : ℝ)| ≤ C0 := by
    intro n hn
    have hne : (f.eval (n : ℤ)).natAbs ≠ 0 := eval_natAbs_ne_zero f hd hf n
    have hpos : (0 : ℝ) < ((f.eval (n : ℤ)).natAbs : ℝ) := by positivity
    rw [abs_le]
    constructor
    · by_cases hbig : n0 ≤ n
      · have h2f : (n : ℤ) ^ 2 ≤ 2 * f.eval (n : ℤ) := by
          rw [eval_eq_quad f hd]
          have hb_le : -(b.natAbs : ℤ) ≤ b := by omega
          have hc_le : -(c.natAbs : ℤ) ≤ c := by omega
          have h1 : (a : ℤ) ≥ 1 := ha_pos
          have h2 : (n0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hbig
          have h3 : (2 * (b.natAbs + c.natAbs) : ℤ) ≤ (n : ℤ) := by
            have : 2 * (b.natAbs + c.natAbs) ≤ n := by omega
            exact_mod_cast this
          have h4 : (c.natAbs : ℤ) ≤ (c.natAbs : ℤ) * (n : ℤ) :=
            le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast hn)
          nlinarith
        have h2abs : (n : ℕ) ^ 2 ≤ 2 * (f.eval (n : ℤ)).natAbs := by
          have hf_nn : 0 ≤ f.eval (n : ℤ) := by nlinarith
          zify [Int.natAbs_of_nonneg hf_nn]
          exact h2f
        have hlog := Real.log_le_log (by positivity)
          (show ((n : ℝ) ^ 2) ≤ 2 * ((f.eval (n : ℤ)).natAbs : ℝ) by exact_mod_cast h2abs)
        rw [Real.log_pow, Real.log_mul two_ne_zero hpos.ne'] at hlog
        have hle : Real.log 2 ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
        push_cast at hlog
        linarith
      · have hlt : n ≤ n0 := by omega
        have h1 : (1 : ℝ) ≤ ((f.eval (n : ℤ)).natAbs : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        have hlog_nn : 0 ≤ Real.log ((f.eval (n : ℤ)).natAbs : ℝ) := Real.log_nonneg h1
        have hlog_n : Real.log (n : ℝ) ≤ Real.log (n0 : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hlt)
        have hle : 2 * Real.log (n0 : ℝ) ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
    · have hup := eval_natAbs_le_mul_sq f hd hn
      have hlog := Real.log_le_log hpos
        (show ((f.eval (n : ℤ)).natAbs : ℝ) ≤ (M : ℝ) * (n : ℝ) ^ 2 by exact_mod_cast hup)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      have hle : Real.log (M : ℝ) ≤ C0 := le_max_left _ _
      push_cast at hlog
      linarith
  refine ⟨C0 + 2, by linarith, fun N hN => ?_⟩
  have hlogP : Real.log (prodValues f N : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, Real.log ((f.eval (n : ℤ)).natAbs : ℝ) := by
    unfold prodValues
    rw [Nat.cast_prod, Real.log_prod]
    intro n _
    exact Nat.cast_ne_zero.mpr (eval_natAbs_ne_zero f hd hf n)
  have hsum_diff : |Real.log (prodValues f N : ℝ) - 2 * Real.log (N.factorial : ℝ)| ≤
      C0 * (N : ℝ) := by
    rw [hlogP, log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Icc 1 N, (Real.log ((f.eval (n : ℤ)).natAbs : ℝ) - 2 * Real.log (n : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N, |Real.log ((f.eval (n : ℤ)).natAbs : ℝ) - 2 * Real.log (n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, C0 := by
          refine Finset.sum_le_sum fun n hn => hpoint n (Finset.mem_Icc.mp hn).1
      _ = C0 * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have hfac := abs_log_factorial_sub_mul_log_le N hN
  have htri : |Real.log (prodValues f N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ)| ≤
      |Real.log (prodValues f N : ℝ) - 2 * Real.log (N.factorial : ℝ)| +
        2 * |Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ)| := by
    have heq : Real.log (prodValues f N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ) =
        (Real.log (prodValues f N : ℝ) - 2 * Real.log (N.factorial : ℝ)) +
          2 * (Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ)) := by ring
    rw [heq]
    calc _ ≤ |Real.log (prodValues f N : ℝ) - 2 * Real.log (N.factorial : ℝ)| +
              |2 * (Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ))| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-! ### Section 2: Factorization split of prodValues and lcmValues -/

private lemma lcmValues_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N : ℕ) :
    lcmValues f N ≠ 0 := by
  unfold lcmValues
  rw [Finset.lcm_ne_zero_iff]
  intro n _
  exact eval_natAbs_ne_zero f hd hf n

private lemma lcmValues_dvd_prodValues (f : ℤ[X]) (N : ℕ) :
    lcmValues f N ∣ prodValues f N := by
  unfold lcmValues prodValues
  refine Finset.lcm_dvd fun n hn => ?_
  exact Finset.dvd_prod_of_mem _ hn

private lemma primeFactors_lcmValues_eq (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N : ℕ) :
    (lcmValues f N).primeFactors = (prodValues f N).primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp, hdvd.trans (lcmValues_dvd_prodValues f N), prodValues_ne_zero f hd hf N⟩
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨hp, ?_, lcmValues_ne_zero f hd hf N⟩
    unfold prodValues at hdvd
    obtain ⟨n, hn, hpn⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    exact hpn.trans (Finset.dvd_lcm hn)

private lemma factorization_prodValues (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N p : ℕ) :
    (prodValues f N).factorization p =
      ∑ n ∈ Finset.Icc 1 N, ((f.eval (n : ℤ)).natAbs).factorization p := by
  unfold prodValues
  rw [Nat.factorization_prod (fun n _ => eval_natAbs_ne_zero f hd hf n)]
  simp

private lemma factorization_lcmValues_eq_sup (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N p : ℕ) :
    (lcmValues f N).factorization p =
      (Finset.Icc 1 N).sup (fun n => ((f.eval (n : ℤ)).natAbs).factorization p) := by
  unfold lcmValues
  exact Finset.factorization_lcm (fun n _ => eval_natAbs_ne_zero f hd hf n) p

private lemma factorization_lcmValues_mul_log_le (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (N : ℕ) (hN : 1 ≤ N) (p : ℕ) :
    ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.log ((((f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs : ℕ) : ℝ) * (N : ℝ) ^ 2) := by
  set M : ℕ := (f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs
  have hM_pos : 1 ≤ M := by
    have : 0 < (f.coeff 2).natAbs := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd)
    omega
  by_cases hp : p.Prime
  · have hbound : ∀ n ∈ Finset.Icc 1 N,
        (((f.eval (n : ℤ)).natAbs).factorization p : ℝ) * Real.log (p : ℝ) ≤
          Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hne := eval_natAbs_ne_zero f hd hf n
      have hdvd : p ^ (((f.eval (n : ℤ)).natAbs).factorization p) ∣ (f.eval (n : ℤ)).natAbs :=
        Nat.ordProj_dvd _ p
      have hle1 : p ^ (((f.eval (n : ℤ)).natAbs).factorization p) ≤ (f.eval (n : ℤ)).natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      have hle2 : (f.eval (n : ℤ)).natAbs ≤ M * N ^ 2 :=
        (eval_natAbs_le_mul_sq f hd hn.1).trans
          (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn.2 2))
      have hle : (p : ℝ) ^ (((f.eval (n : ℤ)).natAbs).factorization p) ≤ (M : ℝ) * (N : ℝ) ^ 2 := by
        exact_mod_cast hle1.trans hle2
      have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hle
      rwa [Real.log_pow] at hlog
    have hne_Icc : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    obtain ⟨n0, hn0, hmax⟩ := Finset.exists_mem_eq_sup _ hne_Icc
      (fun n => ((f.eval (n : ℤ)).natAbs).factorization p)
    rw [factorization_lcmValues_eq_sup f hd hf N p, hmax]
    exact hbound n0 hn0
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.cast_zero, zero_mul]
    exact Real.log_nonneg (by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      change (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) ^ 2
      nlinarith)

private lemma primeCounting_le_const_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → (Nat.primeCounting N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  set N0 : ℕ := max 2 (Nat.ceil X)
  set C1 : ℝ := max (Real.log 4 + 1) ((N0 : ℝ) * Real.log (N0 : ℝ))
  refine ⟨C1, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun N hN => ?_⟩
  by_cases hbig : N0 ≤ N
  · have hNX : X ≤ (N : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast (le_trans (le_max_right 2 _) hbig))
    have h1 := hX (N : ℝ) hNX
    rw [Nat.floor_natCast] at h1
    have hC1 : Real.log 4 + 1 ≤ C1 := le_max_left _ _
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg N)) hlog_pos.le)
  · have hlt : N ≤ N0 := by omega
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hpi_le : (Nat.primeCounting N : ℝ) ≤ (N : ℝ) := by
      have h1 : Nat.primeCounting N ≤ N := by
        rw [Nat.primeCounting, Nat.primeCounting']
        calc Nat.count Nat.Prime (N + 1)
            ≤ (Finset.Icc 1 N).card := by
              rw [Nat.count_eq_card_filter_range]
              refine Finset.card_le_card fun p hp => ?_
              rw [Finset.mem_filter, Finset.mem_range] at hp
              exact Finset.mem_Icc.mpr ⟨hp.2.one_le, by omega⟩
          _ = N := by simp
      exact_mod_cast h1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlt)
    have hN0_pos : (1 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show 1 ≤ N0 by omega)
    have hlog_le_C1 : Real.log (N : ℝ) ≤ C1 := by
      calc Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) := hlog_le
        _ ≤ (N0 : ℝ) * Real.log (N0 : ℝ) :=
            le_mul_of_one_le_left (Real.log_nonneg hN0_pos) hN0_pos
        _ ≤ C1 := le_max_right _ _
    rw [le_div_iff₀ hlog_pos]
    calc (Nat.primeCounting N : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) * C1 := mul_le_mul hpi_le hlog_le_C1 hlog_pos.le (Nat.cast_nonneg N)
      _ = C1 * (N : ℝ) := mul_comm _ _

private lemma card_primesUpTo_eq_primeCounting (N : ℕ) :
    (primesUpTo N).card = Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, by omega⟩, hp⟩

private lemma sum_small_primes_lcm_le (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
        ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) ≤ C * (N : ℝ) := by
  set M : ℕ := (f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs
  have hM_pos : 1 ≤ M := by
    have : 0 < (f.coeff 2).natAbs := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd)
    omega
  obtain ⟨Cpi, hCpi_pos, hpi⟩ := primeCounting_le_const_mul_div_log
  set K : ℝ := (Real.log (M : ℝ) / Real.log 2) + 2
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨Cpi * K, by positivity, fun N hN => ?_⟩
  have hsub : (prodValues f N).primeFactors.filter (· ≤ N) ⊆ primesUpTo N := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.1.one_le, hp.2⟩, hp.1.1⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hlogMN : Real.log ((M : ℝ) * (N : ℝ) ^ 2) ≤ K * Real.log (N : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have h1 : Real.log (M : ℝ) ≤ (Real.log (M : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_mul_of_nonneg_left hlog2_le hM_nn
    dsimp [K]
    linarith
  calc ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
          ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
          Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p _ =>
          factorization_lcmValues_mul_log_le f hd hf N (by omega) p
    _ = (((prodValues f N).primeFactors.filter (· ≤ N)).card : ℝ) *
          Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((primesUpTo N).card : ℝ) * (K * Real.log (N : ℝ)) := by
        have hcard : (((prodValues f N).primeFactors.filter (· ≤ N)).card : ℝ) ≤
            ((primesUpTo N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        have hlog_nn : 0 ≤ Real.log ((M : ℝ) * (N : ℝ) ^ 2) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
          have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
            nlinarith
          nlinarith)
        exact mul_le_mul hcard hlogMN hlog_nn (Nat.cast_nonneg _)
    _ = (Nat.primeCounting N : ℝ) * (K * Real.log (N : ℝ)) := by
        rw [card_primesUpTo_eq_primeCounting]
    _ ≤ (Cpi * (N : ℝ) / Real.log (N : ℝ)) * (K * Real.log (N : ℝ)) := by
        gcongr
        exact hpi N hN
    _ = Cpi * K * (N : ℝ) := by
        field_simp [hlogN_pos.ne']

private lemma sum_large_primes_diff_le (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (ha_pos : 0 < f.coeff 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, max 2 (f.coeff 2).natAbs ≤ N →
      ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
        (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
          Real.log (p : ℝ) ≤ C * (N : ℝ) := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set M : ℕ := a.natAbs + b.natAbs + c.natAbs
  have hM_pos : 1 ≤ M := by
    have : 0 < a.natAbs := Int.natAbs_pos.mpr ha_pos.ne'
    omega
  set B0 : ℕ := M * (b.natAbs + 1) ^ 2
  set CM : ℕ := 2 * a.natAbs + b.natAbs + B0 + 1
  have hCM_pos : 1 ≤ CM := by omega
  obtain ⟨Cpi, hCpi_pos, hpi⟩ := primeCounting_le_const_mul_div_log
  set K : ℝ := (Real.log (M : ℝ) / Real.log 2) + 2
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨Cpi * (CM : ℝ) * K, by positivity, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNa : a.natAbs ≤ N := le_trans (le_max_right _ _) hN
  set L : ℕ := CM * N
  have hL_ge : max B0 (2 * a.natAbs * N + b.natAbs) ≤ L := by
    have hN1 : 1 ≤ N := by omega
    have hB0 : B0 ≤ B0 * N := Nat.le_mul_of_pos_right _ hN1
    have hbN : b.natAbs ≤ b.natAbs * N := Nat.le_mul_of_pos_right _ hN1
    have h1 : 2 * a.natAbs * N + b.natAbs ≤ CM * N := by
      calc 2 * a.natAbs * N + b.natAbs
          ≤ 2 * a.natAbs * N + b.natAbs * N := Nat.add_le_add_left hbN _
        _ = (2 * a.natAbs + b.natAbs) * N := by ring
        _ ≤ CM * N := Nat.mul_le_mul_right N (by omega)
    have h2 : B0 ≤ CM * N := hB0.trans (Nat.mul_le_mul_right N (by omega))
    exact max_le h2 h1
  -- For p > L, at most 1 value in Icc 1 N is divisible by p, so prod factorization = lcm factorization
  have hgt_zero : ∀ p ∈ (prodValues f N).primeFactors, L < p →
      (prodValues f N).factorization p = (lcmValues f N).factorization p := by
    intro p hp hpL
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hNltp : N < p := by
      have : N ≤ L := Nat.le_mul_of_pos_left N hCM_pos
      omega
    have huniq : ∀ n1 ∈ Finset.Icc 1 N, ∀ n2 ∈ Finset.Icc 1 N,
        p ∣ (f.eval (n1 : ℤ)).natAbs → p ∣ (f.eval (n2 : ℤ)).natAbs → n1 = n2 := by
      intro n1 hn1 n2 hn2 h1 h2
      by_contra hne
      wlog hlt : n1 < n2 generalizing n1 n2
      · exact this n2 hn2 n1 hn1 h2 h1 (Ne.symm hne) (by omega)
      rw [Finset.mem_Icc] at hn1 hn2
      have hd1 : (p : ℤ) ∣ f.eval (n1 : ℤ) := Int.natCast_dvd.mpr h1
      have hd2 : (p : ℤ) ∣ f.eval (n2 : ℤ) := Int.natCast_dvd.mpr h2
      have hdiff : (p : ℤ) ∣ f.eval (n2 : ℤ) - f.eval (n1 : ℤ) := dvd_sub hd2 hd1
      have hfac : f.eval (n2 : ℤ) - f.eval (n1 : ℤ) =
          ((n2 : ℤ) - (n1 : ℤ)) * (a * ((n1 : ℤ) + (n2 : ℤ)) + b) := by
        rw [eval_eq_quad f hd, eval_eq_quad f hd]; ring
      rw [hfac] at hdiff
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      rcases hp_int.dvd_or_dvd hdiff with hleft | hright
      · have hpos : 0 < (n2 : ℤ) - (n1 : ℤ) := by omega
        have hle : (p : ℤ) ≤ (n2 : ℤ) - (n1 : ℤ) := Int.le_of_dvd hpos hleft
        omega
      · by_cases hz : a * ((n1 : ℤ) + (n2 : ℤ)) + b = 0
        · have hn1_le : n1 ≤ b.natAbs := by
            have ha1 : (1 : ℤ) ≤ a := ha_pos
            have hsum_pos : (n1 : ℤ) ≤ a * ((n1 : ℤ) + (n2 : ℤ)) := by nlinarith
            have hnb : (n1 : ℤ) ≤ -b := by linarith
            have hb_le : -b ≤ (b.natAbs : ℤ) := by omega
            omega
          have hfn1_ne := eval_natAbs_ne_zero f hd hf n1
          have hple : p ≤ (f.eval (n1 : ℤ)).natAbs :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hfn1_ne) h1
          have hbound : (f.eval (n1 : ℤ)).natAbs ≤ M * (b.natAbs + 1) ^ 2 :=
            (eval_natAbs_le_mul_sq f hd hn1.1).trans
              (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) 2))
          have : p ≤ L := le_trans (hple.trans hbound) (le_trans (le_max_left _ _) hL_ge)
          omega
        · have hple : p ≤ (a * ((n1 : ℤ) + (n2 : ℤ)) + b).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hright)
          have hbound : (a * ((n1 : ℤ) + (n2 : ℤ)) + b).natAbs ≤ 2 * a.natAbs * N + b.natAbs := by
            calc (a * ((n1 : ℤ) + (n2 : ℤ)) + b).natAbs
                ≤ (a * ((n1 : ℤ) + (n2 : ℤ))).natAbs + b.natAbs := Int.natAbs_add_le _ _
              _ = a.natAbs * (n1 + n2) + b.natAbs := by
                  rw [Int.natAbs_mul]; norm_cast
              _ ≤ a.natAbs * (2 * N) + b.natAbs := by gcongr; omega
              _ = 2 * a.natAbs * N + b.natAbs := by ring
          have : p ≤ L := le_trans (hple.trans hbound) (le_trans (le_max_right _ _) hL_ge)
          omega
    rw [factorization_prodValues f hd hf, factorization_lcmValues_eq_sup f hd hf]
    have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨n0, hn0, hmax⟩ := Finset.exists_mem_eq_sup _ hne
      (fun n => ((f.eval (n : ℤ)).natAbs).factorization p)
    rw [hmax]
    by_cases h0 : ((f.eval (n0 : ℤ)).natAbs).factorization p = 0
    · rw [h0]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hle : ((f.eval (n : ℤ)).natAbs).factorization p ≤
          (Finset.Icc 1 N).sup (fun m : ℕ => ((f.eval (m : ℤ)).natAbs).factorization p) :=
        Finset.le_sup (f := fun m : ℕ => ((f.eval (m : ℤ)).natAbs).factorization p) hn
      omega
    · have hd0 : p ∣ (f.eval (n0 : ℤ)).natAbs :=
        (hp_prime.dvd_iff_one_le_factorization (eval_natAbs_ne_zero f hd hf n0)).mpr (by omega)
      rw [Finset.sum_eq_single n0]
      · intro n hn hne_n
        by_contra hnz
        have hdn : p ∣ (f.eval (n : ℤ)).natAbs :=
          (hp_prime.dvd_iff_one_le_factorization (eval_natAbs_ne_zero f hd hf n)).mpr (by omega)
        exact hne_n (huniq n hn n0 hn0 hdn hd0)
      · intro hnot; exact absurd hn0 hnot
  -- For N < p, at most 2 values in Icc 1 N are divisible by p, so prod_fact ≤ 2 * lcm_fact
  have hle_two : ∀ p ∈ (prodValues f N).primeFactors, N < p →
      (prodValues f N).factorization p ≤ 2 * (lcmValues f N).factorization p := by
    intro p hp hpN
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : ¬ p ∣ a.natAbs := Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha_pos.ne') (by omega)
    set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => p ∣ (f.eval (n : ℤ)).natAbs)
    have hcard : S.card ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ S.card := by omega
      obtain ⟨n1, hn1, hcard1⟩ : ∃ n1 ∈ S, 2 ≤ (S.erase n1).card := by
        obtain ⟨n1, hn1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨n1, hn1, by rw [Finset.card_erase_of_mem hn1]; omega⟩
      obtain ⟨n2, hn2, hcard2⟩ : ∃ n2 ∈ S.erase n1, 1 ≤ ((S.erase n1).erase n2).card := by
        obtain ⟨n2, hn2⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase n1).card)
        exact ⟨n2, hn2, by rw [Finset.card_erase_of_mem hn2]; omega⟩
      obtain ⟨n3, hn3⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase n1).erase n2).card)
      have hne21 : n2 ≠ n1 := (Finset.mem_erase.mp hn2).1
      have hne32 : n3 ≠ n2 := (Finset.mem_erase.mp hn3).1
      have hne31 : n3 ≠ n1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn3).2).1
      have hm1 := Finset.mem_filter.mp hn1
      have hm2 := Finset.mem_filter.mp (Finset.mem_erase.mp hn2).2
      have hm3 := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hn3).2).2
      have hlin : ∀ u ∈ Finset.Icc 1 N, ∀ v ∈ Finset.Icc 1 N, u ≠ v →
          p ∣ (f.eval (u : ℤ)).natAbs → p ∣ (f.eval (v : ℤ)).natAbs →
          (p : ℤ) ∣ a * ((u : ℤ) + (v : ℤ)) + b := by
        intro u hu v hv huv hdu hdv
        have hd : (p : ℤ) ∣ ((u : ℤ) - (v : ℤ)) * (a * ((u : ℤ) + (v : ℤ)) + b) := by
          have hsub : (p : ℤ) ∣ f.eval (u : ℤ) - f.eval (v : ℤ) :=
            dvd_sub (Int.natCast_dvd.mpr hdu) (Int.natCast_dvd.mpr hdv)
          convert hsub using 1
          rw [eval_eq_quad f hd, eval_eq_quad f hd]; ring
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
        rcases hp_int.dvd_or_dvd hd with h1 | h2
        · exfalso
          rw [Finset.mem_Icc] at hu hv
          have hnz : (u : ℤ) - (v : ℤ) ≠ 0 := by omega
          have hle : p ≤ ((u : ℤ) - (v : ℤ)).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natCast_dvd.mp h1)
          omega
        · exact h2
      have hd12 := hlin n1 hm1.1 n2 hm2.1 (Ne.symm hne21) hm1.2 hm2.2
      have hd13 := hlin n1 hm1.1 n3 hm3.1 (Ne.symm hne31) hm1.2 hm3.2
      have hsub : (p : ℤ) ∣ a * ((n2 : ℤ) - (n3 : ℤ)) := by
        have h1 := dvd_sub hd12 hd13
        have heq : (a * ((n1 : ℤ) + (n2 : ℤ)) + b) - (a * ((n1 : ℤ) + (n3 : ℤ)) + b) =
            a * ((n2 : ℤ) - (n3 : ℤ)) := by ring
        rwa [heq] at h1
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      rcases hp_int.dvd_or_dvd hsub with ha_dvd | h23_dvd
      · exact hpa (Int.natCast_dvd.mp ha_dvd)
      · have hm2' := Finset.mem_Icc.mp hm2.1
        have hm3' := Finset.mem_Icc.mp hm3.1
        have hnz : (n2 : ℤ) - (n3 : ℤ) ≠ 0 := by omega
        have hle : p ≤ ((n2 : ℤ) - (n3 : ℤ)).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natCast_dvd.mp h23_dvd)
        omega
    rw [factorization_prodValues f hd hf]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, ((f.eval (n : ℤ)).natAbs).factorization p =
        ∑ n ∈ S, ((f.eval (n : ℤ)).natAbs).factorization p := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
        (fun n : ℕ => p ∣ (f.eval (n : ℤ)).natAbs)]
      have hzero : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ p ∣ (f.eval (n : ℤ)).natAbs),
          ((f.eval (n : ℤ)).natAbs).factorization p = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        exact Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hn).2
      rw [hzero, add_zero]
    rw [hsplit]
    calc ∑ n ∈ S, ((f.eval (n : ℤ)).natAbs).factorization p
        ≤ ∑ _n ∈ S, (lcmValues f N).factorization p := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [factorization_lcmValues_eq_sup f hd hf]
          exact Finset.le_sup (f := fun m : ℕ => ((f.eval (m : ℤ)).natAbs).factorization p)
            (Finset.mem_filter.mp hn).1
      _ = S.card * (lcmValues f N).factorization p := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (lcmValues f N).factorization p := Nat.mul_le_mul_right _ hcard
  -- Now restrict sum to N < p ≤ L
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogL_ge : Real.log (N : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_mul_of_pos_left N hCM_pos))
  have hlogL_pos : 0 < Real.log (L : ℝ) := lt_of_lt_of_le hlogN_pos hlogL_ge
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
  have hlogMN : Real.log ((M : ℝ) * (N : ℝ) ^ 2) ≤ K * Real.log (N : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    have h1 : Real.log (M : ℝ) ≤ (Real.log (M : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_mul_of_nonneg_left hlog2_le hM_nn
    dsimp [K]
    linarith
  set T := ((prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N)).filter (· ≤ L)
  have hsum_eq : ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
        (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
          Real.log (p : ℝ) =
      ∑ p ∈ T, (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
        Real.log (p : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ L)]
    have hz : ∑ p ∈ ((prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N)).filter (fun p => ¬ p ≤ L),
        (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
          Real.log (p : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rw [hgt_zero p hp.1.1 (by omega), sub_self, zero_mul]
    rw [hz, add_zero]
  rw [hsum_eq]
  have hT_sub : T ⊆ primesUpTo L := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.1.1.one_le, hp.2⟩, hp.1.1.1⟩
  have hL2 : 2 ≤ L := le_trans hN2 (Nat.le_mul_of_pos_left N hCM_pos)
  calc ∑ p ∈ T, (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
          Real.log (p : ℝ)
      ≤ ∑ p ∈ T, ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have h2 := hle_two p hp.1.1 (by omega)
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp.1.1).one_le)
        have h2r : ((prodValues f N).factorization p : ℝ) ≤
            2 * ((lcmValues f N).factorization p : ℝ) := by exact_mod_cast h2
        nlinarith
    _ ≤ ∑ _p ∈ T, Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p _ =>
          factorization_lcmValues_mul_log_le f hd hf N (by omega) p
    _ = (T.card : ℝ) * Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((primesUpTo L).card : ℝ) * (K * Real.log (N : ℝ)) := by
        have hcard : (T.card : ℝ) ≤ ((primesUpTo L).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hT_sub
        have hlog_nn : 0 ≤ Real.log ((M : ℝ) * (N : ℝ) ^ 2) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
          have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
            nlinarith
          nlinarith)
        exact mul_le_mul hcard hlogMN hlog_nn (Nat.cast_nonneg _)
    _ = (Nat.primeCounting L : ℝ) * (K * Real.log (N : ℝ)) := by
        rw [card_primesUpTo_eq_primeCounting]
    _ ≤ (Cpi * (L : ℝ) / Real.log (L : ℝ)) * (K * Real.log (N : ℝ)) := by
        gcongr
        exact hpi L hL2
    _ ≤ (Cpi * (L : ℝ) / Real.log (N : ℝ)) * (K * Real.log (N : ℝ)) := by
        gcongr
    _ = Cpi * (CM : ℝ) * K * (N : ℝ) := by
        dsimp [L]
        push_cast
        field_simp [hlogN_pos.ne']

/-! ### Section 4: Prime-power tail bound and Mertens first theorem -/

private lemma sum_inv_pow_ge_two_le (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹ ≤ 2 / (p : ℝ) ^ 2 := by
  by_cases hK : K < 2
  · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · have hsum : ∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹ =
        ((p : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
        dsimp only at heq; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← inv_pow, ← inv_pow, ← pow_add, show 2 + (k - 2) = k by omega]
    rw [hsum]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hinv_le : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two (by exact_mod_cast hp)
    have hgeom : ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j ≤ 2 := by
      calc ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j
          ≤ ∑ j ∈ Finset.range (K - 1), (1 / 2 : ℝ) ^ j := by
            refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
        _ = (1 - (1 / 2 : ℝ) ^ (K - 1)) / (1 - (1 / 2 : ℝ)) := by
            rw [geom_sum_eq (by norm_num)]; ring
        _ ≤ 2 := by
            have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K - 1) := by positivity
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
            linarith
    calc ((p : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K - 1), ((p : ℝ)⁻¹) ^ j
        ≤ ((p : ℝ) ^ 2)⁻¹ * 2 := by gcongr
      _ = 2 / (p : ℝ) ^ 2 := by ring

private lemma sum_primes_log_div_sq_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ C := by
  have hsumm : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa [div_eq_mul_inv] using h1.mul_left 2
  refine ⟨∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2), tsum_nonneg (fun n => by positivity), fun N => ?_⟩
  calc ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ primesUpTo N, (2 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hlog : Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
          Real.log_le_rpow_div hp_pos.le (by norm_num)
        have hlog2 : Real.log (p : ℝ) ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        have hpow : (p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) ^ 2 := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hp_pos _)]
        calc Real.log (p : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2)
            ≤ (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
              gcongr
          _ = 2 * ((p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((3 : ℝ) / 2)) := by ring
          _ = 2 * (p : ℝ) ^ 2 := by rw [hpow]
    _ ≤ ∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
        hsumm.sum_le_tsum (primesUpTo N) (fun n _ => by positivity)

private lemma factorization_eq_sum_dvd {m p K : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hK : m.factorization p ≤ K) :
    m.factorization p = ∑ k ∈ Finset.Icc 1 K, if p ^ k ∣ m then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilt : (Finset.Icc 1 K).filter (fun k => p ^ k ∣ m) = Finset.Icc 1 (m.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [hp.pow_dvd_iff_le_factorization hm]
    omega
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_Icc_dvd (N q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 N).filter (fun n => q ∣ n)).card = N / q := by
  have hbij : (Finset.Icc 1 N).filter (fun n => q ∣ n) =
      (Finset.Icc 1 (N / q)).image (fun m => q * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0; simp [show m = 0 by omega] at hn1
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnN)
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right q m⟩
      calc q * m ≤ q * (N / q) := Nat.mul_le_mul_left q hmN
        _ ≤ N := Nat.mul_div_le N q
  rw [hbij, Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  simp

private lemma theta_eq_sum_primesUpTo (N : ℕ) :
    Chebyshev.theta (N : ℝ) = ∑ p ∈ primesUpTo N, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  congr 1
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpN, hp⟩; exact ⟨⟨hp.one_le, hpN⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩; exact ⟨hpN, hp⟩

private lemma mertens_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)| ≤ C := by
  obtain ⟨Csq, hCsq_nn, hCsq⟩ := sum_primes_log_div_sq_bounded
  refine ⟨1 + Real.log 4 + 2 * Csq, by positivity, fun N hN => ?_⟩
  have hfac_ne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hpf : N.factorial.primeFactors = primesUpTo N := by
    ext p
    simp only [Nat.mem_primeFactors, primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpN⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hpN, hfac_ne⟩
  have hlog_fac : Real.log (N.factorial : ℝ) =
      ∑ p ∈ primesUpTo N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, hpf]
  have hleg : ∀ p ∈ primesUpTo N,
      N.factorial.factorization p = ∑ k ∈ Finset.Icc 1 (Nat.log p N), N / p ^ k := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hfac_prod : N.factorial = ∏ n ∈ Finset.Icc 1 N, n := by
      clear hN hfac_ne hp hpf hlog_fac
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, ih]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
    rw [hfac_prod, Nat.factorization_prod (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    have hlayer : ∀ n ∈ Finset.Icc 1 N,
        n.factorization p = ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p ^ k ∣ n then 1 else 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      refine factorization_eq_sum_dvd (by omega) hp_prime ?_
      have hdvd : p ^ (n.factorization p) ≤ N :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)).trans hn.2
      exact Nat.le_log_of_pow_le hp_prime.one_lt hdvd
    rw [Finset.sum_congr rfl hlayer, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_Icc_dvd N (p ^ k) (Nat.one_le_pow k p hp_prime.pos)
  have hsplit_p : ∀ p ∈ primesUpTo N,
      (N.factorial.factorization p : ℝ) =
        ((N / p : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ) := by
    intro p hp
    rw [hleg p hp]
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlog_ge1 : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hpN)
    have hIcc : Finset.Icc 1 (Nat.log p N) = insert 1 (Finset.Icc 2 (Nat.log p N)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), pow_one]
    push_cast
    rfl
  have hsum_split : Real.log (N.factorial : ℝ) =
      ∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) +
      ∑ p ∈ primesUpTo N, (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    rw [hlog_fac, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hsplit_p p hp, add_mul]
  have htail_nn : 0 ≤ ∑ p ∈ primesUpTo N,
      (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have htail_le : ∑ p ∈ primesUpTo N,
      (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      2 * Csq * (N : ℝ) := by
    calc _ ≤ ∑ p ∈ primesUpTo N,
            ((N : ℝ) * (2 / (p : ℝ) ^ 2)) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          calc ∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)
              ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p N), (N : ℝ) * ((p : ℝ) ^ k)⁻¹ := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [← div_eq_mul_inv]
                exact_mod_cast Nat.cast_div_le (m := N) (n := p ^ k)
            _ = (N : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p N), ((p : ℝ) ^ k)⁻¹ := by
                rw [← Finset.mul_sum]
            _ ≤ (N : ℝ) * (2 / (p : ℝ) ^ 2) := by
                gcongr
                exact sum_inv_pow_ge_two_le p (Nat.log p N) hp_prime.two_le
      _ = 2 * (N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * (N : ℝ) * Csq := by gcongr; exact hCsq N
      _ = 2 * Csq * (N : ℝ) := by ring
  have hfloor_err : |∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) -
      (N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)| ≤ Real.log 4 * (N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ primesUpTo N, (((N / p : ℕ) : ℝ) * Real.log (p : ℝ) - (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)))|
        ≤ ∑ p ∈ primesUpTo N, |((N / p : ℕ) : ℝ) * Real.log (p : ℝ) - (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primesUpTo N, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          have heq : ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) - (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) =
              (((N / p : ℕ) : ℝ) - (N : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
          rw [heq, abs_mul, abs_of_nonneg hlog_nn]
          have habs : |((N / p : ℕ) : ℝ) - (N : ℝ) / (p : ℝ)| ≤ 1 := by
            rw [abs_le]
            constructor
            · have hdiv : N < p * (N / p) + p := by
                have := Nat.div_add_mod N p
                have := Nat.mod_lt N hp_prime.pos
                omega
              have hdivr : (N : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hdiv.le
              have hdiv2 : (N : ℝ) / (p : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 :=
                (div_le_iff₀ hp_pos).mpr (by linarith)
              linarith
            · have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
              linarith
          calc _ ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right habs hlog_nn
            _ = Real.log (p : ℝ) := one_mul _
      _ = Chebyshev.theta (N : ℝ) := (theta_eq_sum_primesUpTo N).symm
      _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have hfac := abs_log_factorial_sub_mul_log_le N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcomb : |(N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ))| ≤
      (1 + Real.log 4 + 2 * Csq) * (N : ℝ) := by
    have heq : (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)) =
        ((N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) -
          ∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ)) -
        ∑ p ∈ primesUpTo N,
          (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) := by
      linarith [hsum_split]
    rw [heq]
    have h1 : |(N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) -
        ∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)| ≤ Real.log 4 * (N : ℝ) := by
      rwa [abs_sub_comm]
    have h3 : |∑ p ∈ primesUpTo N,
        (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)| ≤
        2 * Csq * (N : ℝ) := by
      rwa [abs_of_nonneg htail_nn]
    calc _ ≤ |((N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) -
                ∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
              (Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ))| +
            |∑ p ∈ primesUpTo N,
              (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)| :=
          abs_sub _ _
      _ ≤ |(N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) -
              ∑ p ∈ primesUpTo N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)| +
            |Real.log (N.factorial : ℝ) - (N : ℝ) * Real.log (N : ℝ)| +
            |∑ p ∈ primesUpTo N,
              (∑ k ∈ Finset.Icc 2 (Nat.log p N), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ Real.log 4 * (N : ℝ) + (N : ℝ) + 2 * Csq * (N : ℝ) := by linarith
      _ = (1 + Real.log 4 + 2 * Csq) * (N : ℝ) := by ring
  rw [abs_mul, abs_of_pos hN_pos] at hcomb
  nlinarith

/-! ### Section 3: Root counting mod prime powers (good and bad primes) -/

private def countDiv (f : ℤ[X]) (N q : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs)).card

private def numRoots (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter (fun r : ℕ => q ∣ (f.eval (r : ℤ)).natAbs)).card

private lemma dvd_eval_mod (f : ℤ[X]) (hd : f.natDegree = 2) (q : ℕ) (n : ℕ) :
    q ∣ (f.eval (n : ℤ)).natAbs ↔ q ∣ (f.eval ((n % q : ℕ) : ℤ)).natAbs := by
  rw [← Int.natCast_dvd, ← Int.natCast_dvd]
  have hsub : (q : ℤ) ∣ f.eval (n : ℤ) - f.eval ((n % q : ℕ) : ℤ) := by
    rw [eval_eq_quad f hd, eval_eq_quad f hd]
    have hfac : (f.coeff 2 * (n : ℤ) ^ 2 + f.coeff 1 * (n : ℤ) + f.coeff 0) -
        (f.coeff 2 * ((n % q : ℕ) : ℤ) ^ 2 + f.coeff 1 * ((n % q : ℕ) : ℤ) + f.coeff 0) =
        ((n : ℤ) - ((n % q : ℕ) : ℤ)) *
          (f.coeff 2 * ((n : ℤ) + ((n % q : ℕ) : ℤ)) + f.coeff 1) := by ring
    rw [hfac]
    have hq_dvd : (q : ℤ) ∣ (n : ℤ) - ((n % q : ℕ) : ℤ) := by
      refine ⟨(n / q : ℕ), ?_⟩
      have := Nat.div_add_mod n q
      omega
    exact dvd_mul_of_dvd_left hq_dvd _
  constructor
  · intro h
    have h1 := dvd_sub h hsub
    have heq : f.eval (n : ℤ) - (f.eval (n : ℤ) - f.eval ((n % q : ℕ) : ℤ)) =
        f.eval ((n % q : ℕ) : ℤ) := by ring
    rwa [heq] at h1
  · intro h
    have h1 := dvd_add hsub h
    have heq : (f.eval (n : ℤ) - f.eval ((n % q : ℕ) : ℤ)) + f.eval ((n % q : ℕ) : ℤ) =
        f.eval (n : ℤ) := by ring
    rwa [heq] at h1

private lemma countDiv_mul (f : ℤ[X]) (hd : f.natDegree = 2) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    countDiv f (q * k) q = k * numRoots f q := by
  induction k with
  | zero =>
    unfold countDiv
    simp
  | succ k ih =>
    unfold countDiv
    have hunion : Finset.Icc 1 (q * (k + 1)) =
        Finset.Icc 1 (q * k) ∪ Finset.Icc (q * k + 1) (q * (k + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      have : q * (k + 1) = q * k + q := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * k)) (Finset.Icc (q * k + 1) (q * (k + 1))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Icc] at hn1 hn2
      omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    change countDiv f (q * k) q +
        ((Finset.Icc (q * k + 1) (q * (k + 1))).filter
          (fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs)).card = (k + 1) * numRoots f q
    rw [ih]
    suffices hblock :
        ((Finset.Icc (q * k + 1) (q * (k + 1))).filter
          (fun n : ℕ => q ∣ (f.eval (n : ℤ)).natAbs)).card = numRoots f q by
      rw [hblock]; ring
    unfold numRoots
    refine Finset.card_bij (fun n _ => n % q) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt n (by omega)),
        (dvd_eval_mod f hd q n).mp hn.2⟩
    · intro n1 hn1 n2 hn2 hmod
      rw [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      have hqmul : q * (k + 1) = q * k + q := by ring
      have hdiv1 : n1 = q * (n1 / q) + n1 % q := (Nat.div_add_mod n1 q).symm
      have hdiv2 : n2 = q * (n2 / q) + n2 % q := (Nat.div_add_mod n2 q).symm
      by_cases hz : n1 % q = 0
      · have hz2 : n2 % q = 0 := by omega
        have h1 : n1 = q * (k + 1) := by
          have hd1 : q ∣ n1 := Nat.dvd_of_mod_eq_zero hz
          obtain ⟨t, rfl⟩ := hd1
          have ht1 : k < t := by nlinarith
          have ht2 : t ≤ k + 1 := by nlinarith
          have : t = k + 1 := by omega
          rw [this]
        have h2 : n2 = q * (k + 1) := by
          have hd2 : q ∣ n2 := Nat.dvd_of_mod_eq_zero hz2
          obtain ⟨t, rfl⟩ := hd2
          have ht1 : k < t := by nlinarith
          have ht2 : t ≤ k + 1 := by nlinarith
          have : t = k + 1 := by omega
          rw [this]
        omega
      · have hlt1 : n1 % q < q := Nat.mod_lt n1 (by omega)
        have hlt2 : n2 % q < q := Nat.mod_lt n2 (by omega)
        have hq1 : n1 / q = k := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : q * (n1 / q + 1) ≤ q * k := Nat.mul_le_mul_left q (by omega)
            nlinarith
          · have : q * (k + 1) ≤ q * (n1 / q) := Nat.mul_le_mul_left q (by omega)
            omega
        have hq2 : n2 / q = k := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : q * (n2 / q + 1) ≤ q * k := Nat.mul_le_mul_left q (by omega)
            nlinarith
          · have : q * (k + 1) ≤ q * (n2 / q) := Nat.mul_le_mul_left q (by omega)
            omega
        rw [hdiv1, hdiv2, hq1, hq2, hmod]
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · refine ⟨q * (k + 1), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          have hqmul : q * (k + 1) = q * k + q := by ring
          refine ⟨⟨by omega, le_rfl⟩, ?_⟩
          rw [dvd_eval_mod f hd q, Nat.mul_mod_right, ← hr0]
          exact hr.2
        · rw [Nat.mul_mod_right, hr0]
      · refine ⟨q * k + r, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          have hqmul : q * (k + 1) = q * k + q := by ring
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [dvd_eval_mod f hd q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]
          exact hr.2
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr.1]

private lemma countDiv_mono (f : ℤ[X]) {N1 N2 q : ℕ} (h : N1 ≤ N2) :
    countDiv f N1 q ≤ countDiv f N2 q := by
  unfold countDiv
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro n hn
  rw [Finset.mem_Icc] at hn ⊢
  exact ⟨hn.1, hn.2.trans h⟩

private lemma countDiv_bounds (f : ℤ[X]) (hd : f.natDegree = 2) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    (N / q) * numRoots f q ≤ countDiv f N q ∧
      countDiv f N q ≤ (N / q + 1) * numRoots f q := by
  constructor
  · rw [← countDiv_mul f hd hq (N / q)]
    exact countDiv_mono f (Nat.mul_div_le N q)
  · rw [← countDiv_mul f hd hq (N / q + 1)]
    refine countDiv_mono f ?_
    have := Nat.div_add_mod N q
    have := Nat.mod_lt N (by omega : 0 < q)
    have : q * (N / q + 1) = q * (N / q) + q := by ring
    omega

private lemma abs_countDiv_sub_le (f : ℤ[X]) (hd : f.natDegree = 2) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    |(countDiv f N q : ℝ) - (N : ℝ) / (q : ℝ) * (numRoots f q : ℝ)| ≤ (numRoots f q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := countDiv_bounds f hd hq N
  have hloR : ((N / q : ℕ) : ℝ) * (numRoots f q : ℝ) ≤ (countDiv f N q : ℝ) := by exact_mod_cast hlo
  have hhiR : (countDiv f N q : ℝ) ≤ (((N / q : ℕ) : ℝ) + 1) * (numRoots f q : ℝ) := by
    exact_mod_cast hhi
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hdiv_ge : (N : ℝ) / (q : ℝ) - 1 ≤ ((N / q : ℕ) : ℝ) := by
    have h1 : N < q * (N / q) + q := by
      have := Nat.div_add_mod N q
      have := Nat.mod_lt N (by omega : 0 < q)
      omega
    have h1r : (N : ℝ) ≤ (q : ℝ) * ((N / q : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast h1.le
    have h2 : (N : ℝ) / (q : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := (div_le_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hr_nn : (0 : ℝ) ≤ (numRoots f q : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

private lemma countDiv_le_real (f : ℤ[X]) (hd : f.natDegree = 2) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    (countDiv f N q : ℝ) ≤ ((N : ℝ) / (q : ℝ) + 1) * (numRoots f q : ℝ) := by
  have h := (countDiv_bounds f hd hq N).2
  have hR : (countDiv f N q : ℝ) ≤ (((N / q : ℕ) : ℝ) + 1) * (numRoots f q : ℝ) := by
    exact_mod_cast h
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hr_nn : (0 : ℝ) ≤ (numRoots f q : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma numRoots_prime_pow_le_two_of_good (f : ℤ[X]) (hd : f.natDegree = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ p ∣ (f.coeff 2).natAbs)
    (hpD : ¬ p ∣ ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs)
    {k : ℕ} (hk : 1 ≤ k) :
    numRoots f (p ^ k) ≤ 2 := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  set S : Finset ℕ := (Finset.range (p ^ k)).filter (fun r : ℕ => p ^ k ∣ (f.eval (r : ℤ)).natAbs)
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · obtain ⟨r1, hr1⟩ := hne
    have hr1_mem := Finset.mem_filter.mp hr1
    have hr1_lt : r1 < p ^ k := Finset.mem_range.mp hr1_mem.1
    have h2a_cop : Nat.Coprime (p ^ k) (2 * a.natAbs) := by
      refine Nat.Coprime.pow_left k ?_
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (hp.coprime_iff_not_dvd).mpr (by
          intro h; have := hp.two_le; have := Nat.le_of_dvd (by decide) h; omega)
      · exact (hp.coprime_iff_not_dvd).mpr hpa
    have huniq_diff : ∀ r u : ℕ, r < p ^ k → u < p ^ k →
        (p : ℤ) ^ k ∣ (2 * a * (r : ℤ) + b) - (2 * a * (u : ℤ) + b) → r = u := by
      intro r u hr hu hdvd
      have heq : (2 * a * (r : ℤ) + b) - (2 * a * (u : ℤ) + b) =
          2 * a * ((r : ℤ) - (u : ℤ)) := by ring
      rw [heq] at hdvd
      have hdvdN : p ^ k ∣ (2 * a.natAbs) * ((r : ℤ) - (u : ℤ)).natAbs := by
        have h1 : p ^ k ∣ (2 * a * ((r : ℤ) - (u : ℤ))).natAbs := by
          rw [← Int.natCast_dvd]
          simpa using hdvd
        simpa [Int.natAbs_mul, mul_assoc] using h1
      have hdvd_ru : p ^ k ∣ ((r : ℤ) - (u : ℤ)).natAbs :=
        h2a_cop.dvd_of_dvd_mul_left hdvdN
      by_contra hne_ru
      have hpos : 0 < ((r : ℤ) - (u : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
      have hle : p ^ k ≤ ((r : ℤ) - (u : ℤ)).natAbs := Nat.le_of_dvd hpos hdvd_ru
      omega
    have hsplit : ∀ r ∈ S, r = r1 ∨ (p : ℤ) ^ k ∣ (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b) := by
      intro r hr
      have hr_mem := Finset.mem_filter.mp hr
      have hr_lt : r < p ^ k := Finset.mem_range.mp hr_mem.1
      have hsq_r : (p : ℤ) ^ k ∣ (2 * a * (r : ℤ) + b) ^ 2 - Δ := by
        have h1 : (p : ℤ) ^ k ∣ 4 * a * f.eval (r : ℤ) :=
          dvd_mul_of_dvd_right (by simpa using Int.natCast_dvd.mpr hr_mem.2) (4 * a)
        have heq : 4 * a * f.eval (r : ℤ) = (2 * a * (r : ℤ) + b) ^ 2 - Δ := by
          rw [eval_eq_quad f hd]; dsimp [Δ]; ring
        rwa [heq] at h1
      have hsq_r1 : (p : ℤ) ^ k ∣ (2 * a * (r1 : ℤ) + b) ^ 2 - Δ := by
        have h1 : (p : ℤ) ^ k ∣ 4 * a * f.eval (r1 : ℤ) :=
          dvd_mul_of_dvd_right (by simpa using Int.natCast_dvd.mpr hr1_mem.2) (4 * a)
        have heq : 4 * a * f.eval (r1 : ℤ) = (2 * a * (r1 : ℤ) + b) ^ 2 - Δ := by
          rw [eval_eq_quad f hd]; dsimp [Δ]; ring
        rwa [heq] at h1
      have hprod : (p : ℤ) ^ k ∣
          ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
          ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by
        have h1 := dvd_sub hsq_r hsq_r1
        have heq : ((2 * a * (r : ℤ) + b) ^ 2 - Δ) - ((2 * a * (r1 : ℤ) + b) ^ 2 - Δ) =
            ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
            ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by ring
        rwa [heq] at h1
      have hnot_both : ¬ ((p : ℤ) ∣ (2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b) ∧
          (p : ℤ) ∣ (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by
        rintro ⟨hd1, hd2⟩
        have h2y : (p : ℤ) ∣ 2 * (2 * a * (r1 : ℤ) + b) := by
          have h1 := dvd_sub hd2 hd1
          have heq : ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) -
              ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) =
              2 * (2 * a * (r1 : ℤ) + b) := by ring
          rwa [heq] at h1
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hy1 : (p : ℤ) ∣ 2 * a * (r1 : ℤ) + b := by
          rcases hp_int.dvd_or_dvd h2y with h2 | hy
          · exfalso
            have := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp h2)
            have := hp.two_le; omega
          · exact hy
        have hsq1 : (p : ℤ) ∣ (2 * a * (r1 : ℤ) + b) ^ 2 := by
          rw [sq]; exact dvd_mul_of_dvd_left hy1 _
        have hp_pk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self (p : ℤ) (by omega)
        have hsq_p : (p : ℤ) ∣ (2 * a * (r1 : ℤ) + b) ^ 2 - Δ := hp_pk.trans hsq_r1
        have hD : (p : ℤ) ∣ Δ := by
          have h1 := dvd_sub hsq1 hsq_p
          have heq : (2 * a * (r1 : ℤ) + b) ^ 2 - ((2 * a * (r1 : ℤ) + b) ^ 2 - Δ) = Δ := by ring
          rwa [heq] at h1
        exact hpD (Int.natCast_dvd.mp hD)
      have hprodN : p ^ k ∣
          ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)).natAbs *
          ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)).natAbs := by
        have h1 : p ^ k ∣ (((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
            ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b))).natAbs := by
          rw [← Int.natCast_dvd]; simpa using hprod
        simpa [Int.natAbs_mul] using h1
      by_cases hd1 : (p : ℤ) ∣ (2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)
      · left
        have hnd2 : ¬ p ∣ ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)).natAbs := by
          intro h; exact hnot_both ⟨hd1, Int.natCast_dvd.mpr h⟩
        have hcop2 : Nat.Coprime (p ^ k) ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)).natAbs :=
          Nat.Coprime.pow_left k ((hp.coprime_iff_not_dvd).mpr hnd2)
        have hpk1 : p ^ k ∣ ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)).natAbs :=
          hcop2.dvd_of_dvd_mul_right hprodN
        exact huniq_diff r r1 hr_lt hr1_lt (by simpa using Int.natCast_dvd.mpr hpk1)
      · right
        have hnd1 : ¬ p ∣ ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)).natAbs := by
          intro h; exact hd1 (Int.natCast_dvd.mpr h)
        have hcop1 : Nat.Coprime (p ^ k) ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)).natAbs :=
          Nat.Coprime.pow_left k ((hp.coprime_iff_not_dvd).mpr hnd1)
        have hpk2 : p ^ k ∣ ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)).natAbs :=
          hcop1.dvd_of_dvd_mul_left hprodN
        simpa using Int.natCast_dvd.mpr hpk2
    set Splus := S.filter (fun r : ℕ => (p : ℤ) ^ k ∣ (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b))
    have hSplus_card : Splus.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      rw [Finset.mem_filter] at hu hv
      have hu_lt : u < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu.1).1
      have hv_lt : v < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hv.1).1
      have hdiff : (p : ℤ) ^ k ∣ (2 * a * (u : ℤ) + b) - (2 * a * (v : ℤ) + b) := by
        have h1 := dvd_sub hu.2 hv.2
        have heq : ((2 * a * (u : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) -
            ((2 * a * (v : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) =
            (2 * a * (u : ℤ) + b) - (2 * a * (v : ℤ) + b) := by ring
        rwa [heq] at h1
      exact huniq_diff u v hu_lt hv_lt hdiff
    have hsub : S ⊆ insert r1 Splus := by
      intro r hr
      rw [Finset.mem_insert]
      rcases hsplit r hr with rfl | hplus
      · left; rfl
      · right; exact Finset.mem_filter.mpr ⟨hr, hplus⟩
    calc S.card ≤ (insert r1 Splus).card := Finset.card_le_card hsub
      _ ≤ Splus.card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma numRoots_prime_eq_legendre (f : ℤ[X]) (hd : f.natDegree = 2)
    {p : ℕ} [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpa : ¬ p ∣ (f.coeff 2).natAbs) :
    (numRoots f p : ℤ) = legendreSym p ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0) + 1 := by
  have hp : p.Prime := hpF.out
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  rw [← legendreSym.card_sqrts (p := p) hp2 Δ]
  congr 1
  unfold numRoots
  have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
      exact Int.natCast_dvd.mp this
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h
    exact hpa (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
  have h2a_ne : ((2 * a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero h2_ne ha_ne
  have h4a_ne : ((4 * a : ℤ) : ZMod p) ≠ 0 := by
    have : (4 * a : ℤ) = 2 * (2 * a) := by ring
    rw [this, Int.cast_mul]
    exact mul_ne_zero h2_ne h2a_ne
  refine Finset.card_bij (fun r _ => ((2 * a * (r : ℤ) + b : ℤ) : ZMod p)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Set.mem_toFinset, Set.mem_ofPred_eq]
    have hfr0 : ((f.eval (r : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hr.2)
    have hident : 4 * a * f.eval (r : ℤ) = (2 * a * (r : ℤ) + b) ^ 2 - Δ := by
      rw [eval_eq_quad f hd]; dsimp [Δ]; ring
    have hcast : (((2 * a * (r : ℤ) + b) ^ 2 - Δ : ℤ) : ZMod p) = 0 := by
      rw [← hident, Int.cast_mul, hfr0, mul_zero]
    rw [Int.cast_sub, Int.cast_pow] at hcast
    exact sub_eq_zero.mp hcast
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hsub : ((2 * a : ℤ) : ZMod p) * ((r1 : ZMod p) - (r2 : ZMod p)) = 0 := by
      have h1 : (((2 * a * (r1 : ℤ) + b : ℤ) : ZMod p)) - (((2 * a * (r2 : ℤ) + b : ℤ) : ZMod p)) = 0 :=
        sub_eq_zero.mpr heq
      push_cast at h1 ⊢
      linear_combination h1
    have hcast_eq : (r1 : ZMod p) = (r2 : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2a_ne)
    have hv1 : ((r1 : ZMod p)).val = r1 := ZMod.val_natCast_of_lt hr1.1
    have hv2 : ((r2 : ZMod p)).val = r2 := ZMod.val_natCast_of_lt hr2.1
    rw [← hv1, ← hv2, hcast_eq]
  · intro y hy
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
    let x : ZMod p := (y - (b : ZMod p)) * (2 * (a : ZMod p))⁻¹
    have h2a_ne' : (2 : ZMod p) * (a : ZMod p) ≠ 0 := by simpa [Int.cast_mul] using h2a_ne
    have h2ax_eval : ((2 * a * (x.val : ℤ) + b : ℤ) : ZMod p) = y := by
      have hxval : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
      push_cast
      rw [hxval]
      dsimp [x]
      have hmul : (2 : ZMod p) * (a : ZMod p) * ((y - (b : ZMod p)) * (2 * (a : ZMod p))⁻¹) =
          y - (b : ZMod p) := by
        rw [mul_left_comm, mul_inv_cancel₀ h2a_ne', mul_one]
      rw [hmul, sub_add_cancel]
    refine ⟨x.val, ?_, h2ax_eval⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨x.val_lt, ?_⟩
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4af : ((4 * a : ℤ) : ZMod p) * ((f.eval (x.val : ℤ) : ℤ) : ZMod p) = 0 := by
      have hident : (4 * a : ℤ) * f.eval (x.val : ℤ) = (2 * a * (x.val : ℤ) + b) ^ 2 - Δ := by
        rw [eval_eq_quad f hd]; dsimp [Δ]; ring
      rw [← Int.cast_mul, hident, Int.cast_sub, Int.cast_pow, h2ax_eval, hy, sub_self]
    exact (mul_eq_zero.mp h4af).resolve_left h4a_ne

private lemma card_range_pow_mod_eq {p k m c : ℕ} (hp : 1 ≤ p) (hm : m ≤ k) :
    ((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = c)).card ≤ p ^ (k - m) := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have hsub : ((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = c)).image (fun r => r / p ^ m) ⊆
      Finset.range (p ^ (k - m)) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul hpm_pos, ← pow_add, show (k - m) + m = k by omega]
    exact hr.1
  have hinj : Set.InjOn (fun r : ℕ => r / p ^ m)
      ↑((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = c)) := by
    intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr1 hr2
    have h1 := Nat.div_add_mod r1 (p ^ m)
    have h2 := Nat.div_add_mod r2 (p ^ m)
    rw [hr1.2] at h1
    rw [hr2.2] at h2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  calc ((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = c)).card
      = (((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = c)).image (fun r => r / p ^ m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (p ^ (k - m))).card := Finset.card_le_card hsub
    _ = p ^ (k - m) := Finset.card_range _

private lemma numRoots_prime_pow_bounded (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {p : ℕ} (hp : p.Prime) :
    ∃ Cp : ℕ, ∀ k : ℕ, 1 ≤ k → numRoots f (p ^ k) ≤ Cp := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  have hD_ne : Δ ≠ 0 := disc_ne_zero f hd hf
  have ha_ne : a ≠ 0 := coeff_two_ne_zero f hd
  set v : ℕ := Δ.natAbs.factorization p
  set w : ℕ := (2 * a.natAbs).factorization p
  refine ⟨2 * p ^ (v + 2 + w), fun k hk => ?_⟩
  by_cases hsmall : k ≤ v + 2 + w
  · unfold numRoots
    calc ((Finset.range (p ^ k)).filter (fun r : ℕ => p ^ k ∣ (f.eval (r : ℤ)).natAbs)).card
        ≤ (Finset.range (p ^ k)).card := Finset.card_filter_le _ _
      _ = p ^ k := Finset.card_range _
      _ ≤ p ^ (v + 2 + w) := Nat.pow_le_pow_right hp.pos hsmall
      _ ≤ 2 * p ^ (v + 2 + w) := by omega
  · have hk_big : v + 3 + w ≤ k := by omega
    set S : Finset ℕ := (Finset.range (p ^ k)).filter (fun r : ℕ => p ^ k ∣ (f.eval (r : ℤ)).natAbs)
    change S.card ≤ 2 * p ^ (v + 2 + w)
    by_cases hne : S.Nonempty
    · obtain ⟨r1, hr1⟩ := hne
      have hr1_mem := Finset.mem_filter.mp hr1
      set m : ℕ := k - (v + 1 + w)
      have hm_le : m ≤ k := by omega
      have hkm : k - m = v + 1 + w := by omega
      have hdiff_mod : ∀ u1 u2 : ℕ,
          (p : ℤ) ^ (k - (v + 1)) ∣ (2 * a * (u1 : ℤ) + b) - (2 * a * (u2 : ℤ) + b) →
          u1 % p ^ m = u2 % p ^ m := by
        intro u1 u2 hdvd
        have heq : (2 * a * (u1 : ℤ) + b) - (2 * a * (u2 : ℤ) + b) =
            2 * a * ((u1 : ℤ) - (u2 : ℤ)) := by ring
        rw [heq] at hdvd
        have hdvdN : p ^ (k - (v + 1)) ∣ (2 * a.natAbs) * ((u1 : ℤ) - (u2 : ℤ)).natAbs := by
          have h1 : p ^ (k - (v + 1)) ∣ (2 * a * ((u1 : ℤ) - (u2 : ℤ))).natAbs := by
            rw [← Int.natCast_dvd]; simpa using hdvd
          simpa [Int.natAbs_mul, mul_assoc] using h1
        have hpm_dvd : p ^ m ∣ ((u1 : ℤ) - (u2 : ℤ)).natAbs := by
          by_cases h0 : ((u1 : ℤ) - (u2 : ℤ)).natAbs = 0
          · simp [h0]
          · rw [hp.pow_dvd_iff_le_factorization h0]
            have h2a_ne : 2 * a.natAbs ≠ 0 := by
              have := Int.natAbs_pos.mpr ha_ne; omega
            have hprod_ne : (2 * a.natAbs) * ((u1 : ℤ) - (u2 : ℤ)).natAbs ≠ 0 :=
              mul_ne_zero h2a_ne h0
            have hle := (hp.pow_dvd_iff_le_factorization hprod_ne).mp hdvdN
            rw [Nat.factorization_mul h2a_ne h0, Finsupp.add_apply] at hle
            change k - (v + 1) ≤ w + (((u1 : ℤ) - (u2 : ℤ)).natAbs).factorization p at hle
            omega
        have hz : ((p ^ m : ℕ) : ℤ) ∣ (u1 : ℤ) - (u2 : ℤ) := Int.natCast_dvd.mpr hpm_dvd
        have hmodZ : (u1 : ℤ) % (p ^ m : ℤ) = (u2 : ℤ) % (p ^ m : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hz)
        exact_mod_cast hmodZ
      set Sminus := S.filter (fun r : ℕ =>
        (p : ℤ) ^ (k - (v + 1)) ∣ (2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b))
      set Splus := S.filter (fun r : ℕ =>
        (p : ℤ) ^ (k - (v + 1)) ∣ (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b))
      have hsub : S ⊆ Sminus ∪ Splus := by
        intro r hr
        rw [Finset.mem_union]
        have hr_mem := Finset.mem_filter.mp hr
        have hsq_r : (p : ℤ) ^ k ∣ (2 * a * (r : ℤ) + b) ^ 2 - Δ := by
          have h1 : (p : ℤ) ^ k ∣ 4 * a * f.eval (r : ℤ) :=
            dvd_mul_of_dvd_right (by simpa using Int.natCast_dvd.mpr hr_mem.2) (4 * a)
          have heq : 4 * a * f.eval (r : ℤ) = (2 * a * (r : ℤ) + b) ^ 2 - Δ := by
            rw [eval_eq_quad f hd]; dsimp [Δ]; ring
          rwa [heq] at h1
        have hsq_r1 : (p : ℤ) ^ k ∣ (2 * a * (r1 : ℤ) + b) ^ 2 - Δ := by
          have h1 : (p : ℤ) ^ k ∣ 4 * a * f.eval (r1 : ℤ) :=
            dvd_mul_of_dvd_right (by simpa using Int.natCast_dvd.mpr hr1_mem.2) (4 * a)
          have heq : 4 * a * f.eval (r1 : ℤ) = (2 * a * (r1 : ℤ) + b) ^ 2 - Δ := by
            rw [eval_eq_quad f hd]; dsimp [Δ]; ring
          rwa [heq] at h1
        have hprod : (p : ℤ) ^ k ∣
            ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
            ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by
          have h1 := dvd_sub hsq_r hsq_r1
          have heq : ((2 * a * (r : ℤ) + b) ^ 2 - Δ) - ((2 * a * (r1 : ℤ) + b) ^ 2 - Δ) =
              ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
              ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by ring
          rwa [heq] at h1
        have hnot_both : ¬ ((p : ℤ) ^ (v + 2) ∣ (2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b) ∧
            (p : ℤ) ^ (v + 2) ∣ (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) := by
          rintro ⟨hd1, hd2⟩
          have h2y : (p : ℤ) ^ (v + 2) ∣ 2 * (2 * a * (r1 : ℤ) + b) := by
            have h1 := dvd_sub hd2 hd1
            have heq : ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) -
                ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) =
                2 * (2 * a * (r1 : ℤ) + b) := by ring
            rwa [heq] at h1
          have h4y2 : (p : ℤ) ^ (2 * (v + 2)) ∣ 4 * (2 * a * (r1 : ℤ) + b) ^ 2 := by
            have hsq := pow_dvd_pow_of_dvd h2y 2
            have h1 : ((p : ℤ) ^ (v + 2)) ^ 2 = (p : ℤ) ^ (2 * (v + 2)) := by rw [← pow_mul]; ring_nf
            have h2 : (2 * (2 * a * (r1 : ℤ) + b)) ^ 2 = 4 * (2 * a * (r1 : ℤ) + b) ^ 2 := by ring
            rwa [h1, h2] at hsq
          have hpow1 : (p : ℤ) ^ (v + 3) ∣ 4 * (2 * a * (r1 : ℤ) + b) ^ 2 :=
            (pow_dvd_pow (p : ℤ) (by omega : v + 3 ≤ 2 * (v + 2))).trans h4y2
          have hpow2 : (p : ℤ) ^ (v + 3) ∣ 4 * ((2 * a * (r1 : ℤ) + b) ^ 2 - Δ) :=
            (pow_dvd_pow (p : ℤ) (by omega : v + 3 ≤ k)).trans (dvd_mul_of_dvd_right hsq_r1 4)
          have h4D : (p : ℤ) ^ (v + 3) ∣ 4 * Δ := by
            have h1 := dvd_sub hpow1 hpow2
            have heq : 4 * (2 * a * (r1 : ℤ) + b) ^ 2 - 4 * ((2 * a * (r1 : ℤ) + b) ^ 2 - Δ) =
                4 * Δ := by ring
            rwa [heq] at h1
          have h4DN : p ^ (v + 3) ∣ 4 * Δ.natAbs := by
            have h1 : p ^ (v + 3) ∣ (4 * Δ).natAbs := by
              rw [← Int.natCast_dvd]; simpa using h4D
            simpa [Int.natAbs_mul] using h1
          have h4D_ne : 4 * Δ.natAbs ≠ 0 := by
            have := Int.natAbs_pos.mpr hD_ne; omega
          have hle := (hp.pow_dvd_iff_le_factorization h4D_ne).mp h4DN
          rw [Nat.factorization_mul (by decide) (Int.natAbs_ne_zero.mpr hD_ne), Finsupp.add_apply] at hle
          have h4f : (4 : ℕ).factorization p ≤ 2 := by
            have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
            rw [h4eq, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
            split_ifs <;> omega
          change v + 3 ≤ (4 : ℕ).factorization p + v at hle
          omega
        set A := ((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)).natAbs
        set B := ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)).natAbs
        by_cases hA0 : A = 0
        · left
          rw [Finset.mem_filter]
          refine ⟨hr, ?_⟩
          have hz : (2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b) = 0 := Int.natAbs_eq_zero.mp hA0
          rw [hz]; exact dvd_zero _
        · by_cases hB0 : B = 0
          · right
            rw [Finset.mem_filter]
            refine ⟨hr, ?_⟩
            have hz : (2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b) = 0 := Int.natAbs_eq_zero.mp hB0
            rw [hz]; exact dvd_zero _
          · have hprodN : p ^ k ∣ A * B := by
              have h1 : p ^ k ∣ (((2 * a * (r : ℤ) + b) - (2 * a * (r1 : ℤ) + b)) *
                  ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b))).natAbs := by
                rw [← Int.natCast_dvd]; simpa using hprod
              simpa [Int.natAbs_mul, A, B] using h1
            have hsum_v : k ≤ A.factorization p + B.factorization p := by
              have hle := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hA0 hB0)).mp hprodN
              rwa [Nat.factorization_mul hA0 hB0, Finsupp.add_apply] at hle
            have hmin : A.factorization p < v + 2 ∨ B.factorization p < v + 2 := by
              by_contra h
              push Not at h
              have hdA : p ^ (v + 2) ∣ A := (hp.pow_dvd_iff_le_factorization hA0).mpr h.1
              have hdB : p ^ (v + 2) ∣ B := (hp.pow_dvd_iff_le_factorization hB0).mpr h.2
              exact hnot_both ⟨by simpa [A] using Int.natCast_dvd.mpr hdA,
                by simpa [B] using Int.natCast_dvd.mpr hdB⟩
            rcases hmin with hAlt | hBlt
            · right
              rw [Finset.mem_filter]
              refine ⟨hr, ?_⟩
              have hBge : k - (v + 1) ≤ B.factorization p := by omega
              have hdB : p ^ (k - (v + 1)) ∣ B := (hp.pow_dvd_iff_le_factorization hB0).mpr hBge
              simpa [B] using Int.natCast_dvd.mpr hdB
            · left
              rw [Finset.mem_filter]
              refine ⟨hr, ?_⟩
              have hAge : k - (v + 1) ≤ A.factorization p := by omega
              have hdA : p ^ (k - (v + 1)) ∣ A := (hp.pow_dvd_iff_le_factorization hA0).mpr hAge
              simpa [A] using Int.natCast_dvd.mpr hdA
      have hSm_card : Sminus.card ≤ p ^ (v + 1 + w) := by
        have hsub1 : Sminus ⊆ (Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = r1 % p ^ m) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨(Finset.mem_filter.mp hr.1).1, hdiff_mod r r1 hr.2⟩
        calc Sminus.card
            ≤ ((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = r1 % p ^ m)).card :=
              Finset.card_le_card hsub1
          _ ≤ p ^ (k - m) := card_range_pow_mod_eq hp.one_le hm_le
          _ = p ^ (v + 1 + w) := by rw [hkm]
      have hSp_card : Splus.card ≤ p ^ (v + 1 + w) := by
        by_cases hne_p : Splus.Nonempty
        · obtain ⟨r0, hr0⟩ := hne_p
          have hr0_mem := Finset.mem_filter.mp hr0
          have hsub1 : Splus ⊆ (Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = r0 % p ^ m) := by
            intro r hr
            rw [Finset.mem_filter] at hr ⊢
            refine ⟨(Finset.mem_filter.mp hr.1).1, hdiff_mod r r0 ?_⟩
            have h1 := dvd_sub hr.2 hr0_mem.2
            have heq : ((2 * a * (r : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) -
                ((2 * a * (r0 : ℤ) + b) + (2 * a * (r1 : ℤ) + b)) =
                (2 * a * (r : ℤ) + b) - (2 * a * (r0 : ℤ) + b) := by ring
            rwa [heq] at h1
          calc Splus.card
              ≤ ((Finset.range (p ^ k)).filter (fun r : ℕ => r % p ^ m = r0 % p ^ m)).card :=
                Finset.card_le_card hsub1
            _ ≤ p ^ (k - m) := card_range_pow_mod_eq hp.one_le hm_le
            _ = p ^ (v + 1 + w) := by rw [hkm]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_p, Finset.card_empty]
          exact Nat.zero_le _
      calc S.card ≤ (Sminus ∪ Splus).card := Finset.card_le_card hsub
        _ ≤ Sminus.card + Splus.card := Finset.card_union_le _ _
        _ ≤ p ^ (v + 1 + w) + p ^ (v + 1 + w) := Nat.add_le_add hSm_card hSp_card
        _ = 2 * p ^ (v + 1 + w) := by ring
        _ ≤ 2 * p ^ (v + 2 + w) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _

private lemma factorization_prodValues_eq_sum_countDiv (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {N p : ℕ} (hp : p.Prime) :
    (prodValues f N).factorization p =
      ∑ k ∈ Finset.Icc 1
        (Nat.log p (((f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs) * N ^ 2)),
        countDiv f N (p ^ k) := by
  set M : ℕ := (f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs
  rw [factorization_prodValues f hd hf]
  have hlayer : ∀ n ∈ Finset.Icc 1 N,
      ((f.eval (n : ℤ)).natAbs).factorization p =
        ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)),
          if p ^ k ∣ (f.eval (n : ℤ)).natAbs then 1 else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hne := eval_natAbs_ne_zero f hd hf n
    refine factorization_eq_sum_dvd hne hp ?_
    have hle1 : p ^ (((f.eval (n : ℤ)).natAbs).factorization p) ≤ (f.eval (n : ℤ)).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ p)
    have hle2 : (f.eval (n : ℤ)).natAbs ≤ M * N ^ 2 :=
      (eval_natAbs_le_mul_sq f hd hn.1).trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn.2 2))
    exact Nat.le_log_of_pow_le hp.one_lt (hle1.trans hle2)
  rw [Finset.sum_congr rfl hlayer, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  rfl

private lemma sum_bad_primes_factorization_le (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ (primesUpTo N).filter
          (fun p => p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
        ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) ≤ C * (N : ℝ) := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  set Q : ℕ := 2 * a.natAbs * Δ.natAbs
  set M : ℕ := a.natAbs + b.natAbs + c.natAbs
  have hQ_ne : Q ≠ 0 := by
    have ha := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd)
    have hD := Int.natAbs_pos.mpr (disc_ne_zero f hd hf)
    positivity
  have hM_pos : 1 ≤ M := by
    have ha := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd); omega
  -- For each prime p ∈ Q.primeFactors, bound factorization p * log p ≤ C_p * N
  have hsingle : ∀ p ∈ Q.primeFactors, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ N : ℕ, 1 ≤ N →
      ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) ≤ Cp * (N : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨Cp, hCp⟩ := numRoots_prime_pow_bounded f hd hf hp
    set K0 : ℝ := Real.log (M : ℝ) + 2
    have hK0_nn : 0 ≤ K0 := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos); linarith
    refine ⟨(Cp : ℝ) * (Real.log (p : ℝ) + K0), by positivity, fun N hN => ?_⟩
    rw [factorization_prodValues_eq_sum_countDiv f hd hf hp]
    push_cast
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hsum_le : ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ) ≤
        (Cp : ℝ) * ((N : ℝ) + (Nat.log p (M * N ^ 2) : ℝ)) := by
      calc ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)),
              ((N : ℝ) / ((p : ℝ) ^ k) + 1) * (Cp : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            have h1 := countDiv_le_real f hd (Nat.one_le_pow k p hp.pos) N
            have h2 : (numRoots f (p ^ k) : ℝ) ≤ (Cp : ℝ) := by exact_mod_cast hCp k hk.1
            have hpow : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ k := by push_cast; rfl
            rw [hpow] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (Cp : ℝ) * ((N : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), ((p : ℝ) ^ k)⁻¹) +
              (Nat.log p (M * N ^ 2) : ℝ)) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul, mul_one, mul_comm]
            congr 2
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (Cp : ℝ) * ((N : ℝ) * 1 + (Nat.log p (M * N ^ 2) : ℝ)) := by
            gcongr
            have hinv_le : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
              rw [one_div]; exact inv_anti₀ zero_lt_two (by exact_mod_cast hp.two_le)
            calc ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), ((p : ℝ) ^ k)⁻¹
                ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), (1 / 2 : ℝ) ^ k := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [← inv_pow]
                  exact pow_le_pow_left₀ (by positivity) hinv_le k
              _ ≤ 1 := by
                  have hge : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 := by
                    intro K
                    induction K with
                    | zero => simp
                    | succ m ih =>
                      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1), (1 / 2 : ℝ) ^ k =
                          1 - (1 / 2 : ℝ) ^ (m + 1) := by
                        clear ih hIcc
                        induction (m + 1) with
                        | zero => simp
                        | succ t iht =>
                          have hI : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
                            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                          rw [hI, Finset.sum_insert (by simp), iht]; ring
                      rw [hsum_eq]
                      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
                      linarith
                  exact hge _
        _ = (Cp : ℝ) * ((N : ℝ) + (Nat.log p (M * N ^ 2) : ℝ)) := by ring
    have hlog_bound : (Nat.log p (M * N ^ 2) : ℝ) * Real.log (p : ℝ) ≤ K0 * (N : ℝ) := by
      have hpow_le : p ^ (Nat.log p (M * N ^ 2)) ≤ M * N ^ 2 :=
        Nat.pow_log_le_self p (by positivity)
      have hpow_r : (p : ℝ) ^ (Nat.log p (M * N ^ 2)) ≤ (M : ℝ) * (N : ℝ) ^ 2 := by
        exact_mod_cast hpow_le
      have hl := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow_r
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
      push_cast at hl
      have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) by positivity)
        linarith
      have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hM_le : Real.log (M : ℝ) ≤ Real.log (M : ℝ) * (N : ℝ) := le_mul_of_one_le_right hM_nn h1N
      dsimp [K0]
      linarith
    calc (∑ k ∈ Finset.Icc 1 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)
        ≤ (Cp : ℝ) * ((N : ℝ) + (Nat.log p (M * N ^ 2) : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le hlogp_nn
      _ = (Cp : ℝ) * ((N : ℝ) * Real.log (p : ℝ) + (Nat.log p (M * N ^ 2) : ℝ) * Real.log (p : ℝ)) := by
          ring
      _ ≤ (Cp : ℝ) * ((N : ℝ) * Real.log (p : ℝ) + K0 * (N : ℝ)) := by gcongr
      _ = (Cp : ℝ) * (Real.log (p : ℝ) + K0) * (N : ℝ) := by ring
  choose Cpf hCpf_nn hCpf using hsingle
  refine ⟨∑ p ∈ Q.primeFactors.attach, Cpf p.1 p.2,
    Finset.sum_nonneg (fun p _ => hCpf_nn p.1 p.2), fun N hN => ?_⟩
  have hsub : (primesUpTo N).filter (fun p => p ∣ Q) ⊆ Q.primeFactors := by
    intro p hp
    rw [Finset.mem_filter, primesUpTo, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, hQ_ne⟩
  calc ∑ p ∈ (primesUpTo N).filter (fun p => p ∣ Q),
          ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ Q.primeFactors, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = ∑ p ∈ Q.primeFactors.attach, ((prodValues f N).factorization p.1 : ℝ) * Real.log (p.1 : ℝ) := by
        rw [Finset.sum_attach Q.primeFactors
          (fun p => ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ))]
    _ ≤ ∑ p ∈ Q.primeFactors.attach, Cpf p.1 p.2 * (N : ℝ) := by
        refine Finset.sum_le_sum fun p _ => hCpf p.1 p.2 N hN
    _ = (∑ p ∈ Q.primeFactors.attach, Cpf p.1 p.2) * (N : ℝ) := by rw [Finset.sum_mul]

private lemma sum_good_primes_high_pow_le (f : ℤ[X]) (hd : f.natDegree = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ (primesUpTo N).filter
          (fun p => ¬ p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
        (∑ k ∈ Finset.Icc 2
          (Nat.log p (((f.coeff 2).natAbs + (f.coeff 1).natAbs + (f.coeff 0).natAbs) * N ^ 2)),
          (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ) ≤ C * (N : ℝ) := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  set Q : ℕ := 2 * a.natAbs * Δ.natAbs
  set M : ℕ := a.natAbs + b.natAbs + c.natAbs
  have hM_pos : 1 ≤ M := by
    have ha := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd); omega
  obtain ⟨Csq, hCsq_nn, hCsq⟩ := sum_primes_log_div_sq_bounded
  -- Constant for p ≤ sqrt(N) part and p > sqrt(N) part (including small N < M)
  set C1 : ℝ := 4 * Csq + 2 * (Real.log (M : ℝ) + 4) + 10 * Real.log 4 +
    2 * (M : ℝ) * Real.log ((M : ℝ) * (M : ℝ) ^ 2)
  have hC1_nn : 0 ≤ C1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    have : 0 ≤ Real.log ((M : ℝ) * (M : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C1, hC1_nn, fun N hN => ?_⟩
  set G := (primesUpTo N).filter (fun p => ¬ p ∣ Q)
  have hgood_two : ∀ p ∈ G, ∀ k : ℕ, 1 ≤ k → numRoots f (p ^ k) ≤ 2 := by
    intro p hp k hk
    rw [Finset.mem_filter, primesUpTo, Finset.mem_filter] at hp
    have hp_prime : p.Prime := hp.1.2
    have hnd : ¬ p ∣ 2 * a.natAbs * Δ.natAbs := hp.2
    have hp2 : p ≠ 2 := by
      intro h; subst h; exact hnd (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
    have hpa : ¬ p ∣ a.natAbs := fun h =>
      hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) Δ.natAbs)
    have hpD : ¬ p ∣ Δ.natAbs := fun h => hnd (dvd_mul_of_dvd_right h _)
    exact numRoots_prime_pow_le_two_of_good f hd hp_prime hp2 hpa hpD hk
  have hterm : ∀ p ∈ G,
      (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ) ≤
        4 * (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) +
        2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have h1 : ∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ) ≤
        2 * (N : ℝ) * (2 / (p : ℝ) ^ 2) +
        2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) := by
      calc ∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (((N : ℝ) / ((p : ℝ) ^ k) + 1) * 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            have hc := countDiv_le_real f hd (Nat.one_le_pow k p hp_prime.pos) N
            have h2 : (numRoots f (p ^ k) : ℝ) ≤ 2 := by exact_mod_cast hgood_two p hp k (by omega)
            have hpow : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ k := by push_cast; rfl
            rw [hpow] at hc
            exact hc.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 2 * (N : ℝ) * (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), ((p : ℝ) ^ k)⁻¹) +
            2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) := by
            have heq : ∀ k : ℕ, ((N : ℝ) / (p : ℝ) ^ k + 1) * 2 =
                2 * (N : ℝ) * ((p : ℝ) ^ k)⁻¹ + 2 := fun k => by ring
            simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ 2 * (N : ℝ) * (2 / (p : ℝ) ^ 2) +
            2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) := by
            gcongr
            exact sum_inv_pow_ge_two_le p (Nat.log p (M * N ^ 2)) hp_prime.two_le
    calc (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)
        ≤ (2 * (N : ℝ) * (2 / (p : ℝ) ^ 2) +
            2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlogp_nn
      _ = 4 * (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) +
          2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) := by ring
  have hpart1 : ∑ p ∈ G, 4 * (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤ 4 * Csq * (N : ℝ) := by
    rw [← Finset.mul_sum]
    have hsub : G ⊆ primesUpTo N := Finset.filter_subset _ _
    have hle : ∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ Csq :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
        have hp_prime := (Finset.mem_filter.mp hp).2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity))).trans
        (hCsq N)
    calc 4 * (N : ℝ) * ∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ) ^ 2
        ≤ 4 * (N : ℝ) * Csq := by gcongr
      _ = 4 * Csq * (N : ℝ) := by ring
  -- Now bound ∑ p ∈ G, 2 * card(Icc 2 (log p (M * N^2))) * log p
  have hpart2 : ∑ p ∈ G, 2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) ≤
      (2 * (Real.log (M : ℝ) + 4) + 10 * Real.log 4 +
        2 * (M : ℝ) * Real.log ((M : ℝ) * (M : ℝ) ^ 2)) * (N : ℝ) := by
    by_cases hNM : N < M
    · -- Small N < M: crude bound suffices
      have hcard_G : (G.card : ℝ) ≤ (M : ℝ) := by
        have h1 : G.card ≤ (Finset.Icc 1 N).card :=
          Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        have h2 : (Finset.Icc 1 N).card = N := by simp
        exact_mod_cast (show G.card ≤ M by omega)
      calc ∑ p ∈ G, 2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _p ∈ G, 2 * Real.log ((M : ℝ) * (M : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hcard_le : (Finset.Icc 2 (Nat.log p (M * N ^ 2))).card ≤ Nat.log p (M * N ^ 2) := by
              rw [Nat.card_Icc]; omega
            have hpow_le : (p : ℝ) ^ (Nat.log p (M * N ^ 2)) ≤ (M : ℝ) * (M : ℝ) ^ 2 := by
              have h1 : p ^ (Nat.log p (M * N ^ 2)) ≤ M * N ^ 2 :=
                Nat.pow_log_le_self p (by positivity)
              have h2 : M * N ^ 2 ≤ M * M ^ 2 :=
                Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) 2)
              exact_mod_cast h1.trans h2
            have hl := Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _) hpow_le
            rw [Real.log_pow] at hl
            have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
            have hcr : ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) ≤ (Nat.log p (M * N ^ 2) : ℝ) := by
              exact_mod_cast hcard_le
            nlinarith
        _ = (G.card : ℝ) * (2 * Real.log ((M : ℝ) * (M : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (2 * Real.log ((M : ℝ) * (M : ℝ) ^ 2)) := by
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            have hlog_nn : 0 ≤ Real.log ((M : ℝ) * (M : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
            exact mul_le_mul_of_nonneg_right hcard_G (by linarith)
        _ ≤ (2 * (M : ℝ) * Real.log ((M : ℝ) * (M : ℝ) ^ 2)) * (N : ℝ) := by
            have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            have hnn : 0 ≤ 2 * (M : ℝ) * Real.log ((M : ℝ) * (M : ℝ) ^ 2) := by
              have : 0 ≤ Real.log ((M : ℝ) * (M : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
              positivity
            nlinarith
        _ ≤ _ := by
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
            have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
    · -- Main case M ≤ N: split G into p ≤ Nat.sqrt N vs Nat.sqrt N < p
      have hMN : M ≤ N := by omega
      rw [← Finset.sum_filter_add_sum_filter_not G (· ≤ Nat.sqrt N)]
      have hsmall_p : ∑ p ∈ G.filter (· ≤ Nat.sqrt N),
            2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) ≤
          2 * (Real.log (M : ℝ) + 4) * (N : ℝ) := by
        have hcard_sq : ((G.filter (· ≤ Nat.sqrt N)).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have hsub : G.filter (· ≤ Nat.sqrt N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1).1
            exact Finset.mem_Icc.mpr ⟨h1, hp.2⟩
          have h1 : (G.filter (· ≤ Nat.sqrt N)).card ≤ Nat.sqrt N := by
            calc _ ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card hsub
              _ = Nat.sqrt N := by simp
          have h2 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le N
          exact (by exact_mod_cast h1 : ((G.filter (· ≤ Nat.sqrt N)).card : ℝ) ≤ _).trans h2
        have hlogMN : Real.log ((M : ℝ) * (N : ℝ) ^ 2) ≤
            Real.log (M : ℝ) + 4 * Real.sqrt (N : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          have hlog_sq : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
            have h1 := Real.log_le_rpow_div (Nat.cast_nonneg N) (show (0 : ℝ) < 1 / 2 by norm_num)
            rw [← Real.sqrt_eq_rpow] at h1
            linarith
          linarith
        calc ∑ p ∈ G.filter (· ≤ Nat.sqrt N),
                2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _p ∈ G.filter (· ≤ Nat.sqrt N), 2 * Real.log ((M : ℝ) * (N : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_prime := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              have hcard_le : (Finset.Icc 2 (Nat.log p (M * N ^ 2))).card ≤ Nat.log p (M * N ^ 2) := by
                rw [Nat.card_Icc]; omega
              have hpow_le : (p : ℝ) ^ (Nat.log p (M * N ^ 2)) ≤ (M : ℝ) * (N : ℝ) ^ 2 := by
                exact_mod_cast Nat.pow_log_le_self p (by positivity)
              have hl := Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _) hpow_le
              rw [Real.log_pow] at hl
              have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
              have hcr : ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) ≤ (Nat.log p (M * N ^ 2) : ℝ) := by
                exact_mod_cast hcard_le
              nlinarith
          _ = ((G.filter (· ≤ Nat.sqrt N)).card : ℝ) * (2 * Real.log ((M : ℝ) * (N : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.sqrt (N : ℝ) * (2 * (Real.log (M : ℝ) + 4 * Real.sqrt (N : ℝ))) := by
              have hlog_nn : 0 ≤ Real.log ((M : ℝ) * (N : ℝ) ^ 2) := Real.log_nonneg (by
                have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
                have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                nlinarith)
              exact mul_le_mul hcard_sq (by linarith) (by positivity) (Real.sqrt_nonneg _)
          _ = 2 * Real.log (M : ℝ) * Real.sqrt (N : ℝ) + 8 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
              ring
          _ = 2 * Real.log (M : ℝ) * Real.sqrt (N : ℝ) + 8 * (N : ℝ) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
          _ ≤ 2 * Real.log (M : ℝ) * (N : ℝ) + 8 * (N : ℝ) := by
              have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
                have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                rw [Real.sqrt_le_iff]
                exact ⟨by linarith, by nlinarith⟩
              have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
              nlinarith
          _ = 2 * (Real.log (M : ℝ) + 4) * (N : ℝ) := by ring
      have hbig_p : ∑ p ∈ G.filter (fun p => ¬ p ≤ Nat.sqrt N),
            2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) ≤
          10 * Real.log 4 * (N : ℝ) := by
        calc ∑ p ∈ G.filter (fun p => ¬ p ≤ Nat.sqrt N),
                2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ G.filter (fun p => ¬ p ≤ Nat.sqrt N), 10 * Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_filter] at hp
              have hp_prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2
              have hN_lt_p2 : N < p ^ 2 := by
                have h1 : Nat.sqrt N + 1 ≤ p := by omega
                calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
                  _ = (Nat.sqrt N + 1) ^ 2 := by ring
                  _ ≤ p ^ 2 := Nat.pow_le_pow_left h1 2
              have hlt6 : M * N ^ 2 < p ^ 6 := by
                calc M * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hMN
                  _ = N ^ 3 := by ring
                  _ < (p ^ 2) ^ 3 := Nat.pow_lt_pow_left hN_lt_p2 (by decide)
                  _ = p ^ 6 := by ring
              have hlog_lt : Nat.log p (M * N ^ 2) < 6 := Nat.log_lt_of_lt_pow (by positivity) hlt6
              have hcard_le : (Finset.Icc 2 (Nat.log p (M * N ^ 2))).card ≤ 5 := by
                rw [Nat.card_Icc]; omega
              have hcr : ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) ≤ 5 := by
                exact_mod_cast hcard_le
              have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
              nlinarith
          _ = 10 * ∑ p ∈ G.filter (fun p => ¬ p ≤ Nat.sqrt N), Real.log (p : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ 10 * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun p hp _ => ?_
              exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
          _ = 10 * Chebyshev.theta (N : ℝ) := by rw [theta_eq_sum_primesUpTo]
          _ ≤ 10 * (Real.log 4 * (N : ℝ)) := by
              gcongr; exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
          _ = 10 * Real.log 4 * (N : ℝ) := by ring
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hnn : 0 ≤ 2 * (M : ℝ) * Real.log ((M : ℝ) * (M : ℝ) ^ 2) * (N : ℝ) := by
        have : 0 ≤ Real.log ((M : ℝ) * (M : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
        positivity
      linarith
  calc ∑ p ∈ G,
          (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)
      ≤ ∑ p ∈ G, (4 * (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) +
          2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ G, 4 * (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) +
        ∑ p ∈ G, 2 * ((Finset.Icc 2 (Nat.log p (M * N ^ 2))).card : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_add_distrib
    _ ≤ C1 * (N : ℝ) := by dsimp [C1]; linarith

private lemma sum_small_primes_prod_approx (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) -
        (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)) -
        (N : ℝ) * (∑ p ∈ (primesUpTo N).filter
          (fun p => ¬ p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
          (jacobiSym ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0) p : ℝ) * Real.log (p : ℝ) / (p : ℝ))| ≤
        C * (N : ℝ) := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  set Q : ℕ := 2 * a.natAbs * Δ.natAbs
  set M : ℕ := a.natAbs + b.natAbs + c.natAbs
  have hQ_ne : Q ≠ 0 := by
    have ha := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd)
    have hD := Int.natAbs_pos.mpr (disc_ne_zero f hd hf)
    positivity
  have hM_pos : 1 ≤ M := by
    have ha := Int.natAbs_pos.mpr (coeff_two_ne_zero f hd); omega
  obtain ⟨Cbad, hCbad_nn, hCbad⟩ := sum_bad_primes_factorization_le f hd hf
  obtain ⟨Chigh, hChigh_nn, hChigh⟩ := sum_good_primes_high_pow_le f hd
  set Cq : ℝ := ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) / (p : ℝ)
  have hCq_nn : 0 ≤ Cq := Finset.sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      (Nat.cast_nonneg _)
  refine ⟨Cbad + Chigh + 2 * Real.log 4 + Cq, by positivity, fun N hN => ?_⟩
  set G := (primesUpTo N).filter (fun p => ¬ p ∣ Q)
  set B := (primesUpTo N).filter (fun p => p ∣ Q)
  -- Split ∑_{p ≤ N} e_p log p into B + G
  have hsplit_e : ∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) +
      ∑ p ∈ G, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∣ Q) _).symm
  -- Split G into k = 1 and k ≥ 2
  have hG_split : ∑ p ∈ G, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) +
      ∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime := (Finset.mem_filter.mp hp_mem.1).2
    have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem.1).1).2
    rw [factorization_prodValues_eq_sum_countDiv f hd hf hp_prime]
    have hlog_ge1 : 1 ≤ Nat.log p (M * N ^ 2) := by
      refine Nat.le_log_of_pow_le hp_prime.one_lt ?_
      rw [pow_one]
      have hN_le : N ≤ M * N ^ 2 := by
        have h1 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
        have h2 : N ^ 2 ≤ M * N ^ 2 := Nat.le_mul_of_pos_left _ hM_pos
        exact h1.trans h2
      exact hpN.trans hN_le
    have hIcc : Finset.Icc 1 (Nat.log p (M * N ^ 2)) =
        insert 1 (Finset.Icc 2 (Nat.log p (M * N ^ 2))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), pow_one]
    push_cast
    ring
  -- For p ∈ G, numRoots f p = 1 + jacobiSym Δ p and ≤ 2
  have hG_k1 : |∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) -
      (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))| ≤
      2 * Real.log 4 * (N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ G, ((countDiv f N p : ℝ) * Real.log (p : ℝ) -
            (N : ℝ) * ((1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))))|
        ≤ ∑ p ∈ G, |(countDiv f N p : ℝ) * Real.log (p : ℝ) -
            (N : ℝ) * ((1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ G, 2 * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hp_prime := (Finset.mem_filter.mp hp_mem.1).2
          have hnd : ¬ p ∣ 2 * a.natAbs * Δ.natAbs := hp_mem.2
          have hp2 : p ≠ 2 := by
            intro h; subst h; exact hnd (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
          have hpa : ¬ p ∣ a.natAbs := fun h =>
            hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) Δ.natAbs)
          have : Fact p.Prime := ⟨hp_prime⟩
          have hrootsZ : (numRoots f p : ℤ) = jacobiSym Δ p + 1 := by
            rw [← jacobiSym.legendreSym.to_jacobiSym p Δ]
            exact numRoots_prime_eq_legendre f hd hp2 hpa
          have hrootsR : (numRoots f p : ℝ) = 1 + (jacobiSym Δ p : ℝ) := by
            have : ((numRoots f p : ℤ) : ℝ) = ((jacobiSym Δ p + 1 : ℤ) : ℝ) := by exact_mod_cast hrootsZ
            push_cast at this
            linarith
          have hroots_le2 : (numRoots f p : ℝ) ≤ 2 := by
            rw [hrootsR]
            have htri := jacobiSym.trichotomy Δ p
            rcases htri with h | h | h
            · simp [h]
            · simp [h]; norm_num
            · simp [h]
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          have heq : (countDiv f N p : ℝ) * Real.log (p : ℝ) -
              (N : ℝ) * ((1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) =
              ((countDiv f N p : ℝ) - (N : ℝ) / (p : ℝ) * (numRoots f p : ℝ)) * Real.log (p : ℝ) := by
            rw [hrootsR]; ring
          rw [heq, abs_mul, abs_of_nonneg hlogp_nn]
          calc |(countDiv f N p : ℝ) - (N : ℝ) / (p : ℝ) * (numRoots f p : ℝ)| * Real.log (p : ℝ)
              ≤ (numRoots f p : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right (abs_countDiv_sub_le f hd hp_prime.one_le N) hlogp_nn
            _ ≤ 2 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hroots_le2 hlogp_nn
      _ = 2 * ∑ p ∈ G, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = 2 * Chebyshev.theta (N : ℝ) := by rw [theta_eq_sum_primesUpTo]
      _ ≤ 2 * (Real.log 4 * (N : ℝ)) := by
          gcongr; exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
      _ = 2 * Real.log 4 * (N : ℝ) := by ring
  -- Compare ∑_{p ∈ G} log p / p vs ∑_{p ≤ N} log p / p
  have hG_vs_all : ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) =
      ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) + ∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∣ Q) _).symm
  have hB_logdiv_nn : 0 ≤ ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
      (Nat.cast_nonneg _)
  have hB_logdiv_le : ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) ≤ Cq := by
    have hsub : B ⊆ Q.primeFactors := by
      intro p hp
      rw [Finset.mem_filter, primesUpTo, Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, hQ_ne⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      (Nat.cast_nonneg _)
  have hB_e_nn : 0 ≤ ∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
  have hhigh_nn : 0 ≤ ∑ p ∈ G,
      (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
  have hsplit_main : (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) =
      (N : ℝ) * ∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ) +
      (N : ℝ) * ∑ p ∈ G, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by ring
  have hG_vs_all_mul : (N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) =
      (N : ℝ) * ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) +
      (N : ℝ) * ∑ p ∈ G, Real.log (p : ℝ) / (p : ℝ) := by
    rw [hG_vs_all, mul_add]
  have hrew : ∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) -
      (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)) -
      (N : ℝ) * (∑ p ∈ G, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) =
      (∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)) +
      (∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) -
        (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) -
      (N : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ)) := by
    linarith [hsplit_e, hG_split, hG_vs_all_mul, hsplit_main]
  change |∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) -
      (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)) -
      (N : ℝ) * (∑ p ∈ G, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ))| ≤ _
  rw [hrew]
  have h1 : |∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)| ≤ Cbad * (N : ℝ) := by
    rw [abs_of_nonneg hB_e_nn]; exact hCbad N hN
  have h2 : |∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)| ≤
      Chigh * (N : ℝ) := by
    rw [abs_of_nonneg hhigh_nn]; exact hChigh N hN
  have h4 : |(N : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ))| ≤ Cq * (N : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_logdiv_nn)]
    calc (N : ℝ) * ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) ≤ (N : ℝ) * Cq :=
          mul_le_mul_of_nonneg_left hB_logdiv_le (Nat.cast_nonneg _)
      _ = Cq * (N : ℝ) := mul_comm _ _
  calc _ ≤ |((∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)) +
              (∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ))) +
              (∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) -
                (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)))| +
            |(N : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ))| := abs_sub _ _
    _ ≤ |(∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)) +
            (∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ))| +
          |∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) -
            (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))| +
          |(N : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |∑ p ∈ B, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)| +
          |∑ p ∈ G, (∑ k ∈ Finset.Icc 2 (Nat.log p (M * N ^ 2)), (countDiv f N (p ^ k) : ℝ)) * Real.log (p : ℝ)| +
          |∑ p ∈ G, (countDiv f N p : ℝ) * Real.log (p : ℝ) -
            (N : ℝ) * ∑ p ∈ G, (1 + (jacobiSym Δ p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))| +
          |(N : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (Cbad + Chigh + 2 * Real.log 4 + Cq) * (N : ℝ) := by linarith

/-! ### Section 5: Quadratic Dirichlet character and L-function Mertens bound -/

private lemma nat_exists_squarefree_mul_sq (d : ℕ) (hd : 0 < d) :
    ∃ r m : ℕ, Squarefree r ∧ 0 < r ∧ 0 < m ∧ d = r * m ^ 2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hsf : Squarefree d
    · exact ⟨d, 1, hsf, hd, Nat.one_pos, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hpp⟩ := hsf
      obtain ⟨d', hd'⟩ := hpp
      have hd'_pos : 0 < d' := by
        by_contra h0
        have : d' = 0 := by omega
        subst this; simp at hd'; omega
      have hd'_lt : d' < d := by
        have hp2 : 2 ≤ p := hp.two_le
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨r, m, hsf_r, hr_pos, hm_pos, heq⟩ := ih d' hd'_lt hd'_pos
      refine ⟨r, p * m, hsf_r, hr_pos, Nat.mul_pos hp.pos hm_pos, ?_⟩
      rw [hd', heq]; ring

private lemma strip_prime_factor (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    ∃ e B : ℕ, 0 < B ∧ Nat.Coprime p B ∧ n = p ^ e * B := by
  set e := n.factorization p
  set B := n / p ^ e
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have heq : p ^ e * B = n := Nat.mul_div_cancel' hdvd
  have hB_pos : 0 < B := by
    have hB0 : B ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heq; omega
    exact Nat.pos_of_ne_zero hB0
  have hnd : ¬ p ∣ B := by
    intro h
    have hd1 : p ^ (e + 1) ∣ n := by
      rw [← heq, pow_succ]
      exact mul_dvd_mul_left (p ^ e) h
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd1
    omega
  exact ⟨e, B, hB_pos, hp.coprime_iff_not_dvd.mpr hnd, heq.symm⟩

private def quadCharUnitHom (Δ : ℤ) (hD : Δ ≠ 0) : (ZMod (4 * Δ.natAbs))ˣ →* ℂˣ where
  toFun u :=
    have hq_ne : 4 * Δ.natAbs ≠ 0 := by
      have := Int.natAbs_pos.mpr hD; omega
    have hcop : Nat.Coprime u.val.val (4 * Δ.natAbs) := by
      have hu : IsUnit ((u.val.val : ℕ) : ZMod (4 * Δ.natAbs)) := by
        have : NeZero (4 * Δ.natAbs) := ⟨hq_ne⟩
        simp
      exact (ZMod.isUnit_iff_coprime u.val.val (4 * Δ.natAbs)).mp hu
    have hgcd : Δ.gcd u.val.val = 1 := by
      have h1 : Nat.Coprime u.val.val Δ.natAbs := hcop.coprime_dvd_right (dvd_mul_left _ 4)
      rw [Int.gcd, Int.natAbs_natCast, h1.symm.gcd_eq_one]
    Units.mk0 (jacobiSym Δ u.val.val : ℂ) (Int.cast_ne_zero.mpr (jacobiSym.ne_zero hgcd))
  map_one' := by
    ext
    have hq_gt : 1 < 4 * Δ.natAbs := by
      have := Int.natAbs_pos.mpr hD; omega
    have : Fact (1 < 4 * Δ.natAbs) := ⟨hq_gt⟩
    simp only [Units.val_one, Units.val_mk0]
    change (jacobiSym Δ (1 : ZMod (4 * Δ.natAbs)).val : ℂ) = 1
    rw [ZMod.val_one, jacobiSym.one_right]
    simp
  map_mul' u v := by
    ext
    have hq_ne : 4 * Δ.natAbs ≠ 0 := by
      have := Int.natAbs_pos.mpr hD; omega
    have : NeZero (4 * Δ.natAbs) := ⟨hq_ne⟩
    have hcop_u : Nat.Coprime u.val.val (4 * Δ.natAbs) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    have hcop_v : Nat.Coprime v.val.val (4 * Δ.natAbs) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    have hodd_u : Odd u.val.val := Nat.odd_iff.mpr (by
      have h2 := (hcop_u.coprime_dvd_right (show 2 ∣ 4 * Δ.natAbs from ⟨2 * Δ.natAbs, by ring⟩)).symm
      rw [Nat.prime_two.coprime_iff_not_dvd] at h2
      omega)
    have hodd_v : Odd v.val.val := Nat.odd_iff.mpr (by
      have h2 := (hcop_v.coprime_dvd_right (show 2 ∣ 4 * Δ.natAbs from ⟨2 * Δ.natAbs, by ring⟩)).symm
      rw [Nat.prime_two.coprime_iff_not_dvd] at h2
      omega)
    have hu_ne : u.val.val ≠ 0 := by
      intro h; rw [h] at hodd_u; exact Nat.not_odd_zero hodd_u
    have hv_ne : v.val.val ≠ 0 := by
      intro h; rw [h] at hodd_v; exact Nat.not_odd_zero hodd_v
    have hval_mul : (u.val * v.val).val = (u.val.val * v.val.val) % (4 * Δ.natAbs) :=
      ZMod.val_mul u.val v.val
    simp only [Units.val_mul, Units.val_mk0]
    rw [hval_mul, ← jacobiSym.mod_right Δ (hodd_u.mul hodd_v),
      jacobiSym.mul_right' Δ hu_ne hv_ne, Int.cast_mul]

private def quadChar (Δ : ℤ) (hD : Δ ≠ 0) : DirichletCharacter ℂ (4 * Δ.natAbs) :=
  MulChar.ofUnitHom (quadCharUnitHom Δ hD)

private lemma quadChar_apply_nat (Δ : ℤ) (hD : Δ ≠ 0) {n : ℕ}
    (hcop : Nat.Coprime n (4 * Δ.natAbs)) :
    quadChar Δ hD (n : ZMod (4 * Δ.natAbs)) = (jacobiSym Δ n : ℂ) := by
  have hq_ne : 4 * Δ.natAbs ≠ 0 := by have := Int.natAbs_pos.mpr hD; omega
  have : NeZero (4 * Δ.natAbs) := ⟨hq_ne⟩
  have hu : IsUnit (n : ZMod (4 * Δ.natAbs)) := (ZMod.isUnit_iff_coprime n (4 * Δ.natAbs)).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  unfold quadChar
  rw [MulChar.ofUnitHom_coe]
  dsimp [quadCharUnitHom]
  have hval : u.val.val = n % (4 * Δ.natAbs) := by
    rw [hu_eq, ZMod.val_natCast]
  have hodd : Odd n := Nat.odd_iff.mpr (by
    have h2 := (hcop.coprime_dvd_right (show 2 ∣ 4 * Δ.natAbs from ⟨2 * Δ.natAbs, by ring⟩)).symm
    rw [Nat.prime_two.coprime_iff_not_dvd] at h2
    omega)
  rw [hval, ← jacobiSym.mod_right Δ hodd]

private lemma quadChar_apply_noncoprime (Δ : ℤ) (hD : Δ ≠ 0) {n : ℕ}
    (hncop : ¬ Nat.Coprime n (4 * Δ.natAbs)) :
    quadChar Δ hD (n : ZMod (4 * Δ.natAbs)) = 0 := by
  have hnu : ¬ IsUnit (n : ZMod (4 * Δ.natAbs)) := by
    rwa [ZMod.isUnit_iff_coprime]
  exact MulChar.map_nonunit _ hnu

private lemma quadChar_ne_one (Δ : ℤ) (hnsq : ∀ t : ℤ, t ^ 2 ≠ Δ) :
    quadChar Δ (fun h => hnsq 0 (by simpa using h.symm)) ≠ 1 := by
  have hD : Δ ≠ 0 := fun h => hnsq 0 (by simpa using h.symm)
  intro h1
  -- It suffices to find n coprime to 4 * Δ.natAbs with jacobiSym Δ n = -1
  suffices hex : ∃ n : ℕ, Nat.Coprime n (4 * Δ.natAbs) ∧ jacobiSym Δ n = -1 by
    obtain ⟨n, hcop, hneg⟩ := hex
    have hval1 : quadChar Δ hD (n : ZMod (4 * Δ.natAbs)) = -1 := by
      rw [quadChar_apply_nat Δ hD hcop, hneg]; simp
    have hval2 : quadChar Δ hD (n : ZMod (4 * Δ.natAbs)) = 1 := by
      rw [h1, MulChar.one_apply ((ZMod.isUnit_iff_coprime n _).mpr hcop)]
    rw [hval1] at hval2
    norm_num at hval2
  -- Factor Δ.natAbs = r * m^2 with Squarefree r
  have hD_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hD
  obtain ⟨r, m, hsf_r, hr_pos, hm_pos, hD_fac⟩ := nat_exists_squarefree_mul_sq Δ.natAbs hD_pos
  set s : ℤ := if 0 < Δ then (r : ℤ) else -(r : ℤ)
  have hDelta_eq : Δ = s * (m : ℤ) ^ 2 := by
    by_cases hpos : 0 < Δ
    · simp only [s, hpos, ↓reduceIte]
      have : Δ = (Δ.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
      rw [this, hD_fac]; push_cast; ring
    · simp only [s, hpos, ↓reduceIte]
      have hneg : Δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD
      have : -Δ = (Δ.natAbs : ℤ) := by omega
      have h2 : Δ = -(Δ.natAbs : ℤ) := by omega
      rw [h2, hD_fac]; push_cast; ring
  have hs_ne1 : s ≠ 1 := by
    intro hs1
    rw [hs1, one_mul] at hDelta_eq
    exact hnsq (m : ℤ) hDelta_eq.symm
  have hreduce : ∀ n : ℕ, Nat.Coprime n (4 * Δ.natAbs) → jacobiSym Δ n = jacobiSym s n := by
    intro n hcop
    rw [hDelta_eq, jacobiSym.mul_left]
    have hcop_m : Nat.Coprime n m := by
      have hm_dvd : m ∣ Δ.natAbs := by
        rw [hD_fac]; exact dvd_mul_of_dvd_right (dvd_pow_self m (by decide)) r
      exact hcop.coprime_dvd_right (hm_dvd.trans (dvd_mul_left _ 4))
    have hgcd_m : ((m : ℤ)).gcd n = 1 := by
      rw [Int.gcd]; simpa using hcop_m.symm.gcd_eq_one
    rw [jacobiSym.sq_one' hgcd_m, mul_one]
  -- Strip 2 from Δ.natAbs: Δ.natAbs = 2^e2 * B2 with Odd B2
  obtain ⟨e2, B2, hB2_pos, hcop2B2, hD_2⟩ := strip_prime_factor Δ.natAbs 2 hD_pos Nat.prime_two
  by_cases hodd_p : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ r
  · -- Case A: r has an odd prime factor p
    obtain ⟨p, hp, hp2, hpr⟩ := hodd_p
    have hp_odd : Odd p := Nat.odd_iff.mpr (by
      have := hp.eq_two_or_odd; omega)
    -- Strip p from B2: B2 = p^ep * B with Coprime p B and Coprime 2 B
    obtain ⟨ep, B, hB_pos, hcop_pB, hB2_p⟩ := strip_prime_factor B2 p hB2_pos hp
    have hcop_2B : Nat.Coprime 2 B :=
      hcop2B2.coprime_dvd_right (hB2_p ▸ dvd_mul_left B (p ^ ep))
    have hcop_8B : Nat.Coprime 8 B := by
      have : (8 : ℕ) = 2 ^ 3 := by decide
      rw [this]; exact hcop_2B.pow_left 3
    have hcop_8p : Nat.Coprime 8 p := by
      have : (8 : ℕ) = 2 ^ 3 := by decide
      rw [this]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h; have := hp.eq_two_or_odd; omega)).pow_left 3
    -- Pick nonsquare u0 mod p
    have : Fact p.Prime := ⟨hp⟩
    have hringChar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare hringChar
    have hu_leg : legendreSym p (u.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu_nsq
    have hu_ne0 : u.val ≠ 0 := by
      intro h0
      simp [h0] at hu_leg
    -- Solve CRT: n ≡ 1 (mod 8), n ≡ u.val (mod p), n ≡ 1 (mod B)
    let c1 := Nat.chineseRemainder hcop_8p 1 u.val
    have hcop_8p_B : Nat.Coprime (8 * p) B := hcop_8B.mul_left hcop_pB
    let c2 := Nat.chineseRemainder hcop_8p_B c1.val 1
    set n : ℕ := c2.val
    have hn_8 : n ≡ 1 [MOD 8] := by
      have h1 : n ≡ c1.val [MOD 8 * p] := c2.property.1
      have h2 : n ≡ c1.val [MOD 8] := Nat.ModEq.of_mul_right p h1
      exact h2.trans c1.property.1
    have hn_p : n ≡ u.val [MOD p] := by
      have h1 : n ≡ c1.val [MOD 8 * p] := c2.property.1
      have h2 : n ≡ c1.val [MOD p] := Nat.ModEq.of_mul_left 8 h1
      exact h2.trans c1.property.2
    have hn_B : n ≡ 1 [MOD B] := c2.property.2
    have hn_mod8 : n % 8 = 1 := by
      change n % 8 = 1 % 8 at hn_8; omega
    have hn_mod4 : n % 4 = 1 := by omega
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hcop_n : Nat.Coprime n (4 * Δ.natAbs) := by
      rw [hD_2, hB2_p]
      have hcop_n2 : Nat.Coprime n 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      have hcop_np : Nat.Coprime n p := by
        refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => ?_)
        have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd h
        have hmodu : u.val % p = u.val := Nat.mod_eq_of_lt u.val_lt
        have heq : n % p = u.val % p := hn_p
        omega
      have hcop_nB : Nat.Coprime n B := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd n B = Nat.gcd (n % B) B := by rw [Nat.gcd_comm, Nat.gcd_rec]
        have hmod : n % B = 1 % B := hn_B
        rw [h1, hmod]
        by_cases hB1 : B = 1
        · subst hB1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < B)]; simp
      have h1 : Nat.Coprime n (4 * 2 ^ e2) := by
        have : 4 * 2 ^ e2 = 2 ^ (e2 + 2) := by rw [pow_add]; ring
        rw [this]; exact hcop_n2.pow_right _
      have h2 : Nat.Coprime n (p ^ ep) := hcop_np.pow_right _
      have h3 : 4 * (2 ^ e2 * (p ^ ep * B)) = (4 * 2 ^ e2) * (p ^ ep * B) := by ring
      rw [h3]
      exact h1.mul_right (h2.mul_right hcop_nB)
    refine ⟨n, hcop_n, ?_⟩
    rw [hreduce n hcop_n]
    -- Factor r = 2^dr * p * r_odd where r_odd ∣ B and Odd r_odd
    obtain ⟨dr, r1, hr1_pos, hcop2r1, hr_2⟩ := strip_prime_factor r 2 hr_pos Nat.prime_two
    have hp_dvd_r1 : p ∣ r1 := by
      have : p ∣ 2 ^ dr * r1 := hr_2 ▸ hpr
      have hcop_p2 : Nat.Coprime p (2 ^ dr) :=
        (hp.coprime_iff_not_dvd.mpr (by
          intro h; have := hp.two_le; have := Nat.le_of_dvd (by decide) h; omega)).pow_right dr
      exact hcop_p2.dvd_of_dvd_mul_left this
    obtain ⟨r_odd, hr1_eq⟩ := hp_dvd_r1
    have hrodd_pos : 0 < r_odd := by
      by_contra h0; have : r_odd = 0 := by omega
      rw [this, mul_zero] at hr1_eq; omega
    have hrodd_odd : Odd r_odd := Nat.odd_iff.mpr (by
      have h2 := hcop2r1.coprime_dvd_right (show r_odd ∣ r1 from ⟨p, by rw [hr1_eq, mul_comm]⟩)
      rw [Nat.prime_two.coprime_iff_not_dvd] at h2
      omega)
    have hrodd_dvd_B : r_odd ∣ B := by
      have hr_dvd_D : r ∣ Δ.natAbs := ⟨m ^ 2, hD_fac⟩
      have hrodd_dvd_D : r_odd ∣ Δ.natAbs :=
        (show r_odd ∣ r from ⟨2 ^ dr * p, by rw [hr_2, hr1_eq]; ring⟩).trans hr_dvd_D
      have hnd_p : ¬ p ∣ r_odd := by
        intro h
        have hpp : p * p ∣ r := by
          obtain ⟨t, ht⟩ := h
          exact ⟨2 ^ dr * t, by rw [hr_2, hr1_eq, ht]; ring⟩
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf_r p hp) hpp
      have hcop_r2 : Nat.Coprime r_odd (2 ^ e2) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          have := Nat.odd_iff.mp hrodd_odd; omega)).symm.pow_right e2
      have hcop_rp : Nat.Coprime r_odd (p ^ ep) :=
        (hp.coprime_iff_not_dvd.mpr hnd_p).symm.pow_right ep
      rw [hD_2, hB2_p] at hrodd_dvd_D
      have h1 : r_odd ∣ p ^ ep * B := hcop_r2.dvd_of_dvd_mul_left hrodd_dvd_D
      exact hcop_rp.dvd_of_dvd_mul_left h1
    -- Compute jacobiSym s n = jacobiSym (sign) n * jacobiSym (2^dr) n * jacobiSym p n * jacobiSym r_odd n
    have hJ_2 : jacobiSym (2 : ℤ) n = 1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; decide
    have hJ_neg1 : jacobiSym (-1 : ℤ) n = 1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; decide
    have hJ_p : jacobiSym (p : ℤ) n = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hn_mod4,
        ← jacobiSym.legendreSym.to_jacobiSym p (n : ℤ)]
      have hmodZ : (n : ℤ) % (p : ℤ) = (u.val : ℤ) % (p : ℤ) := by
        exact_mod_cast hn_p
      rw [legendreSym.mod, hmodZ, ← legendreSym.mod]
      exact hu_leg
    have hJ_rodd : jacobiSym (r_odd : ℤ) n = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hrodd_odd hn_mod4]
      have hmod_rodd : n ≡ 1 [MOD r_odd] := Nat.ModEq.of_dvd hrodd_dvd_B hn_B
      have hmodZ : (n : ℤ) % (r_odd : ℤ) = (1 : ℤ) % (r_odd : ℤ) := by
        exact_mod_cast hmod_rodd
      rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
    have hJ_r : jacobiSym (r : ℤ) n = -1 := by
      rw [hr_2, hr1_eq]
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, hJ_2, one_pow, one_mul,
        hJ_p, hJ_rodd, mul_one]
    by_cases hpos : 0 < Δ
    · simp only [s, hpos, ↓reduceIte]
      exact hJ_r
    · simp only [s, hpos, ↓reduceIte]
      have hneg_eq : -(r : ℤ) = (-1 : ℤ) * (r : ℤ) := by ring
      rw [hneg_eq, jacobiSym.mul_left, hJ_neg1, one_mul, hJ_r]
  · -- Case B: r has no odd prime factors, so r = 1 or r = 2, hence s ∈ {-1, 2, -2}
    push Not at hodd_p
    have hr_12 : r = 1 ∨ r = 2 := by
      have hr_dvd2 : r ∣ 2 := by
        obtain ⟨dr, r1, hr1_pos, hcop2r1, hr_2⟩ := strip_prime_factor r 2 hr_pos Nat.prime_two
        have hr1_eq1 : r1 = 1 := by
          by_contra hne1
          obtain ⟨q, hq, hqr1⟩ := Nat.exists_prime_and_dvd hne1
          have hq2 : q ≠ 2 := by
            intro h; subst h
            exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop2r1) hqr1
          exact hodd_p q hq hq2 (hqr1.trans (hr_2 ▸ dvd_mul_left r1 (2 ^ dr)))
        have hdr_le : dr ≤ 1 := by
          by_contra hgt
          have h4 : 2 * 2 ∣ r := by
            rw [hr_2, hr1_eq1, mul_one]
            exact (show 2 * 2 = 2 ^ 2 by decide) ▸ pow_dvd_pow 2 (by omega)
          exact (Nat.squarefree_iff_prime_squarefree.mp hsf_r 2 Nat.prime_two) h4
        rw [hr_2, hr1_eq1, mul_one]
        interval_cases dr <;> decide
      have := Nat.le_of_dvd (by decide) hr_dvd2
      omega
    have hs_cases : s = -1 ∨ s = 2 ∨ s = -2 := by
      rcases hr_12 with rfl | rfl
      · by_cases hpos : 0 < Δ
        · exfalso; apply hs_ne1; simp [s, hpos]
        · left; simp [s, hpos]
      · by_cases hpos : 0 < Δ
        · right; left; simp [s, hpos]
        · right; right; simp [s, hpos]
    have hcop_8B2 : Nat.Coprime 8 B2 := by
      have : (8 : ℕ) = 2 ^ 3 := by decide
      rw [this]; exact hcop2B2.pow_left 3
    let c : ℕ := if s = -2 then 5 else 3
    let n := (Nat.chineseRemainder hcop_8B2 c 1).val
    have hn_8 : n ≡ c [MOD 8] := (Nat.chineseRemainder hcop_8B2 c 1).property.1
    have hn_B2 : n ≡ 1 [MOD B2] := (Nat.chineseRemainder hcop_8B2 c 1).property.2
    have hn_mod8 : n % 8 = c := by
      change n % 8 = c % 8 at hn_8
      have hc_lt : c < 8 := by dsimp [c]; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt hc_lt] at hn_8
      exact hn_8
    have hn_odd : Odd n := Nat.odd_iff.mpr (by dsimp [c] at hn_mod8; split_ifs at hn_mod8 <;> omega)
    have hcop_n : Nat.Coprime n (4 * Δ.natAbs) := by
      rw [hD_2]
      have hcop_n2 : Nat.Coprime n 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        have := Nat.odd_iff.mp hn_odd; omega))
      have hcop_nB2 : Nat.Coprime n B2 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd n B2 = Nat.gcd (n % B2) B2 := by rw [Nat.gcd_comm, Nat.gcd_rec]
        have hmod : n % B2 = 1 % B2 := hn_B2
        rw [h1, hmod]
        by_cases hB1 : B2 = 1
        · subst hB1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < B2)]; simp
      have h1 : Nat.Coprime n (4 * 2 ^ e2) := by
        have : 4 * 2 ^ e2 = 2 ^ (e2 + 2) := by rw [pow_add]; ring
        rw [this]; exact hcop_n2.pow_right _
      have h3 : 4 * (2 ^ e2 * B2) = (4 * 2 ^ e2) * B2 := by ring
      rw [h3]
      exact h1.mul_right hcop_nB2
    refine ⟨n, hcop_n, ?_⟩
    rw [hreduce n hcop_n]
    dsimp [c] at hn_mod8
    rcases hs_cases with hs_eq | hs_eq | hs_eq
    · rw [hs_eq] at hn_mod8 ⊢
      simp only [show (-1 : ℤ) ≠ -2 by decide, ↓reduceIte] at hn_mod8
      have hn_mod4 : n % 4 = 3 := by omega
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_mod_four, hn_mod4]; decide
    · rw [hs_eq] at hn_mod8 ⊢
      simp only [show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hn_mod8
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]; decide
    · rw [hs_eq] at hn_mod8 ⊢
      simp only [↓reduceIte] at hn_mod8
      have hn_mod4 : n % 4 = 1 := by omega
      have hneg2 : (-2 : ℤ) = (-1 : ℤ) * 2 := by ring
      rw [hneg2, jacobiSym.mul_left, jacobiSym.at_neg_one hn_odd, jacobiSym.at_two hn_odd,
        ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, hn_mod4, hn_mod8]
      decide

/-! ### Section 5.3 - 5.6: Discrete Abel summation, L(1, χ) ≠ 0, and character Mertens -/

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (g n - g (n + 1)) = g a - g b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih h]
      ring
    · have : a = b + 1 := by omega
      subst this; simp

private lemma abel_summation_eq (a : ℕ → ℂ) (g : ℕ → ℝ) {M N : ℕ} (hMN : M < N) :
    ∑ n ∈ Finset.Ioc M N, a n * (g n : ℂ) =
      (∑ k ∈ Finset.Icc 1 N, a k) * (g N : ℂ) -
      (∑ k ∈ Finset.Icc 1 M, a k) * (g (M + 1) : ℂ) +
      ∑ n ∈ Finset.Ico (M + 1) N, (∑ k ∈ Finset.Icc 1 n, a k) * (((g n - g (n + 1) : ℝ) : ℂ)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hlt : M < N
    · have hIoc : Finset.Ioc M (N + 1) = insert (N + 1) (Finset.Ioc M N) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (M + 1) (N + 1) = insert N (Finset.Ico (M + 1) N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih hlt, hIco, Finset.sum_insert (by simp),
        hIcc, Finset.sum_insert (by simp)]
      push_cast
      ring
    · have hNM : N = M := by omega
      subst hNM
      have hIoc : Finset.Ioc N (N + 1) = {N + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
        hIcc, Finset.sum_insert (by simp)]
      ring

private lemma abel_summation_bound (a : ℕ → ℂ) (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ k : ℕ, ‖∑ n ∈ Finset.Icc 1 k, a n‖ ≤ B)
    {M0 M N : ℕ} (hM0 : M0 ≤ M) (hMN : M ≤ N)
    (hg_nn : ∀ n : ℕ, M0 + 1 ≤ n → 0 ≤ g n)
    (hg_anti : ∀ n : ℕ, M0 + 1 ≤ n → g (n + 1) ≤ g n) :
    ‖∑ n ∈ Finset.Ioc M N, a n * (g n : ℂ)‖ ≤ 2 * B * g (M + 1) := by
  by_cases heq : M = N
  · subst heq
    rw [Finset.Ioc_eq_empty (lt_irrefl _), Finset.sum_empty, norm_zero]
    have := hg_nn (M + 1) (by omega)
    positivity
  · have hlt : M < N := lt_of_le_of_ne hMN heq
    rw [abel_summation_eq a g hlt]
    have hgN_nn : 0 ≤ g N := hg_nn N (by omega)
    have hgM1_nn : 0 ≤ g (M + 1) := hg_nn (M + 1) (by omega)
    have h1 : ‖(∑ k ∈ Finset.Icc 1 N, a k) * (g N : ℂ)‖ ≤ B * g N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgN_nn]
      exact mul_le_mul_of_nonneg_right (hA N) hgN_nn
    have h2 : ‖(∑ k ∈ Finset.Icc 1 M, a k) * (g (M + 1) : ℂ)‖ ≤ B * g (M + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgM1_nn]
      exact mul_le_mul_of_nonneg_right (hA M) hgM1_nn
    have h3 : ‖∑ n ∈ Finset.Ico (M + 1) N,
        (∑ k ∈ Finset.Icc 1 n, a k) * (((g n - g (n + 1) : ℝ) : ℂ))‖ ≤
        B * (g (M + 1) - g N) := by
      calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              ‖(∑ k ∈ Finset.Icc 1 n, a k) * (((g n - g (n + 1) : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, B * (g n - g (n + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Ico] at hn
            have hdiff_nn : 0 ≤ g n - g (n + 1) := sub_nonneg.mpr (hg_anti n (by omega))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hA n) hdiff_nn
        _ = B * ∑ n ∈ Finset.Ico (M + 1) N, (g n - g (n + 1)) := by rw [← Finset.mul_sum]
        _ = B * (g (M + 1) - g N) := by rw [sum_Ico_sub_succ g (by omega)]
    calc _ ≤ ‖(∑ k ∈ Finset.Icc 1 N, a k) * (g N : ℂ) -
              (∑ k ∈ Finset.Icc 1 M, a k) * (g (M + 1) : ℂ)‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) N,
              (∑ k ∈ Finset.Icc 1 n, a k) * (((g n - g (n + 1) : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ ‖(∑ k ∈ Finset.Icc 1 N, a k) * (g N : ℂ)‖ +
            ‖(∑ k ∈ Finset.Icc 1 M, a k) * (g (M + 1) : ℂ)‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) N,
              (∑ k ∈ Finset.Icc 1 n, a k) * (((g n - g (n + 1) : ℝ) : ℂ))‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ B * g N + B * g (M + 1) + B * (g (M + 1) - g N) := by linarith
      _ = 2 * B * g (M + 1) := by ring

private lemma dirichlet_char_partial_sum_bounded {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hsum_zero : ∑ x : ZMod q, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  -- Any complete block Icc (q * k + 1) (q * (k + 1)) sums to 0
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.Icc (q * k + 1) (q * (k + 1)), χ (n : ZMod q) = 0 := by
    intro k
    rw [← hsum_zero]
    refine Finset.sum_bij (fun n _ => (n : ZMod q)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro n1 hn1 n2 hn2 heq
      rw [Finset.mem_Icc] at hn1 hn2
      have hmod : n1 ≡ n2 [MOD q] := (ZMod.natCast_eq_natCast_iff n1 n2 q).mp heq
      have hqmul : q * (k + 1) = q * k + q := by ring
      have hmod_eq : n1 % q = n2 % q := hmod
      have hdiv1 := (Nat.div_add_mod n1 q).symm
      have hdiv2 := (Nat.div_add_mod n2 q).symm
      by_cases hz : n1 % q = 0
      · have hz2 : n2 % q = 0 := by omega
        obtain ⟨t1, ht1⟩ := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨t2, ht2⟩ := Nat.dvd_of_mod_eq_zero hz2
        have : t1 = k + 1 := by
          have : k < t1 := by nlinarith
          have : t1 ≤ k + 1 := by nlinarith
          omega
        have : t2 = k + 1 := by
          have : k < t2 := by nlinarith
          have : t2 ≤ k + 1 := by nlinarith
          omega
        rw [ht1, ht2]; simp [*]
      · have hlt1 : n1 % q < q := Nat.mod_lt n1 hq_pos
        have hlt2 : n2 % q < q := Nat.mod_lt n2 hq_pos
        have hq1 : n1 / q = k := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : q * (n1 / q + 1) ≤ q * k := Nat.mul_le_mul_left q (by omega)
            nlinarith
          · have : q * (k + 1) ≤ q * (n1 / q) := Nat.mul_le_mul_left q (by omega)
            omega
        have hq2 : n2 / q = k := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : q * (n2 / q + 1) ≤ q * k := Nat.mul_le_mul_left q (by omega)
            nlinarith
          · have : q * (k + 1) ≤ q * (n2 / q) := Nat.mul_le_mul_left q (by omega)
            omega
        rw [hdiv1, hdiv2, hq1, hq2, hmod_eq]
    · intro x _
      by_cases hx0 : x.val = 0
      · refine ⟨q * (k + 1), Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩
        have hx : x = 0 := by
          rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
        rw [hx, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · refine ⟨q * k + x.val, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · have := x.val_lt
          have : q * (k + 1) = q * k + q := by ring
          omega
        · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            ZMod.natCast_zmod_val]
    · intro _ _; rfl
  have hmul_zero : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 (q * k), χ (n : ZMod q) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hunion : Finset.Icc 1 (q * (k + 1)) =
          Finset.Icc 1 (q * k) ∪ Finset.Icc (q * k + 1) (q * (k + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]
        have : q * (k + 1) = q * k + q := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * k)) (Finset.Icc (q * k + 1) (q * (k + 1))) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, ih, hblock k, add_zero]
  set k := M / q
  have hle : q * k ≤ M := Nat.mul_div_le M q
  have hunion : Finset.Icc 1 M = Finset.Icc 1 (q * k) ∪ Finset.Icc (q * k + 1) M := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * k)) (Finset.Icc (q * k + 1) M) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj, hmul_zero k, zero_add]
  calc ‖∑ n ∈ Finset.Icc (q * k + 1) M, χ (n : ZMod q)‖
      ≤ ∑ n ∈ Finset.Icc (q * k + 1) M, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (q * k + 1) M, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one (n : ZMod q)
    _ = ((Finset.Icc (q * k + 1) M).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        have hcard : (Finset.Icc (q * k + 1) M).card ≤ q := by
          rw [Nat.card_Icc]
          have := Nat.div_add_mod M q
          have := Nat.mod_lt M hq_pos
          dsimp [k]; omega
        exact_mod_cast hcard

private lemma dirichlet_char_mertens {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖∑ p ∈ primesUpTo N, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)‖ ≤ C := by
  have hq_pos : 0 < q := NeZero.pos q
  have hS : ∀ k : ℕ, ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod q)‖ ≤ (q : ℝ) :=
    dirichlet_char_partial_sum_bounded χ hχ
  -- Step 1: Convergence of T M = ∑_{n=1}^M χ(n)/n to some L1
  let T : ℕ → ℂ := fun M => ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ)
  have hT_diff : ∀ M N : ℕ, M ≤ N →
      ‖T N - T M‖ ≤ 2 * (q : ℝ) / ((M : ℝ) + 1) := by
    intro M N hMN
    have hsub : T N - T M = ∑ n ∈ Finset.Ioc M N, χ (n : ZMod q) * (((1 / (n : ℝ) : ℝ) : ℂ)) := by
      dsimp [T]
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [hsub]
    have hab := abel_summation_bound (fun n => χ (n : ZMod q)) (fun n => 1 / (n : ℝ)) (q : ℝ)
      (Nat.cast_nonneg q) hS (M0 := 0) (Nat.zero_le M) hMN
      (fun n _ => by positivity)
      (fun n hn => by
        refine one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega)) ?_
        exact_mod_cast Nat.le_succ n)
    calc _ ≤ 2 * (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) := hab
      _ = 2 * (q : ℝ) / ((M : ℝ) + 1) := by push_cast; ring
  have hCauchy : CauchySeq T := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨Nat.ceil (2 * (q : ℝ) / ε) + 1, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖T n - T m‖ ≤ 2 * (q : ℝ) / ((m : ℝ) + 1) := hT_diff m n hmn
      _ < ε := by
          have hm_gt : 2 * (q : ℝ) / ε < (m : ℝ) + 1 := by
            have h1 : 2 * (q : ℝ) / ε ≤ (Nat.ceil (2 * (q : ℝ) / ε) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (2 * (q : ℝ) / ε) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp hm_gt
          linarith
  obtain ⟨L1, hL1_tendsto⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hT_tail : ∀ M : ℕ, ‖T M - L1‖ ≤ 2 * (q : ℝ) / ((M : ℝ) + 1) := by
    intro M
    have htend : Filter.Tendsto (fun N => ‖T N - T M‖) Filter.atTop (nhds ‖L1 - T M‖) :=
      ((hL1_tendsto.sub tendsto_const_nhds).norm)
    have hle : ‖L1 - T M‖ ≤ 2 * (q : ℝ) / ((M : ℝ) + 1) := by
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop M] with N hN
      exact hT_diff M N hN
    rwa [norm_sub_rev] at hle
  -- Step 2: Show L1 = χ.LFunction 1, hence L1 ≠ 0
  have hLFunc_tail : ∀ (σ : ℝ), 1 < σ → ∀ M : ℕ,
      ‖χ.LFunction (σ : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ)‖ ≤
        2 * (q : ℝ) / ((M : ℝ) + 1) := by
    intro σ hσ M
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    have hsumm : LSeriesSummable (fun n => χ (n : ZMod q)) (σ : ℂ) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre
    have hhasSum : HasSum (LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ))
        (LSeries (fun n => χ (n : ZMod q)) (σ : ℂ)) := hsumm.hasSum
    have htend : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ))
        Filter.atTop (nhds (LSeries (fun n : ℕ => χ (n : ZMod q)) (σ : ℂ))) := by
      have h1 := hhasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun N => ?_
      have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Function.comp_apply, hrange, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0]
    have hdiff : ∀ N : ℕ, M ≤ N →
        ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ)) -
          (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ))‖ ≤
          2 * (q : ℝ) / ((M : ℝ) + 1) := by
      intro N hMN
      have hsub : (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ)) -
            (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ (σ : ℂ)) =
          ∑ n ∈ Finset.Ioc M N, χ (n : ZMod q) * (((1 / (n : ℝ) ^ σ : ℝ) : ℂ)) := by
        have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
          Complex.ofReal_natCast, mul_one_div]
      rw [hsub]
      have hab := abel_summation_bound (fun n => χ (n : ZMod q))
        (fun n => 1 / (n : ℝ) ^ σ) (q : ℝ) (Nat.cast_nonneg q) hS (M0 := 0) (Nat.zero_le M) hMN
        (fun n _ => by positivity)
        (fun n hn => by
          refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) σ) ?_
          exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) (by linarith))
      calc _ ≤ 2 * (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ) := hab
        _ ≤ 2 * (q : ℝ) * (1 / ((M : ℝ) + 1)) := by
            gcongr
            have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
            have hpow : ((M + 1 : ℕ) : ℝ) ^ (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ σ :=
              Real.rpow_le_rpow_of_exponent_le hM1 hσ.le
            rw [Real.rpow_one] at hpow
            push_cast at hpow ⊢
            exact hpow
        _ = 2 * (q : ℝ) / ((M : ℝ) + 1) := by ring
    exact le_of_tendsto ((htend.sub tendsto_const_nhds).norm) (by
      filter_upwards [Filter.eventually_ge_atTop M] with N hN
      exact hdiff N hN)
  have hL1_eq : L1 = χ.LFunction 1 := by
    by_contra hne
    set ε : ℝ := ‖χ.LFunction 1 - L1‖
    have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    set M : ℕ := Nat.ceil (8 * (q : ℝ) / ε) + 1
    have hM_bound : 2 * (q : ℝ) / ((M : ℝ) + 1) < ε / 4 := by
      have h1 : 8 * (q : ℝ) / ε ≤ (Nat.ceil (8 * (q : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : 8 * (q : ℝ) / ε < (M : ℝ) + 1 := by
        dsimp [M]; push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hε).mp h2
      linarith
    let σseq : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
    have hσ_gt : ∀ k : ℕ, 1 < σseq k := fun k => by
      dsimp [σseq]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hσ_tend : Filter.Tendsto σseq Filter.atTop (nhds (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [σseq] using tendsto_const_nhds.add h0
    have hσC : Filter.Tendsto (fun k : ℕ => ((σseq k : ℝ) : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
      have h1 : Filter.Tendsto (Complex.ofReal ∘ σseq) Filter.atTop (nhds ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp hσ_tend
      simpa [Function.comp_def] using h1
    have hL_tend : Filter.Tendsto (fun k : ℕ => χ.LFunction ((σseq k : ℝ) : ℂ))
        Filter.atTop (nhds (χ.LFunction 1)) := by
      have hcont : ContinuousAt χ.LFunction 1 :=
        (DirichletCharacter.differentiableAt_LFunction χ 1 (.inr hχ)).continuousAt
      exact hcont.tendsto.comp hσC
    have hsum_tend : Filter.Tendsto
        (fun k : ℕ => ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ))
        Filter.atTop (nhds (T M)) := by
      dsimp [T]
      refine tendsto_finsetSum _ fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_tend : Filter.Tendsto (fun k : ℕ => (n : ℂ) ^ ((σseq k : ℝ) : ℂ))
          Filter.atTop (nhds (n : ℂ)) := by
        have hcont : ContinuousAt (fun z : ℂ => (n : ℂ) ^ z) 1 := by
          have heq : (fun z : ℂ => (n : ℂ) ^ z) = (fun z : ℂ => Complex.exp (Complex.log (n : ℂ) * z)) := by
            ext z; exact Complex.cpow_def_of_ne_zero hnC_ne z
          rw [heq]; fun_prop
        have h1 : Filter.Tendsto ((fun z : ℂ => (n : ℂ) ^ z) ∘ (fun k : ℕ => ((σseq k : ℝ) : ℂ)))
            Filter.atTop (nhds ((n : ℂ) ^ (1 : ℂ))) := hcont.tendsto.comp hσC
        simpa [Function.comp_def] using h1
      exact tendsto_const_nhds.div hpow_tend hnC_ne
    have hev1 : ∀ᶠ k in Filter.atTop, ‖χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)‖ < ε / 4 := by
      have h := (Metric.tendsto_atTop.mp hL_tend) (ε / 4) (by positivity)
      rw [Filter.eventually_atTop]
      obtain ⟨K, hK⟩ := h
      exact ⟨K, fun k hk => by rw [norm_sub_rev, ← dist_eq_norm]; exact hK k hk⟩
    have hev2 : ∀ᶠ k in Filter.atTop,
        ‖(∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M‖ < ε / 4 := by
      have h := (Metric.tendsto_atTop.mp hsum_tend) (ε / 4) (by positivity)
      rw [Filter.eventually_atTop]
      obtain ⟨K, hK⟩ := h
      exact ⟨K, fun k hk => by rw [← dist_eq_norm]; exact hK k hk⟩
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hk3 := (hLFunc_tail (σseq k) (hσ_gt k) M).trans_lt hM_bound
    have hk4 := (hT_tail M).trans_lt hM_bound
    have htri : ‖χ.LFunction 1 - L1‖ ≤
        ‖χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)‖ +
        ‖χ.LFunction ((σseq k : ℝ) : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M‖ +
        ‖T M - L1‖ := by
      calc ‖χ.LFunction 1 - L1‖
          = ‖(χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)) +
              ((χ.LFunction ((σseq k : ℝ) : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) +
              (((∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M) +
              (T M - L1)))‖ := by ring_nf
        _ ≤ _ := by
            calc _ ≤ ‖χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)‖ +
                  ‖(χ.LFunction ((σseq k : ℝ) : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) +
                  (((∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M) +
                  (T M - L1))‖ := norm_add_le _ _
              _ ≤ ‖χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)‖ +
                  (‖χ.LFunction ((σseq k : ℝ) : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)‖ +
                  ‖((∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M) +
                  (T M - L1)‖) := by gcongr; exact norm_add_le _ _
              _ ≤ ‖χ.LFunction 1 - χ.LFunction ((σseq k : ℝ) : ℂ)‖ +
                  (‖χ.LFunction ((σseq k : ℝ) : ℂ) - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)‖ +
                  (‖(∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) / (n : ℂ) ^ ((σseq k : ℝ) : ℂ)) - T M‖ +
                  ‖T M - L1‖)) := by gcongr; exact norm_add_le _ _
              _ = _ := by ring
    change ε ≤ _ at htri
    linarith
  have hL1_ne : L1 ≠ 0 := by
    rw [hL1_eq]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
  have hL1_norm_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL1_ne
  -- Step 3: Uniform bound on H N = ∑_{n=1}^N χ(n) * log(n) / n
  have hlog_anti : ∀ n : ℕ, 3 ≤ n → Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      Real.log (n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have h1_le_logn : 1 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 1 ≤ (n : ℝ) := by
        have hlt := Real.exp_one_lt_d9
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at this
    have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
      calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    push_cast at hmul ⊢
    nlinarith
  set Clog : ℝ := 3 * Real.log 3 + 2 * (q : ℝ) * (Real.log 4 / 4)
  have hClog_nn : 0 ≤ Clog := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hH_bound : ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ ≤ Clog := by
    intro N
    by_cases hN3 : N ≤ 3
    · calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log 3 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Icc] at hn
            have h1 : 1 ≤ n := hn.1
            have h3 : n ≤ 3 := by omega
            have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn, Complex.norm_natCast]
            have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
            have hlog3 : Real.log (n : ℝ) ≤ Real.log 3 :=
              Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast h3)
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
            calc ‖χ (n : ZMod q)‖ * Real.log (n : ℝ) / (n : ℝ)
                ≤ 1 * Real.log 3 / 1 := by
                  exact div_le_div₀ (by positivity)
                    (mul_le_mul hχ1 hlog3 hlog_nn zero_le_one) zero_lt_one hn1
              _ = Real.log 3 := by ring
        _ = (N : ℝ) * Real.log 3 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ Clog := by
            have hN3r : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
            have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
            have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            dsimp [Clog]; nlinarith
    · have h3le : 3 ≤ N := by omega
      have hunion : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Ioc 3 N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Ioc 3 N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      rw [hunion, Finset.sum_union hdisj]
      have hhead : ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ ≤
          3 * Real.log 3 := by
        calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 3, ‖χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) 3, Real.log 3 := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [Finset.mem_Icc] at hn
              have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
              rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn, Complex.norm_natCast]
              have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
              have hlog3 : Real.log (n : ℝ) ≤ Real.log 3 :=
                Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.2)
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
              calc ‖χ (n : ZMod q)‖ * Real.log (n : ℝ) / (n : ℝ)
                  ≤ 1 * Real.log 3 / 1 :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul hχ1 hlog3 hlog_nn zero_le_one) zero_lt_one hn1
                _ = Real.log 3 := by ring
          _ = 3 * Real.log 3 := by simp
      have htail : ‖∑ n ∈ Finset.Ioc 3 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ ≤
          2 * (q : ℝ) * (Real.log 4 / 4) := by
        have hrew : ∑ n ∈ Finset.Ioc 3 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ) =
            ∑ n ∈ Finset.Ioc 3 N, χ (n : ZMod q) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast; ring
        rw [hrew]
        have hab := abel_summation_bound (fun n => χ (n : ZMod q))
          (fun n => Real.log (n : ℝ) / (n : ℝ)) (q : ℝ) (Nat.cast_nonneg q) hS
          (M0 := 2) (by decide) h3le
          (fun n hn => div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
            (Nat.cast_nonneg n))
          (fun n hn => hlog_anti n hn)
        simpa [show (3 + 1 : ℕ) = 4 by decide] using hab
      calc _ ≤ ‖∑ n ∈ Finset.Icc (1 : ℕ) 3, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ +
              ‖∑ n ∈ Finset.Ioc 3 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ Clog := by dsimp [Clog]; linarith
  -- Step 4: Hyperbola identity & bound on ∑_{d=1}^N χ(d) Λ(d) / d
  set Cpsi : ℝ := 2 * (q : ℝ) * (Real.log 4 + 4)
  have hCpsi_nn : 0 ≤ Cpsi := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  have hLambda_bound : ∀ N : ℕ, 1 ≤ N →
      ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ ≤
        (Clog + Cpsi) / ‖L1‖ := by
    intro N hN
    have hhyper : ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ) =
        ∑ d ∈ Finset.Icc 1 N,
          (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * T (N / d) := by
      have h1 : ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ) =
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
            χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (n : ℂ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← ArithmeticFunction.vonMangoldt_sum]
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
      rw [h1, Finset.sum_sigma']
      have h2 : ∑ d ∈ Finset.Icc 1 N,
            (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * T (N / d) =
          ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
            χ ((p.1 * p.2 : ℕ) : ZMod q) * ((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ) /
              ((p.1 * p.2 : ℕ) : ℂ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [T]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.cast_mul, map_mul, Nat.cast_mul]
        ring
      rw [h2]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp ⊢
        rw [Finset.mem_Icc] at hp
        rw [Nat.mem_divisors] at hp
        have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
        have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hp.2.1
        have hq_pos : 0 < p.1 / p.2 := Nat.div_pos hd_le hd_pos
        exact ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hp.1.2⟩,
          Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hp.1.2⟩⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        have h2 : p1.2 = p2.2 := congrArg Sigma.fst heq
        have hq : p1.1 / p1.2 = p2.1 / p2.2 := by
          have := congrArg Sigma.snd heq
          simpa using this
        have h1 : p1.1 = p2.1 := by
          calc p1.1 = p1.2 * (p1.1 / p1.2) := (Nat.mul_div_cancel' hp1.2.1).symm
            _ = p2.2 * (p2.1 / p2.2) := by rw [hq, h2]
            _ = p2.1 := Nat.mul_div_cancel' hp2.2.1
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro r hr
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hr
        have hmul_le : r.1 * r.2 ≤ N :=
          (Nat.mul_le_mul_left r.1 hr.2.2).trans (Nat.mul_div_le N r.1)
        have hmul_pos : 1 ≤ r.1 * r.2 := by nlinarith
        refine ⟨⟨r.1 * r.2, r.1⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_right r.1 r.2,
            Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hmul_pos)⟩
        · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left r.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr.1.1)))
      · intro p hp
        rw [Finset.mem_sigma, Nat.mem_divisors] at hp
        dsimp only
        rw [Nat.mul_div_cancel' hp.2.1]
    have hsplit : ∑ d ∈ Finset.Icc 1 N,
          (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * T (N / d) =
        L1 * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) +
        ∑ d ∈ Finset.Icc 1 N,
          (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * (T (N / d) - L1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have herr : ‖∑ d ∈ Finset.Icc 1 N,
        (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * (T (N / d) - L1)‖ ≤
        Cpsi := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 N,
              ‖(χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * (T (N / d) - L1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N,
              (2 * (q : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_Icc] at hd
            have hd_pos : 0 < d := hd.1
            have hLnn : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
            rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLnn, Complex.norm_natCast]
            have h1 : ‖χ (d : ZMod q)‖ ≤ 1 := χ.norm_le_one _
            have h2 := hT_tail (N / d)
            have hNlt : (N : ℝ) ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
              have hnat : N < d * (N / d + 1) := by
                have := Nat.div_add_mod N d
                have := Nat.mod_lt N hd_pos
                have : d * (N / d + 1) = d * (N / d) + d := by ring
                omega
              exact_mod_cast hnat.le
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
            have hdenom_pos : (0 : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by positivity
            have hinv : 2 * (q : ℝ) / ((d : ℝ) * (((N / d : ℕ) : ℝ) + 1)) ≤ 2 * (q : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hN_pos hNlt
            calc ‖χ (d : ZMod q)‖ * ArithmeticFunction.vonMangoldt d / (d : ℝ) * ‖T (N / d) - L1‖
                ≤ 1 * ArithmeticFunction.vonMangoldt d / (d : ℝ) * (2 * (q : ℝ) / (((N / d : ℕ) : ℝ) + 1)) := by
                  gcongr
              _ = (2 * (q : ℝ) / ((d : ℝ) * (((N / d : ℕ) : ℝ) + 1))) * ArithmeticFunction.vonMangoldt d := by
                  field_simp
              _ ≤ (2 * (q : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt d :=
                  mul_le_mul_of_nonneg_right hinv hLnn
        _ = (2 * (q : ℝ) / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d := by
            rw [← Finset.mul_sum]
        _ = (2 * (q : ℝ) / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by
            congr 1
            rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
            have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        _ ≤ (2 * (q : ℝ) / (N : ℝ)) * ((Real.log 4 + 4) * (N : ℝ)) := by
            gcongr
            exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
        _ = Cpsi := by
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp [Cpsi]; field_simp [hN_ne]
    have hL1_mul : ‖L1‖ *
        ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ ≤
        Clog + Cpsi := by
      rw [← norm_mul]
      have hrearr : L1 * (∑ d ∈ Finset.Icc 1 N,
            χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) =
          (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)) -
          (∑ d ∈ Finset.Icc 1 N,
            (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * (T (N / d) - L1)) := by
        rw [hhyper, hsplit]; ring
      rw [hrearr]
      calc _ ≤ ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) / (n : ℂ)‖ +
              ‖∑ d ∈ Finset.Icc 1 N,
                (χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * (T (N / d) - L1)‖ :=
            norm_sub_le _ _
        _ ≤ Clog + Cpsi := add_le_add (hH_bound N) herr
    exact (le_div_iff₀' hL1_norm_pos).mpr hL1_mul
  -- Step 5: Subtract non-primes (bounded by summable non-prime Λ(n)/n)
  have hsumm_np : Summable (fun n : ℕ => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)) := by
    have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    refine h.congr fun n => ?_
    congr 1
    split_ifs
    · rfl
    · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim ((n : ZMod 1)) 0]
  set Cnp : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)
  have hCnp_nn : 0 ≤ Cnp := tsum_nonneg fun n => by
    split_ifs
    · simp
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  refine ⟨(Clog + Cpsi) / ‖L1‖ + Cnp, by positivity, fun N hN => ?_⟩
  have hsplit_p : ∑ d ∈ Finset.Icc 1 N,
        χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ) =
      (∑ p ∈ primesUpTo N, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)) +
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hnp_bound : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
      χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ ≤ Cnp := by
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
            ‖χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
            (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hnd : ¬ d.Prime := (Finset.mem_filter.mp hd).2
          simp only [hnd, ↓reduceIte]
          have hLnn : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLnn, Complex.norm_natCast]
          have h1 : ‖χ (d : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          calc ‖χ (d : ZMod q)‖ * ArithmeticFunction.vonMangoldt d / (d : ℝ)
              ≤ 1 * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by gcongr
            _ = ArithmeticFunction.vonMangoldt d / (d : ℝ) := by ring
      _ ≤ Cnp := hsumm_np.sum_le_tsum _ fun n _ => by
          split_ifs
          · simp
          · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hrearr : ∑ p ∈ primesUpTo N, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) / (p : ℂ) =
      (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) -
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) := by
    linear_combination -hsplit_p
  rw [hrearr]
  calc _ ≤ ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ +
          ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
            χ (d : ZMod q) * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Clog + Cpsi) / ‖L1‖ + Cnp := add_le_add (hLambda_bound N hN) hnp_bound

private lemma jacobi_mertens_bound (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ (primesUpTo N).filter
          (fun p => ¬ p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
        (jacobiSym ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0) p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤ C := by
  set a := f.coeff 2
  set b := f.coeff 1
  set c := f.coeff 0
  set Δ := b ^ 2 - 4 * a * c
  have hnsq : ∀ t : ℤ, t ^ 2 ≠ Δ := disc_not_sq f hd hf
  have hD : Δ ≠ 0 := disc_ne_zero f hd hf
  have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (coeff_two_ne_zero f hd)
  have hq_ne : 4 * Δ.natAbs ≠ 0 := by have := Int.natAbs_pos.mpr hD; omega
  have : NeZero (4 * Δ.natAbs) := ⟨hq_ne⟩
  let χ : DirichletCharacter ℂ (4 * Δ.natAbs) := quadChar Δ hD
  have hχ : χ ≠ 1 := quadChar_ne_one Δ hnsq
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := dirichlet_char_mertens χ hχ
  set Ca : ℝ := ∑ p ∈ a.natAbs.primeFactors, Real.log (p : ℝ) / (p : ℝ)
  have hCa_nn : 0 ≤ Ca := Finset.sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      (Nat.cast_nonneg _)
  refine ⟨Cχ + Ca, by positivity, fun N hN => ?_⟩
  -- For any prime p, Re(χ p * log p / p) = if ¬ p ∣ 4 * Δ.natAbs then J(Δ|p) * log p / p else 0
  have hre_sum : (∑ p ∈ primesUpTo N, χ (p : ZMod (4 * Δ.natAbs)) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)).re =
      ∑ p ∈ (primesUpTo N).filter (fun p => ¬ p ∣ 4 * Δ.natAbs),
        (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
    rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not (primesUpTo N) (fun p => ¬ p ∣ 4 * Δ.natAbs)]
    have hz : ∑ p ∈ (primesUpTo N).filter (fun p => ¬ ¬ p ∣ 4 * Δ.natAbs),
        (χ (p : ZMod (4 * Δ.natAbs)) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)).re = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hp_prime := (Finset.mem_filter.mp hp.1).2
      have hdiv : p ∣ 4 * Δ.natAbs := not_not.mp hp.2
      have hncop : ¬ Nat.Coprime p (4 * Δ.natAbs) := by
        rwa [hp_prime.coprime_iff_not_dvd, not_not]
      dsimp [χ]
      rw [quadChar_apply_noncoprime Δ hD hncop]
      simp
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hp_prime := (Finset.mem_filter.mp hp.1).2
    have hcop : Nat.Coprime p (4 * Δ.natAbs) := hp_prime.coprime_iff_not_dvd.mpr hp.2
    dsimp [χ]
    rw [quadChar_apply_nat Δ hD hcop]
    have hcast : ((jacobiSym Δ p : ℂ) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)) =
        (((jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hχ_re : |∑ p ∈ (primesUpTo N).filter (fun p => ¬ p ∣ 4 * Δ.natAbs),
      (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤ Cχ := by
    rw [← hre_sum]
    exact (Complex.abs_re_le_norm _).trans (hCχ N hN)
  -- Compare filter (¬ p ∣ 4 * Δ.natAbs) vs filter (¬ p ∣ 2 * a.natAbs * Δ.natAbs)
  set S1 := (primesUpTo N).filter (fun p => ¬ p ∣ 4 * Δ.natAbs)
  set S2 := (primesUpTo N).filter (fun p => ¬ p ∣ 2 * a.natAbs * Δ.natAbs)
  have hS2_sub : S2 ⊆ S1 := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, fun hd4 => hp.2 ?_⟩
    have hp_prime := (Finset.mem_filter.mp hp.1).2
    rcases hp_prime.dvd_mul.mp hd4 with h4 | hD_dvd
    · have hp2 : p = 2 := by
        have h4eq : (4 : ℕ) = 2 * 2 := by decide
        rw [h4eq] at h4
        rcases hp_prime.dvd_mul.mp h4 with h2 | h2 <;>
        · have := hp_prime.two_le; have := Nat.le_of_dvd (by decide) h2; omega
      subst hp2
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
    · exact dvd_mul_of_dvd_right hD_dvd _
  have hsdiff_sub : S1 \ S2 ⊆ a.natAbs.primeFactors := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hp
    have hp_prime := (Finset.mem_filter.mp hp.1.1).2
    have hd_all : p ∣ 2 * a.natAbs * Δ.natAbs := by
      by_contra h; exact hp.2 ⟨hp.1.1, h⟩
    have hnd4 : ¬ p ∣ 4 * Δ.natAbs := hp.1.2
    have hpa : p ∣ a.natAbs := by
      rcases hp_prime.dvd_mul.mp hd_all with h2a | hD_dvd
      · rcases hp_prime.dvd_mul.mp h2a with h2 | ha_dvd
        · exfalso; exact hnd4 (h2.trans (show 2 ∣ 4 * Δ.natAbs from ⟨2 * Δ.natAbs, by ring⟩))
        · exact ha_dvd
      · exfalso; exact hnd4 (dvd_mul_of_dvd_right hD_dvd 4)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpa, ha_ne⟩
  have hdiff_eq : ∑ p ∈ S1, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) -
      ∑ p ∈ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) =
      ∑ p ∈ S1 \ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_sdiff hS2_sub]; ring
  have hdiff_le : |∑ p ∈ S1 \ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤ Ca := by
    calc _ ≤ ∑ p ∈ S1 \ S2, |(jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S1 \ S2, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime := Nat.prime_of_mem_primeFactors (hsdiff_sub hp)
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          rw [abs_div, abs_mul, abs_of_nonneg hlog_nn, Nat.abs_cast]
          have hJ_le : |(jacobiSym Δ p : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy Δ p with h | h | h <;> simp [h]
          calc |(jacobiSym Δ p : ℝ)| * Real.log (p : ℝ) / (p : ℝ)
              ≤ 1 * Real.log (p : ℝ) / (p : ℝ) := by gcongr
            _ = Real.log (p : ℝ) / (p : ℝ) := by ring
      _ ≤ Ca := Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun p hp _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
            (Nat.cast_nonneg _)
  have htri : |∑ p ∈ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤
      |∑ p ∈ S1, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| +
      |∑ p ∈ S1 \ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| := by
    have heq : ∑ p ∈ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ S1, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ S1 \ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) := by
      linarith [hdiff_eq]
    rw [heq]; exact abs_sub _ _
  change |∑ p ∈ S2, (jacobiSym Δ p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤ Cχ + Ca
  linarith

/-! ### Section 6: Final assembly of Cilleruelo's degree-2 theorem -/

private lemma cilleruelo_pos_leading (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (ha_pos : 0 < f.coeff 2) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      |Real.log (lcmValues f N : ℝ) - (N : ℝ) * Real.log (N : ℝ)| ≤ C * (N : ℝ) := by
  obtain ⟨C1, hC1_nn, hlogP⟩ := log_prodValues_sub_two_mul_log f hd hf ha_pos
  obtain ⟨C2, hC2_nn, hsmallL⟩ := sum_small_primes_lcm_le f hd hf
  obtain ⟨C3, hC3_nn, hlarge⟩ := sum_large_primes_diff_le f hd hf ha_pos
  obtain ⟨C4, hC4_nn, hsmallP⟩ := sum_small_primes_prod_approx f hd hf
  obtain ⟨C5, hC5_nn, hmert⟩ := mertens_first
  obtain ⟨C6, hC6_nn, hjac⟩ := jacobi_mertens_bound f hd hf
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 (f.coeff 2).natAbs)] with N hN
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_left _ _) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  -- Exact factorization decomposition of log P_N - log L_N
  have hlogP_sum : Real.log (prodValues f N : ℝ) =
      ∑ p ∈ (prodValues f N).primeFactors, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlogL_sum : Real.log (lcmValues f N : ℝ) =
      ∑ p ∈ (prodValues f N).primeFactors, ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      primeFactors_lcmValues_eq f hd hf]
  have hP_small_eq : ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
        ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      rw [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.one_le, hp.2⟩, hp.1.1⟩
    · intro p hp
      rw [Finset.mem_sdiff, primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter] at hp
      have hnot_pf : p ∉ (prodValues f N).primeFactors := fun h => hp.2 ⟨h, hp.1.1.2⟩
      have hndvd : ¬ p ∣ prodValues f N := fun h =>
        hnot_pf (Nat.mem_primeFactors.mpr ⟨hp.1.2, h, prodValues_ne_zero f hd hf N⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_mul]
  have hdecomp : Real.log (prodValues f N : ℝ) - Real.log (lcmValues f N : ℝ) =
      (∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
        ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
        (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
          Real.log (p : ℝ)) := by
    have hP_split : ∑ p ∈ (prodValues f N).primeFactors,
          ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
          ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) +
        ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
          ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ (· ≤ N) _).symm
    have hL_split : ∑ p ∈ (prodValues f N).primeFactors,
          ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
          ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) +
        ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
          ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ (· ≤ N) _).symm
    have hbig : ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
          ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) -
        ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
          ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
          (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
            Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith [hlogP_sum, hlogL_sum, hP_split, hL_split, hP_small_eq, hbig]
  have hsmallL_nn : 0 ≤ ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
      ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
  have hlarge_nn : 0 ≤ ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
      (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
        Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hdvd := lcmValues_dvd_prodValues f N
    have hle : (lcmValues f N).factorization p ≤ (prodValues f N).factorization p :=
      (Nat.factorization_le_iff_dvd (lcmValues_ne_zero f hd hf N) (prodValues_ne_zero f hd hf N)).mpr hdvd p
    have hler : ((lcmValues f N).factorization p : ℝ) ≤ ((prodValues f N).factorization p : ℝ) := by
      exact_mod_cast hle
    exact mul_nonneg (sub_nonneg.mpr hler) (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
  set A1 := Real.log (prodValues f N : ℝ) - 2 * (N : ℝ) * Real.log (N : ℝ)
  set A2 := ∑ p ∈ (prodValues f N).primeFactors.filter (· ≤ N),
    ((lcmValues f N).factorization p : ℝ) * Real.log (p : ℝ)
  set A3 := ∑ p ∈ (prodValues f N).primeFactors.filter (fun p => ¬ p ≤ N),
    (((prodValues f N).factorization p : ℝ) - ((lcmValues f N).factorization p : ℝ)) *
      Real.log (p : ℝ)
  set A4 := ∑ p ∈ primesUpTo N, ((prodValues f N).factorization p : ℝ) * Real.log (p : ℝ) -
    (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)) -
    (N : ℝ) * (∑ p ∈ (primesUpTo N).filter
      (fun p => ¬ p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
      (jacobiSym ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0) p : ℝ) * Real.log (p : ℝ) / (p : ℝ))
  set A5 := (N : ℝ) * (∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ))
  set A6 := (N : ℝ) * (∑ p ∈ (primesUpTo N).filter
    (fun p => ¬ p ∣ 2 * (f.coeff 2).natAbs * ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0).natAbs),
    (jacobiSym ((f.coeff 1) ^ 2 - 4 * f.coeff 2 * f.coeff 0) p : ℝ) * Real.log (p : ℝ) / (p : ℝ))
  have hcomb : Real.log (lcmValues f N : ℝ) - (N : ℝ) * Real.log (N : ℝ) =
      A1 + A2 - A3 - A4 - A5 - A6 := by
    dsimp [A1, A2, A3, A4, A5, A6]
    linarith [hdecomp]
  have hb1 : |A1| ≤ C1 * (N : ℝ) := hlogP N hN1
  have hb2 : |A2| ≤ C2 * (N : ℝ) := by rw [abs_of_nonneg hsmallL_nn]; exact hsmallL N hN2
  have hb3 : |A3| ≤ C3 * (N : ℝ) := by rw [abs_of_nonneg hlarge_nn]; exact hlarge N hN
  have hb4 : |A4| ≤ C4 * (N : ℝ) := hsmallP N hN1
  have hb5 : |A5| ≤ C5 * (N : ℝ) := by
    dsimp [A5]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc (N : ℝ) * |∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)|
        ≤ (N : ℝ) * C5 := mul_le_mul_of_nonneg_left (hmert N hN1) (Nat.cast_nonneg N)
      _ = C5 * (N : ℝ) := mul_comm _ _
  have hb6 : |A6| ≤ C6 * (N : ℝ) := by
    dsimp [A6]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc _ ≤ (N : ℝ) * C6 := mul_le_mul_of_nonneg_left (hjac N hN1) (Nat.cast_nonneg N)
      _ = C6 * (N : ℝ) := mul_comm _ _
  rw [hcomb]
  calc |A1 + A2 - A3 - A4 - A5 - A6|
      ≤ |A1 + A2 - A3 - A4 - A5| + |A6| := abs_sub _ _
    _ ≤ |A1 + A2 - A3 - A4| + |A5| + |A6| := by gcongr; exact abs_sub _ _
    _ ≤ |A1 + A2 - A3| + |A4| + |A5| + |A6| := by gcongr; exact abs_sub _ _
    _ ≤ |A1 + A2| + |A3| + |A4| + |A5| + |A6| := by gcongr; exact abs_sub _ _
    _ ≤ |A1| + |A2| + |A3| + |A4| + |A5| + |A6| := by gcongr; exact abs_add_le _ _
    _ ≤ (C1 + C2 + C3 + C4 + C5 + C6) * (N : ℝ) := by linarith

private theorem cilleruelo_deg_two :
    ∀ f : ℤ[X], f.natDegree = 2 → Irreducible (f.map (Int.castRingHom ℚ)) →
      (fun N : ℕ => Real.log (lcmValues f N : ℝ)) ~[Filter.atTop]
        (fun N : ℕ => ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) := by
  intro f hd hf
  -- Reduce to positive leading coefficient
  have hmain_pos : ∀ g : ℤ[X], g.natDegree = 2 → Irreducible (g.map (Int.castRingHom ℚ)) →
      0 < g.coeff 2 →
      (fun N : ℕ => Real.log (lcmValues g N : ℝ)) ~[Filter.atTop]
        (fun N : ℕ => ((g.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) := by
    intro g hgd hg hg_pos
    have htarget : (fun N : ℕ => ((g.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) =
        (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) := by
      ext N; rw [hgd]; norm_num
    rw [htarget]
    obtain ⟨C, hC⟩ := cilleruelo_pos_leading g hgd hg hg_pos
    have hBigO : (fun N : ℕ => Real.log (lcmValues g N : ℝ) - (N : ℝ) * Real.log (N : ℝ)) =O[Filter.atTop]
        (fun N : ℕ => (N : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound (max C 0) ?_
      filter_upwards [hC] with N hN
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg N))
    have hLittleO : (fun N : ℕ => (N : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp (1 / c)) + 2)] with N hN
      have hN_ge : Real.exp (1 / c) ≤ (N : ℝ) := by
        have h1 : Real.exp (1 / c) ≤ (Nat.ceil (Real.exp (1 / c)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp (1 / c)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show _ ≤ N by omega)
        linarith
      have hlog_ge : 1 / c ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (Real.exp_pos (1 / c)) hN_ge
        rwa [Real.log_exp] at this
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := le_trans (by positivity) hlog_ge
      rw [Real.norm_of_nonneg (Nat.cast_nonneg N), Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hlog_nn)]
      have hc1 : 1 ≤ c * Real.log (N : ℝ) := by
        have := (div_le_iff₀ hc).mp hlog_ge
        linarith
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (c * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg N)
        _ = c * ((N : ℝ) * Real.log (N : ℝ)) := by ring
    exact hBigO.trans_isLittleO hLittleO
  have ha_ne : f.coeff 2 ≠ 0 := coeff_two_ne_zero f hd
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hneg_deg : (-f).natDegree = 2 := by rw [Polynomial.natDegree_neg, hd]
    have hneg_irred : Irreducible ((-f).map (Int.castRingHom ℚ)) := by
      rw [Polynomial.map_neg]
      have hassoc : Associated (f.map (Int.castRingHom ℚ)) (-(f.map (Int.castRingHom ℚ))) :=
        ⟨Units.mk (-1) (-1) (by ring) (by ring), by simp⟩
      exact hassoc.irreducible hf
    have hneg_pos : 0 < (-f).coeff 2 := by
      rw [Polynomial.coeff_neg]; omega
    have h_lcm_eq : ∀ N : ℕ, lcmValues (-f) N = lcmValues f N := by
      intro N
      unfold lcmValues
      congr 1
      ext n
      rw [Polynomial.eval_neg, Int.natAbs_neg]
    have hres := hmain_pos (-f) hneg_deg hneg_irred hneg_pos
    simpa [h_lcm_eq, hneg_deg, hd] using hres
  · exact hmain_pos f hd hf ha_pos

end

end OMA.P_arxiv_1911_00168_R1_H1

theorem OMA.solution : OMA.R_arxiv_1911_00168_R1.H1 :=
  OMA.P_arxiv_1911_00168_R1_H1.cilleruelo_deg_two

