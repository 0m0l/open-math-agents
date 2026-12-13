import OMAStatements.S_mo_480288
import Mathlib

/-!
# Proof of OMA.S_mo_480288.main

Establishes that for any `1 < a < 100 / 99`, the `x^(99/100)`-neighborhoods of
`(log x)^a`-smooth integers cover a `0` asymptotic proportion of `(x, 2x]`:
* Covering reduction bounds `coveredProportion x y` by `3 * x^(99/100 - 1)` times
  the count of `y`-smooth integers in `[1, 3x]`.
* Rankin's trick with exponent `σ = (1 - 1/a + 1/100) / 2 ∈ (0, 1/100)` bounds
  the smooth-number count by `(3x)^σ * ∏_{p ≤ y} (1 - p^(-σ))⁻¹`.
* Splitting primes at the fixed cutoff `2^(1/σ)` and bounding `∑_{m ≤ y} m^(-σ)`
  via MVT yields a bound `O(exp(C (log x)^(a(1 - σ)))) = o(x^δ)` since
  `a(1 - σ) < 1`, driving `coveredProportion` to `0`.
* Choosing `a ∈ (1 + ε, 100 / 99)` places `y x = (log x)^a` strictly inside the
  range `((log x)^(1 + ε), exp((log x)^(2/3)))` eventually.
-/

namespace OMA.Proof_mo_480288

open OMA.S_mo_480288 Filter

private lemma sum_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (1 - σ) / (1 - σ) := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, Nat.cast_zero]
    positivity
  | @succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [zero_add, Nat.cast_one, Real.one_rpow,
        Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, add_zero]
      exact le_div_self (by norm_num) (by linarith) (by linarith)
    · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      have hmvt : ∃ c ∈ Set.Ioo (M : ℝ) (M + 1 : ℝ),
          (1 - σ) * c ^ (-σ) = ((M + 1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ)) /
            ((M + 1 : ℝ) - M) := by
        refine exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - σ))
          (fun t : ℝ => (1 - σ) * t ^ (-σ)) (by linarith) ?_ ?_
        · intro t ht
          exact (Real.continuousAt_rpow_const t (1 - σ)
            (Or.inl (lt_of_lt_of_le hMpos ht.1).ne')).continuousWithinAt
        · intro t ht
          have ht0 : t ≠ 0 := (lt_trans hMpos ht.1).ne'
          have hd : HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * t ^ ((1 - σ) - 1)) t :=
            Real.hasDerivAt_rpow_const (Or.inl ht0)
          simpa [show (1 - σ) - 1 = -σ by ring] using hd
      rcases hmvt with ⟨c, ⟨hc1, hc2⟩, hslope⟩
      have hdenom : (M + 1 : ℝ) - M = 1 := by ring
      rw [hdenom, div_one] at hslope
      have hcpos : 0 < c := lt_trans hMpos hc1
      have hpow_le : ((M + 1 : ℝ)) ^ (-σ) ≤ c ^ (-σ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hcpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hcpos σ)
          (Real.rpow_le_rpow hcpos.le hc2.le hσ0.le)
      have hstep : (1 - σ) * ((M + 1 : ℝ)) ^ (-σ) ≤
          (M + 1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := by
        calc (1 - σ) * ((M + 1 : ℝ)) ^ (-σ)
            ≤ (1 - σ) * c ^ (-σ) := mul_le_mul_of_nonneg_left hpow_le (by linarith)
          _ = (M + 1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := hslope
      have hdiv : ((M + 1 : ℝ)) ^ (-σ) ≤
          ((M + 1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ)) / (1 - σ) :=
        (le_div_iff₀ (by linarith : 0 < 1 - σ)).mpr (by linarith)
      rw [sub_div] at hdiv
      push_cast
      linarith

private lemma inv_one_sub_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1t : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    have := Real.add_one_le_exp (2 * t)
    linarith
  have hprod2 : 1 ≤ (1 - t) * Real.exp (2 * t) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp h1t.le)
  rw [inv_le_iff_one_le_mul₀ h1t, mul_comm]
  exact hprod2

private lemma smooth_count_rankin {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (N : ℕ) {y : ℝ} (hy : 0 ≤ y) [DecidablePred (IsSmooth y)] :
    (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) ≤
      (N : ℝ) ^ σ * Real.exp (2 * (y ^ (1 - σ) / (1 - σ))) *
        ∏ p ∈ (Finset.Icc 2 ⌈(2 : ℝ) ^ (1 / σ)⌉₊).filter Nat.Prime,
          (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have hzero : ((Finset.Icc 1 0).filter (IsSmooth y)).card = 0 := by simp
    have hprod_nonneg : 0 ≤ ∏ p ∈ (Finset.Icc 2 ⌈(2 : ℝ) ^ (1 / σ)⌉₊).filter Nat.Prime,
        (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
      have hr1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      positivity
    rw [hzero]
    simp only [CharP.cast_eq_zero, Real.zero_rpow hσ0.ne', zero_mul]
    exact le_rfl
  · let S := (Finset.Icc 1 N).filter (IsSmooth y)
    let P := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
    let φ : (↥P → Fin (N + 1)) → ℕ := fun e => ∏ p : ↥P, (p.1) ^ (e p).1
    have hS_card : (S.card : ℝ) ≤ (N : ℝ) ^ σ * ∑ m ∈ S, (m : ℝ) ^ (-σ) := by
      rw [Finset.mul_sum]
      calc (S.card : ℝ) = ∑ _m ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ m ∈ S, (N : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          rw [Real.rpow_neg hmpos.le, ← div_eq_mul_inv]
          exact (one_le_div (Real.rpow_pos_of_pos hmpos σ)).mpr
            (Real.rpow_le_rpow hmpos.le (by exact_mod_cast hmN) hσ0.le)
    have hS_cov : ∀ m ∈ S, ∃ e : ↥P → Fin (N + 1), φ e = m := by
      intro m hm
      have hm_mem := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm_mem.1).2
      have hm0 : m ≠ 0 := by omega
      have hsm : IsSmooth y m := hm_mem.2
      have hsub : m.primeFactors ⊆ P := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        rcases hp with ⟨hp_prime, hp_dvd, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, ?_⟩, hp_prime⟩
        exact Nat.le_floor (hsm.2 p hp_prime hp_dvd)
      have hlt : ∀ p : ↥P, m.factorization p.1 < N + 1 := by
        intro p
        have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
        have hpow_dvd : p.1 ^ (m.factorization p.1) ∣ m := Nat.ordProj_dvd m p.1
        have hpow_le : p.1 ^ (m.factorization p.1) ≤ m := Nat.le_of_dvd (by omega) hpow_dvd
        have h2pow : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
        have hp2 : 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        omega
      refine ⟨fun p => ⟨m.factorization p.1, hlt p⟩, ?_⟩
      change (∏ p : ↥P, (p.1) ^ (m.factorization p.1)) = m
      rw [Finset.prod_coe_sort P (fun p => p ^ (m.factorization p))]
      have hprod_sub : ∏ p ∈ P, p ^ (m.factorization p) =
          ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        refine (Finset.prod_subset hsub ?_).symm
        intro p hpP hp_not
        have hndvd : ¬ p ∣ m := fun hdvd =>
          hp_not (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hdvd, hm0⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
      rw [hprod_sub]
      exact Nat.prod_factorization_pow_eq_self hm0
    have hsum_le_e : ∑ m ∈ S, (m : ℝ) ^ (-σ) ≤
        ∑ e : ↥P → Fin (N + 1), (φ e : ℝ) ^ (-σ) := by
      have hchoose : ∀ m : ↥S, ∃ e : ↥P → Fin (N + 1), φ e = m.1 := fun m => hS_cov m.1 m.2
      choose ψ hψ using hchoose
      have hψ_inj : Function.Injective ψ := by
        intro m₁ m₂ h
        exact Subtype.ext (by rw [← hψ m₁, ← hψ m₂, h])
      calc ∑ m ∈ S, (m : ℝ) ^ (-σ)
          = ∑ m ∈ S.attach, (φ (ψ m) : ℝ) ^ (-σ) := by
            rw [← Finset.sum_attach S (fun m => (m : ℝ) ^ (-σ))]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hψ m]
        _ = ∑ e ∈ S.attach.image ψ, (φ e : ℝ) ^ (-σ) := by
            rw [Finset.sum_image (fun m₁ _ m₂ _ h => hψ_inj h)]
        _ ≤ ∑ e : ↥P → Fin (N + 1), (φ e : ℝ) ^ (-σ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
            intro e _ _
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hprod_eval : ∑ e : ↥P → Fin (N + 1), (φ e : ℝ) ^ (-σ) =
        ∏ p : ↥P, ∑ k : Fin (N + 1), ((p.1 : ℝ) ^ (-σ)) ^ k.1 := by
      have hterm : ∀ e : ↥P → Fin (N + 1),
          (φ e : ℝ) ^ (-σ) = ∏ p : ↥P, ((p.1 : ℝ) ^ (-σ)) ^ (e p).1 := by
        intro e
        simp only [φ, Nat.cast_prod, Nat.cast_pow]
        rw [← Real.finsetProd_rpow Finset.univ (fun p : ↥P => ((p.1 : ℝ) ^ (e p).1))
          (fun p _ => pow_nonneg (Nat.cast_nonneg _) _)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hp0 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
        rw [← Real.rpow_natCast (p.1 : ℝ) (e p).1, ← Real.rpow_mul hp0,
          ← Real.rpow_natCast ((p.1 : ℝ) ^ (-σ)) (e p).1, ← Real.rpow_mul hp0, mul_comm]
      simp_rw [hterm]
      exact (Fintype.prod_sum (fun (p : ↥P) (k : Fin (N + 1)) => ((p.1 : ℝ) ^ (-σ)) ^ k.1)).symm
    have hgeom : ∀ p : ↥P,
        ∑ k : Fin (N + 1), ((p.1 : ℝ) ^ (-σ)) ^ k.1 ≤ (1 - (p.1 : ℝ) ^ (-σ))⁻¹ := by
      intro p
      have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
      have hp1 : (1 : ℝ) < p.1 := by exact_mod_cast hp_prime.one_lt
      have hr0 : 0 ≤ (p.1 : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
      have hr1 : (p.1 : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      rw [Fin.sum_univ_eq_sum_range (fun k => ((p.1 : ℝ) ^ (-σ)) ^ k), geom_sum_eq hr1.ne]
      have hrew : (((p.1 : ℝ) ^ (-σ)) ^ (N + 1) - 1) / ((p.1 : ℝ) ^ (-σ) - 1) =
          (1 - ((p.1 : ℝ) ^ (-σ)) ^ (N + 1)) / (1 - (p.1 : ℝ) ^ (-σ)) := by
        have hne1 : 1 - (p.1 : ℝ) ^ (-σ) ≠ 0 := by linarith
        have hne2 : (p.1 : ℝ) ^ (-σ) - 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      rw [hrew, div_le_iff₀ (by linarith : 0 < 1 - (p.1 : ℝ) ^ (-σ)),
        inv_mul_cancel₀ (by linarith : 1 - (p.1 : ℝ) ^ (-σ) ≠ 0)]
      linarith [pow_nonneg hr0 (N + 1)]
    have hprod_le : ∑ m ∈ S, (m : ℝ) ^ (-σ) ≤
        ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine hsum_le_e.trans ?_
      rw [hprod_eval, ← Finset.prod_coe_sort P (fun p => (1 - (p : ℝ) ^ (-σ))⁻¹)]
      refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => hgeom p)
      exact Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / σ)⌉₊
    let P_small := P.filter (fun p => p ≤ P₀)
    let P_large := P.filter (fun p => P₀ < p)
    have hsplit : ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ =
        (∏ p ∈ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹) *
          (∏ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
      have hnot : P.filter (fun p => ¬ p ≤ P₀) = P_large := by
        ext p; simp [P_large, not_le]
      rw [← hnot]
      exact (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ P₀)
        (fun p => (1 - (p : ℝ) ^ (-σ))⁻¹)).symm
    let P_cut := (Finset.Icc 2 P₀).filter Nat.Prime
    have hsmall_sub : P_small ⊆ P_cut := by
      intro p hp
      have hpm := Finset.mem_filter.mp hp
      have hpP := Finset.mem_filter.mp hpm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.2.two_le, hpm.2⟩, hpP.2⟩
    have hP_small_nonneg : 0 ≤ ∏ p ∈ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_lt
      have hr1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      positivity
    have hsmall_le : ∏ p ∈ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
        ∏ p ∈ P_cut, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      have hfact : ∏ p ∈ P_cut, (1 - (p : ℝ) ^ (-σ))⁻¹ =
          (∏ p ∈ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹) *
            (∏ p ∈ P_cut \ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹) :=
        (Finset.prod_sdiff hsmall_sub).symm.trans (mul_comm _ _)
      rw [hfact]
      refine le_mul_of_one_le_right hP_small_nonneg ?_
      refine Finset.one_le_prod fun p hp => ?_
      have hp_prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
      have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
      have hr1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - (p : ℝ) ^ (-σ))]
      linarith
    have hlarge_le : ∏ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
        Real.exp (2 * (y ^ (1 - σ) / (1 - σ))) := by
      have hterm : ∀ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
        intro p hp
        have hpm := Finset.mem_filter.mp hp
        have hP₀p : P₀ < p := hpm.2
        have h2p : (2 : ℝ) ^ (1 / σ) ≤ p := by
          have hceil : (2 : ℝ) ^ (1 / σ) ≤ P₀ := Nat.le_ceil _
          exact hceil.trans (by exact_mod_cast hP₀p.le)
        have hp_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
          have hpow : (2 : ℝ) ≤ (p : ℝ) ^ σ := by
            calc (2 : ℝ)
                = ((2 : ℝ) ^ (1 / σ)) ^ σ := by
                  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hσ0.ne', Real.rpow_one]
              _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) h2p hσ0.le
          rw [Real.rpow_neg (Nat.cast_nonneg _)]
          exact (inv_anti₀ (by norm_num) hpow).trans_eq (by norm_num)
        exact inv_one_sub_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp_half
      have hprod_exp : ∏ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
          ∏ p ∈ P_large, Real.exp (2 * (p : ℝ) ^ (-σ)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) hterm
        have hp_prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
        have hr1 : (p : ℝ) ^ (-σ) < 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
        positivity
      have hsum_P_large : ∑ p ∈ P_large, (p : ℝ) ^ (-σ) ≤ y ^ (1 - σ) / (1 - σ) := by
        have hsub : P_large ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have h1 : ∑ p ∈ P_large, (p : ℝ) ^ (-σ) ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (m : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h2 : ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (m : ℝ) ^ (-σ) ≤ (⌊y⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) :=
          sum_rpow_neg_le hσ0 hσ1 ⌊y⌋₊
        have h3 : (⌊y⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) ≤ y ^ (1 - σ) / (1 - σ) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hy) (by linarith))
            (by linarith)
        exact h1.trans (h2.trans h3)
      calc ∏ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ ∏ p ∈ P_large, Real.exp (2 * (p : ℝ) ^ (-σ)) := hprod_exp
        _ = Real.exp (∑ p ∈ P_large, 2 * (p : ℝ) ^ (-σ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * ∑ p ∈ P_large, (p : ℝ) ^ (-σ)) := by rw [← Finset.mul_sum]
        _ ≤ Real.exp (2 * (y ^ (1 - σ) / (1 - σ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_P_large (by norm_num))
    have hsmall_nonneg : 0 ≤ ∏ p ∈ P_cut, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
      have hr1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      positivity
    calc (S.card : ℝ)
        ≤ (N : ℝ) ^ σ * ∑ m ∈ S, (m : ℝ) ^ (-σ) := hS_card
      _ ≤ (N : ℝ) ^ σ * (∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (N : ℝ) ^ σ * ((∏ p ∈ P_small, (1 - (p : ℝ) ^ (-σ))⁻¹) *
            (∏ p ∈ P_large, (1 - (p : ℝ) ^ (-σ))⁻¹)) := by rw [hsplit]
      _ ≤ (N : ℝ) ^ σ * ((∏ p ∈ P_cut, (1 - (p : ℝ) ^ (-σ))⁻¹) *
            Real.exp (2 * (y ^ (1 - σ) / (1 - σ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact mul_le_mul hsmall_le hlarge_le
            (Finset.prod_nonneg fun p hp => by
              have hp1 : (1 : ℝ) < p := by
                exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_lt
              have hr1 : (p : ℝ) ^ (-σ) < 1 := by
                rw [Real.rpow_neg (by positivity)]
                exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
              positivity)
            hsmall_nonneg
      _ = (N : ℝ) ^ σ * Real.exp (2 * (y ^ (1 - σ) / (1 - σ))) *
            ∏ p ∈ P_cut, (1 - (p : ℝ) ^ (-σ))⁻¹ := by ring

private lemma coveredProportion_le {x : ℕ} (hx1 : 1 ≤ x) (y : ℝ) [DecidablePred (IsSmooth y)] :
    coveredProportion x y ≤
      (((Finset.Icc 1 (3 * x)).filter (IsSmooth y)).card : ℝ) *
        (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
  classical
  let H : ℝ := (x : ℝ) ^ (99 / 100 : ℝ)
  have hx_real : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hH1 : 1 ≤ H := Real.one_le_rpow hx_real (by norm_num)
  have hHx : H ≤ x := by
    simpa [H, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx_real
      (by norm_num : (99 / 100 : ℝ) ≤ 1)
  let S := (Finset.Icc 1 (3 * x)).filter (IsSmooth y)
  unfold coveredProportion
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub_mem : ∀ n : ℕ, n ∈ Finset.Ioc x (2 * x) →
      (∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - (n : ℝ)| ≤ H) →
      n ∈ S.biUnion fun m => Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊) := by
    intro n hn_ioc ⟨m, hm_sm, hm_dist⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨_hxn, hn2x⟩
    have hm_pos : 1 ≤ m := hm_sm.1
    have hmn_le : (m : ℝ) - (n : ℝ) ≤ H := (abs_le.mp hm_dist).2
    have hnm_le : (n : ℝ) - (m : ℝ) ≤ H := by linarith [(abs_le.mp hm_dist).1]
    have hm3x : m ≤ 3 * x := by
      have hreal : (m : ℝ) ≤ ((3 * x : ℕ) : ℝ) := by
        push_cast
        have hn_real : (n : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hn2x
        linarith
      exact Nat.cast_le.mp hreal
    refine Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm3x⟩, hm_sm⟩, ?_⟩
    rw [Finset.mem_Icc]
    by_cases hmn : m ≤ n
    · have hdiff : n - m ≤ ⌊H⌋₊ := Nat.le_floor (by
        have : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
        linarith)
      omega
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hdiff : m - n ≤ ⌊H⌋₊ := Nat.le_floor (by
        have : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by rw [Nat.cast_sub hnm]
        linarith)
      omega
  have hunion_card : (S.biUnion fun m => Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊)).card ≤
      S.card * (2 * ⌊H⌋₊ + 1) := by
    calc (S.biUnion fun m => Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊)).card
        ≤ ∑ m ∈ S, (Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊)).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ S, (2 * ⌊H⌋₊ + 1) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Nat.card_Icc]
          omega
      _ = S.card * (2 * ⌊H⌋₊ + 1) := by simp
  have hfloor : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le (by positivity)
  have h3H : 2 * (⌊H⌋₊ : ℝ) + 1 ≤ 3 * H := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3H (Nat.cast_nonneg _))
  have hcard_nat : ((Finset.Ioc x (2 * x) >>= fun a : ℕ => pure (a : ℝ)).filter fun n =>
      ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ (x : ℝ) ^ (99 / 100 : ℝ)).card ≤
      S.card * (2 * ⌊H⌋₊ + 1) := by
    calc ((Finset.Ioc x (2 * x) >>= fun a : ℕ => pure (a : ℝ)).filter fun n =>
            ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ (x : ℝ) ^ (99 / 100 : ℝ)).card
        ≤ ((S.biUnion fun m => Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊)).image (Nat.cast : ℕ → ℝ)).card := by
          refine Finset.card_le_card fun r hr => ?_
          rcases Finset.mem_filter.mp hr with ⟨hr_bind, hr_ex⟩
          change r ∈ (Finset.Ioc x (2 * x)).sup (fun a : ℕ => ({(a : ℝ)} : Finset ℝ)) at hr_bind
          rw [Finset.mem_sup] at hr_bind
          rcases hr_bind with ⟨n, hn_ioc, hn_mem⟩
          rw [Finset.mem_singleton] at hn_mem
          subst hn_mem
          exact Finset.mem_image_of_mem Nat.cast (hsub_mem n hn_ioc hr_ex)
      _ ≤ (S.biUnion fun m => Finset.Icc (m - ⌊H⌋₊) (m + ⌊H⌋₊)).card := Finset.card_image_le
      _ ≤ S.card * (2 * ⌊H⌋₊ + 1) := hunion_card
  exact_mod_cast hcard_nat

private lemma tendsto_coveredProportion_rpow {a : ℝ} (ha1 : 1 < a) (ha2 : a < 100 / 99) :
    Tendsto (fun x : ℕ => coveredProportion x (Real.log x ^ a)) atTop (nhds 0) := by
  classical
  have ha0 : 0 < a := by linarith
  have h1a_gt : 99 / 100 < 1 / a := by
    have := (one_div_lt_one_div (by norm_num : (0 : ℝ) < 100 / 99) ha0).mpr ha2
    norm_num at this
    simpa [one_div] using this
  have h1a_lt : 1 / a < 1 := (div_lt_one ha0).mpr ha1
  let σ : ℝ := (1 - 1 / a + 1 / 100) / 2
  have hσ_gt : 1 - 1 / a < σ := by
    dsimp only [σ]; linarith
  have hσ_lt : σ < 1 / 100 := by
    dsimp only [σ]; linarith
  have hσ0 : 0 < σ := by
    dsimp only [σ]; linarith
  have hσ1 : σ < 1 := by linarith
  let δ : ℝ := (1 / 100 - σ) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith
  let β : ℝ := a * (1 - σ)
  have hβ : β < 1 := by
    have h1σ : 1 - σ < 1 / a := by linarith
    calc β = a * (1 - σ) := rfl
      _ < a * (1 / a) := mul_lt_mul_of_pos_left h1σ ha0
      _ = 1 := mul_one_div_cancel ha0.ne'
  let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / σ)⌉₊
  let C₀ : ℝ := ∏ p ∈ (Finset.Icc 2 P₀).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹
  let C₁ : ℝ := (3 : ℝ) ^ σ * C₀ * 3
  have hC₀_nonneg : 0 ≤ C₀ := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
    have hr1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
    positivity
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hlog_top : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_neg_zero : Tendsto (fun x : ℕ => (Real.log x) ^ (β - 1)) atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (-(1 - β))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)
    have h1 : Tendsto (fun t : ℝ => t ^ (β - 1)) atTop (nhds 0) :=
      h0.congr fun t => by rw [show -(1 - β) = β - 1 by ring]
    exact h1.comp hlog_top
  have hev_log : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log x := hlog_top.eventually_ge_atTop 1
  have hev_x : ∀ᶠ x : ℕ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hev_small : ∀ᶠ x : ℕ in atTop, (Real.log x) ^ (β - 1) ≤ δ * (1 - σ) / 2 :=
    hpow_neg_zero.eventually (Iic_mem_nhds (by positivity))
  have hev_bound : ∀ᶠ x : ℕ in atTop,
      0 ≤ coveredProportion x (Real.log x ^ a) ∧
      coveredProportion x (Real.log x ^ a) ≤ C₁ * (x : ℝ) ^ (-δ) := by
    filter_upwards [hev_log, hev_x, hev_small] with x hxlog hx1 hxsmall
    have hy0 : 0 ≤ Real.log x ^ a := Real.rpow_nonneg (by linarith) a
    constructor
    · unfold coveredProportion
      positivity
    · have hcov := coveredProportion_le hx1 (Real.log x ^ a)
      have hrankin := smooth_count_rankin hσ0 hσ1 (3 * x) hy0
      have hy_pow : (Real.log x ^ a) ^ (1 - σ) = (Real.log x) ^ β := by
        rw [← Real.rpow_mul (by linarith)]
      have hexp_le : 2 * ((Real.log x ^ a) ^ (1 - σ) / (1 - σ)) ≤ δ * Real.log x := by
        rw [hy_pow]
        have h1 : (Real.log x) ^ β = (Real.log x) ^ (β - 1) * Real.log x := by
          have hxlog_pos : 0 < Real.log x := by linarith
          calc (Real.log x) ^ β
              = (Real.log x) ^ ((β - 1) + 1) := by ring_nf
            _ = (Real.log x) ^ (β - 1) * (Real.log x) ^ (1 : ℝ) := Real.rpow_add hxlog_pos _ _
            _ = (Real.log x) ^ (β - 1) * Real.log x := by rw [Real.rpow_one]
        have h2 : (Real.log x) ^ β ≤ (δ * (1 - σ) / 2) * Real.log x := by
          rw [h1]
          exact mul_le_mul_of_nonneg_right hxsmall (by linarith)
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - σ)]
        linarith
      have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
      have hexp_x : Real.exp (2 * ((Real.log x ^ a) ^ (1 - σ) / (1 - σ))) ≤ (x : ℝ) ^ δ := by
        calc Real.exp (2 * ((Real.log x ^ a) ^ (1 - σ) / (1 - σ)))
            ≤ Real.exp (δ * Real.log x) := Real.exp_le_exp.mpr hexp_le
          _ = (x : ℝ) ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
      have h3x : (((3 * x : ℕ) : ℝ) ^ σ) = (3 : ℝ) ^ σ * (x : ℝ) ^ σ := by
        push_cast
        exact Real.mul_rpow (by norm_num) hxpos.le
      have hsmooth_le : (((Finset.Icc 1 (3 * x)).filter (IsSmooth (Real.log x ^ a))).card : ℝ) ≤
          ((3 : ℝ) ^ σ * C₀) * ((x : ℝ) ^ σ * (x : ℝ) ^ δ) := by
        calc (((Finset.Icc 1 (3 * x)).filter (IsSmooth (Real.log x ^ a))).card : ℝ)
            ≤ ((3 * x : ℕ) : ℝ) ^ σ * Real.exp (2 * ((Real.log x ^ a) ^ (1 - σ) / (1 - σ))) * C₀ :=
                hrankin
          _ ≤ ((3 : ℝ) ^ σ * (x : ℝ) ^ σ) * (x : ℝ) ^ δ * C₀ := by
              rw [h3x]
              refine mul_le_mul_of_nonneg_right ?_ hC₀_nonneg
              exact mul_le_mul_of_nonneg_left hexp_x (by positivity)
          _ = ((3 : ℝ) ^ σ * C₀) * ((x : ℝ) ^ σ * (x : ℝ) ^ δ) := by ring
      have hpow_comb : ((x : ℝ) ^ σ * (x : ℝ) ^ δ) * (x : ℝ) ^ (99 / 100 : ℝ) / (x : ℝ) =
          (x : ℝ) ^ (-δ) := by
        calc ((x : ℝ) ^ σ * (x : ℝ) ^ δ) * (x : ℝ) ^ (99 / 100 : ℝ) / (x : ℝ)
            = (x : ℝ) ^ (σ + δ + 99 / 100) * (x : ℝ) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, Real.rpow_neg hxpos.le,
                Real.rpow_one, div_eq_mul_inv]
          _ = (x : ℝ) ^ (σ + δ + 99 / 100 - 1) := by
              rw [← Real.rpow_add hxpos, sub_eq_add_neg]
          _ = (x : ℝ) ^ (-δ) := by
              congr 1
              dsimp only [δ]
              ring
      calc coveredProportion x (Real.log x ^ a)
          ≤ (((Finset.Icc 1 (3 * x)).filter (IsSmooth (Real.log x ^ a))).card : ℝ) *
              (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := hcov
        _ ≤ (((3 : ℝ) ^ σ * C₀) * ((x : ℝ) ^ σ * (x : ℝ) ^ δ)) *
              (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
              refine div_le_div_of_nonneg_right ?_ hxpos.le
              exact mul_le_mul_of_nonneg_right hsmooth_le (by positivity)
        _ = C₁ * (((x : ℝ) ^ σ * (x : ℝ) ^ δ) * (x : ℝ) ^ (99 / 100 : ℝ) / x) := by
              simp only [C₁]
              ring
        _ = C₁ * (x : ℝ) ^ (-δ) := by rw [hpow_comb]
  have hlim : Tendsto (fun x : ℕ => C₁ * (x : ℝ) ^ (-δ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℕ => (x : ℝ) ^ (-δ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using h0.const_mul C₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hev_bound.mono fun _ h => h.1) (hev_bound.mono fun _ h => h.2)

end OMA.Proof_mo_480288

theorem OMA.solution : type_of% @OMA.S_mo_480288.main := by
  refine ⟨fun a ha1 ha2 => OMA.Proof_mo_480288.tendsto_coveredProportion_rpow ha1 ha2, ?_⟩
  intro ε hε0 hε1
  let a : ℝ := 1 + ε + (1 / 99 - ε) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith
  have ha2 : a < 100 / 99 := by dsimp only [a]; linarith
  have hεa : 1 + ε < a := by dsimp only [a]; linarith
  refine ⟨fun x => Real.log x ^ a, ?_,
    OMA.Proof_mo_480288.tendsto_coveredProportion_rpow ha1 ha2⟩
  have hlog_top : Filter.Tendsto (fun x : ℕ => Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ x : ℕ in Filter.atTop, 7 ^ (3 / 2 : ℝ) < Real.log x :=
    hlog_top.eventually_gt_atTop (7 ^ (3 / 2 : ℝ))
  filter_upwards [hev_log] with x hxlog
  have hxlog1 : 1 < Real.log x := by
    have h1 : (1 : ℝ) ≤ 7 ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hxlog1 hεa, ?_⟩
  let t : ℝ := Real.log x ^ (2 / 3 : ℝ)
  have ht7 : 7 < t := by
    calc (7 : ℝ) = (7 ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ < Real.log x ^ (2 / 3 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hxlog (by norm_num)
  have ht1 : 1 ≤ t := by linarith
  have hpow : Real.log x ^ a = t ^ (3 * a / 2) := by
    dsimp only [t]
    rw [← Real.rpow_mul (by linarith)]
    congr 1
    ring
  have hpow_le : t ^ (3 * a / 2) ≤ t ^ 2 := by
    have hexp : 3 * a / 2 ≤ (2 : ℝ) := by linarith
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht1 hexp
  have hfact := Real.pow_div_factorial_le_exp t (by linarith) 3
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [h3] at hfact
  have hstrict : t ^ 2 < t ^ 3 / 6 := by nlinarith
  linarith
