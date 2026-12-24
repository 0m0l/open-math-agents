import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2
import Mathlib

/-!
# Complete Unconditional Proof of `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R2.H2` (High-Altitude Log-Abundancy & Convexity Bridge)

Combines the prime-power log-abundancy proxy (adapted under Apache-2.0 from Jonas Whidden /
`kimihiro64/Robin1984`) with the convex slope overhang bound (`≤ 1 / ⌊H⌋₊`), proving
unconditionally that for every `m > 5040` with `74500 ≤ log m`, the 1D upper and lower prime
benchmarks at `H = log m` imply `σ_1(m) < e^γ · m · log(log m)` (`0 sorryAx`).
-/

namespace AuxLagariasHighBridge

open Real Finset
open scoped ArithmeticFunction.sigma

lemma epure_term_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1p_lt1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr h1p_lt1)
  linarith

lemma epure_term_le_telescoping {p : ℕ} (hp : p.Prime) :
    -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp_pos.ne']
  have hinv : (((p : ℝ) - 1) / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hneg_log : -Real.log (1 - 1 / (p : ℝ)) = Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hsub, ← Real.log_inv, hinv]
  have h_upper : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (p : ℝ) / ((p : ℝ) - 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos hp1_pos)
  have h_alg : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
    field_simp [hp1_pos.ne']
    ring
  linarith

lemma sum_Ioc_telescoping (N : ℕ) (hN : 1 ≤ N) :
    ∀ M : ℕ, ∑ n ∈ Finset.Ioc N (N + M), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / (N : ℝ) := by
  intro M
  induction M with
  | zero =>
    rw [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty]
    positivity
  | succ k hk =>
    have hexact : ∀ m : ℕ,
        ∑ n ∈ Finset.Ioc N (N + m), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (N : ℝ) - 1 / ((N : ℝ) + m) := by
      intro m
      induction m with
      | zero => simp
      | succ j hj =>
        have hIoc : Finset.Ioc N (N + (j + 1)) = insert (N + j + 1) (Finset.Ioc N (N + j)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega), hj]
        push_cast
        ring
    rw [hexact (k + 1)]
    have hpos : 0 ≤ 1 / ((N : ℝ) + ↑(k + 1)) := by positivity
    linarith

lemma convex_slope_cantilever_overhang {N : ℕ} (hN : 1 ≤ N) (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p) :
    (∑ p ∈ T, -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) ≤
      (∑ p ∈ Nat.primesLE N, -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) + 1 / (N : ℝ) := by
  classical
  set f : ℕ → ℝ := fun p => -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))
  have hsplit : T = (T ∩ Nat.primesLE N) ∪ (T \ Nat.primesLE N) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (T ∩ Nat.primesLE N) (T \ Nat.primesLE N) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hp1 hp2
    exact hp2.2 hp1.2
  have hsum_split : ∑ p ∈ T, f p = ∑ p ∈ T ∩ Nat.primesLE N, f p + ∑ p ∈ T \ Nat.primesLE N, f p := by
    conv_lhs => rw [hsplit]
    exact Finset.sum_union hdisj
  have hinter_le : ∑ p ∈ T ∩ Nat.primesLE N, f p ≤ ∑ p ∈ Nat.primesLE N, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p hp _ => epure_term_nonneg (Nat.prime_of_mem_primesLE hp))
  set M := T.sup id
  have h_sub_Ioc : T \ Nat.primesLE N ⊆ Finset.Ioc N (N + M) := by
    intro p hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE] at hp
    have hpT : p ∈ T := hp.1
    have hp_prime : p.Prime := hT p hpT
    have hp_gt : N < p := by
      by_contra hle
      exact hp.2 ⟨Nat.le_of_not_lt hle, hp_prime⟩
    have hp_le_M : p ≤ M := Finset.le_sup (f := id) hpT
    simp only [Finset.mem_Ioc]
    omega
  have hoverhang_le : ∑ p ∈ T \ Nat.primesLE N, f p ≤ 1 / (N : ℝ) := by
    calc ∑ p ∈ T \ Nat.primesLE N, f p
        ≤ ∑ p ∈ T \ Nat.primesLE N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact epure_term_le_telescoping (hT p (Finset.mem_sdiff.mp hp).1)
      _ ≤ ∑ n ∈ Finset.Ioc N (N + M), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg h_sub_Ioc fun n hn _ => ?_
          have hn2 : (2 : ℝ) ≤ n := by
            have : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            exact_mod_cast this
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ ≤ 1 / (N : ℝ) := sum_Ioc_telescoping N hN M
  linarith

lemma prime_ref_atom_sign {u v : ℝ} (hu : 1 < u) (hv : 1 < v) :
    (u ≤ v → 0 ≤ 1 / u - Real.log u / (v * Real.log v)) ∧
      (v ≤ u → 1 / u - Real.log u / (v * Real.log v) ≤ 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) * (u * (v * Real.log v)) =
      v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  · intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u ≤ v * Real.log v := by gcongr
    nlinarith
  · intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v ≤ u * Real.log u := by gcongr
    nlinarith

lemma absent_prime_cost {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (hpH : p ≤ H / 2) :
    p⁻¹ ^ 2 ≤ 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLog : Real.log p ≤ Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) ≤ 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H ≤ 1 / (2 * p) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : p⁻¹ ^ 2 ≤ 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < p⁻¹ := inv_pos.mpr hpPos
    have hInvLe : p⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : ℝ) * p⁻¹ := by ring
    rw [hEq]
    nlinarith
  linarith

lemma exponent_proxy_plus_cost_le_benchmark {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (a : ℕ) :
    (if a = 0 then 0 else 1 / p - (a : ℝ) * Real.log p / (H * Real.log H) - p⁻¹ ^ (a + 1)) +
      (if p ≤ H / 2 then min (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2) else 0) ≤
    (if p ≤ H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 ≤ Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 ≤ p⁻¹ ^ (a + 1) := by positivity
  have hSigns := prime_ref_atom_sign hpOne hHOne
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl, zero_add]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (absent_prime_cost hH hp hpHalf)
    · rw [if_neg hpHalf]
      split_ifs with hpFull
      · exact hSigns.1 hpFull
      · exact le_rfl
  · have haOne : 1 ≤ a := by omega
    have haReal : (1 : ℝ) ≤ a := by exact_mod_cast haOne
    rw [if_neg ha]
    have hMul : (a : ℝ) * Real.log p / (H * Real.log H) = (a : ℝ) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      · subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) ((p ^ 2)⁻¹)]
      · have haTwo : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2)
        nlinarith
    · rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p ≤ H
      · rw [if_pos hpFull]
        nlinarith
      · rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith

lemma complete_exponent_proxy_bound {H : ℝ} (hH : 2 ≤ H) (a : ℕ → ℕ) (S : Finset ℕ)
    (hPrime : ∀ p ∈ S, Nat.Prime p)
    (hContains : ∀ p ∈ Nat.primesLE ⌊H⌋₊, p ∈ S) :
    (∑ p ∈ S, (if a p = 0 then 0 else 1 / (p : ℝ) - (a p : ℝ) * Real.log (p : ℝ) / (H * Real.log H) - (p : ℝ)⁻¹ ^ (a p + 1))) +
      (∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2)) ≤
    ∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - Real.log (p : ℝ) / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 ≤ H := by linarith
  have hHalfNonneg : 0 ≤ H / 2 := by linarith
  have hSubset : Nat.primesLE ⌊H⌋₊ ⊆ S := hContains
  have hHalfSubset : Nat.primesLE ⌊H / 2⌋₊ ⊆ S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 ≤ H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    exponent_proxy_plus_cost_le_benchmark (p := (p : ℝ)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : ℝ) (hy : 0 ≤ y) (hSub : Nat.primesLE ⌊y⌋₊ ⊆ S) :
      S.filter (fun p : ℕ => (p : ℝ) ≤ y) = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨Nat.le_floor hp.2, hPrime p hp.1⟩
    · intro hp
      exact ⟨hSub (Nat.mem_primesLE.mpr hp), (Nat.le_floor_iff hy).mp hp.1⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum

lemma one_sub_prime_inv_pow_pos {p : ℕ} (hp : 1 < (p : ℝ)) {j : ℕ} (hj : 0 < j) :
    0 < 1 - (p : ℝ)⁻¹ ^ j := by
  have hp_nonneg : 0 ≤ (p : ℝ) := by linarith
  have hpow_gt : 1 < (p : ℝ) ^ j := (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  rw [inv_pow]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow_gt)

lemma log_abundancy_le_actual_proxy {n : ℕ} (hn : n ≠ 0) (H : ℝ) :
    Real.log ((σ 1 n : ℝ) / n) ≤
      (∑ p ∈ n.factorization.support, -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      (∑ p ∈ n.factorization.support,
        (if n.factorization p = 0 then 0
         else 1 / (p : ℝ) - (n.factorization p : ℝ) * Real.log (p : ℝ) / (H * Real.log H) -
           (p : ℝ)⁻¹ ^ (n.factorization p + 1))) +
      Real.log (n : ℝ) / (H * Real.log H) := by
  classical
  let localGain : ℕ → ℝ := fun p =>
    (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i) / ((p : ℝ) ^ n.factorization p)
  have hPrime (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hlocal_pos : ∀ p ∈ n.factorization.support, 0 < localGain p := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hPrime p hp).pos
    have hnum : 0 < ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i :=
      Finset.sum_pos (fun i _ => pow_pos hp_pos i) ⟨0, by simp⟩
    exact div_pos hnum (pow_pos hp_pos _)
  have hsigma : (σ 1 n : ℝ) / n = ∏ p ∈ n.factorization.support, localGain p := by
    have hs : (σ 1 n : ℝ) = ∏ p ∈ n.factorization.support,
        ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i := by
      have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (n := n) hn
      rw [h]; simp [Nat.support_factorization]
    have hn_prod : (n : ℝ) = ∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p := by
      have hNat : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
      exact_mod_cast hNat.symm
    rw [hs, hn_prod, Finset.prod_div_distrib]
  have hlog_eq : Real.log ((σ 1 n : ℝ) / n) = ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [hsigma, Real.log_prod (fun p hp => (hlocal_pos p hp).ne')]
  have hgain_bound : ∀ p ∈ n.factorization.support,
      Real.log (localGain p) ≤
        -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) +
          (1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) := by
    intro p hp
    have hpr := hPrime p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    set a := n.factorization p
    have h1_pos : 0 < 1 - (p : ℝ)⁻¹ ^ (a + 1) := one_sub_prime_inv_pow_pos hp1 (Nat.succ_pos a)
    have h0_pos : 0 < 1 - 1 / (p : ℝ) := by
      simpa [one_div] using one_sub_prime_inv_pow_pos hp1 (by decide : 0 < 1)
    have hgeom : localGain p = (1 - (p : ℝ)⁻¹ ^ (a + 1)) / (1 - 1 / (p : ℝ)) := by
      dsimp [localGain]
      rw [geom_sum_eq hp1.ne', inv_pow]
      field_simp [hp_pos.ne', (sub_ne_zero.mpr hp1.ne')]
      ring
    rw [hgeom, Real.log_div h1_pos.ne' h0_pos.ne']
    have hlog_le := Real.log_le_sub_one_of_pos h1_pos
    linarith
  have hsum_le := Finset.sum_le_sum hgain_bound
  rw [← hlog_eq, Finset.sum_add_distrib] at hsum_le
  have hHeight : (∑ p ∈ n.factorization.support,
      (n.factorization p : ℝ) * Real.log (p : ℝ) / (H * Real.log H)) =
      Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : (∑ p ∈ n.factorization.support,
      (if n.factorization p = 0 then 0
       else 1 / (p : ℝ) - (n.factorization p : ℝ) * Real.log (p : ℝ) / (H * Real.log H) -
         (p : ℝ)⁻¹ ^ (n.factorization p + 1))) =
      (∑ p ∈ n.factorization.support, (1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (n.factorization p + 1))) -
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← hHeight, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [if_neg (Finsupp.mem_support_iff.mp hp)]
    ring
  linarith

end AuxLagariasHighBridge

open Real Finset AuxLagariasHighBridge in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2.H2 := by
  intro m hm hH_ge h_up h_lo
  set H := Real.log (m : ℝ)
  have hm0 : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hσ_pos : (0 : ℝ) < σ 1 m := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 m hm0.ne')
  have hH2 : 2 ≤ H := by linarith
  have hH1 : 1 < H := by linarith
  have hN1 : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by norm_num; linarith)
  let S := m.factorization.support ∪ Nat.primesLE ⌊H⌋₊
  have primes (p : ℕ) (hp : p ∈ m.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have sp (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · exact primes p h
    · exact Nat.prime_of_mem_primesLE h
  have hproxy := complete_exponent_proxy_bound hH2 m.factorization S sp
    (fun _ => Finset.mem_union_right _)
  have heq :
      (∑ p ∈ m.factorization.support,
        (if m.factorization p = 0 then 0
         else 1 / (p : ℝ) - (m.factorization p : ℝ) * Real.log (p : ℝ) / (H * Real.log H) -
           (p : ℝ)⁻¹ ^ (m.factorization p + 1))) =
      ∑ p ∈ S,
        (if m.factorization p = 0 then 0
         else 1 / (p : ℝ) - (m.factorization p : ℝ) * Real.log (p : ℝ) / (H * Real.log H) -
           (p : ℝ)⁻¹ ^ (m.factorization p + 1)) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, if_pos rfl]
  rw [← heq] at hproxy
  have ha := log_abundancy_le_actual_proxy hm0.ne' H
  have h_overhang := convex_slope_cantilever_overhang hN1 m.factorization.support primes
  have h_fuse :
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - Real.log (p : ℝ) / (H * Real.log H))) =
      ∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hlog_lt : Real.log ((σ 1 m : ℝ) / m) < eulerMascheroniConstant + Real.log (Real.log H) := by
    change _ ≤ _ + _ + H / (H * Real.log H) at ha
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (div_pos hσ_pos hmR_pos), Real.exp_add, Real.exp_log (Real.log_pos hH1)] at hexp
  rw [div_lt_iff₀ hmR_pos] at hexp
  dsimp [H] at hexp
  linarith
