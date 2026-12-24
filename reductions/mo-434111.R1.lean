import OMAStatements.S_mo_434111

namespace OMA.R_mo_434111_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ) ≤
      (1 + 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (1 - 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ)

section Helpers

private noncomputable def evenPiSigma (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card

private theorem s_one : OMA.S_mo_434111.s 1 = 2 := by
  unfold OMA.S_mo_434111.s
  rw [Finset.sum_range_one, Nat.nth_prime_zero_eq_two]

private theorem nth_prime_odd {i : ℕ} (hi : 1 ≤ i) : Odd (Nat.nth Nat.Prime i) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hgt : 2 < Nat.nth Nat.Prime i := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact hmono (by omega : 0 < i)
  have hprime : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  rcases hprime.eq_two_or_odd with h2 | hodd
  · omega
  · exact Nat.odd_iff.mpr hodd

private theorem s_odd_even (k : ℕ) : Even (OMA.S_mo_434111.s (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by omega, s_one]
    exact ⟨1, by omega⟩
  | succ m ih =>
    have hstep :
        OMA.S_mo_434111.s (2 * (m + 1) + 1) =
          OMA.S_mo_434111.s (2 * m + 1) +
            (Nat.nth Nat.Prime (2 * m + 1) + Nat.nth Nat.Prime (2 * m + 2)) := by
      unfold OMA.S_mo_434111.s
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ,
          show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ]
      ring
    rw [hstep]
    have ho1 : Odd (Nat.nth Nat.Prime (2 * m + 1)) := nth_prime_odd (by omega)
    have ho2 : Odd (Nat.nth Nat.Prime (2 * m + 2)) := nth_prime_odd (by omega)
    exact ih.add (ho1.add_odd ho2)

private theorem s_ge_three {n : ℕ} (hn : 2 ≤ n) : 3 ≤ OMA.S_mo_434111.s n := by
  unfold OMA.S_mo_434111.s
  have hsub : Finset.range 2 ⊆ Finset.range n := Finset.range_mono hn
  calc 3 ≤ Nat.nth Nat.Prime 0 + Nat.nth Nat.Prime 1 := by
        rw [Nat.nth_prime_zero_eq_two]
        have hp1 : 2 ≤ Nat.nth Nat.Prime 1 :=
          (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 1).two_le
        omega
    _ = ∑ i ∈ Finset.range 2, Nat.nth Nat.Prime i := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
    _ ≤ ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
        Finset.sum_le_sum_of_subset hsub

private theorem s_odd_not_prime {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nat.Prime (OMA.S_mo_434111.s (2 * k + 1)) := by
  intro hprime
  rcases s_odd_even k with ⟨t, ht⟩
  have hge := s_ge_three (n := 2 * k + 1) (by omega)
  rcases hprime.eq_one_or_self_of_dvd 2 ⟨t, by omega⟩ with h | h <;> omega

private theorem piSigma_eq_one_add_evenPiSigma {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_mo_434111.piSigma n = 1 + evenPiSigma (n / 2) := by
  unfold OMA.S_mo_434111.piSigma evenPiSigma
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun k => Nat.Prime (OMA.S_mo_434111.s k))
  let B : Finset ℕ := (Finset.Icc 2 n).filter (fun k => Nat.Prime (OMA.S_mo_434111.s k))
  have hsplit : A = insert 1 B := by
    ext k
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hp⟩
      by_cases heq : k = 1
      · exact Or.inl heq
      · exact Or.inr ⟨⟨by omega, hkn⟩, hp⟩
    · rintro (rfl | ⟨⟨hk2, hkn⟩, hp⟩)
      · exact ⟨⟨le_rfl, hn⟩, by rw [s_one]; exact Nat.prime_two⟩
      · exact ⟨⟨by omega, hkn⟩, hp⟩
  have hnotmem : 1 ∉ B := by
    simp [B]
  have hcardA : A.card = 1 + B.card := by
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, add_comm]
  have hcardB : B.card =
      ((Finset.Icc 1 (n / 2)).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card := by
    apply Finset.card_bij (fun k _ => k / 2)
    · intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have heven : k % 2 = 0 := by
        by_contra hodd
        have hkeq : k = 2 * (k / 2) + 1 := by omega
        have hkpos : 1 ≤ k / 2 := by omega
        rw [hkeq] at hk
        exact s_odd_not_prime hkpos hk.2
      have hk2eq : 2 * (k / 2) = k := by omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hk2eq]
      exact hk.2
    · intro k1 hk1 k2 hk2 hdiv
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      have he1 : k1 % 2 = 0 := by
        by_contra hodd
        rw [show k1 = 2 * (k1 / 2) + 1 by omega] at hk1
        exact s_odd_not_prime (by omega) hk1.2
      have he2 : k2 % 2 = 0 := by
        by_contra hodd
        rw [show k2 = 2 * (k2 / 2) + 1 by omega] at hk2
        exact s_odd_not_prime (by omega) hk2.2
      omega
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨2 * j, ⟨⟨by omega, by omega⟩, hj.2⟩, by omega⟩
  change A.card = _
  rw [hcardA, hcardB]

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  conv_lhs => rw [← hsq]
  rw [Real.log_pow]
  push_cast
  linarith

private theorem log_ratio_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ Real.log (n : ℝ) / Real.log ((n / 2 : ℕ) : ℝ) ∧
    Real.log (n : ℝ) / Real.log ((n / 2 : ℕ) : ℝ) ≤
      1 + Real.log 3 / Real.log ((n / 2 : ℕ) : ℝ) := by
  have hm2 : 2 ≤ n / 2 := by omega
  have hm_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hm_gt1 : (1 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n / 2)
  have hlogm_pos : 0 < Real.log ((n / 2 : ℕ) : ℝ) := Real.log_pos hm_gt1
  have hle_nat : n / 2 ≤ n := Nat.div_le_self n 2
  have hge_nat : n ≤ 3 * (n / 2) := by omega
  have hleR : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
  have hgeR : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hge_nat
  constructor
  · rw [one_le_div hlogm_pos]
    exact Real.log_le_log hm_pos hleR
  · rw [div_le_iff₀ hlogm_pos]
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (3 * ((n / 2 : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hgeR
    rw [Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
    have heq : (1 + Real.log 3 / Real.log ((n / 2 : ℕ) : ℝ)) * Real.log ((n / 2 : ℕ) : ℝ) =
        Real.log ((n / 2 : ℕ) : ℝ) + Real.log 3 := by
      field_simp [hlogm_pos.ne']
    linarith

private theorem ratio_close {δ ε E A B r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) (hδε : 8 * δ ≤ ε)
    (hE0 : 0 ≤ E) (hE_lb : 1 - δ ≤ E) (hE_ub : E ≤ 1 + δ)
    (hA0 : 0 ≤ A) (hA_lb : 1 - δ ≤ A) (hA_ub : A ≤ 1)
    (hB_lb : 1 ≤ B) (hB_ub : B ≤ 1 + δ)
    (hr0 : 0 ≤ r) (hr_ub : r < δ) :
    |r + E * A * B - 1| < ε := by
  have hEA_ub : E * A ≤ 1 + δ := by nlinarith
  have hEAB_ub : E * A * B ≤ (1 + δ) * (1 + δ) := by nlinarith
  have hEA_lb : (1 - δ) * (1 - δ) ≤ E * A := by nlinarith
  have hEAB_lb : (1 - δ) * (1 - δ) ≤ E * A * B := by nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_434111.main := by
  intro h1 h2
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * Real.log (n : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min ε 1 / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 / 8 := by
    dsimp [δ]
    linarith [min_le_right ε 1]
  have hδ_le_eps : 8 * δ ≤ ε := by
    dsimp [δ]
    linarith [min_le_left ε 1]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk_lt : 1 / ((k + 1 : ℕ) : ℝ) < δ := by
    have hk1 : 1 / δ < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hδ_pos).mp hk1
    linarith
  rcases h1 k with ⟨M1, hM1⟩
  rcases h2 k with ⟨M2, hM2⟩
  let N_log : ℕ := 2 * (Nat.ceil (Real.exp (Real.log 3 / δ)) + 2)
  let N_sqrt : ℕ := Nat.ceil ((4 / δ) ^ 2) + 1
  let N_lin : ℕ := Nat.ceil (1 / δ) + 1
  let N_m : ℕ := 2 * max M1 M2 + 4
  let N : ℕ := max (max N_m N_log) (max N_sqrt N_lin)
  refine ⟨N, fun n hn => ?_⟩
  have hn_m : N_m ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_sqrt : N_sqrt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lin : N_lin ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := by dsimp [N_m] at hn_m; omega
  have hm_ge1 : M1 ≤ n / 2 := by dsimp [N_m] at hn_m; omega
  have hm_ge2 : M2 ≤ n / 2 := by dsimp [N_m] at hn_m; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hlogm_pos : 0 < Real.log ((n / 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n / 2))
  -- Bounds on log ratio, m/n, and 2*log(n)/n
  have hlog_ratio := log_ratio_bounds hn4
  have hlog3_lt : Real.log 3 / Real.log ((n / 2 : ℕ) : ℝ) < δ := by
    have hm_gt_exp : Real.exp (Real.log 3 / δ) < ((n / 2 : ℕ) : ℝ) := by
      have hceil : Nat.ceil (Real.exp (Real.log 3 / δ)) < n / 2 := by
        dsimp [N_log] at hn_log
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hlogm_gt : Real.log 3 / δ < Real.log ((n / 2 : ℕ) : ℝ) := by
      rw [← Real.log_exp (Real.log 3 / δ)]
      exact Real.log_lt_log (Real.exp_pos _) hm_gt_exp
    rw [div_lt_iff₀ hlogm_pos]
    have := (div_lt_iff₀ hδ_pos).mp hlogm_gt
    linarith
  have hlog_ratio_ub : Real.log (n : ℝ) / Real.log ((n / 2 : ℕ) : ℝ) ≤ 1 + δ := by
    linarith [hlog_ratio.2]
  have hlin_lt : 1 / (n : ℝ) < δ := by
    have hgt : 1 / δ < (n : ℝ) := by
      have hc : Nat.ceil (1 / δ) < n := by dsimp [N_lin] at hn_lin; omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hc)
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hm_ratio_ub : 2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hm_ratio_lb : 1 - δ ≤ 2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
    have h2m : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiv : 1 - 1 / (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have heq : (1 - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    linarith
  have herr_lt : 2 * Real.log (n : ℝ) / (n : ℝ) < δ := by
    have hsq_gt : (4 / δ) ^ 2 < (n : ℝ) := by
      have hc : Nat.ceil ((4 / δ) ^ 2) < n := by dsimp [N_sqrt] at hn_sqrt; omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hc)
    have hsqrt_gt : 4 / δ < Real.sqrt (n : ℝ) := by
      have : 4 / δ = Real.sqrt ((4 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      rw [this]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_gt
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h4_lt : 4 / Real.sqrt (n : ℝ) < δ := by
      rw [div_lt_iff₀ hsqrt_pos]
      have := (div_lt_iff₀ hδ_pos).mp hsqrt_gt
      linarith
    have hlog_le := log_le_two_sqrt hn_pos
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hle : 2 * Real.log (n : ℝ) / (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]
      calc 2 * Real.log (n : ℝ) * Real.sqrt (n : ℝ)
          ≤ 2 * (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 2))
              hsqrt_pos.le
        _ = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 4 * (n : ℝ) := by rw [hsq_n]
    linarith
  -- Combine even count bounds
  have hratio_eq :
      (OMA.S_mo_434111.piSigma n : ℝ) / ((n : ℝ) / (2 * Real.log (n : ℝ))) =
        2 * Real.log (n : ℝ) / (n : ℝ) +
          (evenPiSigma (n / 2) : ℝ) / (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) *
            (2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ)) *
            (Real.log (n : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) := by
    rw [piSigma_eq_one_add_evenPiSigma (by omega : 1 ≤ n)]
    push_cast
    field_simp [hn_pos.ne', hlogn_pos.ne', hm_pos.ne', hlogm_pos.ne']
  have hbase_pos : 0 < ((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ) := by positivity
  have heven_ub :
      (evenPiSigma (n / 2) : ℝ) / (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) ≤ 1 + δ := by
    rw [div_le_iff₀ hbase_pos]
    have hub := hM1 (n / 2) hm_ge1
    change (evenPiSigma (n / 2) : ℝ) ≤ _ at hub
    have hmul : (1 + 1 / ((k + 1 : ℕ) : ℝ)) * (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) ≤
        (1 + δ) * (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hbase_pos.le
    linarith
  have heven_lb :
      1 - δ ≤ (evenPiSigma (n / 2) : ℝ) / (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ hbase_pos]
    have hlb := hM2 (n / 2) hm_ge2
    change _ ≤ (evenPiSigma (n / 2) : ℝ) at hlb
    have hmul : (1 - δ) * (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) ≤
        (1 - 1 / ((k + 1 : ℕ) : ℝ)) * (((n / 2 : ℕ) : ℝ) / Real.log ((n / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hbase_pos.le
    linarith
  rw [Real.dist_eq, Pi.div_apply, hratio_eq]
  exact ratio_close hδ_pos hδ_le_one hδ_le_eps
    (by positivity) heven_lb heven_ub
    (by positivity) hm_ratio_lb hm_ratio_ub
    hlog_ratio.1 hlog_ratio_ub
    (by positivity) herr_lt

end OMA.R_mo_434111_R1
