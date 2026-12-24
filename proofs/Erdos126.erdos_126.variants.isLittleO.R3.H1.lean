import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R3

/-!
Proof of `Erdos126.erdos_126.variants.isLittleO.R3.H1`: elementary Chebyshev upper bound on primes
below `y(n) = n / (Nat.log 2 n + 1)` via central binomial coefficients `(2 * m).choose m`, showing
`π(y(n)) = o(n / log n)`.
-/

-- Step Erdos126.erdos_126.variants.isLittleO.R3.H1: hypothesis H1 of reduction Erdos126.erdos_126.variants.isLittleO.R3
-- Credit: @GusEllerm

namespace Erdos126H1

open Filter Asymptotics

private lemma prod_primes_dvd_of_dvd {S : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : Nat.Prime a := hprime a (Finset.mem_insert_self a s)
    have haD : a ∣ N := hdvd a (Finset.mem_insert_self a s)
    have hsD : (∏ p ∈ s, p) ∣ N :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
         (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : Nat.Prime p := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd haD hsD

private lemma prime_dvd_central_binom {m p : ℕ} (hp : Nat.Prime p) (hlo : m < p) (hhi : p ≤ 2 * m) :
    p ∣ (2 * m).choose m := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hfac
  have hdvd_num : p ∣ (2 * m).factorial := hp.dvd_factorial.mpr hhi
  rw [← hfac] at hdvd_num
  have hndvd_m : ¬(p ∣ m.factorial) := by
    rw [hp.dvd_factorial]
    omega
  rcases hp.dvd_mul.mp hdvd_num with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact False.elim (hndvd_m h4)
  · exact False.elim (hndvd_m h2)

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc n.choose k
        ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma card_primes_Ioc_mul_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.log 2 m * ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ 2 * m := by
  let S := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hS_dvd : (∏ p ∈ S, p) ∣ (2 * m).choose m := by
    refine prod_primes_dvd_of_dvd (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    exact prime_dvd_central_binom hmem.2 hIoc.1 hIoc.2
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hle1 : ∏ p ∈ S, p ≤ (2 * m).choose m := Nat.le_of_dvd hpos hS_dvd
  have hle2 : (2 * m).choose m ≤ 2 ^ (2 * m) := choose_le_two_pow (2 * m) m
  have hpow_le : 2 ^ (Nat.log 2 m * S.card) ≤ ∏ p ∈ S, p := by
    rw [pow_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact le_trans (Nat.pow_log_le_self 2 (by omega)) (le_of_lt hIoc.1)
  have h2pow : 2 ^ (Nat.log 2 m * S.card) ≤ 2 ^ (2 * m) :=
    le_trans hpow_le (le_trans hle1 hle2)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow

private lemma sum_two_pow_le (k : ℕ) : (∑ j ∈ Finset.range k, 2 * 2 ^ j) ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 * 2 ^ k := by ring
    omega

private lemma dyadic_primes_bound {k : ℕ} (hk : 2 ≤ k) :
    (k / 2) * ((Finset.Ioc (2 ^ (k / 2)) (2 ^ k)).filter Nat.Prime).card ≤ 2 ^ (k + 1) := by
  let h := k / 2
  have hh : 1 ≤ h := by omega
  let S := (Finset.Ioc (2 ^ h) (2 ^ k)).filter Nat.Prime
  have hsub : S ⊆ (Finset.Ico h k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hp_ge : 2 ≤ 2 ^ h := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hh
      simpa using this
    have hp1_pos : p - 1 ≠ 0 := by omega
    let j := Nat.log 2 (p - 1)
    have hj_lo : h ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hj_hi : j < k := Nat.log_lt_of_lt_pow hp1_pos (by omega)
    have h2j_le : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos
    have hlt_2j1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hmem.2⟩
    · omega
    · have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega
  calc h * S.card
      ≤ h * ((Finset.Ico h k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime)).card :=
        Nat.mul_le_mul_left h (Finset.card_le_card hsub)
    _ ≤ h * ∑ j ∈ Finset.Ico h k, ((Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime).card :=
        Nat.mul_le_mul_left h Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Ico h k, h * ((Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Ico h k, 2 * 2 ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ge : h ≤ j := (Finset.mem_Ico.mp hj).1
        have h2j : 2 ≤ 2 ^ j := by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_trans hh hj_ge)
          simpa using this
        have hlog : Nat.log 2 (2 ^ j) = j := Nat.log_pow (by norm_num : 1 < 2) j
        have hcb := card_primes_Ioc_mul_le h2j
        rw [hlog] at hcb
        exact le_trans (Nat.mul_le_mul_right _ hj_ge) hcb
    _ ≤ ∑ j ∈ Finset.range k, 2 * 2 ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    _ ≤ 2 ^ (k + 1) := sum_two_pow_le k

private lemma prime_count_mul_le {x : ℕ} (hx : 4 ≤ x) :
    let k := Nat.log 2 x + 1
    (k / 2) * ((Finset.range (x + 1)).filter Nat.Prime).card ≤
      (k / 2) * (2 ^ (k / 2) + 1) + 2 ^ (k + 1) := by
  intro k
  have hk_ge : 3 ≤ k := by
    have : 2 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hx_lt : x < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) x
  let A := (Finset.range (x + 1)).filter Nat.Prime
  let B := Finset.range (2 ^ (k / 2) + 1)
  let C := (Finset.Ioc (2 ^ (k / 2)) (2 ^ k)).filter Nat.Prime
  have hsub : A ⊆ B ∪ C := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    by_cases hle : p ≤ 2 ^ (k / 2)
    · exact Finset.mem_union_left C (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right B
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmem.2⟩)
  have hcard : A.card ≤ (2 ^ (k / 2) + 1) + C.card := by
    calc A.card ≤ (B ∪ C).card := Finset.card_le_card hsub
      _ ≤ B.card + C.card := Finset.card_union_le B C
      _ = (2 ^ (k / 2) + 1) + C.card := by rw [Finset.card_range]
  have hdy := dyadic_primes_bound (by omega : 2 ≤ k)
  calc (k / 2) * A.card
      ≤ (k / 2) * ((2 ^ (k / 2) + 1) + C.card) := Nat.mul_le_mul_left _ hcard
    _ = (k / 2) * (2 ^ (k / 2) + 1) + (k / 2) * C.card := Nat.mul_add _ _ _
    _ ≤ (k / 2) * (2 ^ (k / 2) + 1) + 2 ^ (k + 1) := Nat.add_le_add_left hdy _

private lemma linear_le_two_pow (m : ℕ) (hm : 4 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma quad_le_two_pow (m : ℕ) (hm : 12 ≤ m) : 18 * (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hstep : 18 * (m + 1 + 1) ^ 2 ≤ 2 * (18 * (m + 1) ^ 2) := by nlinarith
    omega

private lemma log_le_natLog_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hle : (n : ℝ) ≤ Real.exp (Nat.log 2 n + 1 : ℝ) := by
    calc (n : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
      _ = (2 : ℝ) ^ (Nat.log 2 n + 1) := by push_cast; rfl
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((Nat.log 2 n + 1 : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Nat.log 2 n + 1 : ℝ) := by push_cast; ring_nf
  exact (Real.log_le_iff_le_exp hn_pos).mpr hle

end Erdos126H1

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R3.H1 := by
  unfold OMA.R_Erdos126_erdos_126_variants_isLittleO_R3.H1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (64 / c)
  let N := max 32 M
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ N, fun n hn => ?_⟩
  let L := Nat.log 2 n
  have hL_ge : N ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have hL32 : 32 ≤ L := le_trans (le_max_left 32 M) hL_ge
  have hLM : M ≤ L := le_trans (le_max_right 32 M) hL_ge
  have hn_pos : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by
    have h2N : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
    omega)
  have hn_ge2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let x := n / (L + 1)
  -- Show 2 ^ (L / 2) ≤ x
  have hsub_ge4 : 4 ≤ L - L / 2 := by omega
  have hlin : L + 1 ≤ 2 ^ (L - L / 2) := by
    have := Erdos126H1.linear_le_two_pow (L - L / 2) hsub_ge4
    omega
  have hx_lo : 2 ^ (L / 2) ≤ x := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).mpr ?_
    calc 2 ^ (L / 2) * (L + 1)
        ≤ 2 ^ (L / 2) * 2 ^ (L - L / 2) := Nat.mul_le_mul_left _ hlin
      _ = 2 ^ (L / 2 + (L - L / 2)) := (pow_add 2 _ _).symm
      _ = 2 ^ L := by congr 1; omega
      _ ≤ n := hn_pos
  have hx_ge4 : 4 ≤ x := by
    have : 2 ^ 2 ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let k := Nat.log 2 x + 1
  have hk_lo : L / 2 + 1 ≤ k := by
    have : L / 2 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hx_lo
    omega
  have hk_hi : k ≤ L + 1 := by
    have hx_le : x ≤ n := Nat.div_le_self n (L + 1)
    have : Nat.log 2 x ≤ L := Nat.log_mono_right hx_le
    omega
  have hk2_pos : 0 < k / 2 := by omega
  have h2k_le : 2 ^ k ≤ 2 * x := by
    have hlogx : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    change 2 ^ (Nat.log 2 x + 1) ≤ 2 * x
    rw [pow_succ']
    omega
  have hcb := Erdos126H1.prime_count_mul_le hx_ge4
  dsimp only at hcb
  -- Bound 2 ^ (k / 2) + 1 ≤ n / (L + 1) ^ 2
  have hhalf_le : k / 2 ≤ L / 2 + 1 := by omega
  have hrem_ge12 : 12 ≤ L - (L / 2 + 1) := by omega
  have hquad := Erdos126H1.quad_le_two_pow (L - (L / 2 + 1)) hrem_ge12
  have hsq_term : (2 ^ (k / 2) + 1) * (L + 1) ^ 2 ≤ n := by
    have h1 : 2 ^ (k / 2) + 1 ≤ 2 * 2 ^ (L / 2 + 1) := by
      have : 2 ^ (k / 2) ≤ 2 ^ (L / 2 + 1) := Nat.pow_le_pow_right (by norm_num) hhalf_le
      have : 1 ≤ 2 ^ (L / 2 + 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hL_le : 2 * (L + 1) ^ 2 ≤ 2 ^ (L - (L / 2 + 1)) := by
      have h3 : L + 1 ≤ 3 * (L - (L / 2 + 1) + 1) := by omega
      have hsq : (L + 1) ^ 2 ≤ (3 * (L - (L / 2 + 1) + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
      have h2sq : 2 * (L + 1) ^ 2 ≤ 18 * (L - (L / 2 + 1) + 1) ^ 2 := by nlinarith
      exact le_trans h2sq hquad
    calc (2 ^ (k / 2) + 1) * (L + 1) ^ 2
        ≤ (2 * 2 ^ (L / 2 + 1)) * (L + 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (L / 2 + 1) * (2 * (L + 1) ^ 2) := by ring
      _ ≤ 2 ^ (L / 2 + 1) * 2 ^ (L - (L / 2 + 1)) := Nat.mul_le_mul_left _ hL_le
      _ = 2 ^ (L / 2 + 1 + (L - (L / 2 + 1))) := (pow_add 2 _ _).symm
      _ = 2 ^ L := by congr 1; omega
      _ ≤ n := hn_pos
  -- Bound 2 ^ (k + 1) * (L + 1) ≤ 4 * n
  have h2k1_le : 2 ^ (k + 1) * (L + 1) ≤ 4 * n := by
    have hxmul : x * (L + 1) ≤ n := Nat.div_mul_le_self n (L + 1)
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    calc 2 ^ (k + 1) * (L + 1)
        = 2 * 2 ^ k * (L + 1) := by rw [h2k1]
      _ ≤ 2 * (2 * x) * (L + 1) := by
          exact Nat.mul_le_mul_right (L + 1) (Nat.mul_le_mul_left 2 h2k_le)
      _ = 4 * (x * (L + 1)) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hxmul
  -- Combine into a single Nat inequality: (L + 1)^2 * π(x) ≤ 64 * n!
  have hL_div : L + 1 ≤ 8 * (k / 2) := by omega
  have hnat_bound : (L + 1) ^ 2 * ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 64 * n := by
    have h1 : (k / 2) * ((L + 1) ^ 2 * ((Finset.range (x + 1)).filter Nat.Prime).card) ≤
        (k / 2) * (64 * n) := by
      calc (k / 2) * ((L + 1) ^ 2 * ((Finset.range (x + 1)).filter Nat.Prime).card)
          = (L + 1) ^ 2 * ((k / 2) * ((Finset.range (x + 1)).filter Nat.Prime).card) := by ring
        _ ≤ (L + 1) ^ 2 * ((k / 2) * (2 ^ (k / 2) + 1) + 2 ^ (k + 1)) :=
            Nat.mul_le_mul_left _ hcb
        _ = (k / 2) * ((2 ^ (k / 2) + 1) * (L + 1) ^ 2) + (L + 1) * (2 ^ (k + 1) * (L + 1)) := by ring
        _ ≤ (k / 2) * n + (8 * (k / 2)) * (4 * n) := by
            refine Nat.add_le_add (Nat.mul_le_mul_left _ hsq_term) ?_
            exact Nat.mul_le_mul hL_div h2k1_le
        _ = (k / 2) * (33 * n) := by ring
        _ ≤ (k / 2) * (64 * n) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_left h1 hk2_pos
  -- Convert to Real and finish!
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn_ge2)
  have hlog_le : Real.log (n : ℝ) ≤ (L + 1 : ℝ) := Erdos126H1.log_le_natLog_add_one (by omega)
  have hL1_pos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  have hc_bound : (64 : ℝ) / (L + 1 : ℝ) ≤ c := by
    rw [div_le_iff₀ hL1_pos]
    have hML : (M : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : M ≤ L + 1)
    have h64 : 64 < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
    nlinarith
  have hpi_nonneg : (0 : ℝ) ≤ (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by positivity
  have hrhs_nonneg : (0 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := div_nonneg (by positivity) (le_of_lt hlog_pos)
  rw [Real.norm_of_nonneg hpi_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  have hnat_real : ((L + 1 : ℝ) ^ 2) * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
      64 * (n : ℝ) := by exact_mod_cast hnat_bound
  have hpi_le : (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
      (64 / (L + 1 : ℝ)) * ((n : ℝ) / (L + 1 : ℝ)) := by
    have : ((L + 1 : ℝ) ^ 2) * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
        ((L + 1 : ℝ) ^ 2) * ((64 / (L + 1 : ℝ)) * ((n : ℝ) / (L + 1 : ℝ))) := by
      have heq : ((L + 1 : ℝ) ^ 2) * ((64 / (L + 1 : ℝ)) * ((n : ℝ) / (L + 1 : ℝ))) = 64 * (n : ℝ) := by
        field_simp
      rw [heq]
      exact hnat_real
    exact le_of_mul_le_mul_left this (by positivity)
  calc (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ)
      ≤ (64 / (L + 1 : ℝ)) * ((n : ℝ) / (L + 1 : ℝ)) := hpi_le
    _ ≤ c * ((n : ℝ) / (L + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ ≤ c * ((n : ℝ) / Real.log (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc)
        exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le

