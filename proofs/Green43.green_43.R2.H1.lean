import OMAReductions.R_Green43_green_43_R2
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188866 by daniel0tgc.

open Nat in
-- Proof of the incidence supply bound via a quantitative Bertrand argument.
/-- Quantitative Bertrand bound: the central binomial coefficient is at most
`(2n)^sqrt(2n) * 4^(2n/3)` times the product of the primes in `(n, 2n]`. -/
theorem OMA.centralBinom_le_mul_prod_primes (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have hsub : Finset.range (2 * n / 3 + 1) ⊆ Finset.range (2 * n + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hsplit : centralBinom n = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) *
      ∏ x ∈ Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1), f x := by
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact (n.prod_pow_factorization_centralBinom).symm
  rw [hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- the part above 2n/3: only primes in (n, 2n] contribute, each with exponent at most one
    let T := Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1)
    have h1 : ∏ x ∈ T, f x = ∏ x ∈ T.filter (fun x => x.Prime ∧ n < x), f x := by
      refine (Finset.prod_filter_of_ne fun p hp h => ?_).symm
      by_contra hcon
      apply h
      dsimp only [f]
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hp
      by_cases hpp : p.Prime
      · have hpn : p ≤ n := by
          by_contra h'
          exact hcon ⟨hpp, by omega⟩
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn (by omega),
          _root_.pow_zero]
      · rw [factorization_eq_zero_of_not_prime n.centralBinom hpp, _root_.pow_zero]
    rw [h1]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨_, hpp, hnp⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ hpp.one_lt.le ?_).trans (pow_one p).le
      apply Nat.factorization_choose_le_one
      nlinarith [hnp, n_large]
    · refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        obtain ⟨hT, hpp, hnp⟩ := Finset.mem_filter.1 hp
        rw [Finset.mem_sdiff, Finset.mem_range] at hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnp, by omega⟩, hpp⟩
      · exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le


/-- Lemma B: the number `c` of primes in `(n, 2n]` satisfies a pure natural-number inequality. -/
theorem OMA.four_pow_lt_of_primes (n : ℕ) (hn : 4 ≤ n) :
    4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have h1 := Nat.four_pow_lt_mul_centralBinom n hn
  have h2 := OMA.centralBinom_le_mul_prod_primes n (by omega)
  have h3 : ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p
      ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    apply Finset.prod_le_pow_card
    intro p hp
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  calc 4 ^ n < n * Nat.centralBinom n := h1
    _ ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
          ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)

/-- Lemma C: a residue class mod `p` meets `[1, N]` in at least `N / p` integers. -/
theorem OMA.card_residue_ge (p N : ℕ) (hp : 0 < p) (a : ℤ) :
    N / p ≤ ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a)).card := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : ∀ k ∈ Finset.range (N / p),
      ((a - 1) % p + 1 + (k : ℤ) * p) ∈ (Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 := Int.emod_nonneg (a - 1) hp'.ne'
    have h1 := Int.emod_lt_of_pos (a - 1) hp'
    have hk0 : (0 : ℤ) ≤ (k : ℤ) * p := by positivity
    have hkN : ((k : ℤ) + 1) * p ≤ N := by
      have : (k + 1) * p ≤ N := (Nat.mul_le_mul_right p hk).trans (Nat.div_mul_le_self N p)
      exact_mod_cast this
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
    have e : (a - 1) % p + 1 + (k : ℤ) * p - a = (p : ℤ) * ((k : ℤ) - (a - 1) / p) := by
      have := Int.emod_add_mul_ediv (a - 1) p
      linarith
    rw [e]
    exact dvd_mul_right _ _
  have := Finset.card_le_card_of_injOn (fun k : ℕ => (a - 1) % p + 1 + (k : ℤ) * p) key
    (by
      intro k1 _ k2 _ h
      have h' : (k1 : ℤ) * p = (k2 : ℤ) * p := by simpa using h
      have := mul_right_cancel₀ hp'.ne' h'
      exact_mod_cast this)
  simpa using this

/-- Lemma D: from the natural-number inequality to `m ≤ 5 c log (2m)` for large `m`. -/
theorem OMA.prime_count_real (m c : ℕ) (hm : 7400000 ≤ m)
    (h : 4 ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ c)) :
    (m : ℝ) ≤ 5 * c * Real.log (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2m : (0 : ℝ) < 2 * m := by positivity
  have hR : ((4 : ℝ) ^ m) < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ c) := by
    exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul hm0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  set L := Real.log (2 * m) with hL
  set t := (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg h2m.le _
  have ht4 : t ^ 4 = 2 * m := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h2m.le]; norm_num
  have hLt : L ≤ 4 * t := by
    have := Real.log_le_rpow_div h2m.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hL, ht]; linarith
  have hmR : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlogm : Real.log m ≤ L := Real.log_le_log hm0 (by linarith)
  have hsq : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt ((2 * m : ℕ) : ℝ) = t ^ 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith
  have hdiv : (((2 * m / 3 : ℕ)) : ℝ) ≤ 2 * m / 3 := by
    have : ((2 * m / 3 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) / 3 := Nat.cast_div_le
    push_cast at this; linarith
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_gt_d9; linarith
  have hlog4pos : 0 < Real.log 4 := by linarith
  have ht62 : 62 ≤ t := by
    by_contra hlt
    rw [not_le] at hlt
    have : t ^ 4 < 62 ^ 4 := by gcongr
    have hm' : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
    rw [ht4] at this; norm_num at this; linarith
  -- combine
  have hA : (m : ℝ) * Real.log 4 < Real.log m + (t ^ 2 * L + (2 * m / 3) * Real.log 4 + c * L) := by
    have a1 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) * L ≤ t ^ 2 * L := mul_le_mul_of_nonneg_right hsq hL0
    have a2 : (((2 * m / 3 : ℕ)) : ℝ) * Real.log 4 ≤ (2 * m / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv hlog4pos.le
    push_cast at hlog a1 a2 ⊢
    linarith
  have hB : t ^ 2 * L ≤ 4 * t ^ 3 := by nlinarith [sq_nonneg t]
  have hC : 4 * t + 4 * t ^ 3 ≤ 0.13 * t ^ 4 := by nlinarith [sq_nonneg t, mul_nonneg ht0 ht0, pow_nonneg ht0 3]
  have hcL : (m : ℝ) / 5 ≤ c * L := by
    have : (m : ℝ) * Real.log 4 / 3 - (4 * t + 4 * t ^ 3) < c * L := by nlinarith
    have h46 : (m : ℝ) * 1.38 / 3 ≤ (m : ℝ) * Real.log 4 / 3 := by nlinarith
    rw [ht4] at hC
    linarith
  linarith


open Filter in
theorem OMA.solution : OMA.R_Green43_green_43_R2.H1 := by
  intro δ hδ
  have T49 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.49 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have T51 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.51 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have E3 : ∀ᶠ N : ℕ in atTop, 20 * Real.log N ≤ (N : ℝ) ^ δ := by
    have h1 := (isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 := tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [h2, eventually_ge_atTop 1] with N h hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (Real.log_nonneg hN'), Real.norm_of_nonneg (by positivity)] at h
    linarith
  filter_upwards [T51.eventually_ge_atTop 7400001, T49.eventually_ge_atTop 4, E3,
    eventually_ge_atTop 1] with N h51 h49 h3 hN1
  intro a x r
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have hxN : x * (N : ℝ) ^ (0.49 : ℝ) = N := by
    show (N : ℝ) ^ (0.51 : ℝ) * (N : ℝ) ^ (0.49 : ℝ) = N
    rw [← Real.rpow_add hN0]; norm_num
  have h4x : 4 * x ≤ N := by nlinarith
  set m := ⌊x⌋₊ with hmdef
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hx51 : (7400001 : ℝ) ≤ x := h51
  have hm : 7400000 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hmR : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime with hP
  set c := P.card with hcdef
  have hc : (m : ℝ) ≤ 5 * c * Real.log (2 * m) :=
    OMA.prime_count_real m c hm (OMA.four_pow_lt_of_primes m (by omega))
  -- discrete part
  have hr : ∀ n : ℤ, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card ≤ r n := by
    intro n
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
    have hp1R : (m : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have hne : p ≠ 2 * m := by
      rintro rfl
      have := (Nat.prime_mul_iff.mp hpp)
      rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp2R : (p : ℝ) + 1 ≤ 2 * m := by
      have : p + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp, by linarith, by linarith, hdvd⟩
    have : (p : ℝ) < (N : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hswap : ∑ n ∈ Finset.Icc (1 : ℤ) N, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card
      = ∑ p ∈ P, ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : c * (N / (2 * m)) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, r n := by
    calc c * (N / (2 * m)) = ∑ _p ∈ P, N / (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ P, ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a p)).card := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
          exact (Nat.div_le_div_left hp2 hpp.pos).trans (OMA.card_residue_ge p N hpp.pos (a p))
      _ = ∑ n ∈ Finset.Icc (1 : ℤ) N, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card := hswap.symm
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, r n := Finset.sum_le_sum fun n _ => hr n
  -- real part
  have hcast : ((c * (N / (2 * m)) : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ) := by
    have : ((c * (N / (2 * m)) : ℕ) : ℝ) ≤ ((∑ n ∈ Finset.Icc (1 : ℤ) N, r n : ℕ) : ℝ) := by
      exact_mod_cast hlow
    rwa [Nat.cast_sum] at this
  refine le_trans ?_ hcast
  set q := N / (2 * m) with hq
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.log (2 * m) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hLN : L ≤ Real.log N := Real.log_le_log (by positivity) (by linarith)
  have hqlow : (N : ℝ) / (2 * m) - 1 < q := by
    have h := Nat.lt_div_mul_add (a := N) (b := 2 * m) (by omega)
    have h' : (N : ℝ) < (q : ℝ) * (2 * m) + 2 * m := by exact_mod_cast h
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hq4 : (N : ℝ) / (4 * m) ≤ q := by
    have hu : 1 ≤ (N : ℝ) / (4 * m) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have e : (N : ℝ) / (2 * m) = 2 * ((N : ℝ) / (4 * m)) := by
      field_simp
      ring
    linarith
  have hcq : (N : ℝ) ≤ 20 * L * (c * q) := by
    have h1 : (N : ℝ) / (4 * m) * (20 * L * c) ≤ 20 * L * (c * q) := by
      have : 0 ≤ 20 * L * c := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hq4 this]
    have h2 : (N : ℝ) ≤ (N : ℝ) / (4 * m) * (20 * L * c) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow : (N : ℝ) ^ (1 - δ) = N / (N : ℝ) ^ δ := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
  have hNd : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN0 _
  rw [hpow, div_le_iff₀ hNd]
  push_cast
  have hcq0 : (0 : ℝ) ≤ c * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 20 * L ≤ (N : ℝ) ^ δ by linarith) hcq0]

