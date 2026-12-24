import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R2

/-!
Step Erdos287.erdos_287.variants.prime_conjecture.R2.H1.R2.H1:
Rosser linear lower-bound sieve with small-prime pre-sifting.
Credit: @ordinarybob
-/

open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt

namespace Erdos287H1
noncomputable section

/- ## Part 1: Elementary Mertens 1st & 2nd Theorems and V-ratio bound -/

def oddPrimesLE (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 n).filter Nat.Prime

def oddPrimesIoc (y0 n : ℕ) : Finset ℕ :=
  (Finset.Ioc y0 n).filter (fun p => 3 ≤ p ∧ p.Prime)

def V (n : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLE n, (1 - 1 / ((p : ℝ) - 1))

def V_tail (y0 n : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesIoc y0 n, (1 - 1 / ((p : ℝ) - 1))

lemma odd_prime_factor_pos {p : ℕ} (hp : 3 ≤ p) : 0 < 1 - 1 / ((p : ℝ) - 1) := by
  have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hdiv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma V_pos (n : ℕ) : 0 < V n := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
  exact odd_prime_factor_pos hp.1.1

lemma V_tail_pos (y0 n : ℕ) : 0 < V_tail y0 n := by
  unfold V_tail
  apply Finset.prod_pos
  intro p hp
  simp only [oddPrimesIoc, Finset.mem_filter] at hp
  exact odd_prime_factor_pos hp.2.1

lemma V_tail_self (y0 : ℕ) : V_tail y0 y0 = 1 := by
  simp [V_tail, oddPrimesIoc]

lemma V_mul_V_tail {y0 n : ℕ} (h : y0 ≤ n) : V y0 * V_tail y0 n = V n := by
  unfold V V_tail
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [oddPrimesLE, oddPrimesIoc, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, h3, hp⟩)
      · exact ⟨⟨h1, h2.trans h⟩, hp⟩
      · exact ⟨⟨h3, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ y0
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h1, hp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [oddPrimesLE, oddPrimesIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega

lemma V_tail_succ (y0 k : ℕ) (hy : 2 ≤ y0) (hk : y0 ≤ k) :
    V_tail y0 (k + 1) =
      if (k + 1).Prime then V_tail y0 k * (1 - 1 / (((k + 1 : ℕ) : ℝ) - 1)) else V_tail y0 k := by
  unfold V_tail
  by_cases hpr : (k + 1).Prime
  · rw [if_pos hpr]
    have hset : oddPrimesIoc y0 (k + 1) = insert (k + 1) (oddPrimesIoc y0 k) := by
      ext p
      simp only [oddPrimesIoc, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, hp⟩
        by_cases heq : p = k + 1
        · exact Or.inl heq
        · exact Or.inr ⟨⟨h1, by omega⟩, h3, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3, hp⟩)
        · exact ⟨⟨by omega, le_rfl⟩, by omega, hpr⟩
        · exact ⟨⟨h1, by omega⟩, h3, hp⟩
    have hnot : k + 1 ∉ oddPrimesIoc y0 k := by
      simp [oddPrimesIoc]
    rw [hset, Finset.prod_insert hnot, mul_comm]
  · rw [if_neg hpr]
    congr 1
    ext p
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, hp⟩
      have hne : p ≠ k + 1 := by rintro rfl; exact hpr hp
      exact ⟨⟨h1, by omega⟩, h3, hp⟩
    · rintro ⟨⟨h1, h2⟩, h3, hp⟩
      exact ⟨⟨h1, by omega⟩, h3, hp⟩

lemma V_tail_step (y0 k : ℕ) (hy : 2 ≤ y0) (hk : y0 < k) :
    V_tail y0 (k - 1) - V_tail y0 k =
      if k.Prime then V_tail y0 (k - 1) / ((k : ℝ) - 1) else 0 := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hstep := V_tail_succ y0 (k - 1) hy (by omega)
  rw [← hk1] at hstep
  rw [hstep]
  split_ifs with hpr
  · ring
  · ring

lemma V_tail_div_eq {y0 w t : ℕ} (hw : y0 ≤ w) (ht : w ≤ t) :
    V_tail y0 w / V_tail y0 t = V w / V t := by
  have h1 : V y0 * V_tail y0 w = V w := V_mul_V_tail hw
  have h2 : V y0 * V_tail y0 t = V t := V_mul_V_tail (hw.trans ht)
  have hVy0 : V y0 ≠ 0 := (V_pos y0).ne'
  rw [← h1, ← h2, mul_div_mul_left _ _ hVy0]

lemma sum_log_Icc_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, Real.log k := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ r =>
      have hm : 1 ≤ r + 1 := by omega
      have ih' := ih hm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : ((r + 2 : ℕ) : ℝ) * Real.log (r + 2 : ℕ) - ((r + 1 : ℕ) : ℝ) * Real.log (r + 1 : ℕ) - 1 ≤
          Real.log (r + 2 : ℕ) := by
        have hpos1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
        have hdiv : Real.log (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
            ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        rw [Real.log_div hpos2.ne' hpos1.ne'] at hdiv
        have hmul := mul_le_mul_of_nonneg_left hdiv hpos1.le
        have hcalc : ((r + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp [hpos1.ne']
          push_cast
          ring
        rw [hcalc] at hmul
        push_cast at hmul ⊢
        linarith
      push_cast at ih' hstep ⊢
      rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
      linarith

lemma sum_log_Icc_upper (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log k ≤ (n : ℝ) * Real.log n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < n := by positivity
    calc ∑ k ∈ Finset.Icc 1 n, Real.log k
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log n := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Icc] at hk
          exact Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
      _ = (n : ℝ) * Real.log n := by
          simp [Nat.card_Icc]

lemma sum_log_Icc_eq_sum_vonMangoldt_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log k = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∀ k ∈ Finset.Icc 1 n, Real.log k = ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, hk0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk.1, (Nat.le_of_dvd hk.1 hd).trans hk.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hcard : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
    have hbij : ((Finset.Icc 1 n).filter (fun k => d ∣ k)) =
        (Finset.Icc 1 (n / d)).image (fun m => d * m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0
          have hm0' : m = 0 := by omega
          subst hm0'; omega
        · exact (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hkn)
      · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        · have := (Nat.le_div_iff_mul_le hd.1).mp hmn
          linarith
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd.1 hab)]
    simp
  exact hcard

lemma sum_nonprime_vonMangoldt_div_bounded :
    ∃ C_pp : ℝ, 0 ≤ C_pp ∧ ∀ n : ℕ,
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => IsPrimePow d ∧ ¬ d.Prime), Λ d / (d : ℝ) ≤ C_pp := by
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 : ℝ) / 2)) := by
    rw [Real.summable_nat_rpow]
    norm_num
  refine ⟨4 * ∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2), by positivity, fun n => ?_⟩
  have hlog_le : ∀ p : ℕ, 2 ≤ p → Real.log p ≤ 2 * Real.sqrt p := by
    intro p hp
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hsp
    have hsq : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt p) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by positivity)]
    linarith
  let S_pp := (Finset.Icc 1 n).filter (fun d => IsPrimePow d ∧ ¬ d.Prime)
  let P_set := (Finset.Icc 2 n).filter Nat.Prime
  let K_set := Finset.Icc 2 (n + 2)
  have hsub : S_pp ⊆ (P_set ×ˢ K_set).image (fun pk => pk.1 ^ pk.2) := by
    intro d hd
    simp only [S_pp, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2.1 with ⟨p, k, hp, hk, rfl⟩
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hd
      exact hd.2.2 hp'
    have hpn : p ≤ n := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      omega
    have hkn : k ≤ n + 2 := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
      omega
    simp only [Finset.mem_image, Finset.mem_product, P_set, K_set, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨(p, k), ⟨⟨⟨hp'.two_le, hpn⟩, hp'⟩, ⟨hk2, hkn⟩⟩, rfl⟩
  have hle1 : ∑ d ∈ S_pp, Λ d / (d : ℝ) ≤
      ∑ pk ∈ P_set ×ˢ K_set, Λ (pk.1 ^ pk.2) / ((pk.1 ^ pk.2 : ℕ) : ℝ) := by
    calc ∑ d ∈ S_pp, Λ d / (d : ℝ)
        ≤ ∑ d ∈ (P_set ×ˢ K_set).image (fun pk => pk.1 ^ pk.2), Λ d / (d : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _; positivity
      _ ≤ ∑ pk ∈ P_set ×ˢ K_set, Λ (pk.1 ^ pk.2) / ((pk.1 ^ pk.2 : ℕ) : ℝ) := by
          exact Finset.sum_image_le_of_nonneg (fun pk _ => by positivity)
  rw [Finset.sum_product] at hle1
  have hle2 : ∀ p ∈ P_set,
      ∑ k ∈ K_set, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤ 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
    intro p hp
    simp only [P_set, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pr : p.Prime := hp.2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hterms : ∀ k ∈ K_set,
        Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) = Real.log p * ((p : ℝ)⁻¹) ^ k := by
      intro k hk
      simp only [K_set, Finset.mem_Icc] at hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp_pr, Nat.cast_pow, div_eq_mul_inv, inv_pow]
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
    have hgeom : ∑ k ∈ K_set, ((p : ℝ)⁻¹) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      have hsum_range : ∑ k ∈ K_set, ((p : ℝ)⁻¹) ^ k ≤
          ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (n + 1), ((p : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        have hbij : K_set = (Finset.range (n + 1)).image (fun j => j + 2) := by
          ext k; simp only [K_set, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - 2, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun a _ b _ hab => by omega)]
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, mul_comm]
      have hgeo : ∑ j ∈ Finset.range (n + 1), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [geom_sum_eq hr.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hpos_d : 0 < 1 - (p : ℝ)⁻¹ := by linarith
        rw [div_le_iff₀ hpos_d, inv_mul_cancel₀ hpos_d.ne']
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by positivity
        linarith
      calc ∑ k ∈ K_set, ((p : ℝ)⁻¹) ^ k
          ≤ ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := hsum_range.trans (mul_le_mul_of_nonneg_left hgeo (by positivity))
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
    calc Real.log p * ∑ k ∈ K_set, ((p : ℝ)⁻¹) ^ k
        ≤ (2 * Real.sqrt p) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          exact mul_le_mul (hlog_le p hp_pr.two_le) hgeom
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
          have hp0 : (0 : ℝ) < p := by linarith
          have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
          have hinv : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / ((p : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
            nlinarith
          have hpow : Real.sqrt p / ((p : ℝ) ^ 2) = (p : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, show ((p : ℝ) ^ 2) = (p : ℝ) ^ (2 : ℝ) by norm_cast,
              ← Real.rpow_sub hp0]
            congr 1; norm_num
          calc (2 * Real.sqrt p) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))
              ≤ (2 * Real.sqrt p) * (2 / ((p : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 4 * (Real.sqrt p / ((p : ℝ) ^ 2)) := by ring
            _ = 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by rw [hpow]
  calc ∑ d ∈ S_pp, Λ d / (d : ℝ)
      ≤ ∑ p ∈ P_set, ∑ k ∈ K_set, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) := hle1
    _ ≤ ∑ p ∈ P_set, 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) := Finset.sum_le_sum hle2
    _ = 4 * ∑ p ∈ P_set, (p : ℝ) ^ (-(3 : ℝ) / 2) := by rw [← Finset.mul_sum]
    _ ≤ 4 * ∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hsumm.sum_le_tsum P_set (fun m _ => by positivity)

def S_mertens (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log p / (p : ℝ)

lemma mertens_first :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n → |S_mertens n - Real.log n| ≤ C₁ := by
  obtain ⟨C_pp, hCpp0, hCpp⟩ := sum_nonprime_vonMangoldt_div_bounded
  refine ⟨C_pp + Real.log 4 + 2, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hsum := sum_log_Icc_eq_sum_vonMangoldt_div n
  have hlow := sum_log_Icc_lower n (by omega)
  have hupp := sum_log_Icc_upper n
  -- Split Icc 1 n into primes, non-prime prime powers, and non-prime-powers (where Λ = 0)
  let P := (Finset.Icc 1 n).filter Nat.Prime
  let Q := (Finset.Icc 1 n).filter (fun d => IsPrimePow d ∧ ¬ d.Prime)
  have hP_eq : P = (Finset.Icc 2 n).filter Nat.Prime := by
    ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
  have hsplit : ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) =
      (∑ p ∈ P, Real.log p * ((n / p : ℕ) : ℝ)) +
      (∑ d ∈ Q, Λ d * ((n / d : ℕ) : ℝ)) := by
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [P, Q, Finset.mem_filter] at hd1 hd2
      exact hd2.2.2 hd1.2
    have hPQ : P ∪ Q ⊆ Finset.Icc 1 n :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hPQ]
    · rw [Finset.sum_union hdisj]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
    · intro d hd hnot
      simp only [P, Q, Finset.mem_union, Finset.mem_filter] at hnot
      have hnp : ¬ IsPrimePow d := by
        intro hpp
        by_cases hpr : d.Prime
        · exact hnot (Or.inl ⟨hd, hpr⟩)
        · exact hnot (Or.inr ⟨hd, hpp, hpr⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_mul]
  -- Bound prime part vs n * S_mertens n
  have hprime_hi : ∑ p ∈ P, Real.log p * ((n / p : ℕ) : ℝ) ≤ (n : ℝ) * S_mertens n := by
    rw [hP_eq, S_mertens, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
    calc Real.log p * ((n / p : ℕ) : ℝ)
        ≤ Real.log p * ((n : ℝ) / p) := mul_le_mul_of_nonneg_left hdiv (Real.log_natCast_nonneg p)
      _ = (n : ℝ) * (Real.log p / p) := by ring
  have hprime_lo : (n : ℝ) * S_mertens n - Real.log 4 * (n : ℝ) ≤
      ∑ p ∈ P, Real.log p * ((n / p : ℕ) : ℝ) := by
    have hdiff : (n : ℝ) * S_mertens n - ∑ p ∈ P, Real.log p * ((n / p : ℕ) : ℝ) ≤
        ∑ p ∈ P, Real.log p := by
      rw [hP_eq, S_mertens, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hfl : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hp.2.pos
          nlinarith
        have hlt' : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hfl (Real.log_natCast_nonneg p)
      have : (n : ℝ) * (Real.log p / p) - Real.log p * ((n / p : ℕ) : ℝ) =
          Real.log p * ((n : ℝ) / p - ((n / p : ℕ) : ℝ)) := by ring
      rw [this]
      nlinarith
    have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (n : ℝ) := by
      have heq : ∑ p ∈ P, Real.log p = Chebyshev.theta (n : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        congr 1
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨h2, hp⟩
        · rintro ⟨h2, hp⟩; exact ⟨⟨hp.one_le, h2⟩, hp⟩
      rw [heq]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    linarith
  -- Bound non-prime prime power part
  have hQ_nonneg : 0 ≤ ∑ d ∈ Q, Λ d * ((n / d : ℕ) : ℝ) :=
    Finset.sum_nonneg (fun d _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have hQ_hi : ∑ d ∈ Q, Λ d * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) * C_pp := by
    calc ∑ d ∈ Q, Λ d * ((n / d : ℕ) : ℝ)
        ≤ ∑ d ∈ Q, Λ d * ((n : ℝ) / d) := by
          apply Finset.sum_le_sum
          intro d _
          exact mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
      _ = (n : ℝ) * ∑ d ∈ Q, Λ d / d := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (n : ℝ) * C_pp := mul_le_mul_of_nonneg_left (hCpp n) (Nat.cast_nonneg n)
  rw [abs_le]
  constructor
  · have h1 : (n : ℝ) * Real.log n - (n : ℝ) ≤ (n : ℝ) * S_mertens n + (n : ℝ) * C_pp := by
      linarith
    have h2 : (n : ℝ) * (-(C_pp + Real.log 4 + 2)) ≤ (n : ℝ) * (S_mertens n - Real.log n) := by
      have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    exact le_of_mul_le_mul_left h2 hn0
  · have h1 : (n : ℝ) * S_mertens n - Real.log 4 * (n : ℝ) ≤ (n : ℝ) * Real.log n := by
      linarith
    have h2 : (n : ℝ) * (S_mertens n - Real.log n) ≤ (n : ℝ) * (C_pp + Real.log 4 + 2) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hn0

lemma S_mertens_step (k : ℕ) (hk : 2 ≤ k) :
    S_mertens k - S_mertens (k - 1) = if k.Prime then Real.log k / (k : ℝ) else 0 := by
  unfold S_mertens
  have hk1 : k = (k - 1) + 1 := by omega
  by_cases hpr : k.Prime
  · rw [if_pos hpr]
    have hset : (Finset.Icc 2 k).filter Nat.Prime =
        insert k ((Finset.Icc 2 (k - 1)).filter Nat.Prime) := by
      ext p; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases heq : p = k
        · exact Or.inl heq
        · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨hk, le_rfl⟩, hpr⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
    have hnot : k ∉ (Finset.Icc 2 (k - 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot]
    ring
  · rw [if_neg hpr]
    have hset : (Finset.Icc 2 k).filter Nat.Prime = (Finset.Icc 2 (k - 1)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have hne : p ≠ k := by rintro rfl; exact hpr hp
        exact ⟨⟨h1, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
    rw [hset, sub_self]

lemma sum_by_parts_Ioc (a b : ℕ) (hab : a ≤ b) (F G : ℕ → ℝ) :
    ∑ k ∈ Finset.Ioc a b, (F k - F (k - 1)) * G k =
      F b * G b - F a * G a +
      ∑ k ∈ Finset.Ico a b, F k * (G k - G (k + 1)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; simp
    · have ham : a ≤ m := by omega
      have h1 : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have hnot1 : m + 1 ∉ Finset.Ioc a m := by simp
      have h2 : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot2 : m ∉ Finset.Ico a m := by simp
      rw [h1, Finset.sum_insert hnot1, ih ham, h2, Finset.sum_insert hnot2]
      simp only [Nat.add_sub_cancel]
      ring

lemma sum_Ico_telescope (a b : ℕ) (hab : a ≤ b) (H : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (H k - H (k + 1)) = H a - H b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; simp
    · have ham : a ≤ m := by omega
      have h2 : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot2 : m ∉ Finset.Ico a m := by simp
      rw [h2, Finset.sum_insert hnot2, ih ham]
      ring

lemma mertens_V_ratio :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w t : ℕ, 3 ≤ w → w ≤ t →
      V w / V t ≤ (Real.log t / Real.log w) * Real.exp (C₂ / Real.log w) := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first
  refine ⟨2 * C₁ + 4, by positivity, fun w t hw hwt => ?_⟩
  have hlogw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hVw : 0 < V w := V_pos w
  have hVt : 0 < V t := V_pos t
  -- Suffices to bound Real.log (V w / V t)
  rw [← Real.exp_log (div_pos hVw hVt)]
  have hlog_eq : Real.log (V w / V t) =
      ∑ p ∈ oddPrimesIoc w t, -Real.log (1 - 1 / ((p : ℝ) - 1)) := by
    have hdiv_eq : V w / V t = (V_tail w t)⁻¹ := by
      rw [← V_mul_V_tail hwt, div_mul_cancel_left₀ hVw.ne']
    rw [hdiv_eq, Real.log_inv, V_tail,
      Real.log_prod (fun p hp => by
        simp only [oddPrimesIoc, Finset.mem_filter] at hp
        exact (odd_prime_factor_pos hp.2.1).ne'), ← Finset.sum_neg_distrib]
  have hsum_Ioc : ∑ p ∈ oddPrimesIoc w t, -Real.log (1 - 1 / ((p : ℝ) - 1)) =
      ∑ k ∈ Finset.Ioc w t, if k.Prime then -Real.log (1 - 1 / ((k : ℝ) - 1)) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, _, hp⟩; exact ⟨h1, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨h1, by omega, hp⟩
  have hterm_le : ∀ k ∈ Finset.Ioc w t,
      (if k.Prime then -Real.log (1 - 1 / ((k : ℝ) - 1)) else 0) ≤
      (S_mertens k - S_mertens (k - 1)) * (1 / Real.log k) +
      4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    have hk3 : 3 ≤ k := by omega
    have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
    rw [S_mertens_step k (by omega)]
    by_cases hpr : k.Prime
    · rw [if_pos hpr, if_pos hpr]
      have hsimp : Real.log k / (k : ℝ) * (1 / Real.log k) = 1 / (k : ℝ) := by
        field_simp [hlogk.ne']
      rw [hsimp]
      have hneglog : -Real.log (1 - 1 / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 2) := by
        have h1 : 1 - 1 / ((k : ℝ) - 1) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
          field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
          ring
        rw [h1, ← Real.log_inv, inv_div]
        have h2 : ((k : ℝ) - 1) / ((k : ℝ) - 2) - 1 = 1 / ((k : ℝ) - 2) := by
          field_simp [show (k : ℝ) - 2 ≠ 0 by linarith]
          ring
        rw [← h2]
        exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      have hdiff : 1 / ((k : ℝ) - 2) - 1 / (k : ℝ) ≤ 4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        have hd1 : 1 / ((k : ℝ) - 2) - 1 / (k : ℝ) = 2 / ((k : ℝ) * ((k : ℝ) - 2)) := by
          field_simp [show (k : ℝ) - 2 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]
          ring
        have hd2 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]
          ring
        rw [hd1, hd2, show 4 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) = 4 / ((k : ℝ) * ((k : ℝ) - 1)) by ring]
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith
    · rw [if_neg hpr, if_neg hpr, zero_mul, zero_add]
      have : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
  have hmain : ∑ k ∈ Finset.Ioc w t, (S_mertens k - S_mertens (k - 1)) * (1 / Real.log k) ≤
      Real.log (Real.log t / Real.log w) + 2 * C₁ / Real.log w := by
    rw [sum_by_parts_Ioc w t hwt S_mertens (fun k => 1 / Real.log k)]
    have hEt := abs_le.mp (hM1 t (by omega))
    have hEw := abs_le.mp (hM1 w (by omega))
    have hS_bound : ∀ k ∈ Finset.Ico w t,
        S_mertens k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
        (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) +
        C₁ * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1 : 0 < Real.log (k + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hmono : Real.log k ≤ Real.log (k + 1 : ℕ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
      have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
        rw [sub_nonneg, div_le_div_iff₀ hlk1 hlk]; linarith
      have hEk := (abs_le.mp (hM1 k (by omega))).2
      have hstep1 : S_mertens k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
          (Real.log k + C₁) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
      have hlog_step : Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
          Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k) := by
        have hident : Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
            1 - Real.log k / Real.log (k + 1 : ℕ) := by
          field_simp [hlk.ne', hlk1.ne']
        rw [hident]
        have hls := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
        rw [Real.log_div hlk.ne' hlk1.ne'] at hls
        linarith
      linarith
    have htel1 : ∑ k ∈ Finset.Ico w t, (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) =
        Real.log (Real.log t) - Real.log (Real.log w) := by
      have := sum_Ico_telescope w t hwt (fun k => -Real.log (Real.log k))
      simp only [neg_sub_neg] at this
      linarith
    have htel2 : ∑ k ∈ Finset.Ico w t, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        1 / Real.log w - 1 / Real.log t :=
      sum_Ico_telescope w t hwt (fun k => 1 / Real.log k)
    have hsum_le : ∑ k ∈ Finset.Ico w t, S_mertens k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
        (Real.log (Real.log t) - Real.log (Real.log w)) +
        C₁ * (1 / Real.log w - 1 / Real.log t) := by
      calc ∑ k ∈ Finset.Ico w t, S_mertens k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))
          ≤ ∑ k ∈ Finset.Ico w t,
              ((Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) +
               C₁ * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := Finset.sum_le_sum hS_bound
        _ = (∑ k ∈ Finset.Ico w t, (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k))) +
            C₁ * (∑ k ∈ Finset.Ico w t, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (Real.log (Real.log t) - Real.log (Real.log w)) +
            C₁ * (1 / Real.log w - 1 / Real.log t) := by
            rw [htel1, htel2]
    have hbd1 : S_mertens t * (1 / Real.log t) ≤ 1 + C₁ / Real.log t := by
      have : S_mertens t ≤ Real.log t + C₁ := by linarith
      calc S_mertens t * (1 / Real.log t)
          ≤ (Real.log t + C₁) * (1 / Real.log t) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 + C₁ / Real.log t := by field_simp [hlogt.ne']
    have hbd2 : 1 - C₁ / Real.log w ≤ S_mertens w * (1 / Real.log w) := by
      have : Real.log w - C₁ ≤ S_mertens w := by linarith
      calc 1 - C₁ / Real.log w
          = (Real.log w - C₁) * (1 / Real.log w) := by field_simp [hlogw.ne']
        _ ≤ S_mertens w * (1 / Real.log w) :=
            mul_le_mul_of_nonneg_right this (by positivity)
    rw [Real.log_div hlogt.ne' hlogw.ne']
    have hmul : C₁ * (1 / Real.log w - 1 / Real.log t) = C₁ / Real.log w - C₁ / Real.log t := by ring
    have h2c : 2 * C₁ / Real.log w = C₁ / Real.log w + C₁ / Real.log w := by ring
    linarith
  have htail : ∑ k ∈ Finset.Ioc w t, 4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 4 / Real.log w := by
    rw [← Finset.mul_sum]
    have htel : ∑ k ∈ Finset.Ioc w t, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 / (w : ℝ) - 1 / (t : ℝ) := by
      have hbij : Finset.Ioc w t = (Finset.Ico w t).image (fun k => k + 1) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ hab => by omega)]
      have hcongr : ∀ j ∈ Finset.Ico w t,
          (1 / (((j + 1 : ℕ) : ℝ) - 1) - 1 / ((j + 1 : ℕ) : ℝ)) =
          1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
        intro j _; push_cast; ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_Ico_telescope w t hwt (fun k => 1 / (k : ℝ))
    rw [htel]
    have hlog_le_w : Real.log w ≤ (w : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w by positivity)
      linarith
    have h1 : 1 / (w : ℝ) ≤ 1 / Real.log w := by
      rw [div_le_div_iff₀ (by positivity) hlogw]; linarith
    have h2 : 0 ≤ 1 / (t : ℝ) := by positivity
    have h4 : 4 * (1 / Real.log w) = 4 / Real.log w := by ring
    linarith
  have hlog_ub : Real.log (V w / V t) ≤
      Real.log (Real.log t / Real.log w) + (2 * C₁ + 4) / Real.log w := by
    rw [hlog_eq, hsum_Ioc]
    have hsum_all := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib] at hsum_all
    have hadd : 2 * C₁ / Real.log w + 4 / Real.log w = (2 * C₁ + 4) / Real.log w := by ring
    linarith
  calc Real.exp (Real.log (V w / V t))
      ≤ Real.exp (Real.log (Real.log t / Real.log w) + (2 * C₁ + 4) / Real.log w) :=
        Real.exp_le_exp.mpr hlog_ub
    _ = (Real.log t / Real.log w) * Real.exp ((2 * C₁ + 4) / Real.log w) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlogt hlogw)]

/- ## Part 2: Mertens 3rd Lower Bound (V z * log z >= 732 / 1000 eventually) -/

def primesLE2 (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter Nat.Prime

lemma V_inv_factorization {z : ℕ} (hz : 2 ≤ z) :
    (V z)⁻¹ = (1 / 2 : ℝ) *
      (∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
      (∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹) := by
  have h2mem : (2 : ℕ) ∈ primesLE2 z := by
    simp [primesLE2, hz, Nat.prime_two]
  have hsplit : primesLE2 z = insert 2 (oddPrimesLE z) := by
    ext p; simp only [primesLE2, oddPrimesLE, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨le_rfl, hz⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have h2not : (2 : ℕ) ∉ oddPrimesLE z := by
    simp [oddPrimesLE]
  rw [hsplit, Finset.prod_insert h2not]
  have h2val : (1 - 1 / ((2 : ℕ) : ℝ))⁻¹ = (2 : ℝ) := by norm_num
  rw [h2val]
  rw [show (1 / 2 : ℝ) * (∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (2 * ∏ p ∈ oddPrimesLE z, (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
        (∏ p ∈ oddPrimesLE z, (1 - 1 / (p : ℝ))⁻¹) by ring]
  rw [← Finset.prod_mul_distrib, V, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
  rw [← mul_inv]
  congr 1
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

lemma twin_prime_factor_ub (z : ℕ) :
    ∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤ 1522 / 1000 := by
  have hterm_ge1 : ∀ p : ℕ, 3 ≤ p → 1 ≤ (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    rw [one_le_inv₀ hpos]
    have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  have hhead : ∏ p ∈ oddPrimesLE 73, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤ 15112 / 10000 := by
    have h73 : oddPrimesLE 73 =
        {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73} := by
      ext p
      simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        interval_cases p <;> norm_num at hp <;> tauto
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    rw [h73]
    norm_num
  by_cases hz : z ≤ 73
  · have hsub : oddPrimesLE z ⊆ oddPrimesLE 73 := by
      intro p hp
      simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hz⟩, hp.2⟩
    have hle : ∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤
        ∏ p ∈ oddPrimesLE 73, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
      rw [← Finset.prod_sdiff hsub]
      have hge1 : 1 ≤ ∏ p ∈ oddPrimesLE 73 \ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
        apply Finset.prod_induction (p := fun x : ℝ => 1 ≤ x)
        · intro a b ha hb; exact one_le_mul_of_one_le_of_one_le ha hb
        · exact le_rfl
        · intro p hp
          have hp' := (Finset.mem_sdiff.mp hp).1
          simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp'
          exact hterm_ge1 p hp'.1.1
      have hnn : 0 ≤ ∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ :=
        Finset.prod_nonneg (fun p hp => by
          simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
          linarith [hterm_ge1 p hp.1.1])
      exact le_mul_of_one_le_left hnn hge1
    linarith
  · push Not at hz
    have hunion : oddPrimesLE z = oddPrimesLE 73 ∪ oddPrimesIoc 73 z := by
      ext p; simp only [oddPrimesLE, oddPrimesIoc, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ 73
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h1, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, h3, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨h3, h2⟩, hp⟩
    have hdisj : Disjoint (oddPrimesLE 73) (oddPrimesIoc 73 z) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [oddPrimesLE, oddPrimesIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.prod_union hdisj]
    -- Bound tail product <= exp(1/146) <= 146/145
    have htail_le : ∏ p ∈ oddPrimesIoc 73 z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤ 146 / 145 := by
      have hterm : ∀ p ∈ oddPrimesIoc 73 z,
          (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤ Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        intro p hp
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp74 : (74 : ℝ) ≤ p := by exact_mod_cast (by omega : 74 ≤ p)
        have heq : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ = 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
          apply inv_eq_of_mul_eq_one_right
          have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (p : ℝ) ≠ 0 := by linarith
          have h3 : (p : ℝ) - 2 ≠ 0 := by linarith
          field_simp [h1, h2, h3]
          ring
        rw [heq]
        have := Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 2)))
        linarith
      have hprod_exp : ∏ p ∈ oddPrimesIoc 73 z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤
          Real.exp (∑ p ∈ oddPrimesIoc 73 z, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        rw [Real.exp_sum]
        apply Finset.prod_le_prod
        · intro p hp
          simp only [oddPrimesIoc, Finset.mem_filter] at hp
          linarith [hterm_ge1 p hp.2.1]
        · exact hterm
      have hsum_le : ∑ p ∈ oddPrimesIoc 73 z, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 1 / 146 := by
        -- Map odd prime p in (73, z] to m = p / 2 in [37, z]
        let f : ℕ → ℝ := fun m => (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1))
        have hstep_eq : ∀ p ∈ oddPrimesIoc 73 z,
            1 / ((p : ℝ) * ((p : ℝ) - 2)) = f (p / 2) := by
          intro p hp
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hodd : p % 2 = 1 := by
            rcases hp.2.2.eq_two_or_odd with h2 | hodd
            · omega
            · exact hodd
          have hp_eq : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
            have : p = 2 * (p / 2) + 1 := by omega
            exact_mod_cast this
          have hm37 : (37 : ℝ) ≤ (p / 2 : ℕ) := by exact_mod_cast (by omega : 37 ≤ p / 2)
          simp only [f, hp_eq]
          have h1 : 2 * ((p / 2 : ℕ) : ℝ) + 1 ≠ 0 := by linarith
          have h2 : 2 * ((p / 2 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
          have h3 : 2 * ((p / 2 : ℕ) : ℝ) + 1 - 2 = 2 * ((p / 2 : ℕ) : ℝ) - 1 := by ring
          rw [h3]
          field_simp [h1, h2]
          ring
        rw [Finset.sum_congr rfl hstep_eq]
        have hinj : Set.InjOn (fun p : ℕ => p / 2) (oddPrimesIoc 73 z : Set ℕ) := by
          intro p1 hp1 p2 hp2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
          have h1 : p1 % 2 = 1 := by rcases hp1.2.2.eq_two_or_odd with h | h <;> omega
          have h2 : p2 % 2 = 1 := by rcases hp2.2.2.eq_two_or_odd with h | h <;> omega
          omega
        rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        have hsub_m : (oddPrimesIoc 73 z).image (fun p => p / 2) ⊆ Finset.Ico 37 (z + 1) := by
          intro m hm
          simp only [Finset.mem_image, oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢
          rcases hm with ⟨p, ⟨⟨h1, h2⟩, _, hp⟩, rfl⟩
          have : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
          omega
        have hf_nn : ∀ m ∈ Finset.Ico 37 (z + 1), 0 ≤ f m := by
          intro m hm
          simp only [Finset.mem_Ico] at hm
          have hm37 : (37 : ℝ) ≤ m := by exact_mod_cast hm.1
          simp only [f]
          have : 1 / (2 * (m : ℝ) + 1) ≤ 1 / (2 * (m : ℝ) - 1) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
        calc ∑ m ∈ (oddPrimesIoc 73 z).image (fun p => p / 2), f m
            ≤ ∑ m ∈ Finset.Ico 37 (z + 1), f m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun m hm _ => hf_nn m hm)
          _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico 37 (z + 1),
                (1 / (2 * (m : ℝ) - 1) - 1 / (2 * ((m + 1 : ℕ) : ℝ) - 1)) := by
              rw [← Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro m _
              push_cast; ring
          _ = (1 / 2 : ℝ) * (1 / (2 * (37 : ℝ) - 1) - 1 / (2 * ((z + 1 : ℕ) : ℝ) - 1)) := by
              congr 1
              exact sum_Ico_telescope 37 (z + 1) (by omega) (fun m => 1 / (2 * (m : ℝ) - 1))
          _ ≤ 1 / 146 := by
              have hzpos : (0 : ℝ) < 2 * ((z + 1 : ℕ) : ℝ) - 1 := by
                have : (74 : ℝ) ≤ z := by exact_mod_cast (by omega : 74 ≤ z)
                push_cast; linarith
              have : 0 ≤ 1 / (2 * ((z + 1 : ℕ) : ℝ) - 1) := by positivity
              linarith
      have hexp146 : Real.exp (1 / 146 : ℝ) ≤ 146 / 145 := by
        have h1 : 1 - (1 / 146 : ℝ) ≤ Real.exp (-(1 / 146 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 146 : ℝ))]
        rw [Real.exp_neg] at h1
        have hpos : (0 : ℝ) < 1 - 1 / 146 := by norm_num
        have h2 := inv_anti₀ hpos h1
        rw [inv_inv] at h2
        linarith
      exact hprod_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp146)
    have hnn1 : 0 ≤ ∏ p ∈ oddPrimesLE 73, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ :=
      Finset.prod_nonneg (fun p hp => by
        simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
        linarith [hterm_ge1 p hp.1.1])
    have hnn2 : 0 ≤ ∏ p ∈ oddPrimesIoc 73 z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ :=
      Finset.prod_nonneg (fun p hp => by
        simp only [oddPrimesIoc, Finset.mem_filter] at hp
        linarith [hterm_ge1 p hp.2.1])
    calc (∏ p ∈ oddPrimesLE 73, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) *
          (∏ p ∈ oddPrimesIoc 73 z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹)
        ≤ (15112 / 10000 : ℝ) * (146 / 145) := mul_le_mul hhead htail_le hnn2 (by norm_num)
      _ ≤ 1522 / 1000 := by norm_num

lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  have := (hasDerivAt_neg x).exp
  simpa using this

lemma exp_neg_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let f : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hf : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous f).continuousOn
      · exact (by fun_prop : Differentiable ℝ f).differentiableOn
      · intro x hx
        have hA : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + x) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
            ((hasDerivAt_pow 2 x).div_const 2)
          exact this.congr_deriv (by norm_num)
        have hF : HasDerivAt f ((-1 + x) - (-Real.exp (-x))) x := hA.fun_sub (hasDerivAt_exp_neg x)
        rw [hF.deriv]
        have hx0 : 0 ≤ x := by simp only [interior_Ici, Set.mem_Ioi] at hx; linarith
        linarith [h1 x hx0]
    have := hf (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f, neg_zero, Real.exp_zero] at this
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    let f : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
    have hf : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous f).continuousOn
      · exact (by fun_prop : Differentiable ℝ f).differentiableOn
      · intro x hx
        have hB : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
            (-1 + x - x ^ 2 / 2) x := by
          have := (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
            ((hasDerivAt_pow 2 x).div_const 2)).fun_sub ((hasDerivAt_pow 3 x).div_const 6)
          exact this.congr_deriv (by norm_num; ring)
        have hF : HasDerivAt f (-Real.exp (-x) - (-1 + x - x ^ 2 / 2)) x :=
          (hasDerivAt_exp_neg x).fun_sub hB
        rw [hF.deriv]
        have hx0 : 0 ≤ x := by simp only [interior_Ici, Set.mem_Ioi] at hx; linarith
        linarith [h2 x hx0]
    have := hf (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f, neg_zero, Real.exp_zero] at this
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    let f : ℝ → ℝ := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x)
    have hf : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous f).continuousOn
      · exact (by fun_prop : Differentiable ℝ f).differentiableOn
      · intro x hx
        have hA : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
            (-1 + x - x ^ 2 / 2 + x ^ 3 / 6) x := by
          have := ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
            ((hasDerivAt_pow 2 x).div_const 2)).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
            ((hasDerivAt_pow 4 x).div_const 24)
          exact this.congr_deriv (by norm_num; ring)
        have hF : HasDerivAt f ((-1 + x - x ^ 2 / 2 + x ^ 3 / 6) - (-Real.exp (-x))) x :=
          hA.fun_sub (hasDerivAt_exp_neg x)
        rw [hF.deriv]
        have hx0 : 0 ≤ x := by simp only [interior_Ici, Set.mem_Ioi] at hx; linarith
        linarith [h3 x hx0]
    have := hf (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f, neg_zero, Real.exp_zero] at this
    linarith
  let f : ℝ → ℝ := fun x =>
    Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
  have hf : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous f).continuousOn
    · exact (by fun_prop : Differentiable ℝ f).differentiableOn
    · intro x hx
      have hB : HasDerivAt
          (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
          (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := by
        have := (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
          ((hasDerivAt_pow 2 x).div_const 2)).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
          ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 5 x).div_const 120)
        exact this.congr_deriv (by norm_num; ring)
      have hF : HasDerivAt f (-Real.exp (-x) - (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24)) x :=
        (hasDerivAt_exp_neg x).fun_sub hB
      rw [hF.deriv]
      have hx0 : 0 ≤ x := by simp only [interior_Ici, Set.mem_Ioi] at hx; linarith
      linarith [h4 x hx0]
  have := hf (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, neg_zero, Real.exp_zero] at this
  linarith

lemma neg_log_one_sub_tail12 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, x ^ k / (k : ℝ) ≤ x ^ 13 / (13 * (1 - x)) := by
  let g : ℝ → ℝ := fun t =>
    t ^ 13 / (13 * (1 - x)) - (-Real.log (1 - t) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, t ^ k / (k : ℝ))
  have hderiv_g : ∀ t : ℝ, t < 1 →
      HasDerivAt g (t ^ 12 / (1 - x) - (1 / (1 - t) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, t ^ (k - 1))) t := by
    intro t ht1
    have hA : HasDerivAt (fun s : ℝ => s ^ 13 / (13 * (1 - x))) (t ^ 12 / (1 - x)) t := by
      have := (hasDerivAt_pow 13 t).div_const (13 * (1 - x))
      exact this.congr_deriv (by
        have h1x : (1 - x) ≠ 0 := by linarith
        rw [show (13 - 1 : ℕ) = 12 by rfl, Nat.cast_ofNat]
        field_simp [h1x])
    have hB : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        simpa using this
      have h2 := (h1.log (by linarith)).fun_neg
      exact h2.congr_deriv (by ring)
    have hC : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.Icc (1 : ℕ) 12, s ^ k / (k : ℝ))
        (∑ k ∈ Finset.Icc (1 : ℕ) 12, t ^ (k - 1)) t := by
      exact HasDerivAt.fun_sum (fun k hk => by
        have hk0 : (k : ℝ) ≠ 0 := by
          simp only [Finset.mem_Icc] at hk
          exact_mod_cast (by omega : k ≠ 0)
        exact ((hasDerivAt_pow k t).div_const (k : ℝ)).congr_deriv (mul_div_cancel_left₀ _ hk0))
    exact hA.fun_sub (hB.fun_sub hC)
  have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · apply ContinuousOn.sub
      · exact (by fun_prop : Continuous fun t : ℝ => t ^ 13 / (13 * (1 - x))).continuousOn
      · apply ContinuousOn.sub
        · apply ContinuousOn.neg
          apply ContinuousOn.log (by fun_prop)
          intro t ht; linarith [ht.2]
        · exact (continuous_finsetSum _ (fun k _ => (continuous_pow k).div_const (k : ℝ))).continuousOn
    · intro t ht
      exact (hderiv_g t (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem := interior_subset ht
      have ht1 : t < 1 := by linarith [ht_mem.2]
      rw [(hderiv_g t ht1).deriv]
      have hgeom : ∑ k ∈ Finset.Icc (1 : ℕ) 12, t ^ (k - 1) = (1 - t ^ 12) / (1 - t) := by
        have hbij : Finset.Icc (1 : ℕ) 12 = (Finset.range 12).image (fun j => j + 1) := by decide
        rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
        simp only [Nat.add_sub_cancel]
        rw [geom_sum_eq (by linarith), ← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hgeom]
      have hsub_eq : 1 / (1 - t) - (1 - t ^ 12) / (1 - t) = t ^ 12 / (1 - t) := by
        have h1t : (1 - t) ≠ 0 := by linarith
        field_simp [h1t]; ring
      rw [hsub_eq, sub_nonneg]
      have : 0 ≤ t ^ 12 := by positivity
      exact div_le_div_of_nonneg_left this (by linarith) (by linarith [ht_mem.2])
  have h0x := hg_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by
    have hsum0 : ∑ k ∈ Finset.Icc (1 : ℕ) 12, (0 : ℝ) ^ k / (k : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [zero_pow (by omega : k ≠ 0), zero_div]
    simp only [g, hsum0]
    norm_num
  rw [hg0] at h0x
  simp only [g] at h0x
  linarith

lemma not_prime_of_pow_ge2 {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : ¬ (p ^ k).Prime := by
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | h2
  · exact hp.ne_one h1
  · have hlt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at hlt
    omega

lemma log_zeta_lb_primes_and_pows {z : ℕ} (hz : 3 ≤ z) :
    let δ : ℝ := 1 / Real.log z
    let σ : ℝ := 1 + δ
    (∑ p ∈ primesLE2 (z ^ 5), (p : ℝ) ^ (-σ)) +
    (∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ))) ≤
      Real.log (riemannZeta (σ : ℂ)).re := by
  intro δ σ
  have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hδ : 0 < δ := by positivity
  have hσ : 1 < σ := by linarith
  rw [log_riemannZeta_eq hσ]
  let f : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ σ * Real.log n)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))
  have hf_summ : Summable f := by
    have hrpow : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      rw [Real.summable_nat_rpow]; linarith
    refine Summable.of_nonneg_of_le hf_nn (fun n => ?_) hrpow
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp only [f, Nat.cast_zero, Real.log_zero, mul_zero, div_zero]
        exact Real.rpow_nonneg le_rfl _
      · simp [f]
    · have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc Λ n / ((n : ℝ) ^ σ * Real.log n)
          ≤ Real.log n / ((n : ℝ) ^ σ * Real.log n) :=
            div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
        _ = ((n : ℝ) ^ σ)⁻¹ := by field_simp [hln.ne']
        _ = (n : ℝ) ^ (-σ) := (Real.rpow_neg hn0.le σ).symm
  let A₁ : Finset ℕ := primesLE2 (z ^ 5)
  let A₂ : Finset ℕ := ((primesLE2 z) ×ˢ (Finset.Icc (2 : ℕ) 12)).image (fun pk => pk.1 ^ pk.2)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [A₁, A₂, primesLE2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_product] at hn1 hn2
    rcases hn2 with ⟨⟨p, k⟩, ⟨⟨_, hp⟩, ⟨hk2, _⟩⟩, rfl⟩
    exact not_prime_of_pow_ge2 hp hk2 hn1.2
  have hinj : ∀ a ∈ primesLE2 z ×ˢ Finset.Icc (2 : ℕ) 12,
      ∀ b ∈ primesLE2 z ×ˢ Finset.Icc (2 : ℕ) 12, a.1 ^ a.2 = b.1 ^ b.2 → a = b := by
    rintro ⟨p1, k1⟩ h1 ⟨p2, k2⟩ h2 heq
    simp only [Finset.mem_product, primesLE2, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    have hp1 : p1.Prime := h1.1.2
    have hp2 : p2.Prime := h2.1.2
    have hk1 : k1 ≠ 0 := by omega
    have hk2 : k2 ≠ 0 := by omega
    have hp_eq : p1 = p2 := by
      have h1' : (p1 ^ k1).minFac = p1 := by rw [Nat.pow_minFac hk1, hp1.minFac_eq]
      have h2' : (p2 ^ k2).minFac = p2 := by rw [Nat.pow_minFac hk2, hp2.minFac_eq]
      rw [← h1', ← h2', heq]
    subst hp_eq
    have hk_eq : k1 = k2 := Nat.pow_right_injective hp1.two_le heq
    exact Prod.ext rfl hk_eq
  have hsum1 : ∑ n ∈ A₁, f n = ∑ p ∈ primesLE2 (z ^ 5), (p : ℝ) ^ (-σ) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [A₁, primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.2.one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    simp only [f, ArithmeticFunction.vonMangoldt_apply_prime hp.2]
    rw [Real.rpow_neg hp0.le]
    field_simp [hlp.ne']
  have hsum2 : ∑ n ∈ A₂, f n =
      ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ)) := by
    rw [Finset.sum_image hinj, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.2.one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [f, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp.2, Nat.cast_pow, Real.log_pow]
    have hpow : ((p : ℝ) ^ k) ^ σ = (p : ℝ) ^ ((k : ℝ) * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    rw [hpow]
    field_simp [hlp.ne', show (k : ℝ) ≠ 0 by exact_mod_cast (by omega : k ≠ 0)]
  calc (∑ p ∈ primesLE2 (z ^ 5), (p : ℝ) ^ (-σ)) +
        (∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ)))
      = ∑ n ∈ A₁ ∪ A₂, f n := by rw [Finset.sum_union hdisj, hsum1, hsum2]
    _ ≤ ∑' n, f n := hf_summ.sum_le_tsum (A₁ ∪ A₂) (fun n _ => hf_nn n)

lemma partA_ub {C₁ : ℝ} (hC₁ : 0 < C₁) (hM1 : ∀ n : ℕ, 2 ≤ n → |S_mertens n - Real.log n| ≤ C₁)
    {z : ℕ} (hz : 3 ≤ z) :
    let δ : ℝ := 1 / Real.log z
    ∑ p ∈ primesLE2 z, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) ≤
      5737 / 7200 + (2 * C₁ + 2) / Real.log z := by
  intro δ
  have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hδ : 0 < δ := by positivity
  let φA : ℝ → ℝ := fun u => (1 - Real.exp (-u)) / u
  let pA : ℝ → ℝ := fun u => 1 - u / 2 + u ^ 2 / 6 - u ^ 3 / 24 + u ^ 4 / 120
  let PA : ℝ → ℝ := fun u => u - u ^ 2 / 4 + u ^ 3 / 18 - u ^ 4 / 96 + u ^ 5 / 600
  have hφA_le_1 : ∀ u : ℝ, 0 < u → φA u ≤ 1 := by
    intro u hu
    simp only [φA]
    rw [div_le_one hu]
    linarith [Real.add_one_le_exp (-u)]
  have hφA_nn : ∀ u : ℝ, 0 < u → 0 ≤ φA u := by
    intro u hu
    simp only [φA]
    apply div_nonneg _ hu.le
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hφA_anti : AntitoneOn φA (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · apply ContinuousOn.div
      · exact (by fun_prop : Continuous fun u : ℝ => 1 - Real.exp (-u)).continuousOn
      · exact continuousOn_id
      · intro u hu; exact ne_of_gt hu
    · intro u hu
      have hu' : 0 < u := interior_subset hu
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_exp_neg u)
        simpa using this
      exact ((h1.fun_div (hasDerivAt_id' u) hu'.ne').differentiableAt).differentiableWithinAt
    · intro u hu
      have hu' : 0 < u := interior_subset hu
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_exp_neg u)
        simpa using this
      rw [(h1.fun_div (hasDerivAt_id' u) hu'.ne').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg u)
      have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hmul : (1 + u) * Real.exp (-u) ≤ 1 := by
        calc (1 + u) * Real.exp (-u)
            ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
  have hφA_le_pA : ∀ u : ℝ, 0 < u → φA u ≤ pA u := by
    intro u hu
    simp only [φA, pA]
    rw [div_le_iff₀ hu]
    have h5 := exp_neg_taylor5 hu.le
    nlinarith
  have hpA_anti : AntitoneOn pA (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (by fun_prop : Continuous pA).continuousOn
    · exact (by fun_prop : Differentiable ℝ pA).differentiableOn
    · intro x hx
      have hx' := interior_subset hx
      have hderiv : HasDerivAt pA (-1 / 2 + x / 3 - x ^ 2 / 8 + x ^ 3 / 30) x := by
        have := ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).div_const 2)).fun_add
          ((hasDerivAt_pow 2 x).div_const 6)).fun_sub ((hasDerivAt_pow 3 x).div_const 24)).fun_add
          ((hasDerivAt_pow 4 x).div_const 120)
        exact this.congr_deriv (by norm_num; ring)
      rw [hderiv.deriv]
      have hx0 : 0 ≤ x := hx'.1
      have hx1 : x ≤ 1 := hx'.2
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
      nlinarith
  have hPA_step : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → (b - a) * φA b ≤ PA b - PA a := by
    intro a b ha hab hb1
    by_cases hEq : a = b
    · subst hEq; simp
    · have hlt : a < b := lt_of_le_of_ne hab hEq
      have hderiv : ∀ x : ℝ, HasDerivAt PA (pA x) x := fun x => by
        have := ((((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 4)).fun_add
          ((hasDerivAt_pow 3 x).div_const 18)).fun_sub ((hasDerivAt_pow 4 x).div_const 96)).fun_add
          ((hasDerivAt_pow 5 x).div_const 600)
        exact this.congr_deriv (by simp only [pA]; norm_num; ring)
      obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope PA pA hlt
        (by fun_prop : Continuous PA).continuousOn (fun x _ => hderiv x)
      have hdiff : PA b - PA a = pA c * (b - a) := by
        have hne : b - a ≠ 0 := by linarith
        rw [hc, div_mul_cancel₀ _ hne]
      rw [hdiff, mul_comm (pA c)]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact (hφA_le_pA b (by linarith)).trans (hpA_anti ⟨by linarith, by linarith⟩ ⟨by linarith, hb1⟩ hcb.le)
  -- Separate p = 2 from odd primes in (2, z]
  have h2mem : (2 : ℕ) ∈ primesLE2 z := by simp [primesLE2, Nat.prime_two]; omega
  have hsplit2 : primesLE2 z = insert 2 ((Finset.Ioc 2 z).filter Nat.Prime) := by
    ext p; simp only [primesLE2, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have h2not : (2 : ℕ) ∉ (Finset.Ioc 2 z).filter Nat.Prime := by simp
  rw [hsplit2, Finset.sum_insert h2not]
  have hterm2 : (1 - ((2 : ℕ) : ℝ) ^ (-δ)) / (2 : ℝ) ≤ δ := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    push_cast
    rw [Real.rpow_def_of_pos h2pos]
    have h1 : 1 - Real.exp (Real.log 2 * -δ) ≤ δ * Real.log 2 := by
      have := Real.add_one_le_exp (Real.log 2 * -δ)
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
    have h2 : δ * Real.log 2 / 2 ≤ δ := by nlinarith
    calc (1 - Real.exp (Real.log 2 * -δ)) / 2 ≤ (δ * Real.log 2) / 2 := by linarith
      _ ≤ δ := h2
  -- Rewrite sum over primes in (2, z] via S_mertens
  let gA : ℕ → ℝ := fun k => δ * φA (δ * Real.log k)
  have hsum_Ioc : ∑ p ∈ (Finset.Ioc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc 2 z, (S_mertens k - S_mertens (k - 1)) * gA k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    rw [S_mertens_step k (by omega)]
    split_ifs with hpr
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      simp only [gA, φA]
      rw [Real.rpow_def_of_pos hk0, show Real.log k * -δ = -(δ * Real.log k) by ring]
      field_simp [hlk.ne', hδ.ne']
    · simp
  rw [hsum_Ioc, sum_by_parts_Ioc 2 z (by omega) S_mertens gA]
  let u : ℕ → ℝ := fun k => δ * Real.log k
  have hu_pos : ∀ k : ℕ, 2 ≤ k → 0 < u k := fun k hk =>
    mul_pos hδ (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
  have hu_mono : ∀ k : ℕ, 2 ≤ k → u k ≤ u (k + 1) := fun k hk =>
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))) hδ.le
  have hgA_anti : ∀ k : ℕ, 2 ≤ k → 0 ≤ gA k - gA (k + 1) := by
    intro k hk
    simp only [gA, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (hφA_anti (hu_pos k hk) (hu_pos (k + 1) (by omega)) (hu_mono k hk)) hδ.le
  -- Replace S_mertens k by log k + C₁
  have hS_step : ∀ k ∈ Finset.Ico 2 z,
      S_mertens k * (gA k - gA (k + 1)) ≤
      Real.log k * (gA k - gA (k + 1)) + C₁ * (gA k - gA (k + 1)) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hEk := (abs_le.mp (hM1 k hk.1)).2
    have h1 := mul_le_mul_of_nonneg_right (show S_mertens k ≤ Real.log k + C₁ by linarith) (hgA_anti k hk.1)
    linarith
  have hsum_split : ∑ k ∈ Finset.Ico 2 z, S_mertens k * (gA k - gA (k + 1)) ≤
      (∑ k ∈ Finset.Ico 2 z, u k * (φA (u k) - φA (u (k + 1)))) + C₁ * (gA 2 - gA z) := by
    calc ∑ k ∈ Finset.Ico 2 z, S_mertens k * (gA k - gA (k + 1))
        ≤ ∑ k ∈ Finset.Ico 2 z, (Real.log k * (gA k - gA (k + 1)) + C₁ * (gA k - gA (k + 1))) :=
          Finset.sum_le_sum hS_step
      _ = (∑ k ∈ Finset.Ico 2 z, u k * (φA (u k) - φA (u (k + 1)))) +
          C₁ * ∑ k ∈ Finset.Ico 2 z, (gA k - gA (k + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; simp only [u, gA]; ring
      _ = (∑ k ∈ Finset.Ico 2 z, u k * (φA (u k) - φA (u (k + 1)))) + C₁ * (gA 2 - gA z) := by
          rw [sum_Ico_telescope 2 z (by omega) gA]
  -- Second discrete summation by parts on u k * (φA (u k) - φA (u (k + 1)))
  have hpart2 : u z * φA (u z) - u 2 * φA (u 2) +
      ∑ k ∈ Finset.Ico 2 z, u k * (φA (u k) - φA (u (k + 1))) =
      ∑ k ∈ Finset.Ico 2 z, (u (k + 1) - u k) * φA (u (k + 1)) := by
    have hident : ∀ m : ℕ, 2 ≤ m →
        u m * φA (u m) - u 2 * φA (u 2) +
        ∑ k ∈ Finset.Ico 2 m, u k * (φA (u k) - φA (u (k + 1))) =
        ∑ k ∈ Finset.Ico 2 m, (u (k + 1) - u k) * φA (u (k + 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr2 : r + 1 = 2
        · rw [hr2]; simp
        · have hr : 2 ≤ r := by omega
          have hIco : Finset.Ico 2 (r + 1) = insert r (Finset.Ico 2 r) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          have hnot : r ∉ Finset.Ico 2 r := by simp
          rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot]
          linarith [ih hr]
    exact hident z (by omega)
  have hriemann : ∑ k ∈ Finset.Ico 2 z, (u (k + 1) - u k) * φA (u (k + 1)) ≤ PA (u z) - PA (u 2) := by
    calc ∑ k ∈ Finset.Ico 2 z, (u (k + 1) - u k) * φA (u (k + 1))
        ≤ ∑ k ∈ Finset.Ico 2 z, (PA (u (k + 1)) - PA (u k)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hu1 : u (k + 1) ≤ 1 := by
            simp only [u, δ]
            rw [one_div_mul_eq_div, div_le_one hlogz]
            exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ z))
          exact hPA_step (u k) (u (k + 1)) (hu_pos k hk.1) (hu_mono k hk.1) hu1
      _ = PA (u z) - PA (u 2) := by
          have := sum_Ico_telescope 2 z (by omega) (fun k => -PA (u k))
          simp only [neg_sub_neg] at this
          linarith
  have huz : u z = 1 := by simp only [u, δ]; field_simp [hlogz.ne']
  have hPA1 : PA (u z) = 5737 / 7200 := by rw [huz]; simp only [PA]; norm_num
  have hPA_u2_nn : 0 ≤ PA (u 2) := by
    have hu2_pos : 0 < u 2 := hu_pos 2 le_rfl
    have hu2_le1 : u 2 ≤ 1 := by
      simp only [u, δ]; rw [one_div_mul_eq_div, div_le_one hlogz]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ z))
    simp only [PA]
    have hsq_le : (u 2) ^ 2 ≤ u 2 := by nlinarith
    have h3 : (u 2) ^ 4 ≤ (u 2) ^ 3 := by
      rw [pow_succ]; nlinarith [pow_nonneg hu2_pos.le 3]
    have h5 : 0 ≤ (u 2) ^ 5 := by positivity
    nlinarith
  have hSz : S_mertens z * gA z ≤ u z * φA (u z) + C₁ * gA z := by
    have hEz := (abs_le.mp (hM1 z (by omega))).2
    have hg_nn : 0 ≤ gA z := mul_nonneg hδ.le (hφA_nn (u z) (hu_pos z (by omega)))
    have h1 := mul_le_mul_of_nonneg_right (show S_mertens z ≤ Real.log z + C₁ by linarith) hg_nn
    have heq : Real.log z * gA z = u z * φA (u z) := by simp only [u, gA]; ring
    linarith
  have hS2 : u 2 * φA (u 2) - C₁ * gA 2 ≤ S_mertens 2 * gA 2 := by
    have hE2 := (abs_le.mp (hM1 2 le_rfl)).1
    norm_cast at hE2
    have hg_nn : 0 ≤ gA 2 := mul_nonneg hδ.le (hφA_nn (u 2) (hu_pos 2 le_rfl))
    have h1 := mul_le_mul_of_nonneg_right (show Real.log 2 - C₁ ≤ S_mertens 2 by linarith) hg_nn
    have heq : Real.log 2 * gA 2 = u 2 * φA (u 2) := by
      simp only [u, gA]; push_cast; ring
    linarith
  have hgA2_le : gA 2 ≤ δ := by
    simp only [gA]
    have := hφA_le_1 (u 2) (hu_pos 2 le_rfl)
    nlinarith
  have h2C1 : 2 * C₁ * δ + δ ≤ (2 * C₁ + 2) / Real.log z := by
    simp only [δ]
    rw [show (2 * C₁ + 2) / Real.log z = 2 * C₁ * (1 / Real.log z) + 2 * (1 / Real.log z) by ring]
    have : 0 < 1 / Real.log z := by positivity
    linarith
  have hCgA : C₁ * gA 2 ≤ C₁ * δ := mul_le_mul_of_nonneg_left hgA2_le hC₁.le
  linarith

-- Helper for Part B: single tangent-line lower bound on [a, b] with midpoint m
private def fmB (m u : ℝ) : ℝ := (2 / m - u / m ^ 2) * Real.exp (-u)
private def FmB (m u : ℝ) : ℝ := -Real.exp (-u) * (2 / m - (u + 1) / m ^ 2)

lemma fmB_le_exp_div {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    fmB m u ≤ Real.exp (-u) / u := by
  simp only [fmB]
  rw [show Real.exp (-u) / u = u⁻¹ * Real.exp (-u) by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hsq : 0 ≤ (u - m) ^ 2 / (u * m ^ 2) := by positivity
  have heq : (u - m) ^ 2 / (u * m ^ 2) = u⁻¹ - (2 / m - u / m ^ 2) := by
    field_simp [hm.ne', hu.ne']; ring
  linarith

lemma fmB_antitone {m : ℝ} (hm : 0 < m) :
    AntitoneOn (fmB m) (Set.Icc 0 (2 * m + 1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * m + 1))
  · exact (by unfold fmB; fun_prop : Continuous (fmB m)).continuousOn
  · exact (by unfold fmB; fun_prop : Differentiable ℝ (fmB m)).differentiableOn
  · intro x hx
    have hx' := interior_subset hx
    have hderiv : HasDerivAt (fmB m) (((x - 2 * m - 1) / m ^ 2) * Real.exp (-x)) x := by
      have hA : HasDerivAt (fun t : ℝ => 2 / m - t / m ^ 2) (-1 / m ^ 2) x := by
        have := (hasDerivAt_const x (2 / m)).fun_sub ((hasDerivAt_id' x).div_const (m ^ 2))
        exact this.congr_deriv (by ring)
      have hmul := hA.fun_mul (hasDerivAt_exp_neg x)
      exact hmul.congr_deriv (by field_simp [hm.ne']; ring)
    rw [hderiv.deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg m)
    linarith [hx'.2]

lemma FmB_step {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * m + 1) :
    FmB m b - FmB m a ≤ (b - a) * (Real.exp (-a) / a) := by
  by_cases hEq : a = b
  · subst hEq; simp
  · have hlt : a < b := lt_of_le_of_ne hab hEq
    have hderiv : ∀ x : ℝ, HasDerivAt (FmB m) (fmB m x) x := fun x => by
      have hA : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
        simpa using (hasDerivAt_exp_neg x).fun_neg
      have hB : HasDerivAt (fun t : ℝ => 2 / m - (t + 1) / m ^ 2) (-1 / m ^ 2) x := by
        have := (hasDerivAt_const x (2 / m)).fun_sub (((hasDerivAt_id' x).add_const 1).div_const (m ^ 2))
        exact this.congr_deriv (by ring)
      have hmul := hA.fun_mul hB
      exact hmul.congr_deriv (by simp only [fmB]; field_simp [hm.ne']; ring)
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (FmB m) (fmB m) hlt
      (by unfold FmB; fun_prop : Continuous (FmB m)).continuousOn (fun x _ => hderiv x)
    have hdiff : FmB m b - FmB m a = fmB m c * (b - a) := by
      have hne : b - a ≠ 0 := by linarith
      rw [hc, div_mul_cancel₀ _ hne]
    rw [hdiff, mul_comm (fmB m c)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (fmB_antitone hm ⟨ha.le, by linarith⟩ ⟨by linarith, by linarith⟩ hac.le).trans
      (fmB_le_exp_div hm ha)

lemma partB_numeric_val :
    (2137 / 10000 : ℝ) <
      (FmB (5 / 4) (3 / 2) - FmB (5 / 4) 1) +
      (FmB 2 (5 / 2) - FmB 2 (3 / 2)) +
      (FmB (15 / 4) 5 - FmB (15 / 4) (5 / 2)) := by
  have he1_gt : (367879 / 1000000 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have he1_lt : Real.exp (-1) < (3678795 / 10000000 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  have heh_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have heh_sq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]; norm_num
  have heh_gt : (606530 / 1000000 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by nlinarith
  have heh_lt : Real.exp (-(1 / 2 : ℝ)) < (606531 / 1000000 : ℝ) := by nlinarith
  have he32 : Real.exp (-(3 / 2 : ℝ)) = Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have he52 : Real.exp (-(5 / 2 : ℝ)) = Real.exp (-1) ^ 2 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have he5 : Real.exp (-(5 : ℝ)) = Real.exp (-1) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  simp only [FmB]
  rw [he32, he52, he5]
  -- Simplify linear combination of e₁, e₁*eh, e₁²*eh, e₁⁵
  have hlin :
      (- (Real.exp (-1) * Real.exp (-(1 / 2 : ℝ))) * (2 / (5 / 4) - (3 / 2 + 1) / (5 / 4) ^ 2) -
        -Real.exp (-1) * (2 / (5 / 4) - (1 + 1) / (5 / 4) ^ 2)) +
      (- (Real.exp (-1) ^ 2 * Real.exp (-(1 / 2 : ℝ))) * (2 / 2 - (5 / 2 + 1) / 2 ^ 2) -
        -(Real.exp (-1) * Real.exp (-(1 / 2 : ℝ))) * (2 / 2 - (3 / 2 + 1) / 2 ^ 2)) +
      (-Real.exp (-1) ^ 5 * (2 / (15 / 4) - (5 + 1) / (15 / 4) ^ 2) -
        -(Real.exp (-1) ^ 2 * Real.exp (-(1 / 2 : ℝ))) * (2 / (15 / 4) - (5 / 2 + 1) / (15 / 4) ^ 2)) =
      (8 / 25 : ℝ) * Real.exp (-1) +
      (3 / 8 : ℝ) * (Real.exp (-1) * Real.exp (-(1 / 2 : ℝ))) +
      (287 / 1800 : ℝ) * (Real.exp (-1) ^ 2 * Real.exp (-(1 / 2 : ℝ))) -
      (8 / 75 : ℝ) * Real.exp (-1) ^ 5 := by ring
  rw [hlin]
  have he1_2_gt : (367879 / 1000000 : ℝ) ^ 2 < Real.exp (-1) ^ 2 := by nlinarith
  have he1_5_lt : Real.exp (-1) ^ 5 < (3678795 / 10000000 : ℝ) ^ 5 := by
    have h2 : Real.exp (-1) ^ 2 < (3678795 / 10000000 : ℝ) ^ 2 := by nlinarith
    have h4 : Real.exp (-1) ^ 4 < (3678795 / 10000000 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hp1 : (367879 / 1000000 : ℝ) * (606530 / 1000000) <
      Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) := by nlinarith
  have hp2 : (367879 / 1000000 : ℝ) ^ 2 * (606530 / 1000000) <
      Real.exp (-1) ^ 2 * Real.exp (-(1 / 2 : ℝ)) := by nlinarith
  linarith

lemma partB_lb {C₁ : ℝ} (hC₁ : 0 < C₁) (hM1 : ∀ n : ℕ, 2 ≤ n → |S_mertens n - Real.log n| ≤ C₁) :
    ∀ᶠ z : ℕ in atTop,
      (2132 / 10000 : ℝ) ≤
        ∑ p ∈ (Finset.Ioc z (z ^ 5)).filter Nat.Prime, (p : ℝ) ^ (-(1 / Real.log z)) / (p : ℝ) := by
  -- Define continuous target limit L
  let L : ℝ :=
    (FmB (5 / 4) (3 / 2) - FmB (5 / 4) 1) +
    (FmB 2 (5 / 2) - FmB 2 (3 / 2)) +
    (FmB (15 / 4) 5 - FmB (15 / 4) (5 / 2))
  have hL : (2137 / 10000 : ℝ) < L := partB_numeric_val
  -- As z -> ∞, u(k1) -> 3/2 and u(k2) -> 5/2 for k1 = ⌊z^(3/2)⌋₊, k2 = ⌊z^(5/2)⌋₊
  let k1 : ℕ → ℕ := fun z => ⌊(z : ℝ) ^ (3 / 2 : ℝ)⌋₊
  let k2 : ℕ → ℕ := fun z => ⌊(z : ℝ) ^ (5 / 2 : ℝ)⌋₊
  let uof : ℕ → ℕ → ℝ := fun z k => Real.log k / Real.log z
  have hlogz_top : Tendsto (fun z : ℕ => Real.log z) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio_tendsto : ∀ r : ℝ, 1 < r →
      Tendsto (fun z : ℕ => Real.log (⌊(z : ℝ) ^ r⌋₊ : ℕ) / Real.log z) atTop (𝓝 r) := by
    intro r hr
    have hpow_top : Tendsto (fun z : ℕ => (z : ℝ) ^ r) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hupper : ∀ᶠ z : ℕ in atTop, Real.log (⌊(z : ℝ) ^ r⌋₊ : ℕ) / Real.log z ≤ r := by
      filter_upwards [eventually_ge_atTop (2 : ℕ), hpow_top.eventually_ge_atTop 2] with z hz hp2
      have hfl_pos : (0 : ℝ) < ⌊(z : ℝ) ^ r⌋₊ := by
        exact_mod_cast (Nat.floor_pos.mpr (by linarith) : 0 < ⌊(z : ℝ) ^ r⌋₊)
      have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hle : ((⌊(z : ℝ) ^ r⌋₊ : ℕ) : ℝ) ≤ (z : ℝ) ^ r := Nat.floor_le (by positivity)
      have h1 := Real.log_le_log hfl_pos hle
      rw [Real.log_rpow (by positivity)] at h1
      rw [div_le_iff₀ hlogz]; linarith
    have hlower : ∀ᶠ z : ℕ in atTop, r - Real.log 2 / Real.log z ≤
        Real.log (⌊(z : ℝ) ^ r⌋₊ : ℕ) / Real.log z := by
      filter_upwards [eventually_ge_atTop (2 : ℕ), hpow_top.eventually_ge_atTop 2] with z hz hp2
      have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hge : (z : ℝ) ^ r / 2 ≤ ((⌊(z : ℝ) ^ r⌋₊ : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((z : ℝ) ^ r)
        linarith
      have h1 := Real.log_le_log (by positivity) hge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at h1
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlogz]
      linarith
    have hlo_t : Tendsto (fun z : ℕ => r - Real.log 2 / Real.log z) atTop (𝓝 r) := by
      have h0 : Tendsto (fun z : ℕ => Real.log 2 / Real.log z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogz_top
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds hlower hupper
  have hk1_t : Tendsto (fun z : ℕ => uof z (k1 z)) atTop (𝓝 (3 / 2 : ℝ)) :=
    hratio_tendsto (3 / 2) (by norm_num)
  have hk2_t : Tendsto (fun z : ℕ => uof z (k2 z)) atTop (𝓝 (5 / 2 : ℝ)) :=
    hratio_tendsto (5 / 2) (by norm_num)
  let Lz : ℕ → ℝ := fun z =>
    (1 - 2 / (z : ℝ)) *
      ((FmB (5 / 4) (uof z (k1 z)) - FmB (5 / 4) 1) +
       (FmB 2 (uof z (k2 z)) - FmB 2 (uof z (k1 z))) +
       (FmB (15 / 4) 5 - FmB (15 / 4) (uof z (k2 z)))) -
    2 * C₁ / Real.log z
  have hLz_t : Tendsto Lz atTop (𝓝 L) := by
    have h1 : Tendsto (fun z : ℕ => (1 : ℝ) - 2 / (z : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 : Tendsto (fun z : ℕ => 2 * C₁ / Real.log z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogz_top
    have hc1 : Continuous (FmB (5 / 4)) := by unfold FmB; fun_prop
    have hc2 : Continuous (FmB 2) := by unfold FmB; fun_prop
    have hc3 : Continuous (FmB (15 / 4)) := by unfold FmB; fun_prop
    have hsum : Tendsto (fun z : ℕ =>
        (FmB (5 / 4) (uof z (k1 z)) - FmB (5 / 4) 1) +
        (FmB 2 (uof z (k2 z)) - FmB 2 (uof z (k1 z))) +
        (FmB (15 / 4) 5 - FmB (15 / 4) (uof z (k2 z)))) atTop (𝓝 L) := by
      refine (((hc1.continuousAt.tendsto.comp hk1_t).sub tendsto_const_nhds).add
        ((hc2.continuousAt.tendsto.comp hk2_t).sub (hc2.continuousAt.tendsto.comp hk1_t))).add
        (tendsto_const_nhds.sub (hc3.continuousAt.tendsto.comp hk2_t))
    have hprod := h1.mul hsum
    have hsub := hprod.sub h2
    simpa [Lz, L] using hsub
  have hLz_ev : ∀ᶠ z : ℕ in atTop, (2132 / 10000 : ℝ) ≤ Lz z := by
    filter_upwards [hLz_t.eventually (Ioi_mem_nhds (by linarith : (2132 / 10000 : ℝ) < L))] with z hz
    exact hz.le
  have hk1_bounds : ∀ᶠ z : ℕ in atTop, z ≤ k1 z ∧ k1 z ≤ k2 z ∧ k2 z ≤ z ^ 5 ∧
      uof z (k1 z) ≤ 3 / 2 ∧ uof z (k2 z) ≤ 5 / 2 := by
    filter_upwards [eventually_ge_atTop (10 : ℕ)] with z hz
    have hz_r : (10 : ℝ) ≤ z := by exact_mod_cast hz
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    have hle1 : (z : ℝ) ≤ (z : ℝ) ^ (3 / 2 : ℝ) := by
      calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (z : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hle2 : (z : ℝ) ^ (3 / 2 : ℝ) ≤ (z : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hle3 : (z : ℝ) ^ (5 / 2 : ℝ) ≤ ((z ^ 5 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hk1_ge : z ≤ k1 z := Nat.le_floor hle1
    have hk1_le : k1 z ≤ k2 z := Nat.floor_mono hle2
    have hk2_le : k2 z ≤ z ^ 5 := Nat.floor_le_of_le hle3
    have hu1 : uof z (k1 z) ≤ 3 / 2 := by
      simp only [uof]
      rw [div_le_iff₀ hlogz]
      have hfl : ((k1 z : ℕ) : ℝ) ≤ (z : ℝ) ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k1 z)) hfl
      rw [Real.log_rpow (by linarith)] at h1; linarith
    have hu2 : uof z (k2 z) ≤ 5 / 2 := by
      simp only [uof]
      rw [div_le_iff₀ hlogz]
      have hfl : ((k2 z : ℕ) : ℝ) ≤ (z : ℝ) ^ (5 / 2 : ℝ) := Nat.floor_le (by positivity)
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k2 z)) hfl
      rw [Real.log_rpow (by linarith)] at h1; linarith
    exact ⟨hk1_ge, hk1_le, hk2_le, hu1, hu2⟩
  filter_upwards [hLz_ev, hk1_bounds, eventually_ge_atTop (10 : ℕ)] with z hLz_ge hkb hz10
  obtain ⟨hz_k1, hk1_k2, hk2_z5, hu_k1, hu_k2⟩ := hkb
  have hz_r : (10 : ℝ) ≤ z := by exact_mod_cast hz10
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set δ : ℝ := 1 / Real.log z
  have hδ : 0 < δ := by positivity
  let φB : ℝ → ℝ := fun x => Real.exp (-x) / x
  let gB : ℕ → ℝ := fun k => δ * φB (uof z k)
  have hu_eq : ∀ k : ℕ, uof z k = δ * Real.log k := fun k => by
    simp only [uof, δ]; ring
  have hsum_Ioc : ∑ p ∈ (Finset.Ioc z (z ^ 5)).filter Nat.Prime, (p : ℝ) ^ (-δ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc z (z ^ 5), (S_mertens k - S_mertens (k - 1)) * gB k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    rw [S_mertens_step k (by omega)]
    split_ifs with hpr
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      simp only [gB, φB, hu_eq]
      rw [Real.rpow_def_of_pos hk0, show Real.log k * -δ = -(δ * Real.log k) by ring]
      field_simp [hlk.ne', hδ.ne']
    · simp
  have hφB_anti : AntitoneOn φB (Set.Ioi 0) := by
    intro a ha b hb hab
    simp only [φB]
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    calc Real.exp (-b) / b ≤ Real.exp (-a) / b :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hb0.le
      _ ≤ Real.exp (-a) / a :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le ha0 hab
  have hu_pos : ∀ k : ℕ, z ≤ k → 0 < uof z k := fun k hk =>
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k))) hlogz
  have hu_mono : ∀ k : ℕ, z ≤ k → uof z k ≤ uof z (k + 1) := fun k hk =>
    div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))) hlogz.le
  have hgB_anti : ∀ k : ℕ, z ≤ k → 0 ≤ gB k - gB (k + 1) := by
    intro k hk
    simp only [gB, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (hφB_anti (hu_pos k hk) (hu_pos (k + 1) (by omega)) (hu_mono k hk)) hδ.le
  have huz : uof z z = 1 := by simp only [uof]; exact div_self hlogz.ne'
  have huz5 : uof z (z ^ 5) = 5 := by
    simp only [uof, Nat.cast_pow, Real.log_pow]
    push_cast
    field_simp [hlogz.ne']
  -- Apply sum_by_parts_Ioc and lower bound S_mertens k >= log k - C₁
  have hsbp : ∑ k ∈ Finset.Ioc z (z ^ 5), (S_mertens k - S_mertens (k - 1)) * gB k ≥
      (∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z (k + 1))) -
      2 * C₁ / Real.log z := by
    rw [sum_by_parts_Ioc z (z ^ 5) (by exact hz_k1.trans (hk1_k2.trans hk2_z5)) S_mertens gB]
    have hS_lo : ∀ k ∈ Finset.Ico z (z ^ 5),
        Real.log k * (gB k - gB (k + 1)) - C₁ * (gB k - gB (k + 1)) ≤
        S_mertens k * (gB k - gB (k + 1)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hEk := (abs_le.mp (hM1 k (by omega))).1
      have h1 := mul_le_mul_of_nonneg_right (show Real.log k - C₁ ≤ S_mertens k by linarith) (hgB_anti k hk.1)
      linarith
    have hsum_lo : (∑ k ∈ Finset.Ico z (z ^ 5), uof z k * (φB (uof z k) - φB (uof z (k + 1)))) -
        C₁ * (gB z - gB (z ^ 5)) ≤
        ∑ k ∈ Finset.Ico z (z ^ 5), S_mertens k * (gB k - gB (k + 1)) := by
      calc (∑ k ∈ Finset.Ico z (z ^ 5), uof z k * (φB (uof z k) - φB (uof z (k + 1)))) -
            C₁ * (gB z - gB (z ^ 5))
          = (∑ k ∈ Finset.Ico z (z ^ 5), Real.log k * (gB k - gB (k + 1))) -
            C₁ * ∑ k ∈ Finset.Ico z (z ^ 5), (gB k - gB (k + 1)) := by
            rw [sum_Ico_telescope z (z ^ 5) (by exact hz_k1.trans (hk1_k2.trans hk2_z5)) gB]
            congr 1; apply Finset.sum_congr rfl; intro k _; simp only [gB, hu_eq]; ring
        _ = ∑ k ∈ Finset.Ico z (z ^ 5), (Real.log k * (gB k - gB (k + 1)) - C₁ * (gB k - gB (k + 1))) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ k ∈ Finset.Ico z (z ^ 5), S_mertens k * (gB k - gB (k + 1)) := Finset.sum_le_sum hS_lo
    have hpart2 : uof z (z ^ 5) * φB (uof z (z ^ 5)) - uof z z * φB (uof z z) +
        ∑ k ∈ Finset.Ico z (z ^ 5), uof z k * (φB (uof z k) - φB (uof z (k + 1))) =
        ∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z (k + 1)) := by
      have hident : ∀ m : ℕ, z ≤ m →
          uof z m * φB (uof z m) - uof z z * φB (uof z z) +
          ∑ k ∈ Finset.Ico z m, uof z k * (φB (uof z k) - φB (uof z (k + 1))) =
          ∑ k ∈ Finset.Ico z m, (uof z (k + 1) - uof z k) * φB (uof z (k + 1)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hEq : z = r + 1
          · rw [← hEq]; simp
          · have hr : z ≤ r := by omega
            have hIco : Finset.Ico z (r + 1) = insert r (Finset.Ico z r) := by
              ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
            have hnot : r ∉ Finset.Ico z r := by simp
            rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot]
            linarith [ih hr]
      exact hident (z ^ 5) (by exact hz_k1.trans (hk1_k2.trans hk2_z5))
    have hbd1 : uof z (z ^ 5) * φB (uof z (z ^ 5)) - C₁ * gB (z ^ 5) ≤
        S_mertens (z ^ 5) * gB (z ^ 5) := by
      have hEz5 := (abs_le.mp (hM1 (z ^ 5) (by have := hz_k1.trans (hk1_k2.trans hk2_z5); omega))).1
      have hg_nn : 0 ≤ gB (z ^ 5) := by simp only [gB, φB]; positivity
      have h1 := mul_le_mul_of_nonneg_right (show Real.log (z ^ 5 : ℕ) - C₁ ≤ S_mertens (z ^ 5) by linarith) hg_nn
      have heq : Real.log (z ^ 5 : ℕ) * gB (z ^ 5) = uof z (z ^ 5) * φB (uof z (z ^ 5)) := by
        simp only [gB, hu_eq]; ring
      linarith
    have hbd2 : S_mertens z * gB z ≤ uof z z * φB (uof z z) + C₁ * gB z := by
      have hEz := (abs_le.mp (hM1 z (by omega))).2
      have hg_nn : 0 ≤ gB z := by simp only [gB, φB]; positivity
      have h1 := mul_le_mul_of_nonneg_right (show S_mertens z ≤ Real.log z + C₁ by linarith) hg_nn
      have heq : Real.log z * gB z = uof z z * φB (uof z z) := by
        simp only [gB, hu_eq]; ring
      linarith
    have hgBz_le : gB z ≤ 1 / Real.log z := by
      simp only [gB, φB, huz, div_one, δ]
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith
    have h2C1 : 2 * C₁ * gB z ≤ 2 * C₁ / Real.log z := by
      have := mul_le_mul_of_nonneg_left hgBz_le (by linarith : 0 ≤ 2 * C₁)
      linarith [show 2 * C₁ * (1 / Real.log z) = 2 * C₁ / Real.log z by ring]
    linarith
  -- Compare φB(u_{k+1}) >= (1 - 2/z) * φB(u_k)
  have hshift : ∀ k ∈ Finset.Ico z (z ^ 5),
      (1 - 2 / (z : ℝ)) * ((uof z (k + 1) - uof z k) * φB (uof z k)) ≤
      (uof z (k + 1) - uof z k) * φB (uof z (k + 1)) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk_r : (z : ℝ) ≤ k := by exact_mod_cast hk.1
    have hdu_nn : 0 ≤ uof z (k + 1) - uof z k := sub_nonneg.mpr (hu_mono k hk.1)
    have hdu_le : uof z (k + 1) - uof z k ≤ 1 / (z : ℝ) := by
      have hk0 : (0 : ℝ) < k := by linarith
      have hk10 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff : uof z (k + 1) - uof z k = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) / Real.log z := by
        simp only [uof]
        rw [Real.log_div hk10.ne' hk0.ne', sub_div]
      rw [hdiff]
      have hl1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have hls := Real.log_le_sub_one_of_pos (div_pos hk10 hk0)
        have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          field_simp [hk0.ne']; push_cast; ring
        rw [heq] at hls
        exact hls
      have hlog1 : 1 ≤ Real.log z := by
        have h3 : Real.exp 1 ≤ (z : ℝ) := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      have hk_inv : 1 / (k : ℝ) ≤ 1 / (z : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) / Real.log z
          ≤ (1 / (k : ℝ)) / Real.log z := div_le_div_of_nonneg_right hl1 hlogz.le
        _ ≤ (1 / (k : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog1
        _ = 1 / (k : ℝ) := div_one _
        _ ≤ 1 / (z : ℝ) := hk_inv
    have huk_ge1 : 1 ≤ uof z k := by
      rw [← huz]
      simp only [uof]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hk_r) hlogz.le
    have hphi_ratio : (1 - 2 / (z : ℝ)) * φB (uof z k) ≤ φB (uof z (k + 1)) := by
      simp only [φB]
      have hexp_ratio : (1 - 1 / (z : ℝ)) * Real.exp (-uof z k) ≤ Real.exp (-uof z (k + 1)) := by
        have h1 : 1 - (uof z (k + 1) - uof z k) ≤ Real.exp (-(uof z (k + 1) - uof z k)) := by
          linarith [Real.add_one_le_exp (-(uof z (k + 1) - uof z k))]
        have h2 : 1 - 1 / (z : ℝ) ≤ Real.exp (-(uof z (k + 1) - uof z k)) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-uof z k)).le
        rw [← Real.exp_add] at hmul
        have heq : -(uof z (k + 1) - uof z k) + -uof z k = -uof z (k + 1) := by ring
        rwa [heq] at hmul
      have hden : uof z (k + 1) ≤ (1 + 1 / (z : ℝ)) * uof z k := by nlinarith
      have huk1_pos : 0 < uof z (k + 1) := hu_pos (k + 1) (by omega)
      have hcalc : (1 - 2 / (z : ℝ)) * (1 + 1 / (z : ℝ)) ≤ 1 - 1 / (z : ℝ) := by
        have hring : (1 - 2 / (z : ℝ)) * (1 + 1 / (z : ℝ)) = 1 - 1 / (z : ℝ) - 2 / ((z : ℝ) ^ 2) := by
          field_simp [(by linarith : (z : ℝ) ≠ 0)]; ring
        have h2nn : 0 ≤ 2 / ((z : ℝ) ^ 2) := by positivity
        linarith
      rw [mul_div_assoc', le_div_iff₀ huk1_pos]
      calc (1 - 2 / (z : ℝ)) * Real.exp (-uof z k) / uof z k * uof z (k + 1)
          ≤ (1 - 2 / (z : ℝ)) * Real.exp (-uof z k) / uof z k * ((1 + 1 / (z : ℝ)) * uof z k) := by
            apply mul_le_mul_of_nonneg_left hden
            have : 0 ≤ 1 - 2 / (z : ℝ) := by
              rw [sub_nonneg, div_le_one (by linarith)]; linarith
            positivity
        _ = ((1 - 2 / (z : ℝ)) * (1 + 1 / (z : ℝ))) * Real.exp (-uof z k) := by
            field_simp [(by linarith : uof z k ≠ 0)]
        _ ≤ (1 - 1 / (z : ℝ)) * Real.exp (-uof z k) :=
            mul_le_mul_of_nonneg_right hcalc (Real.exp_pos _).le
        _ ≤ Real.exp (-uof z (k + 1)) := hexp_ratio
    have hmul := mul_le_mul_of_nonneg_left hphi_ratio hdu_nn
    linarith
  -- Split Ico z (z^5) into 3 intervals [z, k1), [k1, k2), [k2, z^5) and telescope FmB!
  have hinterval : ∀ a b : ℕ, ∀ m : ℝ, 0 < m → z ≤ a → a ≤ b → uof z b ≤ 2 * m + 1 →
      FmB m (uof z b) - FmB m (uof z a) ≤
        ∑ k ∈ Finset.Ico a b, (uof z (k + 1) - uof z k) * φB (uof z k) := by
    intro a b m hm hza hab hub
    calc FmB m (uof z b) - FmB m (uof z a)
        = ∑ k ∈ Finset.Ico a b, (FmB m (uof z (k + 1)) - FmB m (uof z k)) := by
          have := sum_Ico_telescope a b hab (fun k => -FmB m (uof z k))
          simp only [neg_sub_neg] at this; linarith
      _ ≤ ∑ k ∈ Finset.Ico a b, (uof z (k + 1) - uof z k) * φB (uof z k) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk1_le : uof z (k + 1) ≤ uof z b :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ b))) hlogz.le
          exact FmB_step hm (hu_pos k (by omega)) (hu_mono k (by omega)) (hk1_le.trans hub)
  have hIco_split : ∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z k) =
      (∑ k ∈ Finset.Ico z (k1 z), (uof z (k + 1) - uof z k) * φB (uof z k)) +
      (∑ k ∈ Finset.Ico (k1 z) (k2 z), (uof z (k + 1) - uof z k) * φB (uof z k)) +
      (∑ k ∈ Finset.Ico (k2 z) (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z k)) := by
    rw [Finset.sum_Ico_consecutive _ hz_k1 hk1_k2,
      Finset.sum_Ico_consecutive _ (hz_k1.trans hk1_k2) hk2_z5]
  have h1 := hinterval z (k1 z) (5 / 4) (by norm_num) le_rfl hz_k1 (by linarith)
  have h2 := hinterval (k1 z) (k2 z) 2 (by norm_num) hz_k1 hk1_k2 (by linarith)
  have h3 := hinterval (k2 z) (z ^ 5) (15 / 4) (by norm_num) (hz_k1.trans hk1_k2) hk2_z5 (by rw [huz5]; norm_num)
  rw [huz] at h1
  rw [huz5] at h3
  have hsum_ge :
      (FmB (5 / 4) (uof z (k1 z)) - FmB (5 / 4) 1) +
      (FmB 2 (uof z (k2 z)) - FmB 2 (uof z (k1 z))) +
      (FmB (15 / 4) 5 - FmB (15 / 4) (uof z (k2 z))) ≤
      ∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z k) := by
    rw [hIco_split]; linarith
  have hfac_nn : 0 ≤ 1 - 2 / (z : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hshift_sum : (1 - 2 / (z : ℝ)) *
      ∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z k) ≤
      ∑ k ∈ Finset.Ico z (z ^ 5), (uof z (k + 1) - uof z k) * φB (uof z (k + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hshift
  have hmain_ge : Lz z ≤ ∑ k ∈ Finset.Ioc z (z ^ 5), (S_mertens k - S_mertens (k - 1)) * gB k := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hfac_nn
    simp only [Lz]
    linarith
  rw [hsum_Ioc]
  exact hLz_ge.trans hmain_ge

lemma mertens_third_V_lb :
    ∀ᶠ z : ℕ in atTop, (732 / 1000 : ℝ) ≤ V z * Real.log z := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first
  -- Residue of riemannZeta at 1 gives log (zeta (1 + 1/log z)).re <= log (log z) + 1/10000
  have hlogz_top : Tendsto (fun z : ℕ => Real.log z) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ_zero : Tendsto (fun z : ℕ => (1 : ℝ) / Real.log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogz_top
  have hσ_nhds : Tendsto (fun z : ℕ => ((1 + 1 / Real.log z : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hre : Tendsto (fun z : ℕ => (1 : ℝ) + 1 / Real.log z) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.add hδ_zero
      exact (Complex.continuous_ofReal.tendsto 1).comp hre
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have : (0 : ℝ) < 1 / Real.log z := by positivity
      linarith
  have hres : Tendsto (fun z : ℕ => (1 / Real.log z) * (riemannZeta ((1 + 1 / Real.log z : ℝ) : ℂ)).re)
      atTop (𝓝 1) := by
    have hcomp := riemannZeta_residue_one.comp hσ_nhds
    have hre := (Complex.continuous_re.tendsto 1).comp hcomp
    refine hre.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
    simp only [Function.comp_apply]
    have hsub : ((1 + 1 / Real.log z : ℝ) : ℂ) - 1 = ((1 / Real.log z : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, Complex.re_ofReal_mul]
  have hzeta_ub : ∀ᶠ z : ℕ in atTop,
      Real.log (riemannZeta ((1 + 1 / Real.log z : ℝ) : ℂ)).re ≤
        Real.log (Real.log z) + 1 / 10000 := by
    have hexp_gt : (1 : ℝ) < Real.exp (1 / 10000) := Real.one_lt_exp_iff.mpr (by norm_num)
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      hres.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) hexp_gt)] with z hz hval
    have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hzr_pos : 0 < (riemannZeta ((1 + 1 / Real.log z : ℝ) : ℂ)).re := by
      have h1 := hval.1
      have hδ : (0 : ℝ) < 1 / Real.log z := by positivity
      nlinarith
    have hle : (riemannZeta ((1 + 1 / Real.log z : ℝ) : ℂ)).re ≤
        Real.log z * Real.exp (1 / 10000) := by
      have h2 := hval.2.le
      rw [one_div_mul_eq_div, div_le_iff₀ hlogz] at h2
      linarith
    calc Real.log (riemannZeta ((1 + 1 / Real.log z : ℝ) : ℂ)).re
        ≤ Real.log (Real.log z * Real.exp (1 / 10000)) := Real.log_le_log hzr_pos hle
      _ = Real.log (Real.log z) + 1 / 10000 := by
          rw [Real.log_mul hlogz.ne' (Real.exp_pos _).ne', Real.log_exp]
  -- Bound higher-power difference sum <= 1/10000 + C_pow / log z
  obtain ⟨C_pp, hCpp0, hCpp⟩ := sum_nonprime_vonMangoldt_div_bounded
  -- Actually we can directly bound ∑ p ∈ primesLE2 z, ∑ k ∈ Icc 2 12, (1 - p^(-k*δ)) / (k * p^k) <= δ * C_pp
  have hlogz_large : ∀ᶠ z : ℕ in atTop,
      (2 * C₁ + 2 + C_pp) / Real.log z ≤ 4 / 10000 := by
    have ht : Tendsto (fun z : ℕ => (2 * C₁ + 2 + C_pp) / Real.log z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogz_top
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 4 / 10000))] with z hz
    exact hz.le
  filter_upwards [eventually_ge_atTop (3 : ℕ), hzeta_ub, partB_lb hC₁ hM1, hlogz_large] with
      z hz3 hzeta hB hsmall
  have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  set δ : ℝ := 1 / Real.log z
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  -- Step 1: Bound log (∏_{p ≤ z} (1 - 1/p)⁻¹)
  have hlogP : Real.log (∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹) =
      ∑ p ∈ primesLE2 z, -Real.log (1 - 1 / (p : ℝ)) := by
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl; intro p _; rw [Real.log_inv]
    · intro p hp
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      exact (inv_pos.mpr hpos).ne'
  -- Bound each prime p ≤ z using neg_log_one_sub_tail12
  have htail12_sum : ∑ p ∈ primesLE2 z,
      (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ)) ≤
      1 / 10000 := by
    have hterm : ∀ p ∈ primesLE2 z,
        -Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ) ≤
        (1 / 26624 : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      intro p hp
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hx1 : (1 / (p : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h1 := neg_log_one_sub_tail12 (by positivity) hx1
      have hden : (1 / (p : ℝ)) ^ 13 / (13 * (1 - 1 / (p : ℝ))) =
          1 / (13 * (p : ℝ) ^ 12 * ((p : ℝ) - 1)) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [hden] at h1
      have hp11 : (2048 : ℝ) ≤ (p : ℝ) ^ 11 := by
        calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (p : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hp2 11
      have h2 : 1 / (13 * (p : ℝ) ^ 12 * ((p : ℝ) - 1)) ≤
          (1 / 26624 : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        have hp_pos : (0 : ℝ) < p := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hdiff : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp_pos.ne', hp1_pos.ne']; ring
        have hmul : (1 / 26624 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
            1 / (26624 * ((p : ℝ) * ((p : ℝ) - 1))) := one_div_mul_one_div _ _
        rw [hdiff, hmul, div_le_div_iff₀ (by positivity) (by positivity)]
        have hp12 : (p : ℝ) ^ 12 = (p : ℝ) ^ 11 * (p : ℝ) := by ring
        have hprod_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp_pos hp1_pos
        nlinarith
      exact h1.trans h2
    calc ∑ p ∈ primesLE2 z,
          (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ))
        ≤ ∑ p ∈ primesLE2 z, (1 / 26624 : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 26624 : ℝ) * ∑ p ∈ primesLE2 z, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 26624 : ℝ) * ∑ k ∈ Finset.Icc 2 z, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro k hk _
          simp only [Finset.mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
          rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ ≤ (1 / 26624 : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hbij : Finset.Icc 2 z = (Finset.Ico 1 z).image (fun j => j + 1) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
          have hcongr : ∀ j ∈ Finset.Ico 1 z,
              1 / (((j + 1 : ℕ) : ℝ) - 1) - 1 / ((j + 1 : ℕ) : ℝ) =
              1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            intro j _; push_cast; ring
          rw [Finset.sum_congr rfl hcongr, sum_Ico_telescope 1 z (by omega) (fun k => 1 / (k : ℝ))]
          have : 0 ≤ 1 / (z : ℝ) := by positivity
          rw [Nat.cast_one, div_one]; linarith
      _ ≤ 1 / 10000 := by norm_num
  -- Bound k = 2..12 difference: ∑_{p ≤ z} ∑_{k=2}^{12} (1 - p^(-kδ)) / (k * p^k) <= δ * C_pp
  have hpow_diff : ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12,
      ((1 / (p : ℝ)) ^ k / (k : ℝ) - 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ))) ≤ δ * C_pp := by
    have hterm : ∀ p ∈ primesLE2 z, ∀ k ∈ Finset.Icc (2 : ℕ) 12,
        (1 / (p : ℝ)) ^ k / (k : ℝ) - 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ)) ≤
        δ * (Λ (p ^ k) / ((p ^ k : ℕ) : ℝ)) := by
      intro p hp k hk
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp hk
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hpow_eq : (p : ℝ) ^ ((k : ℝ) * σ) = (p : ℝ) ^ k * (p : ℝ) ^ ((k : ℝ) * δ) := by
        rw [show (k : ℝ) * σ = (k : ℝ) + (k : ℝ) * δ by simp only [σ]; ring,
          Real.rpow_add hp0, Real.rpow_natCast]
      rw [hpow_eq, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp.2, Nat.cast_pow]
      have h1 : 1 - ((p : ℝ) ^ ((k : ℝ) * δ))⁻¹ ≤ (k : ℝ) * δ * Real.log p := by
        rw [← Real.rpow_neg hp0.le, Real.rpow_def_of_pos hp0]
        have := Real.add_one_le_exp (Real.log p * -((k : ℝ) * δ))
        linarith
      have hdiff_eq : (1 / (p : ℝ)) ^ k / (k : ℝ) - 1 / ((k : ℝ) * ((p : ℝ) ^ k * (p : ℝ) ^ ((k : ℝ) * δ))) =
          (1 - ((p : ℝ) ^ ((k : ℝ) * δ))⁻¹) / ((k : ℝ) * (p : ℝ) ^ k) := by
        have hpk : (p : ℝ) ^ k ≠ 0 := by positivity
        have hpδ : (p : ℝ) ^ ((k : ℝ) * δ) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
        rw [one_div_pow]
        field_simp [hk0.ne', hpk, hpδ]
      rw [hdiff_eq]
      calc (1 - ((p : ℝ) ^ ((k : ℝ) * δ))⁻¹) / ((k : ℝ) * (p : ℝ) ^ k)
          ≤ ((k : ℝ) * δ * Real.log p) / ((k : ℝ) * (p : ℝ) ^ k) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = δ * (Real.log p / (p : ℝ) ^ k) := by field_simp [hk0.ne']
    have hsum1 : ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12,
        ((1 / (p : ℝ)) ^ k / (k : ℝ) - 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ))) ≤
        δ * ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (hterm p hp)
    -- Map (p, k) ↦ p^k injectively into non-prime prime powers ≤ z^12
    have hsum2 : ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤ C_pp := by
      rw [← Finset.sum_product']
      have hinj : ∀ a ∈ primesLE2 z ×ˢ Finset.Icc (2 : ℕ) 12,
          ∀ b ∈ primesLE2 z ×ˢ Finset.Icc (2 : ℕ) 12, a.1 ^ a.2 = b.1 ^ b.2 → a = b := by
        rintro ⟨p1, k1⟩ h1 ⟨p2, k2⟩ h2 heq
        simp only [Finset.mem_product, primesLE2, Finset.mem_filter, Finset.mem_Icc] at h1 h2
        have hk1 : k1 ≠ 0 := by omega
        have hk2 : k2 ≠ 0 := by omega
        have hp_eq : p1 = p2 := by
          have h1' : (p1 ^ k1).minFac = p1 := by rw [Nat.pow_minFac hk1, h1.1.2.minFac_eq]
          have h2' : (p2 ^ k2).minFac = p2 := by rw [Nat.pow_minFac hk2, h2.1.2.minFac_eq]
          rw [← h1', ← h2', heq]
        subst hp_eq
        exact Prod.ext rfl (Nat.pow_right_injective h1.1.2.two_le heq)
      rw [← Finset.sum_image (f := fun d : ℕ => Λ d / (d : ℝ)) hinj]
      have hsub : ((primesLE2 z) ×ˢ (Finset.Icc (2 : ℕ) 12)).image (fun pk => pk.1 ^ pk.2) ⊆
          (Finset.Icc 1 (z ^ 12)).filter (fun d => IsPrimePow d ∧ ¬ d.Prime) := by
        intro d hd
        simp only [Finset.mem_image, Finset.mem_product, primesLE2, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        rcases hd with ⟨⟨p, k⟩, ⟨⟨⟨_, hpz⟩, hp⟩, ⟨hk2, hk12⟩⟩, rfl⟩
        refine ⟨⟨Nat.one_le_pow k p hp.pos, ?_⟩, ?_, not_prime_of_pow_ge2 hp hk2⟩
        · exact (Nat.pow_le_pow_left hpz k).trans (Nat.pow_le_pow_right (by omega) hk12)
        · exact ⟨p, k, hp.prime, by omega, rfl⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hCpp (z ^ 12))
    exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hδ.le)
  -- Split ∑_{p ≤ z^5} p^(-σ) = ∑_{p ≤ z} p^(-σ) + ∑_{z < p ≤ z^5} p^(-σ)
  have hsplit_p5 : ∑ p ∈ primesLE2 (z ^ 5), (p : ℝ) ^ (-σ) =
      (∑ p ∈ primesLE2 z, (p : ℝ) ^ (-σ)) +
      (∑ p ∈ (Finset.Ioc z (z ^ 5)).filter Nat.Prime, (p : ℝ) ^ (-δ) / (p : ℝ)) := by
    have hunion : primesLE2 (z ^ 5) = primesLE2 z ∪ (Finset.Ioc z (z ^ 5)).filter Nat.Prime := by
      ext p; simp only [primesLE2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ z
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans (Nat.le_self_pow (by norm_num) z)⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint (primesLE2 z) ((Finset.Ioc z (z ^ 5)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    rw [show -σ = -δ + (-1 : ℝ) by simp only [σ]; ring, Real.rpow_add hp0,
      Real.rpow_neg_one, div_eq_mul_inv]
  -- Combine all pieces to bound log P(z) <= log(log z) + 5843 / 10000
  have hlogP_ub : Real.log (∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (Real.log z) + 5843 / 10000 := by
    have hA := partA_ub hC₁ hM1 hz3
    have hZ := log_zeta_lb_primes_and_pows hz3
    -- Express ∑_{p ≤ z} (∑_{k=1}^{12} 1/(k p^k)) = ∑_{p ≤ z} 1/p + ∑_{p ≤ z} ∑_{k=2}^{12} 1/(k p^k)
    have hsplit_k : ∀ p ∈ primesLE2 z,
        ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ) =
        1 / (p : ℝ) + ∑ k ∈ Finset.Icc (2 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ) := by
      intro p _
      have h1 : Finset.Icc (1 : ℕ) 12 = insert 1 (Finset.Icc (2 : ℕ) 12) := by decide
      rw [h1, Finset.sum_insert (by decide)]; simp
    have h1p_diff : ∑ p ∈ primesLE2 z, (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) =
        ∑ p ∈ primesLE2 z, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      rw [show -σ = -δ + (-1 : ℝ) by simp only [σ]; ring, Real.rpow_add hp0,
        Real.rpow_neg_one]
      ring
    have hsum_k12 : ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ) =
        (∑ p ∈ primesLE2 z, 1 / (p : ℝ)) +
        (∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ)) := by
      rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib]
    have hsum_sub1 : ∑ p ∈ primesLE2 z, (-Real.log (1 - 1 / (p : ℝ))) -
        ∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (1 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ) ≤ 1 / 10000 := by
      rwa [← Finset.sum_sub_distrib]
    have hsum_sub2 : (∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, (1 / (p : ℝ)) ^ k / (k : ℝ)) -
        (∑ p ∈ primesLE2 z, ∑ k ∈ Finset.Icc (2 : ℕ) 12, 1 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) * σ))) ≤ δ * C_pp := by
      rw [← Finset.sum_sub_distrib]
      convert hpow_diff using 1
      apply Finset.sum_congr rfl; intro p _; rw [← Finset.sum_sub_distrib]
    have hsum_sub3 : (∑ p ∈ primesLE2 z, 1 / (p : ℝ)) - (∑ p ∈ primesLE2 z, (p : ℝ) ^ (-σ)) ≤
        5737 / 7200 + (2 * C₁ + 2) / Real.log z := by
      rw [← Finset.sum_sub_distrib, h1p_diff]; exact hA
    have hδCpp : (2 * C₁ + 2) / Real.log z + δ * C_pp = (2 * C₁ + 2 + C_pp) / Real.log z := by
      simp only [δ]; ring
    rw [hlogP]
    -- Algebra: 5737/7200 - 2132/10000 + 1/10000 + 1/10000 + 4/10000 = 0.584205... <= 5843/10000
    linarith
  -- Bound exp(5843/10000) <= 1794/1000 via exp_neg_taylor5!
  have hexp_ub : Real.exp (5843 / 10000 : ℝ) ≤ 1794 / 1000 := by
    have h5 := exp_neg_taylor5 (show (0 : ℝ) ≤ 5843 / 10000 by norm_num)
    have hnum : (1000 / 1794 : ℝ) ≤
        1 - (5843 / 10000 : ℝ) + (5843 / 10000) ^ 2 / 2 - (5843 / 10000) ^ 3 / 6 +
        (5843 / 10000) ^ 4 / 24 - (5843 / 10000) ^ 5 / 120 := by norm_num
    have hle : (1000 / 1794 : ℝ) ≤ Real.exp (-(5843 / 10000 : ℝ)) := hnum.trans h5
    rw [Real.exp_neg] at hle
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 1794) hle
    rw [inv_inv] at hinv
    linarith
  have hP_ub : ∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹ ≤ (1794 / 1000 : ℝ) * Real.log z := by
    have hP_pos : 0 < ∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹ := by
      apply Finset.prod_pos; intro p hp
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      rw [inv_pos]
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    calc ∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹
        = Real.exp (Real.log (∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹)) := (Real.exp_log hP_pos).symm
      _ ≤ Real.exp (Real.log (Real.log z) + 5843 / 10000) := Real.exp_le_exp.mpr hlogP_ub
      _ = Real.log z * Real.exp (5843 / 10000) := by rw [Real.exp_add, Real.exp_log hlogz]
      _ ≤ Real.log z * (1794 / 1000) := mul_le_mul_of_nonneg_left hexp_ub hlogz.le
      _ = (1794 / 1000 : ℝ) * Real.log z := by ring
  -- Combine with twin_prime_factor_ub and V_inv_factorization!
  have hVinv : (V z)⁻¹ ≤ (1 / 2 : ℝ) * (1522 / 1000) * ((1794 / 1000) * Real.log z) := by
    rw [V_inv_factorization (by omega)]
    have hT_nn : 0 ≤ ∏ p ∈ oddPrimesLE z, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
      apply Finset.prod_nonneg; intro p hp
      simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      exact inv_nonneg.mpr (by linarith)
    have hP_nn : 0 ≤ ∏ p ∈ primesLE2 z, (1 - 1 / (p : ℝ))⁻¹ := by
      apply Finset.prod_nonneg; intro p hp
      simp only [primesLE2, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact inv_nonneg.mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (twin_prime_factor_ub z) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact mul_le_mul h1 hP_ub hP_nn (by norm_num)
  have hVz_pos : 0 < V z := V_pos z
  have hmul := mul_le_mul_of_nonneg_left hVinv hVz_pos.le
  rw [mul_inv_cancel₀ hVz_pos.ne'] at hmul
  -- 1 <= V z * (1/2 * 1.522 * 1.794 * log z) = (1.365234) * (V z * log z), and 1 / 1.365234 = 0.73247 > 0.732!
  have hnum : (732 / 1000 : ℝ) * ((1 / 2 : ℝ) * (1522 / 1000) * (1794 / 1000)) ≤ 1 := by norm_num
  have hprod_pos : (0 : ℝ) < (1 / 2 : ℝ) * (1522 / 1000) * (1794 / 1000) := by norm_num
  nlinarith

/- ## Part 3: Rosser Linear Sieve Sets, Validity, and Exact E± Recurrences -/

open scoped ArithmeticFunction.Moebius

def rosserPair (y0 : ℕ) (t : ℕ) (X : ℝ) : Finset ℕ × Finset ℕ :=
  if t ≤ y0 then
    ({1}, if (t : ℝ) ^ 2 ≤ X then {1} else ∅)
  else
    let Dp : Finset ℕ :=
      insert 1 ((oddPrimesIoc y0 t).attach.biUnion fun ⟨p, hp⟩ =>
        have : p - 1 < t := by
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; omega
        if (p : ℝ) ^ 3 ≤ X then
          ((rosserPair y0 (p - 1) (X / (p : ℝ))).2).image (fun d => p * d)
        else ∅)
    let Dm : Finset ℕ :=
      if (t : ℝ) ^ 2 ≤ X then
        insert 1 ((oddPrimesIoc y0 t).attach.biUnion fun ⟨p, hp⟩ =>
          have : p - 1 < t := by
            simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; omega
          ((rosserPair y0 (p - 1) (X / (p : ℝ))).1).image (fun d => p * d))
      else ∅
    (Dp, Dm)
termination_by t

def D_plus (y0 t : ℕ) (X : ℝ) : Finset ℕ := (rosserPair y0 t X).1
def D_minus (y0 t : ℕ) (X : ℝ) : Finset ℕ := (rosserPair y0 t X).2

lemma D_plus_eq (y0 t : ℕ) (X : ℝ) (ht : y0 ≤ t) :
    D_plus y0 t X =
      insert 1 ((oddPrimesIoc y0 t).biUnion fun p =>
        if (p : ℝ) ^ 3 ≤ X then (D_minus y0 (p - 1) (X / (p : ℝ))).image (fun d => p * d) else ∅) := by
  unfold D_plus D_minus
  rw [rosserPair]
  by_cases hle : t ≤ y0
  · have hEq : t = y0 := by omega
    subst hEq
    simp [oddPrimesIoc]
  · rw [if_neg hle]
    dsimp only
    congr 1
    ext x; simp [Finset.mem_biUnion]

lemma D_minus_eq (y0 t : ℕ) (X : ℝ) (ht : y0 ≤ t) :
    D_minus y0 t X =
      if (t : ℝ) ^ 2 ≤ X then
        insert 1 ((oddPrimesIoc y0 t).biUnion fun p =>
          (D_plus y0 (p - 1) (X / (p : ℝ))).image (fun d => p * d))
      else ∅ := by
  unfold D_plus D_minus
  rw [rosserPair]
  by_cases hle : t ≤ y0
  · have hEq : t = y0 := by omega
    subst hEq
    simp [oddPrimesIoc]
  · rw [if_neg hle]
    dsimp only
    split_ifs
    · congr 1
      ext x; simp [Finset.mem_biUnion]
    · rfl

lemma rosser_mem_props (y0 : ℕ) (hy : 2 ≤ y0) :
    ∀ t : ℕ, y0 ≤ t → ∀ X : ℝ,
      (1 ≤ X → ∀ d ∈ D_plus y0 t X,
        1 ≤ d ∧ (d : ℝ) ≤ X ∧ Odd d ∧ Squarefree d ∧
        (∀ q : ℕ, q.Prime → q ∣ d → y0 < q ∧ q ≤ t)) ∧
      (∀ d ∈ D_minus y0 t X,
        1 ≤ d ∧ (d : ℝ) ≤ X ∧ Odd d ∧ Squarefree d ∧
        (∀ q : ℕ, q.Prime → q ∣ d → y0 < q ∧ q ≤ t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht X
    constructor
    · intro hX1 d hd
      rw [D_plus_eq y0 t X ht] at hd
      rcases Finset.mem_insert.mp hd with rfl | hmem
      · refine ⟨le_rfl, by simpa using hX1, odd_one, squarefree_one, ?_⟩
        intro q hq hdvd; exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
      · rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hdp⟩
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        by_cases hp3 : (p : ℝ) ^ 3 ≤ X
        · rw [if_pos hp3] at hdp
          rcases Finset.mem_image.mp hdp with ⟨d', hd', rfl⟩
          have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
          have hsub := (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).2 d' hd'
          obtain ⟨hd1, hdX, hdodd, hdsf, hdpr⟩ := hsub
          have hp_odd : Odd p := by
            rcases hp.2.2.eq_two_or_odd with h2 | hodd
            · omega
            · exact Nat.odd_iff.mpr hodd
          have hcop : Nat.Coprime p d' := by
            rw [hp.2.2.coprime_iff_not_dvd]
            intro hdvd
            have := (hdpr p hp.2.2 hdvd).2
            omega
          refine ⟨Nat.mul_pos hp.2.2.pos hd1, ?_, hp_odd.mul hdodd, ?_, ?_⟩
          · rw [Nat.cast_mul]
            calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (X / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdX (by linarith)
              _ = X := mul_div_cancel₀ X (by linarith)
          · exact (Nat.squarefree_mul hcop).mpr ⟨hp.2.2.squarefree, hdsf⟩
          · intro q hq hqd
            rcases hq.dvd_mul.mp hqd with hqp | hqd'
            · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.2.2).mp hqp
              subst heq; exact hp.1
            · have := hdpr q hq hqd'
              omega
        · rw [if_neg hp3] at hdp; exact absurd hdp (Finset.notMem_empty _)
    · intro d hd
      rw [D_minus_eq y0 t X ht] at hd
      by_cases ht2 : (t : ℝ) ^ 2 ≤ X
      · rw [if_pos ht2] at hd
        have ht_r : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
        have hX1 : 1 ≤ X := by nlinarith
        rcases Finset.mem_insert.mp hd with rfl | hmem
        · refine ⟨le_rfl, by simpa using hX1, odd_one, squarefree_one, ?_⟩
          intro q hq hdvd; exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
        · rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hdp⟩
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          rcases Finset.mem_image.mp hdp with ⟨d', hd', rfl⟩
          have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
          have hpt_r : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
          have hXp1 : 1 ≤ X / (p : ℝ) := by
            rw [le_div_iff₀ (by linarith)]
            nlinarith
          have hsub := (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).1 hXp1 d' hd'
          obtain ⟨hd1, hdX, hdodd, hdsf, hdpr⟩ := hsub
          have hp_odd : Odd p := by
            rcases hp.2.2.eq_two_or_odd with h2 | hodd
            · omega
            · exact Nat.odd_iff.mpr hodd
          have hcop : Nat.Coprime p d' := by
            rw [hp.2.2.coprime_iff_not_dvd]
            intro hdvd
            have := (hdpr p hp.2.2 hdvd).2
            omega
          refine ⟨Nat.mul_pos hp.2.2.pos hd1, ?_, hp_odd.mul hdodd, ?_, ?_⟩
          · rw [Nat.cast_mul]
            calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (X / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdX (by linarith)
              _ = X := mul_div_cancel₀ X (by linarith)
          · exact (Nat.squarefree_mul hcop).mpr ⟨hp.2.2.squarefree, hdsf⟩
          · intro q hq hqd
            rcases hq.dvd_mul.mp hqd with hqp | hqd'
            · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.2.2).mp hqp
              subst heq; exact hp.1
            · have := hdpr q hq hqd'
              omega
      · rw [if_neg ht2] at hd; exact absurd hd (Finset.notMem_empty _)

lemma rosser_sum_decomp {y0 t : ℕ} (_hy : 2 ≤ y0) (_ht : y0 ≤ t) (F : ℕ → ℝ)
    (S : ℕ → Finset ℕ) (hS_prop : ∀ p ∈ oddPrimesIoc y0 t, ∀ d ∈ S p,
      1 ≤ d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ≤ p - 1) :
    ∑ d ∈ insert 1 ((oddPrimesIoc y0 t).biUnion fun p => (S p).image (fun d' => p * d')), F d =
      F 1 + ∑ p ∈ oddPrimesIoc y0 t, ∑ d' ∈ S p, F (p * d') := by
  have h1not : (1 : ℕ) ∉ (oddPrimesIoc y0 t).biUnion (fun p => (S p).image (fun d' => p * d')) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hdp⟩
    rcases Finset.mem_image.mp hdp with ⟨d', hd', heq⟩
    have hd1 := (hS_prop p hp d' hd').1
    simp only [oddPrimesIoc, Finset.mem_filter] at hp
    have : 3 ≤ p * d' := by nlinarith [hp.2.1]
    omega
  rw [Finset.sum_insert h1not]
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [oddPrimesIoc, Finset.mem_filter] at hp
    exact Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.2.2.pos hab)
  · intro p1 hp1 p2 hp2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_coe, oddPrimesIoc, Finset.mem_filter] at hp1 hp2
    rcases Finset.mem_image.mp hx1 with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨d2, hd2, heq⟩
    by_cases hlt : p1 < p2
    · have hp2_dvd : p2 ∣ p1 * d1 := ⟨d2, heq.symm⟩
      rcases hp2.2.2.dvd_mul.mp hp2_dvd with h21 | h2d1
      · have := (Nat.prime_dvd_prime_iff_eq hp2.2.2 hp1.2.2).mp h21; omega
      · have := (hS_prop p1 (by simpa [oddPrimesIoc] using hp1) d1 hd1).2 p2 hp2.2.2 h2d1
        omega
    · have hgt : p2 < p1 := by omega
      have hp1_dvd : p1 ∣ p2 * d2 := ⟨d1, heq⟩
      rcases hp1.2.2.dvd_mul.mp hp1_dvd with h12 | h1d2
      · have := (Nat.prime_dvd_prime_iff_eq hp1.2.2 hp2.2.2).mp h12; omega
      · have := (hS_prop p2 (by simpa [oddPrimesIoc] using hp2) d2 hd2).2 p1 hp1.2.2 h1d2
        omega

def S_plus (y0 t : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ D_plus y0 t X, if d ∣ m then (μ d : ℝ) else 0

def S_minus (y0 t : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ D_minus y0 t X, if d ∣ m then (μ d : ℝ) else 0

def I_tail (y0 t m : ℕ) : ℝ :=
  if ∀ p ∈ oddPrimesIoc y0 t, ¬ p ∣ m then 1 else 0

lemma I_tail_rec (y0 t m : ℕ) :
    I_tail y0 t m = 1 - ∑ p ∈ oddPrimesIoc y0 t, if p ∣ m then I_tail y0 (p - 1) m else 0 := by
  let S := (oddPrimesIoc y0 t).filter (fun p => p ∣ m)
  by_cases hne : S.Nonempty
  · have hI0 : I_tail y0 t m = 0 := by
      simp only [I_tail]
      rw [if_neg]
      push Not
      rcases hne with ⟨p, hp⟩
      simp only [S, Finset.mem_filter] at hp
      exact ⟨p, hp.1, hp.2⟩
    let p0 := S.min' hne
    have hp0_mem : p0 ∈ S := Finset.min'_mem S hne
    have hp0_in : p0 ∈ oddPrimesIoc y0 t := (Finset.mem_filter.mp hp0_mem).1
    have hp0_dvd : p0 ∣ m := (Finset.mem_filter.mp hp0_mem).2
    have hsum1 : ∑ p ∈ oddPrimesIoc y0 t, (if p ∣ m then I_tail y0 (p - 1) m else 0) = 1 := by
      rw [Finset.sum_eq_single p0]
      · rw [if_pos hp0_dvd]
        simp only [I_tail]
        rw [if_pos]
        intro q hq hqd
        have hq_in : q ∈ S := by
          simp only [S, oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hq hp0_in ⊢
          exact ⟨⟨⟨hq.1.1, by omega⟩, hq.2⟩, hqd⟩
        have hle : p0 ≤ q := Finset.min'_le S q hq_in
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hq
        omega
      · intro p hp hne_p
        by_cases hpm : p ∣ m
        · rw [if_pos hpm]
          have hp_in : p ∈ S := Finset.mem_filter.mpr ⟨hp, hpm⟩
          have hle : p0 ≤ p := Finset.min'_le S p hp_in
          have hlt : p0 < p := lt_of_le_of_ne hle hne_p.symm
          simp only [I_tail]
          rw [if_neg]
          push Not
          refine ⟨p0, ?_, hp0_dvd⟩
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp0_in ⊢
          exact ⟨⟨hp0_in.1.1, by omega⟩, hp0_in.2⟩
        · rw [if_neg hpm]
      · intro hnot; exact absurd hp0_in hnot
    rw [hI0, hsum1]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnone : ∀ p ∈ oddPrimesIoc y0 t, ¬ p ∣ m := by
      intro p hp hpm
      have : p ∈ S := Finset.mem_filter.mpr ⟨hp, hpm⟩
      rw [hne] at this
      exact Finset.notMem_empty p this
    have hI1 : I_tail y0 t m = 1 := if_pos hnone
    have hsum0 : ∑ p ∈ oddPrimesIoc y0 t, (if p ∣ m then I_tail y0 (p - 1) m else 0) = 0 :=
      Finset.sum_eq_zero (fun p hp => if_neg (hnone p hp))
    rw [hI1, hsum0]; ring

lemma S_plus_rec {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) (m : ℕ) :
    S_plus y0 t X m =
      1 - ∑ p ∈ oddPrimesIoc y0 t,
            if (p : ℝ) ^ 3 ≤ X ∧ p ∣ m then S_minus y0 (p - 1) (X / (p : ℝ)) m else 0 := by
  unfold S_plus
  rw [D_plus_eq y0 t X ht]
  let S : ℕ → Finset ℕ := fun p => if (p : ℝ) ^ 3 ≤ X then D_minus y0 (p - 1) (X / (p : ℝ)) else ∅
  have hbiu : (oddPrimesIoc y0 t).biUnion (fun p =>
      if (p : ℝ) ^ 3 ≤ X then (D_minus y0 (p - 1) (X / (p : ℝ))).image (fun d => p * d) else ∅) =
      (oddPrimesIoc y0 t).biUnion (fun p => (S p).image (fun d => p * d)) := by
    apply Finset.biUnion_congr rfl
    intro p _; simp only [S]; split_ifs <;> simp
  rw [hbiu]
  have hSprop : ∀ p ∈ oddPrimesIoc y0 t, ∀ d ∈ S p, 1 ≤ d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p - 1 := by
    intro p hp d hd
    simp only [S] at hd
    split_ifs at hd with hp3
    · simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).2 d hd
      exact ⟨hpr.1, fun q hq hqd => (hpr.2.2.2.2 q hq hqd).2⟩
    · exact absurd hd (Finset.notMem_empty _)
  rw [rosser_sum_decomp hy ht (fun d => if d ∣ m then (μ d : ℝ) else 0) S hSprop]
  have h1 : (if (1 : ℕ) ∣ m then (μ 1 : ℝ) else 0) = 1 := by simp
  rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
  by_cases hp3 : (p : ℝ) ^ 3 ≤ X
  · simp only [S, if_pos hp3]
    by_cases hpm : p ∣ m
    · rw [if_pos ⟨hp3, hpm⟩]
      unfold S_minus
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d' hd'
      have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).2 d' hd'
      have hcop : Nat.Coprime p d' := by
        rw [hp.2.2.coprime_iff_not_dvd]
        intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
      have hdvd_iff : p * d' ∣ m ↔ d' ∣ m := by
        constructor
        · exact fun h => (dvd_mul_left d' p).trans h
        · exact fun h => hcop.mul_dvd_of_dvd_of_dvd hpm h
      simp only [hdvd_iff]
      split_ifs with hd'm
      · have hmu : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp.2.2]
          ring
        exact_mod_cast hmu
      · simp
    · rw [if_neg (fun h => hpm h.2), neg_zero]
      apply Finset.sum_eq_zero
      intro d' _
      rw [if_neg (fun h => hpm ((dvd_mul_right p d').trans h))]
  · simp only [S, if_neg hp3, Finset.sum_empty]
    rw [if_neg (fun h => hp3 h.1), neg_zero]

lemma S_minus_rec {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) (m : ℕ) (ht2 : (t : ℝ) ^ 2 ≤ X) :
    S_minus y0 t X m =
      1 - ∑ p ∈ oddPrimesIoc y0 t,
            if p ∣ m then S_plus y0 (p - 1) (X / (p : ℝ)) m else 0 := by
  unfold S_minus
  rw [D_minus_eq y0 t X ht, if_pos ht2]
  let S : ℕ → Finset ℕ := fun p => D_plus y0 (p - 1) (X / (p : ℝ))
  have hSprop : ∀ p ∈ oddPrimesIoc y0 t, ∀ d ∈ S p, 1 ≤ d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p - 1 := by
    intro p hp d hd
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
    have hpt_r : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
    have hXp1 : 1 ≤ X / (p : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).1 hXp1 d hd
    exact ⟨hpr.1, fun q hq hqd => (hpr.2.2.2.2 q hq hqd).2⟩
  rw [rosser_sum_decomp hy ht (fun d => if d ∣ m then (μ d : ℝ) else 0) S hSprop]
  have h1 : (if (1 : ℕ) ∣ m then (μ 1 : ℝ) else 0) = 1 := by simp
  rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
  have hpt_r : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
  have hXp1 : 1 ≤ X / (p : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  by_cases hpm : p ∣ m
  · rw [if_pos hpm]
    unfold S_plus
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d' hd'
    have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).1 hXp1 d' hd'
    have hcop : Nat.Coprime p d' := by
      rw [hp.2.2.coprime_iff_not_dvd]
      intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
    have hdvd_iff : p * d' ∣ m ↔ d' ∣ m := by
      constructor
      · exact fun h => (dvd_mul_left d' p).trans h
      · exact fun h => hcop.mul_dvd_of_dvd_of_dvd hpm h
    simp only [hdvd_iff]
    split_ifs with hd'm
    · have hmu : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp.2.2]
        ring
      exact_mod_cast hmu
    · simp
  · rw [if_neg hpm, neg_zero]
    apply Finset.sum_eq_zero
    intro d' _
    rw [if_neg (fun h => hpm ((dvd_mul_right p d').trans h))]

lemma rosser_sieve_valid (y0 : ℕ) (hy : 2 ≤ y0) (m : ℕ) :
    ∀ t : ℕ, y0 ≤ t → ∀ X : ℝ,
      S_minus y0 t X m ≤ I_tail y0 t m ∧ I_tail y0 t m ≤ S_plus y0 t X m := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht X
    constructor
    · by_cases ht2 : (t : ℝ) ^ 2 ≤ X
      · rw [S_minus_rec hy ht X m ht2, I_tail_rec y0 t m]
        apply sub_le_sub_left
        apply Finset.sum_le_sum
        intro p hp
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        split_ifs
        · exact (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).2
        · exact le_rfl
      · unfold S_minus
        rw [D_minus_eq y0 t X ht, if_neg ht2, Finset.sum_empty]
        simp only [I_tail]; split_ifs <;> norm_num
    · rw [S_plus_rec hy ht X m, I_tail_rec y0 t m]
      apply sub_le_sub_left
      apply Finset.sum_le_sum
      intro p hp
      simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
      by_cases hpm : p ∣ m
      · rw [if_pos hpm]
        by_cases hp3 : (p : ℝ) ^ 3 ≤ X
        · rw [if_pos ⟨hp3, hpm⟩]
          exact (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).1
        · rw [if_neg (fun h => hp3 h.1)]
          simp only [I_tail]; split_ifs <;> norm_num
      · rw [if_neg (fun h => hpm h.2), if_neg hpm]

def M_plus (y0 t : ℕ) (X : ℝ) : ℝ :=
  ∑ d ∈ D_plus y0 t X, (μ d : ℝ) / (d.totient : ℝ)

def M_minus (y0 t : ℕ) (X : ℝ) : ℝ :=
  ∑ d ∈ D_minus y0 t X, (μ d : ℝ) / (d.totient : ℝ)

def E_plus (y0 t : ℕ) (X : ℝ) : ℝ := M_plus y0 t X - V_tail y0 t
def E_minus (y0 t : ℕ) (X : ℝ) : ℝ := V_tail y0 t - M_minus y0 t X

lemma V_tail_rec (y0 : ℕ) (hy : 2 ≤ y0) :
    ∀ t : ℕ, y0 ≤ t →
      V_tail y0 t = 1 - ∑ p ∈ oddPrimesIoc y0 t, V_tail y0 (p - 1) / ((p : ℝ) - 1) := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hEq : y0 = k + 1
    · subst hEq; simp [V_tail_self, oddPrimesIoc]
    · have hk : y0 ≤ k := by omega
      have hstep := V_tail_step y0 (k + 1) hy (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hih := ih hk
      by_cases hpr : (k + 1).Prime
      · rw [if_pos hpr] at hstep
        have hset : oddPrimesIoc y0 (k + 1) = insert (k + 1) (oddPrimesIoc y0 k) := by
          ext p; simp only [oddPrimesIoc, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, hp⟩
            by_cases heq : p = k + 1
            · exact Or.inl heq
            · exact Or.inr ⟨⟨h1, by omega⟩, h3, hp⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, h3, hp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, by omega, hpr⟩
            · exact ⟨⟨h1, by omega⟩, h3, hp⟩
        have hnot : k + 1 ∉ oddPrimesIoc y0 k := by simp [oddPrimesIoc]
        rw [hset, Finset.sum_insert hnot]
        simp only [Nat.add_sub_cancel]
        linarith
      · rw [if_neg hpr] at hstep
        have hset : oddPrimesIoc y0 (k + 1) = oddPrimesIoc y0 k := by
          ext p; simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, hp⟩
            have hne : p ≠ k + 1 := by rintro rfl; exact hpr hp
            exact ⟨⟨h1, by omega⟩, h3, hp⟩
          · rintro ⟨⟨h1, h2⟩, h3, hp⟩; exact ⟨⟨h1, by omega⟩, h3, hp⟩
        rw [hset]; linarith

lemma M_plus_rec {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) :
    M_plus y0 t X =
      1 - ∑ p ∈ oddPrimesIoc y0 t,
            if (p : ℝ) ^ 3 ≤ X then M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) else 0 := by
  unfold M_plus
  rw [D_plus_eq y0 t X ht]
  let S : ℕ → Finset ℕ := fun p => if (p : ℝ) ^ 3 ≤ X then D_minus y0 (p - 1) (X / (p : ℝ)) else ∅
  have hbiu : (oddPrimesIoc y0 t).biUnion (fun p =>
      if (p : ℝ) ^ 3 ≤ X then (D_minus y0 (p - 1) (X / (p : ℝ))).image (fun d => p * d) else ∅) =
      (oddPrimesIoc y0 t).biUnion (fun p => (S p).image (fun d => p * d)) := by
    apply Finset.biUnion_congr rfl; intro p _; simp only [S]; split_ifs <;> simp
  rw [hbiu]
  have hSprop : ∀ p ∈ oddPrimesIoc y0 t, ∀ d ∈ S p, 1 ≤ d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p - 1 := by
    intro p hp d hd
    simp only [S] at hd
    split_ifs at hd with hp3
    · simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).2 d hd
      exact ⟨hpr.1, fun q hq hqd => (hpr.2.2.2.2 q hq hqd).2⟩
    · exact absurd hd (Finset.notMem_empty _)
  rw [rosser_sum_decomp hy ht (fun d => (μ d : ℝ) / (d.totient : ℝ)) S hSprop]
  have h1 : (μ 1 : ℝ) / ((1 : ℕ).totient : ℝ) = 1 := by simp
  rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
  by_cases hp3 : (p : ℝ) ^ 3 ≤ X
  · simp only [S, if_pos hp3]
    unfold M_minus
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d' hd'
    have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).2 d' hd'
    have hcop : Nat.Coprime p d' := by
      rw [hp.2.2.coprime_iff_not_dvd]
      intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
    have hmu : (μ (p * d') : ℝ) = -(μ d' : ℝ) := by
      have : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp.2.2]
        ring
      exact_mod_cast this
    have hphi : ((p * d').totient : ℝ) = ((p : ℝ) - 1) * (d'.totient : ℝ) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp.2.2, Nat.cast_mul,
        Nat.cast_sub hp.2.2.one_le, Nat.cast_one]
    rw [hmu, hphi, neg_div, mul_comm ((p : ℝ) - 1), ← div_div]
  · simp only [S, if_neg hp3, Finset.sum_empty, neg_zero]

lemma M_minus_rec {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) (ht2 : (t : ℝ) ^ 2 ≤ X) :
    M_minus y0 t X =
      1 - ∑ p ∈ oddPrimesIoc y0 t, M_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) := by
  unfold M_minus
  rw [D_minus_eq y0 t X ht, if_pos ht2]
  let S : ℕ → Finset ℕ := fun p => D_plus y0 (p - 1) (X / (p : ℝ))
  have hSprop : ∀ p ∈ oddPrimesIoc y0 t, ∀ d ∈ S p, 1 ≤ d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p - 1 := by
    intro p hp d hd
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
    have hpt_r : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
    have hXp1 : 1 ≤ X / (p : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).1 hXp1 d hd
    exact ⟨hpr.1, fun q hq hqd => (hpr.2.2.2.2 q hq hqd).2⟩
  rw [rosser_sum_decomp hy ht (fun d => (μ d : ℝ) / (d.totient : ℝ)) S hSprop]
  have h1 : (μ 1 : ℝ) / ((1 : ℕ).totient : ℝ) = 1 := by simp
  rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_r : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
  have hpt_r : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
  have hXp1 : 1 ≤ X / (p : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  unfold M_plus
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d' hd'
  have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).1 hXp1 d' hd'
  have hcop : Nat.Coprime p d' := by
    rw [hp.2.2.coprime_iff_not_dvd]
    intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
  have hmu : (μ (p * d') : ℝ) = -(μ d' : ℝ) := by
    have : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp.2.2]
      ring
    exact_mod_cast this
  have hphi : ((p * d').totient : ℝ) = ((p : ℝ) - 1) * (d'.totient : ℝ) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp.2.2, Nat.cast_mul,
      Nat.cast_sub hp.2.2.one_le, Nat.cast_one]
  rw [hmu, hphi, neg_div, mul_comm ((p : ℝ) - 1), ← div_div]

lemma E_minus_rec {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) (ht2 : (t : ℝ) ^ 2 ≤ X) :
    E_minus y0 t X =
      ∑ p ∈ oddPrimesIoc y0 t, E_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) := by
  unfold E_minus E_plus
  rw [V_tail_rec y0 hy t ht, M_minus_rec hy ht X ht2]
  have : (1 - ∑ p ∈ oddPrimesIoc y0 t, V_tail y0 (p - 1) / ((p : ℝ) - 1)) -
      (1 - ∑ p ∈ oddPrimesIoc y0 t, M_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1)) =
      ∑ p ∈ oddPrimesIoc y0 t,
        (M_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) - V_tail y0 (p - 1) / ((p : ℝ) - 1)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [this]
  apply Finset.sum_congr rfl; intro p _; ring

lemma E_minus_of_gt {y0 t : ℕ} (ht : y0 ≤ t) (X : ℝ) (ht2 : ¬ (t : ℝ) ^ 2 ≤ X) :
    E_minus y0 t X = V_tail y0 t := by
  unfold E_minus M_minus
  rw [D_minus_eq y0 t X ht, if_neg ht2, Finset.sum_empty, sub_zero]

lemma E_plus_rec_ge3 {y0 t : ℕ} (hy : 2 ≤ y0) (ht : y0 ≤ t) (X : ℝ) (ht3 : (t : ℝ) ^ 3 ≤ X) :
    E_plus y0 t X =
      ∑ p ∈ oddPrimesIoc y0 t, E_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) := by
  unfold E_plus E_minus
  rw [M_plus_rec hy ht X, V_tail_rec y0 hy t ht]
  have hcond : ∀ p ∈ oddPrimesIoc y0 t, (p : ℝ) ^ 3 ≤ X := by
    intro p hp
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpt : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
    exact (pow_le_pow_left₀ (by positivity) hpt 3).trans ht3
  have h1 : (∑ p ∈ oddPrimesIoc y0 t,
      if (p : ℝ) ^ 3 ≤ X then M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) else 0) =
      ∑ p ∈ oddPrimesIoc y0 t, M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) :=
    Finset.sum_congr rfl (fun p hp => if_pos (hcond p hp))
  rw [h1]
  have : (1 - ∑ p ∈ oddPrimesIoc y0 t, M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1)) -
      (1 - ∑ p ∈ oddPrimesIoc y0 t, V_tail y0 (p - 1) / ((p : ℝ) - 1)) =
      ∑ p ∈ oddPrimesIoc y0 t,
        (V_tail y0 (p - 1) / ((p : ℝ) - 1) - M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [this]
  apply Finset.sum_congr rfl; intro p _; ring

lemma E_plus_cutoff {y0 t₁ t : ℕ} (hy : 2 ≤ y0) (ht₁ : y0 ≤ t₁) (hle : t₁ ≤ t) (X : ℝ)
    (hcut : ∀ p : ℕ, t₁ < p → ¬ (p : ℝ) ^ 3 ≤ X) :
    E_plus y0 t X = E_plus y0 t₁ X + (V_tail y0 t₁ - V_tail y0 t) := by
  have hM : M_plus y0 t X = M_plus y0 t₁ X := by
    rw [M_plus_rec hy (ht₁.trans hle) X, M_plus_rec hy ht₁ X]
    congr 1
    have hsub : oddPrimesIoc y0 t₁ ⊆ oddPrimesIoc y0 t := by
      intro p hp
      simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hle⟩, hp.2⟩
    symm
    apply Finset.sum_subset hsub
    intro p hp hnot
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp hnot
    have hgt : t₁ < p := by
      by_contra hle'
      exact hnot ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    exact if_neg (hcut p hgt)
  unfold E_plus
  rw [hM]; ring

lemma E_nonneg (y0 : ℕ) (hy : 2 ≤ y0) :
    ∀ t : ℕ, y0 ≤ t → ∀ X : ℝ, 0 ≤ E_plus y0 t X ∧ 0 ≤ E_minus y0 t X := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht X
    constructor
    · unfold E_plus
      rw [M_plus_rec hy ht X, V_tail_rec y0 hy t ht]
      have hle : ∑ p ∈ oddPrimesIoc y0 t,
          (if (p : ℝ) ^ 3 ≤ X then M_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) else 0) ≤
          ∑ p ∈ oddPrimesIoc y0 t, V_tail y0 (p - 1) / ((p : ℝ) - 1) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
          linarith
        split_ifs with hp3
        · apply div_le_div_of_nonneg_right _ hp1.le
          have hEm := (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).2
          unfold E_minus at hEm; linarith
        · exact div_nonneg (V_tail_pos y0 (p - 1)).le hp1.le
      linarith
    · by_cases ht2 : (t : ℝ) ^ 2 ≤ X
      · rw [E_minus_rec hy ht X ht2]
        apply Finset.sum_nonneg
        intro p hp
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
          linarith
        exact div_nonneg (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).1 hp1.le
      · rw [E_minus_of_gt ht X ht2]
        exact (V_tail_pos y0 t).le

/- ## Part 4: Explicit (A, B) Barrier Inequalities and Master E± Induction -/

lemma exp_ge_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_le_inv_taylor5 {u : ℝ} (hu : 0 ≤ u)
    (hpos : 0 < 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120) :
    Real.exp u ≤ (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)⁻¹ := by
  have h := exp_neg_taylor5 hu
  rw [Real.exp_neg] at h
  have hinv := inv_anti₀ hpos h
  rwa [inv_inv] at hinv

lemma exp_neg_le_inv_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120)⁻¹ := by
  have h := exp_ge_taylor5 hu
  have hpos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by positivity
  rw [Real.exp_neg]
  exact inv_anti₀ hpos h

lemma cubic_nonpos_of_endpoints {c3 c2 c1 c0 a b s : ℝ}
    (hab : a ≤ b) (hsa : a ≤ s) (hsb : s ≤ b)
    (hconv : 0 ≤ c3 * (s + a + b) + c2)
    (ha : c3 * a ^ 3 + c2 * a ^ 2 + c1 * a + c0 ≤ 0)
    (hb : c3 * b ^ 3 + c2 * b ^ 2 + c1 * b + c0 ≤ 0) :
    c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 ≤ 0 := by
  by_cases hEq : a = b
  · have : s = a := by linarith
    subst this; exact ha
  · have hlt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hEq)
    have hident : (b - a) * (c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0) =
        (b - s) * (c3 * a ^ 3 + c2 * a ^ 2 + c1 * a + c0) +
        (s - a) * (c3 * b ^ 3 + c2 * b ^ 2 + c1 * b + c0) -
        (b - a) * (s - a) * (b - s) * (c3 * (s + a + b) + c2) := by ring
    have h1 : (b - s) * (c3 * a ^ 3 + c2 * a ^ 2 + c1 * a + c0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
    have h2 : (s - a) * (c3 * b ^ 3 + c2 * b ^ 2 + c1 * b + c0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
    have h3 : 0 ≤ (b - a) * (s - a) * (b - s) * (c3 * (s + a + b) + c2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hlt.le (by linarith)) (by linarith)) hconv
    have hmul : (b - a) * (c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hlt

-- Explicit barrier parameters
private def η : ℝ := 10001 / 10000
private def a1 : ℝ := 2
private def a2 : ℝ := 21 / 10
private def a3 : ℝ := 21 / 100
private def b2 : ℝ := 33 / 20
private def b3 : ℝ := 17 / 10
private def c4 : ℝ := a3 * Real.exp (-2)
private def K_bar : ℝ := 3 * η * (a3 + 1)
private def TA : ℝ := a3 * (1 - Real.exp (-2)) / 2 + c4 / a2

private def B_form (s : ℝ) : ℝ :=
  (η - 1) * (K_bar / (s - 1) - 1) + (η / s) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA)

private def b4 : ℝ := B_form 4
private def d2 : ℝ := B_form 2
private def d3 : ℝ := B_form 3

private def A_bar (s : ℝ) : ℝ :=
  if s < 3 then K_bar / s - 1
  else if s < 4 then a3 * Real.exp (-a1 * (s - 3))
  else c4 * Real.exp (-a2 * (s - 4))

private def B_bar (s : ℝ) : ℝ :=
  if s < 2 then d2
  else if s < 4 then B_form s
  else b4 * Real.exp (-a2 * (s - 4))

private def U_bar (s : ℝ) : ℝ :=
  if s < 3 then d2 * Real.exp (-b2 * (s - 2))
  else if s < 4 then d3 * Real.exp (-b3 * (s - 3))
  else b4 * Real.exp (-a2 * (s - 4))

private def GA (r : ℝ) : ℝ :=
  if r < 3 then K_bar * Real.log (3 / r) - (3 - r) + TA
  else if r < 4 then a3 * (Real.exp (-a1 * (r - 3)) - Real.exp (-a1)) / a1 + c4 / a2
  else (c4 / a2) * Real.exp (-a2 * (r - 4))

private def GB (r : ℝ) : ℝ :=
  if r < 3 then
    d2 * (Real.exp (-b2 * (r - 2)) - Real.exp (-b2)) / b2 +
    d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2
  else if r < 4 then
    d3 * (Real.exp (-b3 * (r - 3)) - Real.exp (-b3)) / b3 + b4 / a2
  else (b4 / a2) * Real.exp (-a2 * (r - 4))

-- Numerical bounds on our barrier constants
lemma exp_neg2_bounds :
    (135335 / 1000000 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < (135336 / 1000000 : ℝ) := by
  have heq : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  rw [heq]
  constructor <;> nlinarith

lemma barrier_const_bounds :
    (28420 / 1000000 : ℝ) < c4 ∧ c4 < (28421 / 1000000 : ℝ) ∧
    (104323 / 1000000 : ℝ) < TA ∧ TA < (104324 / 1000000 : ℝ) ∧
    (26104 / 1000000 : ℝ) < b4 ∧ b4 < (26105 / 1000000 : ℝ) ∧
    (104670 / 100000 : ℝ) < d2 ∧ d2 < (104672 / 100000 : ℝ) ∧
    (19220 / 100000 : ℝ) < d3 ∧ d3 < (19221 / 100000 : ℝ) := by
  obtain ⟨he_lo, he_hi⟩ := exp_neg2_bounds
  have hc4_lo : (28420 / 1000000 : ℝ) < c4 := by unfold c4 a3; linarith
  have hc4_hi : c4 < (28421 / 1000000 : ℝ) := by unfold c4 a3; linarith
  have hTA_eq : TA = (21 / 200 : ℝ) - (1 / 200 : ℝ) * Real.exp (-2) := by
    unfold TA c4 a3 a2; ring
  have hTA_lo : (104323 / 1000000 : ℝ) < TA := by rw [hTA_eq]; linarith
  have hTA_hi : TA < (104324 / 1000000 : ℝ) := by rw [hTA_eq]; linarith
  have hb4_eq : b4 = (η - 1) * (K_bar / 3 - 1) + (η / 4) * TA := by
    unfold b4 B_form
    have hlog1 : Real.log (3 / ((4 : ℝ) - 1)) = 0 := by norm_num
    rw [hlog1]; ring
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have hη : η = 10001 / 10000 := rfl
  have hb4_lo : (26104 / 1000000 : ℝ) < b4 := by
    rw [hb4_eq, hK, hη]; linarith
  have hb4_hi : b4 < (26105 / 1000000 : ℝ) := by
    rw [hb4_eq, hK, hη]; linarith
  have hd2_eq : d2 = (η - 1) * (K_bar - 1) + (η / 2) * (K_bar * Real.log 3 - 2 + TA) := by
    unfold d2 B_form; norm_num
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hd2_lo : (104670 / 100000 : ℝ) < d2 := by
    rw [hd2_eq, hK, hη]; linarith
  have hd2_hi : d2 < (104672 / 100000 : ℝ) := by
    rw [hd2_eq, hK, hη]; linarith
  have hd3_eq : d3 = (η - 1) * (K_bar / 2 - 1) + (η / 3) * (K_bar * (Real.log 3 - Real.log 2) - 1 + TA) := by
    unfold d3 B_form
    have h32 : Real.log (3 / ((3 : ℝ) - 1)) = Real.log 3 - Real.log 2 := by
      rw [show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    rw [h32]; ring
  have hd3_lo : (19220 / 100000 : ℝ) < d3 := by
    rw [hd3_eq, hK, hη]; linarith
  have hd3_hi : d3 < (19221 / 100000 : ℝ) := by
    rw [hd3_eq, hK, hη]; linarith
  exact ⟨hc4_lo, hc4_hi, hTA_lo, hTA_hi, hb4_lo, hb4_hi, hd2_lo, hd2_hi, hd3_lo, hd3_hi⟩

lemma hasDerivAt_B_form {s : ℝ} (hs2 : 2 ≤ s) :
    HasDerivAt B_form
      (-(η - 1) * K_bar / (s - 1) ^ 2 + (η / s) * (1 - K_bar / (s - 1)) -
        (η / s ^ 2) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hsm1 : s - 1 ≠ 0 := by linarith
  have hsm1_d : HasDerivAt (fun x : ℝ => x - 1) 1 s := by
    simpa using (hasDerivAt_id' s).fun_sub (hasDerivAt_const s (1 : ℝ))
  have h1 : HasDerivAt (fun x : ℝ => (η - 1) * (K_bar / (x - 1) - 1))
      (-(η - 1) * K_bar / (s - 1) ^ 2) s := by
    have hd := (((hasDerivAt_const s K_bar).fun_div hsm1_d hsm1).fun_sub
      (hasDerivAt_const s (1 : ℝ))).const_mul (η - 1)
    exact hd.congr_deriv (by field_simp [hsm1]; ring)
  have hlog_d : HasDerivAt (fun x : ℝ => Real.log (3 / (x - 1))) (-1 / (s - 1)) s := by
    have h3div : HasDerivAt (fun x : ℝ => 3 / (x - 1)) (-3 / (s - 1) ^ 2) s := by
      have := (hasDerivAt_const s (3 : ℝ)).fun_div hsm1_d hsm1
      exact this.congr_deriv (by field_simp [hsm1]; ring)
    have hne : (3 : ℝ) / (s - 1) ≠ 0 := div_ne_zero (by norm_num) hsm1
    exact (h3div.log hne).congr_deriv (by field_simp [hsm1])
  have hinner : HasDerivAt (fun x : ℝ => K_bar * Real.log (3 / (x - 1)) - (4 - x) + TA)
      (1 - K_bar / (s - 1)) s := by
    have h4x : HasDerivAt (fun x : ℝ => 4 - x) (-1) s := by
      simpa using (hasDerivAt_const s (4 : ℝ)).fun_sub (hasDerivAt_id' s)
    have := ((hlog_d.const_mul K_bar).fun_sub h4x).fun_add (hasDerivAt_const s TA)
    exact this.congr_deriv (by field_simp [hsm1]; ring)
  have hηs : HasDerivAt (fun x : ℝ => η / x) (-η / s ^ 2) s := by
    have := (hasDerivAt_const s η).fun_div (hasDerivAt_id' s) hs0
    exact this.congr_deriv (by field_simp [hs0]; ring)
  have h2 := hηs.fun_mul hinner
  have htot := h1.fun_add h2
  exact htot.congr_deriv (by ring)

-- Derivative of B_form(s) * exp(b_val * (s - s0)) is <= 0 on [s_lo, s_hi] via cubic tangent bound
lemma B_form_mul_exp_deriv_nonpos {b_val s_lo s_hi u0 log_u0_ub : ℝ}
    (hb1 : 1 / 2 ≤ b_val) (hb2 : b_val ≤ 17 / 10)
    (hlo : 2 ≤ s_lo) (hhi : s_hi ≤ 4) (hlu : s_lo ≤ s_hi)
    (hu0 : 0 < u0) (hlog_ub : Real.log u0 ≤ log_u0_ub)
    (hQ_a : η * (s_lo * (s_lo - 1 - K_bar) +
      (b_val * s_lo - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s_lo) * (s_lo - 1) + 3 * K_bar / u0)) +
      (1 / 1000 : ℝ) * (s_lo - 1) ≤ 0)
    (hQ_b : η * (s_hi * (s_hi - 1 - K_bar) +
      (b_val * s_hi - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s_hi) * (s_hi - 1) + 3 * K_bar / u0)) +
      (1 / 1000 : ℝ) * (s_hi - 1) ≤ 0)
    (hQ_conv : ∀ s, s_lo ≤ s → s ≤ s_hi →
      0 ≤ η * b_val * (s + s_lo + s_hi) + η * (b_val * (K_bar * log_u0_ub - K_bar - 5 + TA))) :
    ∀ s, s_lo ≤ s → s ≤ s_hi →
      HasDerivAt (fun x : ℝ => B_form x * Real.exp (b_val * (x - s_lo)))
        (deriv (fun x : ℝ => B_form x * Real.exp (b_val * (x - s_lo))) s) s ∧
      deriv (fun x : ℝ => B_form x * Real.exp (b_val * (x - s_lo))) s ≤ 0 := by
  intro s hsa hsb
  have hs2 : 2 ≤ s := hlo.trans hsa
  have hs4 : s ≤ 4 := hsb.trans hhi
  have hs0 : s ≠ 0 := by linarith
  have hsm1 : s - 1 ≠ 0 := by linarith
  have hsm1_pos : 0 < s - 1 := by linarith
  have hB_deriv := hasDerivAt_B_form hs2
  have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (b_val * (x - s_lo)))
      (b_val * Real.exp (b_val * (s - s_lo))) s := by
    have hlin : HasDerivAt (fun x : ℝ => b_val * (x - s_lo)) b_val s := by
      have := ((hasDerivAt_id' s).fun_sub (hasDerivAt_const s s_lo)).const_mul b_val
      exact this.congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hprod := hB_deriv.fun_mul hexp_d
  refine ⟨by rw [hprod.deriv]; exact hprod, ?_⟩
  rw [hprod.deriv]
  -- Factor out exp(b_val*(s - s_lo)) / s^2 > 0
  have hfac :
      (-(η - 1) * K_bar / (s - 1) ^ 2 + η / s * (1 - K_bar / (s - 1)) -
        η / s ^ 2 * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA)) * Real.exp (b_val * (s - s_lo)) +
      B_form s * (b_val * Real.exp (b_val * (s - s_lo))) =
      (Real.exp (b_val * (s - s_lo)) / s ^ 2) *
        ((η - 1) * s ^ 2 * (b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2) +
         η * s * (1 - K_bar / (s - 1)) +
         η * (b_val * s - 1) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA)) := by
    unfold B_form
    field_simp [hs0, hsm1]
    ring
  rw [hfac]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  -- Step 1: Bound the tiny (η - 1) term <= 1/1000
  have heps : (η - 1) * s ^ 2 * (b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2) ≤ 1 / 1000 := by
    have hK_val : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
    have hη_val : η - 1 = 1 / 10000 := by unfold η; norm_num
    have hK_ge : 0 ≤ K_bar / (s - 1) - 1 := by
      rw [sub_nonneg, one_le_div hsm1_pos, hK_val]; linarith
    have h1 : b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2 ≤
        (17 / 10 : ℝ) * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2 := by nlinarith
    have h2 : (17 / 10 : ℝ) * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2 =
        ((17 / 10 : ℝ) * K_bar * (s - 1) - (17 / 10 : ℝ) * (s - 1) ^ 2 - K_bar) / (s - 1) ^ 2 := by
      field_simp [hsm1]
    have hnum : (17 / 10 : ℝ) * K_bar * (s - 1) - (17 / 10 : ℝ) * (s - 1) ^ 2 - K_bar ≤ 2 := by
      rw [hK_val]; nlinarith [sq_nonneg (s - 2815 / 1000)]
    have hrat : s ^ 2 / (s - 1) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hsm1_pos)]
      nlinarith
    have h3 : s ^ 2 * (b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2) ≤ 8 := by
      have hle_div : (17 / 10 : ℝ) * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2 ≤ 2 / (s - 1) ^ 2 := by
        rw [h2]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hle_div) (sq_nonneg s)
      have heq : s ^ 2 * (2 / (s - 1) ^ 2) = 2 * (s ^ 2 / (s - 1) ^ 2) := by ring
      linarith
    rw [hη_val]; linarith
  -- Step 2: Apply tangent bound log(3/(s-1)) <= log_u0_ub + 3 / (u0 * (s - 1)) - 1
  have htan : Real.log (3 / (s - 1)) ≤ log_u0_ub + 3 / (u0 * (s - 1)) - 1 := by
    have hdiv_eq : 3 / (s - 1) = u0 * (3 / (u0 * (s - 1))) := by
      field_simp [hu0.ne', hsm1]
    rw [hdiv_eq, Real.log_mul hu0.ne' (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / (u0 * (s - 1)) by positivity)
    linarith only [hlog_ub, h1]
  have hbs1 : 0 ≤ b_val * s - 1 := by nlinarith only [hb1, hs2]
  have hmul_tan : η * (b_val * s - 1) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA) ≤
      η * (b_val * s - 1) * (K_bar * (log_u0_ub + 3 / (u0 * (s - 1)) - 1) - (4 - s) + TA) := by
    have hη_nn : 0 ≤ η := by unfold η; norm_num
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hη_nn hbs1)
    have hK_nn : 0 ≤ K_bar := by unfold K_bar η a3; norm_num
    exact add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left htan hK_nn) (4 - s)) le_rfl
  -- Multiply by (s - 1) > 0 and reduce to cubic_nonpos_of_endpoints!
  have htot_le : (s - 1) * ((η - 1) * s ^ 2 * (b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2) +
      η * s * (1 - K_bar / (s - 1)) +
      η * (b_val * s - 1) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA)) ≤
      η * (s * (s - 1 - K_bar) +
        (b_val * s - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s) * (s - 1) + 3 * K_bar / u0)) +
      (1 / 1000 : ℝ) * (s - 1) := by
    have hstep1 : (η - 1) * s ^ 2 * (b_val * (K_bar / (s - 1) - 1) - K_bar / (s - 1) ^ 2) +
        η * s * (1 - K_bar / (s - 1)) +
        η * (b_val * s - 1) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA) ≤
        (1 / 1000 : ℝ) + η * s * (1 - K_bar / (s - 1)) +
        η * (b_val * s - 1) * (K_bar * (log_u0_ub + 3 / (u0 * (s - 1)) - 1) - (4 - s) + TA) := by
      linarith only [heps, hmul_tan]
    have hmul := mul_le_mul_of_nonneg_left hstep1 hsm1_pos.le
    have halg : (s - 1) * ((1 / 1000 : ℝ) + η * s * (1 - K_bar / (s - 1)) +
        η * (b_val * s - 1) * (K_bar * (log_u0_ub + 3 / (u0 * (s - 1)) - 1) - (4 - s) + TA)) =
        η * (s * (s - 1 - K_bar) +
          (b_val * s - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s) * (s - 1) + 3 * K_bar / u0)) +
        (1 / 1000 : ℝ) * (s - 1) := by
      field_simp [hsm1, hu0.ne']; ring
    linarith only [hmul, halg]
  -- Write the RHS as cubic c3*x^3 + c2*x^2 + c1*x + c0 and apply cubic_nonpos_of_endpoints!
  let c_lin : ℝ := K_bar * log_u0_ub - K_bar - 4 + TA
  let c3 : ℝ := η * b_val
  let c2 : ℝ := η * (b_val * (c_lin - 1))
  let c1 : ℝ := η * (-1 - K_bar + b_val * (3 * K_bar / u0 - c_lin) - (c_lin - 1)) + 1 / 1000
  let c0 : ℝ := η * (c_lin - 3 * K_bar / u0) - 1 / 1000
  have hpoly : ∀ x : ℝ,
      η * (x * (x - 1 - K_bar) +
        (b_val * x - 1) * ((c_lin + x) * (x - 1) + 3 * K_bar / u0)) + (1 / 1000 : ℝ) * (x - 1) =
      c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := fun x => by
    simp only [c3, c2, c1, c0]; ring
  have hcub : c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 ≤ 0 := by
    apply cubic_nonpos_of_endpoints hlu hsa hsb
    · simp only [c3, c2, c_lin]
      have hc := hQ_conv s hsa hsb
      linarith only [hc]
    · rw [← hpoly s_lo]; exact hQ_a
    · rw [← hpoly s_hi]; exact hQ_b
  rw [hpoly s] at htot_le
  exact nonpos_of_mul_nonpos_right (htot_le.trans hcub) hsm1_pos

lemma B_form_continuousOn : ContinuousOn B_form (Set.Icc 2 4) := by
  unfold B_form
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx; exact (by linarith [hx.1] : (0 : ℝ) < x - 1).ne'
  · apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const continuousOn_id
      intro x hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
    · apply ContinuousOn.add _ continuousOn_const
      apply ContinuousOn.sub _ (by fun_prop)
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx; exact (by linarith [hx.1] : (0 : ℝ) < x - 1).ne'
      · intro x hx
        have : 0 < x - 1 := by linarith [hx.1]
        exact (div_pos (by norm_num) this).ne'

lemma B_form_mul_exp_antitone_seg {b_val s_lo s_hi s0 u0 log_u0_ub : ℝ}
    (hb1 : 1 / 2 ≤ b_val) (hb2 : b_val ≤ 17 / 10)
    (hlo : 2 ≤ s_lo) (hhi : s_hi ≤ 4) (hlu : s_lo ≤ s_hi)
    (hu0 : 0 < u0) (hlog_ub : Real.log u0 ≤ log_u0_ub)
    (hQ_a : η * (s_lo * (s_lo - 1 - K_bar) +
      (b_val * s_lo - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s_lo) * (s_lo - 1) + 3 * K_bar / u0)) +
      (1 / 1000 : ℝ) * (s_lo - 1) ≤ 0)
    (hQ_b : η * (s_hi * (s_hi - 1 - K_bar) +
      (b_val * s_hi - 1) * ((K_bar * log_u0_ub - K_bar - 4 + TA + s_hi) * (s_hi - 1) + 3 * K_bar / u0)) +
      (1 / 1000 : ℝ) * (s_hi - 1) ≤ 0)
    (hQ_conv : ∀ s, s_lo ≤ s → s ≤ s_hi →
      0 ≤ η * b_val * (s + s_lo + s_hi) + η * (b_val * (K_bar * log_u0_ub - K_bar - 5 + TA))) :
    AntitoneOn (fun x : ℝ => B_form x * Real.exp (b_val * (x - s0))) (Set.Icc s_lo s_hi) := by
  have hanti0 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b_val * (x - s_lo))) (Set.Icc s_lo s_hi) := by
    have hd := B_form_mul_exp_deriv_nonpos hb1 hb2 hlo hhi hlu hu0 hlog_ub hQ_a hQ_b hQ_conv
    apply antitoneOn_of_deriv_nonpos (convex_Icc s_lo s_hi)
    · exact (B_form_continuousOn.mono (Set.Icc_subset_Icc hlo hhi)).mul (by fun_prop)
    · intro x hx
      have hx' := interior_subset hx
      exact (hd x hx'.1 hx'.2).1.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      exact (hd x hx'.1 hx'.2).2
  intro x hx y hy hxy
  have hfac : ∀ t : ℝ, B_form t * Real.exp (b_val * (t - s0)) =
      (B_form t * Real.exp (b_val * (t - s_lo))) * Real.exp (b_val * (s_lo - s0)) := fun t => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  dsimp only
  rw [hfac x, hfac y]
  exact mul_le_mul_of_nonneg_right (hanti0 hx hy hxy) (Real.exp_pos _).le

lemma antitoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h2 ⟨le_rfl, by linarith [hy.2]⟩ ⟨by linarith, hy.2⟩ (by linarith)).trans
        (h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb)
  · exact h2 ⟨by linarith, hx.2⟩ ⟨by linarith, hy.2⟩ hxy

lemma B_form_mul_exp_b2_antitone :
    AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc 2 3) := by
  obtain ⟨_, _, hTA_lo, hTA_hi, _, _, _, _, _, _⟩ := barrier_const_bounds
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have hη : η = 10001 / 10000 := rfl
  have hb2 : b2 = 33 / 20 := rfl
  have hseg1 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc 2 (9 / 4)) := by
    apply B_form_mul_exp_antitone_seg (u0 := 8 / 3) (log_u0_ub := 98083 / 100000)
      (by rw [hb2]; norm_num) (by rw [hb2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    · rw [hK, hη, hb2]; linarith
    · rw [hK, hη, hb2]; linarith
    · intro s hs1 _; rw [hK, hη, hb2]; linarith
  have hseg2 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc (9 / 4) (5 / 2)) := by
    apply B_form_mul_exp_antitone_seg (u0 := 32 / 15) (log_u0_ub := 75769 / 100000)
      (by rw [hb2]; norm_num) (by rw [hb2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      push_cast; linarith
    · rw [hK, hη, hb2]; linarith
    · rw [hK, hη, hb2]; linarith
    · intro s hs1 _; rw [hK, hη, hb2]; linarith
  have hseg3 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc (5 / 2) (11 / 4)) := by
    apply B_form_mul_exp_antitone_seg (u0 := 15 / 8) (log_u0_ub := 62861 / 100000)
      (by rw [hb2]; norm_num) (by rw [hb2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    · rw [hK, hη, hb2]; linarith
    · rw [hK, hη, hb2]; linarith
    · intro s hs1 _; rw [hK, hη, hb2]; linarith
  have hseg4 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc (11 / 4) 3) := by
    apply B_form_mul_exp_antitone_seg (u0 := 8 / 5) (log_u0_ub := 47001 / 100000)
      (by rw [hb2]; norm_num) (by rw [hb2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    · rw [hK, hη, hb2]; linarith
    · rw [hK, hη, hb2]; linarith
    · intro s hs1 _; rw [hK, hη, hb2]; linarith
  have h12 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc 2 (5 / 2)) :=
    antitoneOn_Icc_union hseg1 hseg2
  have h34 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b2 * (x - 2))) (Set.Icc (5 / 2) 3) :=
    antitoneOn_Icc_union hseg3 hseg4
  exact antitoneOn_Icc_union h12 h34

lemma B_form_mul_exp_b3_antitone :
    AntitoneOn (fun x : ℝ => B_form x * Real.exp (b3 * (x - 3))) (Set.Icc 3 4) := by
  obtain ⟨_, _, hTA_lo, hTA_hi, _, _, _, _, _, _⟩ := barrier_const_bounds
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have hη : η = 10001 / 10000 := rfl
  have hb3 : b3 = 17 / 10 := rfl
  have hseg1 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b3 * (x - 3))) (Set.Icc 3 (10 / 3)) := by
    apply B_form_mul_exp_antitone_seg (u0 := 25 / 18) (log_u0_ub := 32851 / 100000)
      (by rw [hb3]; norm_num) (by rw [hb3]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
        show (18 : ℝ) = 2 * (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast; linarith
    · rw [hK, hη, hb3]; linarith
    · rw [hK, hη, hb3]; linarith
    · intro s hs1 _; rw [hK, hη, hb3]; linarith
  have hseg2 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b3 * (x - 3))) (Set.Icc (10 / 3) (11 / 3)) := by
    apply B_form_mul_exp_antitone_seg (u0 := 6 / 5) (log_u0_ub := 18233 / 100000)
      (by rw [hb3]; norm_num) (by rw [hb3]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    · rw [hK, hη, hb3]; linarith
    · rw [hK, hη, hb3]; linarith
    · intro s hs1 _; rw [hK, hη, hb3]; linarith
  have hseg3 : AntitoneOn (fun x : ℝ => B_form x * Real.exp (b3 * (x - 3))) (Set.Icc (11 / 3) 4) := by
    apply B_form_mul_exp_antitone_seg (u0 := 16 / 15) (log_u0_ub := 6454 / 100000)
      (by rw [hb3]; norm_num) (by rw [hb3]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      push_cast; linarith
    · rw [hK, hη, hb3]; linarith
    · rw [hK, hη, hb3]; linarith
    · intro s hs1 _; rw [hK, hη, hb3]; linarith
  exact antitoneOn_Icc_union (antitoneOn_Icc_union hseg1 hseg2) hseg3

lemma B_form_nonneg {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) : 0 ≤ B_form s := by
  obtain ⟨_, _, hTA_lo, _, _, _, _, _, _, _⟩ := barrier_const_bounds
  unfold B_form
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have hη : η = 10001 / 10000 := rfl
  have h1 : 0 ≤ (η - 1) * (K_bar / (s - 1) - 1) := by
    apply mul_nonneg (by rw [hη]; norm_num)
    rw [sub_nonneg, one_le_div (by linarith), hK]; linarith
  -- Show K * log(3/(s-1)) - (4 - s) + TA >= 0 using log u >= 1 - 1/u!
  have hlog_lb : 1 - (s - 1) / 3 ≤ Real.log (3 / (s - 1)) := by
    have hinv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (s - 1) / 3 by linarith)
    rw [show (3 : ℝ) / (s - 1) = ((s - 1) / 3)⁻¹ by field_simp [(by linarith : s - 1 ≠ 0)],
      Real.log_inv]
    linarith
  have h2 : 0 ≤ K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA := by
    have hK_nn : 0 ≤ K_bar := by rw [hK]; norm_num
    have hmul : K_bar * (1 - (s - 1) / 3) ≤ K_bar * Real.log (3 / (s - 1)) :=
      mul_le_mul_of_nonneg_left hlog_lb hK_nn
    rw [hK] at hmul ⊢; linarith
  have h3 : 0 ≤ (η / s) * (K_bar * Real.log (3 / (s - 1)) - (4 - s) + TA) :=
    mul_nonneg (div_nonneg (by rw [hη]; norm_num) (by linarith)) h2
  linarith

lemma B_form_antitone : AntitoneOn B_form (Set.Icc 2 4) := by
  have h23 : AntitoneOn B_form (Set.Icc 2 3) := by
    intro x hx y hy hxy
    have h1 := B_form_mul_exp_b2_antitone hx hy hxy
    have hexp : Real.exp (b2 * (x - 2)) ≤ Real.exp (b2 * (y - 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by unfold b2; norm_num))
    have hBy : 0 ≤ B_form y := B_form_nonneg hy.1 (by linarith [hy.2])
    have h2 : B_form y * Real.exp (b2 * (x - 2)) ≤ B_form x * Real.exp (b2 * (x - 2)) :=
      (mul_le_mul_of_nonneg_left hexp hBy).trans h1
    exact le_of_mul_le_mul_right h2 (Real.exp_pos _)
  have h34 : AntitoneOn B_form (Set.Icc 3 4) := by
    intro x hx y hy hxy
    have h1 := B_form_mul_exp_b3_antitone hx hy hxy
    have hexp : Real.exp (b3 * (x - 3)) ≤ Real.exp (b3 * (y - 3)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by unfold b3; norm_num))
    have hBy : 0 ≤ B_form y := B_form_nonneg (by linarith [hy.1]) hy.2
    have h2 : B_form y * Real.exp (b3 * (x - 3)) ≤ B_form x * Real.exp (b3 * (x - 3)) :=
      (mul_le_mul_of_nonneg_left hexp hBy).trans h1
    exact le_of_mul_le_mul_right h2 (Real.exp_pos _)
  exact antitoneOn_Icc_union h23 h34

lemma B_form_le_U23 {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    B_form s ≤ d2 * Real.exp (-b2 * (s - 2)) := by
  have h := B_form_mul_exp_b2_antitone ⟨le_rfl, by norm_num⟩ ⟨hs2, hs3⟩ hs2
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b2 * (s - 2))).le
  rw [mul_assoc, ← Real.exp_add, show b2 * (s - 2) + -b2 * (s - 2) = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  exact hmul

lemma B_form_le_U34 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    B_form s ≤ d3 * Real.exp (-b3 * (s - 3)) := by
  have h := B_form_mul_exp_b3_antitone ⟨le_rfl, by norm_num⟩ ⟨hs3, hs4⟩ hs3
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b3 * (s - 3))).le
  rw [mul_assoc, ← Real.exp_add, show b3 * (s - 3) + -b3 * (s - 3) = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  exact hmul

lemma B_bar_le_U_bar {s : ℝ} (hs2 : 2 ≤ s) : B_bar s ≤ U_bar s := by
  unfold B_bar U_bar
  rw [if_neg (by linarith : ¬ s < 2)]
  by_cases h3 : s < 3
  · rw [if_pos (by linarith : s < 4), if_pos h3]
    exact B_form_le_U23 hs2 h3.le
  · push Not at h3
    by_cases h4 : s < 4
    · rw [if_pos h4, if_neg (by linarith : ¬ s < 3), if_pos h4]
      exact B_form_le_U34 h3 h4.le
    · rw [if_neg h4, if_neg (by linarith : ¬ s < 3), if_neg h4]

lemma A_bar_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ A_bar s := by
  obtain ⟨hc4_lo, _, _, _, _, _, _, _, _, _⟩ := barrier_const_bounds
  unfold A_bar
  split_ifs with h3 h4
  · rw [sub_nonneg, one_le_div hs]
    have : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
    linarith
  · exact mul_nonneg (by unfold a3; norm_num) (Real.exp_pos _).le
  · exact mul_nonneg (by linarith) (Real.exp_pos _).le

lemma B_bar_nonneg {s : ℝ} : 0 ≤ B_bar s := by
  obtain ⟨_, _, _, _, hb4_lo, _, hd2_lo, _, _, _⟩ := barrier_const_bounds
  unfold B_bar
  split_ifs with h2 h4
  · linarith
  · exact B_form_nonneg (by linarith) h4.le
  · exact mul_nonneg (by linarith) (Real.exp_pos _).le

lemma A_bar_anti : AntitoneOn A_bar (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  obtain ⟨hc4_lo, _, _, _, _, _, _, _, _, _⟩ := barrier_const_bounds
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have ha3 : a3 = 21 / 100 := rfl
  have ha1 : a1 = 2 := rfl
  have ha2 : a2 = 21 / 10 := rfl
  unfold A_bar
  by_cases hx3 : x < 3
  · rw [if_pos hx3]
    by_cases hy3 : y < 3
    · rw [if_pos hy3]
      have : K_bar / y ≤ K_bar / x := div_le_div_of_nonneg_left (by rw [hK]; norm_num) hx0 hxy
      linarith
    · rw [if_neg hy3]
      have hK3 : a3 ≤ K_bar / x - 1 := by
        have : K_bar / 3 ≤ K_bar / x := div_le_div_of_nonneg_left (by rw [hK]; norm_num) hx0 hx3.le
        rw [hK] at this ⊢; rw [ha3]; linarith
      split_ifs with hy4
      · have hexp : Real.exp (-a1 * (y - 3)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [ha1]; linarith)
        have : a3 * Real.exp (-a1 * (y - 3)) ≤ a3 := by nlinarith [show (0 : ℝ) ≤ a3 by rw [ha3]; norm_num]
        linarith
      · have hexp : Real.exp (-a2 * (y - 4)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [ha2]; linarith)
        have hc4_le : c4 ≤ a3 := by
          unfold c4; have := Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)
          nlinarith [show (0 : ℝ) ≤ a3 by rw [ha3]; norm_num]
        have : c4 * Real.exp (-a2 * (y - 4)) ≤ c4 := by nlinarith
        linarith
  · rw [if_neg hx3, if_neg (by linarith : ¬ y < 3)]
    by_cases hx4 : x < 4
    · rw [if_pos hx4]
      by_cases hy4 : y < 4
      · rw [if_pos hy4]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [ha1]; linarith)) (by rw [ha3]; norm_num)
      · rw [if_neg hy4]
        have h1 : c4 * Real.exp (-a2 * (y - 4)) ≤ c4 := by
          have : Real.exp (-a2 * (y - 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [ha2]; linarith)
          nlinarith
        have h2 : c4 ≤ a3 * Real.exp (-a1 * (x - 3)) := by
          unfold c4
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [ha1]; linarith)) (by rw [ha3]; norm_num)
        exact h1.trans h2
    · rw [if_neg hx4, if_neg (by linarith : ¬ y < 4)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by rw [ha2]; linarith)) (by linarith)

lemma B_bar_anti : AntitoneOn B_bar (Set.Ioi 0) := by
  intro x _ y _ hxy
  obtain ⟨_, _, _, _, hb4_lo, _, _, _, _, _⟩ := barrier_const_bounds
  have ha2 : a2 = 21 / 10 := rfl
  unfold B_bar
  by_cases hx2 : x < 2
  · rw [if_pos hx2]
    by_cases hy2 : y < 2
    · rw [if_pos hy2]
    · rw [if_neg hy2]
      by_cases hy4 : y < 4
      · rw [if_pos hy4]
        exact B_form_antitone ⟨le_rfl, by norm_num⟩ ⟨by linarith, hy4.le⟩ (by linarith)
      · rw [if_neg hy4]
        have h1 : b4 * Real.exp (-a2 * (y - 4)) ≤ b4 := by
          have : Real.exp (-a2 * (y - 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [ha2]; linarith)
          nlinarith
        have h2 : b4 ≤ d2 := B_form_antitone ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
        exact h1.trans h2
  · rw [if_neg hx2, if_neg (by linarith : ¬ y < 2)]
    by_cases hx4 : x < 4
    · rw [if_pos hx4]
      by_cases hy4 : y < 4
      · rw [if_pos hy4]
        exact B_form_antitone ⟨by linarith, hx4.le⟩ ⟨by linarith, hy4.le⟩ hxy
      · rw [if_neg hy4]
        have h1 : b4 * Real.exp (-a2 * (y - 4)) ≤ b4 := by
          have : Real.exp (-a2 * (y - 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [ha2]; linarith)
          nlinarith
        have h2 : b4 ≤ B_form x := B_form_antitone ⟨by linarith, hx4.le⟩ ⟨by norm_num, le_rfl⟩ hx4.le
        exact h1.trans h2
    · rw [if_neg hx4, if_neg (by linarith : ¬ y < 4)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by rw [ha2]; linarith)) (by linarith)

lemma GA_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ GA r := by
  obtain ⟨hc4_lo, _, hTA_lo, _, _, _, _, _, _, _⟩ := barrier_const_bounds
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have ha1 : a1 = 2 := rfl; have ha2 : a2 = 21 / 10 := rfl; have ha3 : a3 = 21 / 100 := rfl
  unfold GA
  split_ifs with h3 h4
  · have hlog_lb : 1 - r / 3 ≤ Real.log (3 / r) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / 3 by linarith)
      rw [show (3 : ℝ) / r = (r / 3)⁻¹ by field_simp [(by linarith : r ≠ 0)], Real.log_inv]
      linarith
    have hmul : K_bar * (1 - r / 3) ≤ K_bar * Real.log (3 / r) :=
      mul_le_mul_of_nonneg_left hlog_lb (by rw [hK]; norm_num)
    rw [hK] at hmul ⊢; linarith
  · have h1 : Real.exp (-a1) ≤ Real.exp (-a1 * (r - 3)) :=
      Real.exp_le_exp.mpr (by rw [ha1]; linarith)
    have h2 : 0 ≤ a3 * (Real.exp (-a1 * (r - 3)) - Real.exp (-a1)) / a1 := by
      rw [ha1] at h1 ⊢; rw [ha3]; linarith
    have h3 : 0 ≤ c4 / a2 := by rw [ha2]; linarith
    linarith
  · exact mul_nonneg (by rw [ha2]; linarith) (Real.exp_pos _).le

lemma GB_nonneg {r : ℝ} (_hr : 2 ≤ r) : 0 ≤ GB r := by
  obtain ⟨_, _, _, _, hb4_lo, _, hd2_lo, _, hd3_lo, _⟩ := barrier_const_bounds
  have hb2 : b2 = 33 / 20 := rfl; have hb3 : b3 = 17 / 10 := rfl; have ha2 : a2 = 21 / 10 := rfl
  unfold GB
  split_ifs with h3 h4
  · have h1 : Real.exp (-b2) ≤ Real.exp (-b2 * (r - 2)) :=
      Real.exp_le_exp.mpr (by rw [hb2]; linarith)
    have h2 : Real.exp (-b3) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hb3]; norm_num)
    have ht1 : 0 ≤ d2 * (Real.exp (-b2 * (r - 2)) - Real.exp (-b2)) / b2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by rw [hb2]; norm_num)
    have ht2 : 0 ≤ d3 * (1 - Real.exp (-b3)) / b3 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by rw [hb3]; norm_num)
    have ht3 : 0 ≤ b4 / a2 := div_nonneg (by linarith) (by rw [ha2]; norm_num)
    linarith
  · have h1 : Real.exp (-b3) ≤ Real.exp (-b3 * (r - 3)) :=
      Real.exp_le_exp.mpr (by rw [hb3]; linarith)
    have ht1 : 0 ≤ d3 * (Real.exp (-b3 * (r - 3)) - Real.exp (-b3)) / b3 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by rw [hb3]; norm_num)
    have ht2 : 0 ≤ b4 / a2 := div_nonneg (by linarith) (by rw [ha2]; norm_num)
    linarith
  · exact mul_nonneg (by rw [ha2]; linarith) (Real.exp_pos _).le

-- Helper: (r2 - r1) * f r2 <= G r1 - G r2 on a single smooth piece where G' = -f and f is antitone
lemma antideriv_step_smooth {f G : ℝ → ℝ} {r1 r2 : ℝ} (h12 : r1 ≤ r2)
    (hcont : ContinuousOn G (Set.Icc r1 r2))
    (hderiv : ∀ x ∈ Set.Ioo r1 r2, HasDerivAt G (-f x) x)
    (hanti : ∀ x ∈ Set.Ioo r1 r2, f r2 ≤ f x) :
    (r2 - r1) * f r2 ≤ G r1 - G r2 := by
  by_cases hEq : r1 = r2
  · subst hEq; simp
  · have hlt : r1 < r2 := lt_of_le_of_ne h12 hEq
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x => -f x) hlt hcont hderiv
    have hdiff : G r1 - G r2 = f c * (r2 - r1) := by
      have hne : r2 - r1 ≠ 0 := by linarith
      have : G r2 - G r1 = (-f c) * (r2 - r1) := by rw [hslope, div_mul_cancel₀ _ hne]
      linarith
    rw [hdiff, mul_comm (f c)]
    exact mul_le_mul_of_nonneg_left (hanti c hc) (by linarith)

lemma GA_step {r1 r2 : ℝ} (hr1 : 1 ≤ r1) (h12 : r1 ≤ r2) :
    (r2 - r1) * A_bar r2 ≤ GA r1 - GA r2 := by
  -- Define smooth piece functions GA1, GA2, GA3 agreeing with GA at knots 3 and 4
  let GA1 : ℝ → ℝ := fun r => K_bar * Real.log (3 / r) - (3 - r) + TA
  let GA2 : ℝ → ℝ := fun r => a3 * (Real.exp (-a1 * (r - 3)) - Real.exp (-a1)) / a1 + c4 / a2
  let GA3 : ℝ → ℝ := fun r => (c4 / a2) * Real.exp (-a2 * (r - 4))
  have hGA1_3 : GA1 3 = GA 3 := by
    simp only [GA1, GA, show ¬ (3 : ℝ) < 3 by norm_num, if_false, show (3 : ℝ) < 4 by norm_num, if_true]
    have hlog1 : Real.log (3 / (3 : ℝ)) = 0 := by norm_num
    rw [hlog1]; unfold TA a1
    have h0 : (-(2 : ℝ)) * (3 - 3) = 0 := by norm_num
    rw [h0, Real.exp_zero]; ring
  have hGA2_4 : GA2 4 = GA 4 := by
    simp only [GA2, GA, show ¬ (4 : ℝ) < 3 by norm_num, show ¬ (4 : ℝ) < 4 by norm_num, if_false]
    unfold a1; norm_num
  have hstep1 : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 3 → (v - u) * (K_bar / v - 1) ≤ GA1 u - GA1 v := by
    intro u v hu huv hv3
    apply antideriv_step_smooth huv
    · apply ContinuousOn.add _ continuousOn_const
      apply ContinuousOn.sub _ (by fun_prop)
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · exact continuousOn_const.div continuousOn_id (fun x hx => by linarith [hx.1])
      · intro x hx; exact (div_pos (by norm_num) (by linarith [hx.1])).ne'
    · intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hlog : HasDerivAt (fun t : ℝ => Real.log (3 / t)) (-1 / x) x := by
        have h3t : HasDerivAt (fun t : ℝ => 3 / t) (-3 / x ^ 2) x :=
          ((hasDerivAt_const x (3 : ℝ)).fun_div (hasDerivAt_id' x) hx0).congr_deriv (by field_simp [hx0]; ring)
        exact (h3t.log (div_ne_zero (by norm_num) hx0)).congr_deriv (by field_simp [hx0])
      have h3x : HasDerivAt (fun t : ℝ => 3 - t) (-1) x := by
        simpa using (hasDerivAt_const x (3 : ℝ)).fun_sub (hasDerivAt_id' x)
      exact (((hlog.const_mul K_bar).fun_sub h3x).fun_add (hasDerivAt_const x TA)).congr_deriv
        (by field_simp [hx0]; ring)
    · intro x hx
      have hK_nn : 0 ≤ K_bar := by unfold K_bar η a3; norm_num
      have := div_le_div_of_nonneg_left hK_nn (by linarith [hx.1]) hx.2.le
      linarith
  have hstep2 : ∀ u v : ℝ, 3 ≤ u → u ≤ v → v ≤ 4 →
      (v - u) * (a3 * Real.exp (-a1 * (v - 3))) ≤ GA2 u - GA2 v := by
    intro u v hu huv hv4
    apply antideriv_step_smooth huv
    · exact (by unfold GA2; fun_prop : Continuous GA2).continuousOn
    · intro x _
      have hlin : HasDerivAt (fun t : ℝ => -a1 * (t - 3)) (-a1) x :=
        (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (3 : ℝ))).const_mul (-a1)).congr_deriv (by ring)
      have h1 := ((hlin.exp.fun_sub (hasDerivAt_const x (Real.exp (-a1)))).const_mul a3).div_const a1
      exact (h1.fun_add (hasDerivAt_const x (c4 / a2))).congr_deriv (by
        have ha1_ne : a1 ≠ 0 := by unfold a1; norm_num
        field_simp [ha1_ne]; ring)
    · intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold a1; linarith [hx.2])) (by unfold a3; norm_num)
  have hstep3 : ∀ u v : ℝ, 4 ≤ u → u ≤ v →
      (v - u) * (c4 * Real.exp (-a2 * (v - 4))) ≤ GA3 u - GA3 v := by
    intro u v hu huv
    obtain ⟨hc4_lo, _, _, _, _, _, _, _, _, _⟩ := barrier_const_bounds
    apply antideriv_step_smooth huv
    · exact (by unfold GA3; fun_prop : Continuous GA3).continuousOn
    · intro x _
      have hlin : HasDerivAt (fun t : ℝ => -a2 * (t - 4)) (-a2) x :=
        (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (4 : ℝ))).const_mul (-a2)).congr_deriv (by ring)
      exact (hlin.exp.const_mul (c4 / a2)).congr_deriv (by
        have ha2_ne : a2 ≠ 0 := by unfold a2; norm_num
        field_simp [ha2_ne])
    · intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold a2; linarith [hx.2])) (by linarith)
  -- Split across knots 3 and 4
  have hGA_eq1 : ∀ r, r < 3 → GA r = GA1 r := fun r hr => by simp only [GA, GA1, if_pos hr]
  have hGA_eq2 : ∀ r, 3 ≤ r → r < 4 → GA r = GA2 r := fun r h3 h4 => by
    simp only [GA, GA2, if_neg (not_lt.mpr h3), if_pos h4]
  have hGA_eq3 : ∀ r, 4 ≤ r → GA r = GA3 r := fun r h4 => by
    simp only [GA, GA3, if_neg (by linarith : ¬ r < 3), if_neg (not_lt.mpr h4)]
  have hA3_ge : ∀ r, 3 ≤ r → A_bar r ≤ K_bar / 3 - 1 := fun r hr => by
    have h1 := A_bar_anti (by norm_num : (0 : ℝ) < 3) (show (0 : ℝ) < r by linarith) hr
    have hK3 : A_bar 3 ≤ K_bar / 3 - 1 := by
      unfold A_bar; simp only [lt_irrefl, if_false, show (3 : ℝ) < 4 by norm_num, if_true, sub_self, mul_zero,
        Real.exp_zero, mul_one]
      unfold K_bar η a3; norm_num
    exact h1.trans hK3
  have hA4_ge : ∀ r, 4 ≤ r → A_bar r ≤ a3 * Real.exp (-a1 * (4 - 3)) := fun r hr => by
    have h1 := A_bar_anti (by norm_num : (0 : ℝ) < 4) (show (0 : ℝ) < r by linarith) hr
    have h4eq : A_bar 4 = a3 * Real.exp (-a1 * (4 - 3)) := by
      unfold A_bar c4 a1
      simp only [show ¬ (4 : ℝ) < 3 by norm_num, lt_irrefl, if_false, sub_self, mul_zero,
        Real.exp_zero, mul_one]
      norm_num
    linarith
  by_cases h2_3 : r2 < 3
  · rw [hGA_eq1 r1 (lt_of_le_of_lt h12 h2_3), hGA_eq1 r2 h2_3]
    unfold A_bar; rw [if_pos h2_3]
    exact hstep1 r1 r2 hr1 h12 h2_3.le
  · push Not at h2_3
    by_cases h2_4 : r2 < 4
    · by_cases h1_3 : r1 < 3
      · rw [hGA_eq1 r1 h1_3, hGA_eq2 r2 h2_3 h2_4]
        have s1 := hstep1 r1 3 hr1 h1_3.le le_rfl
        have s2 := hstep2 3 r2 le_rfl h2_3 h2_4.le
        have hGA2_3 : GA2 3 = GA 3 := (hGA_eq2 3 le_rfl (by norm_num)).symm
        have hAr : A_bar r2 = a3 * Real.exp (-a1 * (r2 - 3)) := by
          unfold A_bar; rw [if_neg (not_lt.mpr h2_3), if_pos h2_4]
        have hle := hA3_ge r2 h2_3
        rw [hAr] at hle ⊢
        have hm1 : (3 - r1) * (a3 * Real.exp (-a1 * (r2 - 3))) ≤ (3 - r1) * (K_bar / 3 - 1) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        linarith
      · push Not at h1_3
        rw [hGA_eq2 r1 h1_3 (lt_of_le_of_lt h12 h2_4), hGA_eq2 r2 h2_3 h2_4]
        unfold A_bar; rw [if_neg (not_lt.mpr h2_3), if_pos h2_4]
        exact hstep2 r1 r2 h1_3 h12 h2_4.le
    · push Not at h2_4
      have hAr : A_bar r2 = c4 * Real.exp (-a2 * (r2 - 4)) := by
        unfold A_bar; rw [if_neg (by linarith), if_neg (not_lt.mpr h2_4)]
      by_cases h1_3 : r1 < 3
      · rw [hGA_eq1 r1 h1_3, hGA_eq3 r2 h2_4, hAr]
        have s1 := hstep1 r1 3 hr1 h1_3.le le_rfl
        have s2 := hstep2 3 4 le_rfl (by norm_num) le_rfl
        have s3 := hstep3 4 r2 le_rfl h2_4
        have hGA2_3 : GA2 3 = GA 3 := (hGA_eq2 3 le_rfl (by norm_num)).symm
        have hGA3_4 : GA3 4 = GA 4 := (hGA_eq3 4 le_rfl).symm
        have hle3 := hA3_ge r2 h2_3; rw [hAr] at hle3
        have hle4 := hA4_ge r2 h2_4; rw [hAr] at hle4
        have hm1 : (3 - r1) * (c4 * Real.exp (-a2 * (r2 - 4))) ≤ (3 - r1) * (K_bar / 3 - 1) :=
          mul_le_mul_of_nonneg_left hle3 (by linarith)
        have hm2 : (4 - 3) * (c4 * Real.exp (-a2 * (r2 - 4))) ≤ (4 - 3) * (a3 * Real.exp (-a1 * (4 - 3))) :=
          mul_le_mul_of_nonneg_left hle4 (by norm_num)
        linarith
      · push Not at h1_3
        by_cases h1_4 : r1 < 4
        · rw [hGA_eq2 r1 h1_3 h1_4, hGA_eq3 r2 h2_4, hAr]
          have s2 := hstep2 r1 4 h1_3 h1_4.le le_rfl
          have s3 := hstep3 4 r2 le_rfl h2_4
          have hGA3_4 : GA3 4 = GA 4 := (hGA_eq3 4 le_rfl).symm
          have hle4 := hA4_ge r2 h2_4; rw [hAr] at hle4
          have hm2 : (4 - r1) * (c4 * Real.exp (-a2 * (r2 - 4))) ≤ (4 - r1) * (a3 * Real.exp (-a1 * (4 - 3))) :=
            mul_le_mul_of_nonneg_left hle4 (by linarith)
          linarith
        · push Not at h1_4
          rw [hGA_eq3 r1 h1_4, hGA_eq3 r2 h2_4, hAr]
          exact hstep3 r1 r2 h1_4 h12

lemma GB_step {r1 r2 : ℝ} (hr1 : 2 ≤ r1) (h12 : r1 ≤ r2) :
    (r2 - r1) * B_bar r2 ≤ GB r1 - GB r2 := by
  obtain ⟨_, _, _, _, hb4_lo, _, hd2_lo, _, hd3_lo, _⟩ := barrier_const_bounds
  -- Bound B_bar r2 <= U_bar r2, and prove (r2 - r1) * U_bar r2 <= GB r1 - GB r2!
  have hBU : B_bar r2 ≤ U_bar r2 := B_bar_le_U_bar (hr1.trans h12)
  have hmul_BU : (r2 - r1) * B_bar r2 ≤ (r2 - r1) * U_bar r2 :=
    mul_le_mul_of_nonneg_left hBU (by linarith)
  refine hmul_BU.trans ?_
  let GB1 : ℝ → ℝ := fun r =>
    d2 * (Real.exp (-b2 * (r - 2)) - Real.exp (-b2)) / b2 +
    d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2
  let GB2 : ℝ → ℝ := fun r =>
    d3 * (Real.exp (-b3 * (r - 3)) - Real.exp (-b3)) / b3 + b4 / a2
  let GB3 : ℝ → ℝ := fun r => (b4 / a2) * Real.exp (-a2 * (r - 4))
  have hGB1_3 : GB1 3 = GB2 3 := by simp only [GB1, GB2]; norm_num
  have hGB2_4 : GB2 4 = GB3 4 := by simp only [GB2, GB3]; norm_num
  have hstep1 : ∀ u v : ℝ, 2 ≤ u → u ≤ v → v ≤ 3 →
      (v - u) * (d2 * Real.exp (-b2 * (v - 2))) ≤ GB1 u - GB1 v := by
    intro u v hu huv hv3
    apply antideriv_step_smooth huv
    · exact (by unfold GB1; fun_prop : Continuous GB1).continuousOn
    · intro x _
      have hlin : HasDerivAt (fun t : ℝ => -b2 * (t - 2)) (-b2) x :=
        (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (2 : ℝ))).const_mul (-b2)).congr_deriv (by ring)
      have h1 := ((hlin.exp.fun_sub (hasDerivAt_const x (Real.exp (-b2)))).const_mul d2).div_const b2
      exact ((h1.fun_add (hasDerivAt_const x (d3 * (1 - Real.exp (-b3)) / b3))).fun_add
        (hasDerivAt_const x (b4 / a2))).congr_deriv (by
        have hb2_ne : b2 ≠ 0 := by unfold b2; norm_num
        field_simp [hb2_ne]; ring)
    · intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b2; linarith [hx.2])) (by linarith)
  have hstep2 : ∀ u v : ℝ, 3 ≤ u → u ≤ v → v ≤ 4 →
      (v - u) * (d3 * Real.exp (-b3 * (v - 3))) ≤ GB2 u - GB2 v := by
    intro u v hu huv hv4
    apply antideriv_step_smooth huv
    · exact (by unfold GB2; fun_prop : Continuous GB2).continuousOn
    · intro x _
      have hlin : HasDerivAt (fun t : ℝ => -b3 * (t - 3)) (-b3) x :=
        (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (3 : ℝ))).const_mul (-b3)).congr_deriv (by ring)
      have h1 := ((hlin.exp.fun_sub (hasDerivAt_const x (Real.exp (-b3)))).const_mul d3).div_const b3
      exact (h1.fun_add (hasDerivAt_const x (b4 / a2))).congr_deriv (by
        have hb3_ne : b3 ≠ 0 := by unfold b3; norm_num
        field_simp [hb3_ne]; ring)
    · intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b3; linarith [hx.2])) (by linarith)
  have hstep3 : ∀ u v : ℝ, 4 ≤ u → u ≤ v →
      (v - u) * (b4 * Real.exp (-a2 * (v - 4))) ≤ GB3 u - GB3 v := by
    intro u v hu huv
    apply antideriv_step_smooth huv
    · exact (by unfold GB3; fun_prop : Continuous GB3).continuousOn
    · intro x _
      have hlin : HasDerivAt (fun t : ℝ => -a2 * (t - 4)) (-a2) x :=
        (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (4 : ℝ))).const_mul (-a2)).congr_deriv (by ring)
      exact (hlin.exp.const_mul (b4 / a2)).congr_deriv (by
        have ha2_ne : a2 ≠ 0 := by unfold a2; norm_num
        field_simp [ha2_ne])
    · intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold a2; linarith [hx.2])) (by linarith)
  -- Verify U_bar is antitone across knots 3 and 4: d3 <= d2*exp(-b2) and b4 <= d3*exp(-b3)
  have hd3_le : d3 ≤ d2 * Real.exp (-b2) := by
    have := B_form_le_U23 (by norm_num : (2 : ℝ) ≤ 3) le_rfl
    simpa only [d3, show (3 : ℝ) - 2 = 1 by norm_num, mul_one] using this
  have hb4_le : b4 ≤ d3 * Real.exp (-b3) := by
    have := B_form_le_U34 (by norm_num : (3 : ℝ) ≤ 4) le_rfl
    simpa only [b4, show (4 : ℝ) - 3 = 1 by norm_num, mul_one] using this
  have hGB_eq1 : ∀ r, r < 3 → GB r = GB1 r := fun r hr => by simp only [GB, GB1, if_pos hr]
  have hGB_eq2 : ∀ r, 3 ≤ r → r < 4 → GB r = GB2 r := fun r h3 h4 => by
    simp only [GB, GB2, if_neg (not_lt.mpr h3), if_pos h4]
  have hGB_eq3 : ∀ r, 4 ≤ r → GB r = GB3 r := fun r h4 => by
    simp only [GB, GB3, if_neg (by linarith : ¬ r < 3), if_neg (not_lt.mpr h4)]
  by_cases h2_3 : r2 < 3
  · rw [hGB_eq1 r1 (lt_of_le_of_lt h12 h2_3), hGB_eq1 r2 h2_3]
    unfold U_bar; rw [if_pos h2_3]
    exact hstep1 r1 r2 hr1 h12 h2_3.le
  · push Not at h2_3
    by_cases h2_4 : r2 < 4
    · have hUr : U_bar r2 = d3 * Real.exp (-b3 * (r2 - 3)) := by
        unfold U_bar; rw [if_neg (not_lt.mpr h2_3), if_pos h2_4]
      by_cases h1_3 : r1 < 3
      · rw [hGB_eq1 r1 h1_3, hGB_eq2 r2 h2_3 h2_4, hUr]
        have s1 := hstep1 r1 3 hr1 h1_3.le le_rfl
        have s2 := hstep2 3 r2 le_rfl h2_3 h2_4.le
        have hle : d3 * Real.exp (-b3 * (r2 - 3)) ≤ d2 * Real.exp (-b2 * (3 - 2)) := by
          have h1 : Real.exp (-b3 * (r2 - 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold b3; linarith)
          have h2 : d3 * Real.exp (-b3 * (r2 - 3)) ≤ d3 := by nlinarith
          have h3 : d2 * Real.exp (-b2 * (3 - 2)) = d2 * Real.exp (-b2) := by norm_num
          linarith
        have hm1 : (3 - r1) * (d3 * Real.exp (-b3 * (r2 - 3))) ≤ (3 - r1) * (d2 * Real.exp (-b2 * (3 - 2))) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        linarith
      · push Not at h1_3
        rw [hGB_eq2 r1 h1_3 (lt_of_le_of_lt h12 h2_4), hGB_eq2 r2 h2_3 h2_4, hUr]
        exact hstep2 r1 r2 h1_3 h12 h2_4.le
    · push Not at h2_4
      have hUr : U_bar r2 = b4 * Real.exp (-a2 * (r2 - 4)) := by
        unfold U_bar; rw [if_neg (by linarith), if_neg (not_lt.mpr h2_4)]
      have hle4 : b4 * Real.exp (-a2 * (r2 - 4)) ≤ d3 * Real.exp (-b3 * (4 - 3)) := by
        have h1 : Real.exp (-a2 * (r2 - 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold a2; linarith)
        have h2 : b4 * Real.exp (-a2 * (r2 - 4)) ≤ b4 := by nlinarith
        have h3 : d3 * Real.exp (-b3 * (4 - 3)) = d3 * Real.exp (-b3) := by norm_num
        linarith
      have hle3 : b4 * Real.exp (-a2 * (r2 - 4)) ≤ d2 * Real.exp (-b2 * (3 - 2)) := by
        have h1 : Real.exp (-b3) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold b3; norm_num)
        have h2 : d3 * Real.exp (-b3 * (4 - 3)) ≤ d3 := by
          rw [show (4 : ℝ) - 3 = 1 by norm_num, mul_one]; nlinarith
        have h3 : d2 * Real.exp (-b2 * (3 - 2)) = d2 * Real.exp (-b2) := by norm_num
        linarith
      by_cases h1_3 : r1 < 3
      · rw [hGB_eq1 r1 h1_3, hGB_eq3 r2 h2_4, hUr]
        have s1 := hstep1 r1 3 hr1 h1_3.le le_rfl
        have s2 := hstep2 3 4 le_rfl (by norm_num) le_rfl
        have s3 := hstep3 4 r2 le_rfl h2_4
        have hm1 : (3 - r1) * (b4 * Real.exp (-a2 * (r2 - 4))) ≤ (3 - r1) * (d2 * Real.exp (-b2 * (3 - 2))) :=
          mul_le_mul_of_nonneg_left hle3 (by linarith)
        have hm2 : (4 - 3) * (b4 * Real.exp (-a2 * (r2 - 4))) ≤ (4 - 3) * (d3 * Real.exp (-b3 * (4 - 3))) :=
          mul_le_mul_of_nonneg_left hle4 (by norm_num)
        linarith
      · push Not at h1_3
        by_cases h1_4 : r1 < 4
        · rw [hGB_eq2 r1 h1_3 h1_4, hGB_eq3 r2 h2_4, hUr]
          have s2 := hstep2 r1 4 h1_3 h1_4.le le_rfl
          have s3 := hstep3 4 r2 le_rfl h2_4
          have hm2 : (4 - r1) * (b4 * Real.exp (-a2 * (r2 - 4))) ≤ (4 - r1) * (d3 * Real.exp (-b3 * (4 - 3))) :=
            mul_le_mul_of_nonneg_left hle4 (by linarith)
          linarith
        · push Not at h1_4
          rw [hGB_eq3 r1 h1_4, hGB_eq3 r2 h2_4, hUr]
          exact hstep3 r1 r2 h1_4 h12

-- Helper: exp(c * x) / (k + x) is monotone on [0, 1] when c * k >= 1, and antitone when c * (k + 1) <= 1
lemma exp_div_add_mono {c k : ℝ} (hk : 0 < k) (hck : 1 ≤ c * k) :
    MonotoneOn (fun x : ℝ => Real.exp (c * x) / (k + x)) (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (c * x)).continuousOn.div
      (by fun_prop) (fun x hx => by linarith [hx.1])
  · intro x hx
    have hx' := interior_subset hx
    have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t) / (k + t))
        (Real.exp (c * x) * (c * (k + x) - 1) / (k + x) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
        ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => k + t) 1 x := by
        simpa using (hasDerivAt_const x k).fun_add (hasDerivAt_id' x)
      exact (h1.fun_div h2 (by linarith [hx'.1])).congr_deriv (by ring)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t) / (k + t))
        (Real.exp (c * x) * (c * (k + x) - 1) / (k + x) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
        ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => k + t) 1 x := by
        simpa using (hasDerivAt_const x k).fun_add (hasDerivAt_id' x)
      exact (h1.fun_div h2 (by linarith [hx'.1])).congr_deriv (by ring)
    rw [hd.deriv]
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg (Real.exp_pos _).le
    have hc : 0 ≤ c := by nlinarith
    nlinarith [hx'.1]

lemma exp_div_add_anti {c k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hck : c * (k + 1) ≤ 1) :
    AntitoneOn (fun x : ℝ => Real.exp (c * x) / (k + x)) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (c * x)).continuousOn.div
      (by fun_prop) (fun x hx => by linarith [hx.1])
  · intro x hx
    have hx' := interior_subset hx
    have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t) / (k + t))
        (Real.exp (c * x) * (c * (k + x) - 1) / (k + x) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
        ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => k + t) 1 x := by
        simpa using (hasDerivAt_const x k).fun_add (hasDerivAt_id' x)
      exact (h1.fun_div h2 (by linarith [hx'.1])).congr_deriv (by ring)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t) / (k + t))
        (Real.exp (c * x) * (c * (k + x) - 1) / (k + x) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
        ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => k + t) 1 x := by
        simpa using (hasDerivAt_const x k).fun_add (hasDerivAt_id' x)
      exact (h1.fun_div h2 (by linarith [hx'.1])).congr_deriv (by ring)
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    nlinarith [hx'.2]

-- Fixed-point inequality for B_bar (all s >= 2)
lemma B_bar_fixedpoint {s : ℝ} (hs2 : 2 ≤ s) :
    (η - 1) * A_bar (s - 1) + (η / s) * GA (s - 1) ≤ B_bar s := by
  obtain ⟨hc4_lo, hc4_hi, hTA_lo, hTA_hi, hb4_lo, hb4_hi, _, _, _, _⟩ := barrier_const_bounds
  by_cases h4 : s < 4
  · -- Exact equality on [2, 4)!
    have hsm1 : s - 1 < 3 := by linarith
    unfold A_bar GA B_bar B_form
    rw [if_pos hsm1, if_pos hsm1, if_neg (by linarith : ¬ s < 2), if_pos h4]
    have heq : 3 - (s - 1) = 4 - s := by ring
    rw [heq]
  · push Not at h4
    by_cases h5 : s < 5
    · -- On [4, 5): multiply by exp(a2 * (s - 4)), check derivative <= 0!
      have hsm1_ge : 3 ≤ s - 1 := by linarith
      have hsm1_lt : s - 1 < 4 := by linarith
      unfold A_bar GA B_bar
      rw [if_neg (not_lt.mpr hsm1_ge), if_pos hsm1_lt, if_neg (not_lt.mpr hsm1_ge), if_pos hsm1_lt,
        if_neg (by linarith : ¬ s < 2), if_neg (not_lt.mpr h4)]
      set x : ℝ := s - 4
      have hx0 : 0 ≤ x := by linarith
      have hx1 : x ≤ 1 := by linarith
      have hs_eq : s = 4 + x := by ring
      have hsm1_eq : s - 1 - 3 = x := by ring
      rw [hsm1_eq]
      -- Multiply by exp(a2 * x) > 0:
      suffices h : ((η - 1) * (a3 * Real.exp (-a1 * x)) +
          (η / (4 + x)) * (a3 * (Real.exp (-a1 * x) - Real.exp (-a1)) / a1 + c4 / a2)) *
          Real.exp (a2 * x) ≤ b4 by
        rw [← hs_eq] at h
        have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a2 * (s - 4))).le
        rw [mul_assoc, ← Real.exp_add, show a2 * (s - 4) + -a2 * (s - 4) = 0 by ring,
          Real.exp_zero, mul_one] at hmul
        exact hmul
      -- Rewrite LHS as (η-1)*a3*exp(0.1*x) + (η*a3/2)*(exp(0.1*x)/(4+x)) + η*C_B45*(exp(2.1*x)/(4+x))
      let CB : ℝ := c4 / a2 - a3 * Real.exp (-a1) / a1
      have hCB_eq : CB = c4 * (1 / a2 - 1 / a1) := by unfold CB c4 a1; ring
      have hCB_neg : CB < 0 := by
        rw [hCB_eq]; unfold a1 a2; nlinarith
      have hrew : ∀ t : ℝ,
          ((η - 1) * (a3 * Real.exp (-a1 * t)) +
            (η / (4 + t)) * (a3 * (Real.exp (-a1 * t) - Real.exp (-a1)) / a1 + c4 / a2)) *
            Real.exp (a2 * t) =
          (η - 1) * a3 * Real.exp ((a2 - a1) * t) +
          (η * a3 / a1) * (Real.exp ((a2 - a1) * t) / (4 + t)) +
          η * CB * (Real.exp (a2 * t) / (4 + t)) := fun t => by
        have he1 : Real.exp (-a1 * t) * Real.exp (a2 * t) = Real.exp ((a2 - a1) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [CB]
        calc ((η - 1) * (a3 * Real.exp (-a1 * t)) +
              (η / (4 + t)) * (a3 * (Real.exp (-a1 * t) - Real.exp (-a1)) / a1 + c4 / a2)) *
              Real.exp (a2 * t)
            = (η - 1) * a3 * (Real.exp (-a1 * t) * Real.exp (a2 * t)) +
              (η * a3 / a1) * ((Real.exp (-a1 * t) * Real.exp (a2 * t)) / (4 + t)) +
              η * (c4 / a2 - a3 * Real.exp (-a1) / a1) * (Real.exp (a2 * t) / (4 + t)) := by ring
          _ = _ := by rw [he1]
      rw [hrew x]
      -- Bound using:
      -- (1) exp(2.1*x)/(4+x) >= 1/4 (monotone on [0, 1]), so η*CB*(exp(2.1*x)/(4+x)) <= η*CB/4!
      -- (2) (η-1)*a3*exp(0.1*x) + (η*a3/2)*(exp(0.1*x)/(4+x)) is ANTITONE on [0, 1]!
      have hterm3 : η * CB * (Real.exp (a2 * x) / (4 + x)) ≤ η * CB * (1 / 4) := by
        have hm := exp_div_add_mono (c := a2) (k := 4) (by norm_num) (by unfold a2; norm_num)
          ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
        simp only [mul_zero, Real.exp_zero, add_zero] at hm
        have hηCB : η * CB < 0 := mul_neg_of_pos_of_neg (by unfold η; norm_num) hCB_neg
        nlinarith
      have h12_anti : AntitoneOn
          (fun t : ℝ => (η - 1) * a3 * Real.exp ((a2 - a1) * t) +
            (η * a3 / a1) * (Real.exp ((a2 - a1) * t) / (4 + t))) (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        · exact (by fun_prop : Continuous fun t : ℝ => (η - 1) * a3 * Real.exp ((a2 - a1) * t)).continuousOn.add
            (continuousOn_const.mul ((by fun_prop : Continuous fun t : ℝ => Real.exp ((a2 - a1) * t)).continuousOn.div
              (by fun_prop) (fun t ht => by linarith [ht.1])))
        · intro t ht
          have ht' := interior_subset ht
          have hlin : HasDerivAt (fun u : ℝ => Real.exp ((a2 - a1) * u))
              ((a2 - a1) * Real.exp ((a2 - a1) * t)) t :=
            ((hasDerivAt_id' t).const_mul (a2 - a1)).exp.congr_deriv (by ring)
          have h4t : HasDerivAt (fun u : ℝ => 4 + u) 1 t := by
            simpa using (hasDerivAt_const t (4 : ℝ)).fun_add (hasDerivAt_id' t)
          have h1 := hlin.const_mul ((η - 1) * a3)
          have h2 := (hlin.fun_div h4t (by linarith [ht'.1])).const_mul (η * a3 / a1)
          exact (h1.fun_add h2).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          have hlin : HasDerivAt (fun u : ℝ => Real.exp ((a2 - a1) * u))
              ((a2 - a1) * Real.exp ((a2 - a1) * t)) t :=
            ((hasDerivAt_id' t).const_mul (a2 - a1)).exp.congr_deriv (by ring)
          have h4t : HasDerivAt (fun u : ℝ => 4 + u) 1 t := by
            simpa using (hasDerivAt_const t (4 : ℝ)).fun_add (hasDerivAt_id' t)
          have h1 := hlin.const_mul ((η - 1) * a3)
          have h2 := (hlin.fun_div h4t (by linarith [ht'.1])).const_mul (η * a3 / a1)
          rw [(h1.fun_add h2).deriv]
          have hfac :
              (η - 1) * a3 * ((a2 - a1) * Real.exp ((a2 - a1) * t)) +
              η * a3 / a1 * (((a2 - a1) * Real.exp ((a2 - a1) * t) * (4 + t) - Real.exp ((a2 - a1) * t) * 1) / (4 + t) ^ 2) =
              Real.exp ((a2 - a1) * t) / (4 + t) ^ 2 *
                ((η - 1) * a3 * (a2 - a1) * (4 + t) ^ 2 + (η * a3 / a1) * ((a2 - a1) * (4 + t) - 1)) := by
            field_simp [show (4 : ℝ) + t ≠ 0 from (by linarith [ht'.1] : (0 : ℝ) < 4 + t).ne']
          rw [hfac]
          apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
          unfold η a3 a1 a2
          have ht0 : 0 ≤ t := ht'.1; have ht1 : t ≤ 1 := ht'.2
          nlinarith
      have hterm12 := h12_anti ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
      simp only [mul_zero, Real.exp_zero, add_zero, mul_one] at hterm12
      -- At x = 0: (η-1)*a3 + (η*a3/a1)/4 + η*CB/4 = (η-1)*a3 + (η/4)*TA <= b4!
      have hat0 : (η - 1) * a3 + η * a3 / a1 * (1 / 4) + η * CB * (1 / 4) ≤ b4 := by
        have hb4_eq : b4 = (η - 1) * (K_bar / 3 - 1) + (η / 4) * TA := by
          unfold b4 B_form; norm_num
        have hTA_eq : TA = a3 / a1 + CB := by unfold TA CB a1; ring
        rw [hb4_eq, hTA_eq]
        have hK3 : a3 ≤ K_bar / 3 - 1 := by unfold K_bar η a3; norm_num
        have hη1 : 0 ≤ η - 1 := by unfold η; norm_num
        have hring : (η / 4) * (a3 / a1 + CB) = η * a3 / a1 * (1 / 4) + η * CB * (1 / 4) := by ring
        nlinarith only [hK3, hη1, hring]
      linarith
    · -- On [5, ∞): contraction chk5B < 1!
      push Not at h5
      unfold A_bar GA B_bar
      rw [if_neg (by linarith : ¬ s - 1 < 3), if_neg (by linarith : ¬ s - 1 < 4),
        if_neg (by linarith : ¬ s - 1 < 3), if_neg (by linarith : ¬ s - 1 < 4),
        if_neg (by linarith : ¬ s < 2), if_neg (by linarith : ¬ s < 4)]
      have hexp_shift : Real.exp (-a2 * (s - 1 - 4)) = Real.exp a2 * Real.exp (-a2 * (s - 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_shift]
      have hfact : (η - 1) * (c4 * (Real.exp a2 * Real.exp (-a2 * (s - 4)))) +
          (η / s) * ((c4 / a2) * (Real.exp a2 * Real.exp (-a2 * (s - 4)))) =
          (c4 * Real.exp a2 * ((η - 1) + η / (a2 * s))) * Real.exp (-a2 * (s - 4)) := by ring
      rw [hfact]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      -- Bound exp(2.1) = exp(1)^2 * exp(1/10) <= 2.7183^2 * 1.1052 < 8.17!
      have he21 : Real.exp a2 ≤ 82 / 10 := by
        have h1 : Real.exp a2 = Real.exp 1 ^ 2 * Real.exp (1 / 10) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; unfold a2; norm_num
        rw [h1]
        have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
        have he01 : Real.exp (1 / 10 : ℝ) ≤ 1106 / 1000 := by
          have hinv := exp_le_inv_taylor5 (u := 1 / 10) (by norm_num) (by norm_num)
          have hnum : (1 - (1 / 10 : ℝ) + (1 / 10) ^ 2 / 2 - (1 / 10) ^ 3 / 6 +
              (1 / 10) ^ 4 / 24 - (1 / 10) ^ 5 / 120)⁻¹ ≤ 1106 / 1000 := by norm_num
          exact hinv.trans hnum
        have hsq : Real.exp 1 ^ 2 ≤ (27183 / 10000 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
        nlinarith [Real.exp_pos (1 / 10 : ℝ)]
      have hdiv_s : η / (a2 * s) ≤ η / (a2 * 5) :=
        div_le_div_of_nonneg_left (by unfold η; norm_num) (by unfold a2; norm_num) (by unfold a2; linarith)
      have hbr : (η - 1) + η / (a2 * s) ≤ 1 / 10 := by
        have : (η - 1) + η / (a2 * 5) ≤ 1 / 10 := by unfold η a2; norm_num
        linarith
      have h1 : c4 * Real.exp a2 ≤ (28421 / 1000000 : ℝ) * (82 / 10) := by
        nlinarith [Real.exp_pos a2]
      have h2 : (c4 * Real.exp a2) * ((η - 1) + η / (a2 * s)) ≤
          ((28421 / 1000000 : ℝ) * (82 / 10)) * (1 / 10) := by
        have hnn : 0 ≤ (η - 1) + η / (a2 * s) := by unfold η a2; positivity
        nlinarith [mul_pos (by linarith : (0 : ℝ) < c4) (Real.exp_pos a2)]
      linarith

-- Fixed-point inequality for A_bar split cleanly into [3, 4), [4, 5), [5, ∞)
lemma exp_neg_b2_lb : (19200 / 100000 : ℝ) ≤ Real.exp (-b2) := by
  have hsplit : Real.exp (-b2) = Real.exp (-1) * Real.exp (-(13 / 20 : ℝ)) := by
    rw [← Real.exp_add]; unfold b2; norm_num
  rw [hsplit]
  have h1 := Real.exp_neg_one_gt_d9
  have h2 : (52195 / 100000 : ℝ) ≤ Real.exp (-(13 / 20 : ℝ)) := by
    have := exp_neg_taylor5 (u := 13 / 20) (by norm_num)
    linarith [show (52195 / 100000 : ℝ) ≤ 1 - (13 / 20 : ℝ) + (13 / 20) ^ 2 / 2 -
      (13 / 20) ^ 3 / 6 + (13 / 20) ^ 4 / 24 - (13 / 20) ^ 5 / 120 by norm_num]
  nlinarith [Real.exp_pos (-1 : ℝ)]

lemma exp_neg_b3_lb : (18260 / 100000 : ℝ) ≤ Real.exp (-b3) := by
  have hsplit : Real.exp (-b3) = Real.exp (-1) * Real.exp (-(7 / 10 : ℝ)) := by
    rw [← Real.exp_add]; unfold b3; norm_num
  rw [hsplit]
  have h1 := Real.exp_neg_one_gt_d9
  have h2 : (49640 / 100000 : ℝ) ≤ Real.exp (-(7 / 10 : ℝ)) := by
    have := exp_neg_taylor5 (u := 7 / 10) (by norm_num)
    linarith [show (49640 / 100000 : ℝ) ≤ 1 - (7 / 10 : ℝ) + (7 / 10) ^ 2 / 2 -
      (7 / 10) ^ 3 / 6 + (7 / 10) ^ 4 / 24 - (7 / 10) ^ 5 / 120 by norm_num]
  nlinarith [Real.exp_pos (-1 : ℝ)]

lemma A_bar_fixedpoint_34 {s : ℝ} (hs3 : 3 ≤ s) (h4 : s < 4) :
    (η - 1) * U_bar (s - 1) + (η / s) * GB (s - 1) ≤ A_bar s := by
  obtain ⟨_, _, _, _, _, hb4_hi, hd2_lo, hd2_hi, _, hd3_hi⟩ := barrier_const_bounds
  have heb2_lo := exp_neg_b2_lb
  have heb3_lo := exp_neg_b3_lb
  have hsm1 : s - 1 < 3 := by linarith
  unfold U_bar GB A_bar
  rw [if_pos hsm1, if_pos hsm1, if_neg (not_lt.mpr hs3), if_pos h4]
  set x : ℝ := s - 3
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs_eq : s = 3 + x := by ring
  have hsm1_eq : s - 1 - 2 = x := by ring
  rw [hsm1_eq]
  suffices h : ((η - 1) * (d2 * Real.exp (-b2 * x)) +
      (η / (3 + x)) * (d2 * (Real.exp (-b2 * x) - Real.exp (-b2)) / b2 +
        d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2)) * Real.exp (a1 * x) ≤ a3 by
    rw [← hs_eq] at h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a1 * (s - 3))).le
    rw [mul_assoc, ← Real.exp_add, show a1 * (s - 3) + -a1 * (s - 3) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
    exact hmul
  let CA34 : ℝ := d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2 - d2 * Real.exp (-b2) / b2
  have hCA34_ub : CA34 ≤ -(169 / 10000 : ℝ) := by
    have hb2_val : b2 = 33 / 20 := rfl
    have hb3_val : b3 = 17 / 10 := rfl
    have ha2_val : a2 = 21 / 10 := rfl
    have h1 : d3 * (1 - Real.exp (-b3)) / b3 ≤ (19221 / 100000 : ℝ) * (1 - 18260 / 100000) / (17 / 10) := by
      have hnn : 0 ≤ 1 - Real.exp (-b3) := by linarith [Real.exp_le_one_iff.mpr (by rw [hb3_val]; norm_num : -b3 ≤ 0)]
      have hmul : d3 * (1 - Real.exp (-b3)) ≤ (19221 / 100000 : ℝ) * (1 - 18260 / 100000) := by nlinarith
      change d3 * (1 - Real.exp (-b3)) / b3 ≤ (19221 / 100000 : ℝ) * (1 - 18260 / 100000) / b3
      exact div_le_div_of_nonneg_right hmul (by rw [hb3_val]; norm_num)
    have h2 : (104670 / 100000 : ℝ) * (19200 / 100000) / (33 / 20) ≤ d2 * Real.exp (-b2) / b2 := by
      have hmul : (104670 / 100000 : ℝ) * (19200 / 100000) ≤ d2 * Real.exp (-b2) := by nlinarith
      change (104670 / 100000 : ℝ) * (19200 / 100000) / b2 ≤ d2 * Real.exp (-b2) / b2
      exact div_le_div_of_nonneg_right hmul (by rw [hb2_val]; norm_num)
    have h3 : b4 / a2 ≤ (26105 / 1000000 : ℝ) / (21 / 10) := by rw [ha2_val]; linarith
    simp only [CA34]; linarith only [h1, h2, h3]
  have hrew : ((η - 1) * (d2 * Real.exp (-b2 * x)) +
      (η / (3 + x)) * (d2 * (Real.exp (-b2 * x) - Real.exp (-b2)) / b2 +
        d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2)) * Real.exp (a1 * x) =
      (η - 1) * d2 * Real.exp ((a1 - b2) * x) +
      (η * d2 / b2) * (Real.exp ((a1 - b2) * x) / (3 + x)) +
      η * CA34 * (Real.exp (a1 * x) / (3 + x)) := by
    have he1 : Real.exp (-b2 * x) * Real.exp (a1 * x) = Real.exp ((a1 - b2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [CA34]
    calc ((η - 1) * (d2 * Real.exp (-b2 * x)) +
          (η / (3 + x)) * (d2 * (Real.exp (-b2 * x) - Real.exp (-b2)) / b2 +
            d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2)) * Real.exp (a1 * x)
        = (η - 1) * d2 * (Real.exp (-b2 * x) * Real.exp (a1 * x)) +
          (η * d2 / b2) * ((Real.exp (-b2 * x) * Real.exp (a1 * x)) / (3 + x)) +
          η * (d3 * (1 - Real.exp (-b3)) / b3 + b4 / a2 - d2 * Real.exp (-b2) / b2) *
            (Real.exp (a1 * x) / (3 + x)) := by ring
      _ = _ := by rw [he1]
  rw [hrew]
  have hm1 : MonotoneOn (fun t : ℝ => Real.exp ((a1 - b2) * t) / (3 + t)) (Set.Icc 0 1) :=
    exp_div_add_mono (by norm_num) (by unfold a1 b2; norm_num)
  have hm2 : MonotoneOn (fun t : ℝ => Real.exp (a1 * t) / (3 + t)) (Set.Icc 0 1) :=
    exp_div_add_mono (by norm_num) (by unfold a1; norm_num)
  have hseg_bound : ∀ lo hi ex1_ub ex2_lb : ℝ,
      0 ≤ lo → lo ≤ x → x ≤ hi → hi ≤ 1 →
      Real.exp ((a1 - b2) * hi) ≤ ex1_ub → ex2_lb ≤ Real.exp (a1 * lo) →
      (η - 1) * (104672 / 100000) * ex1_ub +
        (η * (104672 / 100000) / b2) * (ex1_ub / (3 + hi)) +
        η * (-(169 / 10000)) * (ex2_lb / (3 + lo)) ≤ a3 →
      (η - 1) * d2 * Real.exp ((a1 - b2) * x) +
        (η * d2 / b2) * (Real.exp ((a1 - b2) * x) / (3 + x)) +
        η * CA34 * (Real.exp (a1 * x) / (3 + x)) ≤ a3 := by
    intro lo hi ex1_ub ex2_lb hlo0 hlox hxhi hhi1 hex1 hex2 hnum
    have h_ex : Real.exp ((a1 - b2) * x) ≤ ex1_ub :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxhi (by unfold a1 b2; norm_num))).trans hex1
    have h_m1 : Real.exp ((a1 - b2) * x) / (3 + x) ≤ ex1_ub / (3 + hi) :=
      (hm1 ⟨hx0, hx1⟩ ⟨by linarith, hhi1⟩ hxhi).trans (div_le_div_of_nonneg_right hex1 (by linarith))
    have h_m2 : ex2_lb / (3 + lo) ≤ Real.exp (a1 * x) / (3 + x) :=
      (div_le_div_of_nonneg_right hex2 (by linarith)).trans (hm2 ⟨hlo0, by linarith⟩ ⟨hx0, hx1⟩ hlox)
    have ht1 : (η - 1) * d2 * Real.exp ((a1 - b2) * x) ≤ (η - 1) * (104672 / 100000) * ex1_ub := by
      have hη1 : 0 ≤ η - 1 := by unfold η; norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd2_hi.le hη1) h_ex (Real.exp_pos _).le (by nlinarith)
    have ht2 : (η * d2 / b2) * (Real.exp ((a1 - b2) * x) / (3 + x)) ≤
        (η * (104672 / 100000) / b2) * (ex1_ub / (3 + hi)) := by
      have hpos1 : 0 ≤ Real.exp ((a1 - b2) * x) / (3 + x) := by positivity
      have hpos2 : 0 ≤ η * (104672 / 100000) / b2 := by unfold η b2; norm_num
      have hle_c : η * d2 / b2 ≤ η * (104672 / 100000) / b2 := by unfold η b2; linarith
      exact mul_le_mul hle_c h_m1 hpos1 hpos2
    have ht3 : η * CA34 * (Real.exp (a1 * x) / (3 + x)) ≤ η * (-(169 / 10000)) * (ex2_lb / (3 + lo)) := by
      have hpos_m : 0 ≤ Real.exp (a1 * x) / (3 + x) := by positivity
      have h1 : η * CA34 * (Real.exp (a1 * x) / (3 + x)) ≤ η * (-(169 / 10000)) * (Real.exp (a1 * x) / (3 + x)) :=
        mul_le_mul_of_nonneg_right (by unfold η; linarith) hpos_m
      have h2 : η * (-(169 / 10000)) * (Real.exp (a1 * x) / (3 + x)) ≤ η * (-(169 / 10000)) * (ex2_lb / (3 + lo)) :=
        mul_le_mul_of_nonpos_left h_m2 (by unfold η; norm_num)
      exact h1.trans h2
    linarith only [ht1, ht2, ht3, hnum]
  by_cases hx_13 : x ≤ 1 / 3
  · apply hseg_bound 0 (1 / 3) (1124 / 1000) 1 le_rfl hx0 hx_13 (by norm_num)
    · have heq : (a1 - b2) * (1 / 3 : ℝ) = 7 / 60 := by unfold a1 b2; norm_num
      rw [heq]
      have h := exp_le_inv_taylor5 (u := 7 / 60) (by norm_num) (by norm_num)
      linarith only [h, show (1 - (7 / 60 : ℝ) + (7 / 60) ^ 2 / 2 - (7 / 60) ^ 3 / 6 +
        (7 / 60) ^ 4 / 24 - (7 / 60) ^ 5 / 120)⁻¹ ≤ 1124 / 1000 by norm_num]
    · simp
    · unfold η b2 a3; norm_num
  · by_cases hx_23 : x ≤ 2 / 3
    · apply hseg_bound (1 / 3) (2 / 3) (1263 / 1000) (1947 / 1000) (by norm_num) (by linarith) hx_23 (by norm_num)
      · have heq : (a1 - b2) * (2 / 3 : ℝ) = 7 / 30 := by unfold a1 b2; norm_num
        rw [heq]
        have h := exp_le_inv_taylor5 (u := 7 / 30) (by norm_num) (by norm_num)
        linarith only [h, show (1 - (7 / 30 : ℝ) + (7 / 30) ^ 2 / 2 - (7 / 30) ^ 3 / 6 +
          (7 / 30) ^ 4 / 24 - (7 / 30) ^ 5 / 120)⁻¹ ≤ 1263 / 1000 by norm_num]
      · have heq : a1 * (1 / 3 : ℝ) = 2 / 3 := by unfold a1; norm_num
        rw [heq]
        have h := exp_ge_taylor5 (u := 2 / 3) (by norm_num)
        linarith only [h, show (1947 / 1000 : ℝ) ≤ 1 + (2 / 3) + (2 / 3) ^ 2 / 2 +
          (2 / 3) ^ 3 / 6 + (2 / 3) ^ 4 / 24 + (2 / 3) ^ 5 / 120 by norm_num]
      · unfold η b2 a3; norm_num
    · apply hseg_bound (2 / 3) 1 (1420 / 1000) ((1947 / 1000) ^ 2) (by norm_num) (by linarith) hx1 le_rfl
      · have heq : (a1 - b2) * (1 : ℝ) = 7 / 20 := by unfold a1 b2; norm_num
        rw [heq]
        have h := exp_le_inv_taylor5 (u := 7 / 20) (by norm_num) (by norm_num)
        linarith only [h, show (1 - (7 / 20 : ℝ) + (7 / 20) ^ 2 / 2 - (7 / 20) ^ 3 / 6 +
          (7 / 20) ^ 4 / 24 - (7 / 20) ^ 5 / 120)⁻¹ ≤ 1420 / 1000 by norm_num]
      · have heq : a1 * (2 / 3 : ℝ) = 2 / 3 + 2 / 3 := by unfold a1; norm_num
        rw [heq, Real.exp_add, ← sq]
        have h := exp_ge_taylor5 (u := 2 / 3) (by norm_num)
        have h1 : (1947 / 1000 : ℝ) ≤ Real.exp (2 / 3) := by
          linarith only [h, show (1947 / 1000 : ℝ) ≤ 1 + (2 / 3) + (2 / 3) ^ 2 / 2 +
            (2 / 3) ^ 3 / 6 + (2 / 3) ^ 4 / 24 + (2 / 3) ^ 5 / 120 by norm_num]
        nlinarith only [h1]
      · unfold η b2 a3; norm_num

lemma A_bar_fixedpoint_45 {s : ℝ} (h4 : 4 ≤ s) (h5 : s < 5) :
    (η - 1) * U_bar (s - 1) + (η / s) * GB (s - 1) ≤ A_bar s := by
  obtain ⟨hc4_lo, _, _, _, _, hb4_hi, _, _, hd3_lo, hd3_hi⟩ := barrier_const_bounds
  have heb3_lo := exp_neg_b3_lb
  have hsm1_ge : 3 ≤ s - 1 := by linarith
  have hsm1_lt : s - 1 < 4 := by linarith
  unfold U_bar GB A_bar
  rw [if_neg (not_lt.mpr hsm1_ge), if_pos hsm1_lt, if_neg (not_lt.mpr hsm1_ge), if_pos hsm1_lt,
    if_neg (by linarith : ¬ s < 3), if_neg (not_lt.mpr h4)]
  set x : ℝ := s - 4
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs_eq : s = 4 + x := by ring
  have hsm1_eq : s - 1 - 3 = x := by ring
  rw [hsm1_eq]
  suffices h : ((η - 1) * (d3 * Real.exp (-b3 * x)) +
      (η / (4 + x)) * (d3 * (Real.exp (-b3 * x) - Real.exp (-b3)) / b3 + b4 / a2)) *
      Real.exp (a2 * x) ≤ c4 by
    rw [← hs_eq] at h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a2 * (s - 4))).le
    rw [mul_assoc, ← Real.exp_add, show a2 * (s - 4) + -a2 * (s - 4) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
    exact hmul
  let CA45 : ℝ := b4 / a2 - d3 * Real.exp (-b3) / b3
  have hCA45_ub : CA45 ≤ -(820 / 100000 : ℝ) := by
    have hb3_val : b3 = 17 / 10 := rfl
    have ha2_val : a2 = 21 / 10 := rfl
    have h1 : (19220 / 100000 : ℝ) * (18260 / 100000) / (17 / 10) ≤ d3 * Real.exp (-b3) / b3 := by
      have hmul : (19220 / 100000 : ℝ) * (18260 / 100000) ≤ d3 * Real.exp (-b3) := by nlinarith
      change (19220 / 100000 : ℝ) * (18260 / 100000) / b3 ≤ d3 * Real.exp (-b3) / b3
      exact div_le_div_of_nonneg_right hmul (by rw [hb3_val]; norm_num)
    have h2 : b4 / a2 ≤ (26105 / 1000000 : ℝ) / (21 / 10) := by rw [ha2_val]; linarith
    simp only [CA45]; linarith only [h1, h2]
  have hrew : ((η - 1) * (d3 * Real.exp (-b3 * x)) +
      (η / (4 + x)) * (d3 * (Real.exp (-b3 * x) - Real.exp (-b3)) / b3 + b4 / a2)) *
      Real.exp (a2 * x) =
      (η - 1) * d3 * Real.exp ((a2 - b3) * x) +
      (η * d3 / b3) * (Real.exp ((a2 - b3) * x) / (4 + x)) +
      η * CA45 * (Real.exp (a2 * x) / (4 + x)) := by
    have he1 : Real.exp (-b3 * x) * Real.exp (a2 * x) = Real.exp ((a2 - b3) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [CA45]
    calc ((η - 1) * (d3 * Real.exp (-b3 * x)) +
          (η / (4 + x)) * (d3 * (Real.exp (-b3 * x) - Real.exp (-b3)) / b3 + b4 / a2)) *
          Real.exp (a2 * x)
        = (η - 1) * d3 * (Real.exp (-b3 * x) * Real.exp (a2 * x)) +
          (η * d3 / b3) * ((Real.exp (-b3 * x) * Real.exp (a2 * x)) / (4 + x)) +
          η * (b4 / a2 - d3 * Real.exp (-b3) / b3) * (Real.exp (a2 * x) / (4 + x)) := by ring
      _ = _ := by rw [he1]
  rw [hrew]
  have hm1 : MonotoneOn (fun t : ℝ => Real.exp ((a2 - b3) * t) / (4 + t)) (Set.Icc 0 1) :=
    exp_div_add_mono (by norm_num) (by unfold a2 b3; norm_num)
  have hm2 : MonotoneOn (fun t : ℝ => Real.exp (a2 * t) / (4 + t)) (Set.Icc 0 1) :=
    exp_div_add_mono (by norm_num) (by unfold a2; norm_num)
  have hseg_bound : ∀ lo hi ex1_ub ex2_lb : ℝ,
      0 ≤ lo → lo ≤ x → x ≤ hi → hi ≤ 1 →
      Real.exp ((a2 - b3) * hi) ≤ ex1_ub → ex2_lb ≤ Real.exp (a2 * lo) →
      (η - 1) * (19221 / 100000) * ex1_ub +
        (η * (19221 / 100000) / b3) * (ex1_ub / (4 + hi)) +
        η * (-(820 / 100000)) * (ex2_lb / (4 + lo)) ≤ 28420 / 1000000 →
      (η - 1) * d3 * Real.exp ((a2 - b3) * x) +
        (η * d3 / b3) * (Real.exp ((a2 - b3) * x) / (4 + x)) +
        η * CA45 * (Real.exp (a2 * x) / (4 + x)) ≤ c4 := by
    intro lo hi ex1_ub ex2_lb hlo0 hlox hxhi hhi1 hex1 hex2 hnum
    have h_ex : Real.exp ((a2 - b3) * x) ≤ ex1_ub :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxhi (by unfold a2 b3; norm_num))).trans hex1
    have h_m1 : Real.exp ((a2 - b3) * x) / (4 + x) ≤ ex1_ub / (4 + hi) :=
      (hm1 ⟨hx0, hx1⟩ ⟨by linarith, hhi1⟩ hxhi).trans (div_le_div_of_nonneg_right hex1 (by linarith))
    have h_m2 : ex2_lb / (4 + lo) ≤ Real.exp (a2 * x) / (4 + x) :=
      (div_le_div_of_nonneg_right hex2 (by linarith)).trans (hm2 ⟨hlo0, by linarith⟩ ⟨hx0, hx1⟩ hlox)
    have ht1 : (η - 1) * d3 * Real.exp ((a2 - b3) * x) ≤ (η - 1) * (19221 / 100000) * ex1_ub := by
      have hη1 : 0 ≤ η - 1 := by unfold η; norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd3_hi.le hη1) h_ex (Real.exp_pos _).le (by nlinarith)
    have ht2 : (η * d3 / b3) * (Real.exp ((a2 - b3) * x) / (4 + x)) ≤
        (η * (19221 / 100000) / b3) * (ex1_ub / (4 + hi)) := by
      have hpos1 : 0 ≤ Real.exp ((a2 - b3) * x) / (4 + x) := by positivity
      have hpos2 : 0 ≤ η * (19221 / 100000) / b3 := by unfold η b3; norm_num
      have hle_c : η * d3 / b3 ≤ η * (19221 / 100000) / b3 := by unfold η b3; linarith
      exact mul_le_mul hle_c h_m1 hpos1 hpos2
    have ht3 : η * CA45 * (Real.exp (a2 * x) / (4 + x)) ≤ η * (-(820 / 100000)) * (ex2_lb / (4 + lo)) := by
      have hpos_m : 0 ≤ Real.exp (a2 * x) / (4 + x) := by positivity
      have h1 : η * CA45 * (Real.exp (a2 * x) / (4 + x)) ≤ η * (-(820 / 100000)) * (Real.exp (a2 * x) / (4 + x)) :=
        mul_le_mul_of_nonneg_right (by unfold η; linarith) hpos_m
      have h2 : η * (-(820 / 100000)) * (Real.exp (a2 * x) / (4 + x)) ≤
          η * (-(820 / 100000)) * (ex2_lb / (4 + lo)) :=
        mul_le_mul_of_nonpos_left h_m2 (by unfold η; norm_num)
      exact h1.trans h2
    linarith only [ht1, ht2, ht3, hnum, hc4_lo]
  by_cases hx_13 : x ≤ 1 / 3
  · apply hseg_bound 0 (1 / 3) (1143 / 1000) 1 le_rfl hx0 hx_13 (by norm_num)
    · have heq : (a2 - b3) * (1 / 3 : ℝ) = 2 / 15 := by unfold a2 b3; norm_num
      rw [heq]
      have h := exp_le_inv_taylor5 (u := 2 / 15) (by norm_num) (by norm_num)
      linarith only [h, show (1 - (2 / 15 : ℝ) + (2 / 15) ^ 2 / 2 - (2 / 15) ^ 3 / 6 +
        (2 / 15) ^ 4 / 24 - (2 / 15) ^ 5 / 120)⁻¹ ≤ 1143 / 1000 by norm_num]
    · simp
    · unfold η b3; norm_num
  · by_cases hx_23 : x ≤ 2 / 3
    · apply hseg_bound (1 / 3) (2 / 3) (1306 / 1000) (2013 / 1000) (by norm_num) (by linarith) hx_23 (by norm_num)
      · have heq : (a2 - b3) * (2 / 3 : ℝ) = 4 / 15 := by unfold a2 b3; norm_num
        rw [heq]
        have h := exp_le_inv_taylor5 (u := 4 / 15) (by norm_num) (by norm_num)
        linarith only [h, show (1 - (4 / 15 : ℝ) + (4 / 15) ^ 2 / 2 - (4 / 15) ^ 3 / 6 +
          (4 / 15) ^ 4 / 24 - (4 / 15) ^ 5 / 120)⁻¹ ≤ 1306 / 1000 by norm_num]
      · have heq : a2 * (1 / 3 : ℝ) = 7 / 10 := by unfold a2; norm_num
        rw [heq]
        have h := exp_ge_taylor5 (u := 7 / 10) (by norm_num)
        linarith only [h, show (2013 / 1000 : ℝ) ≤ 1 + (7 / 10) + (7 / 10) ^ 2 / 2 +
          (7 / 10) ^ 3 / 6 + (7 / 10) ^ 4 / 24 + (7 / 10) ^ 5 / 120 by norm_num]
      · unfold η b3; norm_num
    · apply hseg_bound (2 / 3) 1 (1492 / 1000) ((2013 / 1000) ^ 2) (by norm_num) (by linarith) hx1 le_rfl
      · have heq : (a2 - b3) * (1 : ℝ) = 2 / 5 := by unfold a2 b3; norm_num
        rw [heq]
        have h := exp_le_inv_taylor5 (u := 2 / 5) (by norm_num) (by norm_num)
        linarith only [h, show (1 - (2 / 5 : ℝ) + (2 / 5) ^ 2 / 2 - (2 / 5) ^ 3 / 6 +
          (2 / 5) ^ 4 / 24 - (2 / 5) ^ 5 / 120)⁻¹ ≤ 1492 / 1000 by norm_num]
      · have heq : a2 * (2 / 3 : ℝ) = 7 / 10 + 7 / 10 := by unfold a2; norm_num
        rw [heq, Real.exp_add, ← sq]
        have h := exp_ge_taylor5 (u := 7 / 10) (by norm_num)
        have h1 : (2013 / 1000 : ℝ) ≤ Real.exp (7 / 10) := by
          linarith only [h, show (2013 / 1000 : ℝ) ≤ 1 + (7 / 10) + (7 / 10) ^ 2 / 2 +
            (7 / 10) ^ 3 / 6 + (7 / 10) ^ 4 / 24 + (7 / 10) ^ 5 / 120 by norm_num]
        nlinarith only [h1]
      · unfold η b3; norm_num

lemma A_bar_fixedpoint {s : ℝ} (hs3 : 3 ≤ s) :
    (η - 1) * B_bar (s - 1) + (η / s) * GB (s - 1) ≤ A_bar s := by
  obtain ⟨hc4_lo, _, _, _, hb4_lo, hb4_hi, _, _, _, _⟩ := barrier_const_bounds
  have hBU : B_bar (s - 1) ≤ U_bar (s - 1) := B_bar_le_U_bar (by linarith)
  have hstep_U : (η - 1) * B_bar (s - 1) + (η / s) * GB (s - 1) ≤
      (η - 1) * U_bar (s - 1) + (η / s) * GB (s - 1) := by
    have : 0 ≤ η - 1 := by unfold η; norm_num
    nlinarith
  refine hstep_U.trans ?_
  by_cases h4 : s < 4
  · exact A_bar_fixedpoint_34 hs3 h4
  · push Not at h4
    by_cases h5 : s < 5
    · exact A_bar_fixedpoint_45 h4 h5
    · -- Case s >= 5: contraction chk5A < 1!
      push Not at h5
      unfold U_bar GB A_bar
      rw [if_neg (by linarith : ¬ s - 1 < 3), if_neg (by linarith : ¬ s - 1 < 4),
        if_neg (by linarith : ¬ s - 1 < 3), if_neg (by linarith : ¬ s - 1 < 4),
        if_neg (by linarith : ¬ s < 3), if_neg (by linarith : ¬ s < 4)]
      have hexp_shift : Real.exp (-a2 * (s - 1 - 4)) = Real.exp a2 * Real.exp (-a2 * (s - 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_shift]
      have hfact : (η - 1) * (b4 * (Real.exp a2 * Real.exp (-a2 * (s - 4)))) +
          (η / s) * ((b4 / a2) * (Real.exp a2 * Real.exp (-a2 * (s - 4)))) =
          (b4 * Real.exp a2 * ((η - 1) + η / (a2 * s))) * Real.exp (-a2 * (s - 4)) := by ring
      rw [hfact]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have he21 : Real.exp a2 ≤ 82 / 10 := by
        have h1 : Real.exp a2 = Real.exp 1 ^ 2 * Real.exp (1 / 10) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; unfold a2; norm_num
        rw [h1]
        have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
        have he01 : Real.exp (1 / 10 : ℝ) ≤ 1106 / 1000 := by
          have hinv := exp_le_inv_taylor5 (u := 1 / 10) (by norm_num) (by norm_num)
          exact hinv.trans (by norm_num)
        have hsq : Real.exp 1 ^ 2 ≤ (27183 / 10000 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
        nlinarith [Real.exp_pos (1 / 10 : ℝ)]
      have hdiv_s : η / (a2 * s) ≤ η / (a2 * 5) :=
        div_le_div_of_nonneg_left (by unfold η; norm_num) (by unfold a2; norm_num) (by unfold a2; linarith)
      have hbr : (η - 1) + η / (a2 * s) ≤ 1 / 10 := by
        have : (η - 1) + η / (a2 * 5) ≤ 1 / 10 := by unfold η a2; norm_num
        linarith
      have h1 : b4 * Real.exp a2 ≤ (26105 / 1000000 : ℝ) * (82 / 10) := by
        nlinarith [Real.exp_pos a2]
      have h2 : (b4 * Real.exp a2) * ((η - 1) + η / (a2 * s)) ≤
          ((26105 / 1000000 : ℝ) * (82 / 10)) * (1 / 10) := by
        have hnn : 0 ≤ (η - 1) + η / (a2 * s) := by unfold η a2; positivity
        nlinarith [mul_pos (by linarith : (0 : ℝ) < b4) (Real.exp_pos a2)]
      linarith

-- The 15-line two-step discrete summation-by-parts master lemma!
lemma sbp_barrier_step {y0 t : ℕ} (hy : 3 ≤ y0) (ht : y0 ≤ t) {X : ℝ}
    (hX_ge : (t : ℝ) ^ 2 ≤ X)
    (hV_ratio : ∀ k ∈ Finset.Ico y0 t,
      V_tail y0 k / V_tail y0 t ≤ η * (Real.log t / Real.log (k + 1 : ℕ)))
    (hV_y0 : V_tail y0 y0 / V_tail y0 t ≤ η * (Real.log t / Real.log y0))
    {f G : ℝ → ℝ}
    (hf_nn : ∀ r, 0 < r → 0 ≤ f r)
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (r0 : ℝ) (hr0 : 0 < r0)
    (hG_nn : ∀ r, r0 ≤ r → 0 ≤ G r)
    (hG_step : ∀ r1 r2, r0 ≤ r1 → r1 ≤ r2 → (r2 - r1) * f r2 ≤ G r1 - G r2)
    (hr_low : r0 ≤ Real.log X / Real.log t - 1) :
    (∑ p ∈ oddPrimesIoc y0 t, (V_tail y0 (p - 1) / ((p : ℝ) - 1)) * f (Real.log X / Real.log p - 1)) /
      V_tail y0 t ≤
      (η - 1) * f (Real.log X / Real.log t - 1) +
      (η / (Real.log X / Real.log t)) * G (Real.log X / Real.log t - 1) := by
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlogy0 : 0 < Real.log y0 := Real.log_pos (by exact_mod_cast (by omega : 1 < y0))
  have hlogX : 0 < Real.log X := by
    have ht2 : (1 : ℝ) < (t : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
      nlinarith
    exact Real.log_pos (lt_of_lt_of_le ht2 hX_ge)
  set s : ℝ := Real.log X / Real.log t
  have hs_pos : 0 < s := div_pos hlogX hlogt
  let v : ℕ → ℝ := fun k => V_tail y0 k
  let u : ℕ → ℝ := fun k => Real.log X / Real.log k
  let a : ℕ → ℝ := fun k => f (u k - 1)
  have hu_ge : ∀ k : ℕ, y0 ≤ k → k ≤ t → r0 + 1 ≤ u k := by
    intro k hk1 hk2
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log k ≤ Real.log t :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk2)
    have hs_ge : r0 + 1 ≤ s := by linarith
    calc r0 + 1 ≤ s := hs_ge
      _ = Real.log X / Real.log t := rfl
      _ ≤ Real.log X / Real.log k := div_le_div_of_nonneg_left hlogX.le hlk hle
  have hu_anti : ∀ k : ℕ, y0 ≤ k → u (k + 1) ≤ u k := by
    intro k hk
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    exact div_le_div_of_nonneg_left hlogX.le hlk hle
  have ha_mono : ∀ k ∈ Finset.Ico y0 t, 0 ≤ a (k + 1) - a k := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [sub_nonneg]
    have h1 : 0 < u (k + 1) - 1 := by linarith [hu_ge (k + 1) (by omega) hk.2]
    have h2 : 0 < u k - 1 := by linarith [hu_ge k hk.1 hk.2.le]
    exact hf_anti h1 h2 (by linarith [hu_anti k hk.1])
  -- Step 1: Rewrite prime sum as sum over Ioc y0 t of (v(k-1) - v(k)) * a(k)
  have hsum_eq : ∑ p ∈ oddPrimesIoc y0 t, (V_tail y0 (p - 1) / ((p : ℝ) - 1)) * f (Real.log X / Real.log p - 1) =
      ∑ k ∈ Finset.Ioc y0 t, (v (k - 1) - v k) * a k := by
    have hfilt : oddPrimesIoc y0 t = (Finset.Ioc y0 t).filter Nat.Prime := by
      ext p; simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, _, hp⟩; exact ⟨h1, hp⟩
      · rintro ⟨h1, hp⟩; exact ⟨h1, by omega, hp⟩
    rw [hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    have hstep := V_tail_step y0 k (by omega) hk.1
    simp only [v, a, u]
    rw [hstep]
    split_ifs <;> simp
  -- Exact summation by parts 1: ∑_{k ∈ Ioc y0 t} (v(k-1) - v(k)) a(k) = v(y0) a(y0) - v(t) a(t) + ∑_{k ∈ Ico y0 t} v(k) (a(k+1) - a(k))
  have hsbp1 : ∑ k ∈ Finset.Ioc y0 t, (v (k - 1) - v k) * a k =
      v y0 * a y0 - v t * a t + ∑ k ∈ Finset.Ico y0 t, v k * (a (k + 1) - a k) := by
    have h := sum_by_parts_Ioc y0 t ht (fun k => -v k) a
    have h1 : ∑ k ∈ Finset.Ioc y0 t, (-v k - -v (k - 1)) * a k =
        ∑ k ∈ Finset.Ioc y0 t, (v (k - 1) - v k) * a k := by
      apply Finset.sum_congr rfl; intro k _; ring
    have h2 : ∑ k ∈ Finset.Ico y0 t, -v k * (a k - a (k + 1)) =
        ∑ k ∈ Finset.Ico y0 t, v k * (a (k + 1) - a k) := by
      apply Finset.sum_congr rfl; intro k _; ring
    linarith
  -- Exact summation by parts 2: ∑_{k ∈ Ico y0 t} u(k+1) * (a(k+1) - a(k)) = u(t) a(t) - u(y0) a(y0) + ∑_{k ∈ Ico y0 t} (u(k) - u(k+1)) a(k)
  have hsbp2 : ∑ k ∈ Finset.Ico y0 t, u (k + 1) * (a (k + 1) - a k) =
      u t * a t - u y0 * a y0 + ∑ k ∈ Finset.Ico y0 t, (u k - u (k + 1)) * a k := by
    have hident : ∀ m : ℕ, y0 ≤ m →
        ∑ k ∈ Finset.Ico y0 m, u (k + 1) * (a (k + 1) - a k) =
        u m * a m - u y0 * a y0 + ∑ k ∈ Finset.Ico y0 m, (u k - u (k + 1)) * a k := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hEq : y0 = r + 1
        · subst hEq; simp
        · have hr : y0 ≤ r := by omega
          have hIco : Finset.Ico y0 (r + 1) = insert r (Finset.Ico y0 r) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          have hnot : r ∉ Finset.Ico y0 r := by simp
          rw [hIco, Finset.sum_insert hnot, Finset.sum_insert hnot, ih hr]
          ring
    exact hident t ht
  have hvt_pos : 0 < v t := V_tail_pos y0 t
  -- Divide hsbp1 by v t and apply hV_ratio and hV_y0
  have hdiv : (∑ k ∈ Finset.Ioc y0 t, (v (k - 1) - v k) * a k) / v t =
      (v y0 / v t) * a y0 - a t + ∑ k ∈ Finset.Ico y0 t, (v k / v t) * (a (k + 1) - a k) := by
    rw [hsbp1, add_div, sub_div, Finset.sum_div]
    congr 1
    · rw [mul_div_right_comm, mul_div_cancel_left₀ _ hvt_pos.ne']
    · apply Finset.sum_congr rfl; intro k _; rw [mul_div_right_comm]
  have hterm_le : ∑ k ∈ Finset.Ico y0 t, (v k / v t) * (a (k + 1) - a k) ≤
      (η / s) * ∑ k ∈ Finset.Ico y0 t, u (k + 1) * (a (k + 1) - a k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hVk := hV_ratio k hk
    have hrel : η * (Real.log t / Real.log (k + 1 : ℕ)) = (η / s) * u (k + 1) := by
      simp only [s, u]; field_simp [hlogt.ne', hlogX.ne']
    rw [← mul_assoc, ← hrel]
    exact mul_le_mul_of_nonneg_right hVk (ha_mono k hk)
  have hbd_y0 : (v y0 / v t) * a y0 ≤ (η / s) * (u y0 * a y0) := by
    have hrel : η * (Real.log t / Real.log y0) = (η / s) * u y0 := by
      simp only [s, u]; field_simp [hlogt.ne', hlogX.ne']
    rw [← mul_assoc, ← hrel]
    exact mul_le_mul_of_nonneg_right hV_y0 (hf_nn _ (by linarith [hu_ge y0 le_rfl ht]))
  -- Bound ∑ (u k - u (k+1)) * a k <= G (s - 1) - G (u y0 - 1) <= G (s - 1)
  have hint_le : ∑ k ∈ Finset.Ico y0 t, (u k - u (k + 1)) * a k ≤ G (s - 1) := by
    calc ∑ k ∈ Finset.Ico y0 t, (u k - u (k + 1)) * a k
        ≤ ∑ k ∈ Finset.Ico y0 t, (G (u (k + 1) - 1) - G (u k - 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have h1 : r0 ≤ u (k + 1) - 1 := by linarith [hu_ge (k + 1) (by omega) hk.2]
          have h2 : u (k + 1) - 1 ≤ u k - 1 := by linarith [hu_anti k hk.1]
          have heq : (u k - 1) - (u (k + 1) - 1) = u k - u (k + 1) := by ring
          have hs_step := hG_step (u (k + 1) - 1) (u k - 1) h1 h2
          rw [heq] at hs_step
          exact hs_step
      _ = G (u t - 1) - G (u y0 - 1) := by
          have := sum_Ico_telescope y0 t ht (fun k => -G (u k - 1))
          simp only [neg_sub_neg] at this; linarith
      _ ≤ G (s - 1) := by
          have hG0 : 0 ≤ G (u y0 - 1) := hG_nn _ (by linarith [hu_ge y0 le_rfl ht])
          have hut : u t = s := rfl
          rw [hut]; linarith
  -- Put everything together!
  rw [hsum_eq, hdiv]
  have hηs_nn : 0 ≤ η / s := div_nonneg (by unfold η; norm_num) hs_pos.le
  have hut : u t = s := rfl
  have hcancel : (η / s) * (u t * a t) - a t = (η - 1) * f (s - 1) := by
    simp only [hut, a]; field_simp [hs_pos.ne']
  rw [hsbp2, mul_add, mul_sub] at hterm_le
  have hfinal := mul_le_mul_of_nonneg_left hint_le hηs_nn
  linarith only [hbd_y0, hterm_le, hcancel, hfinal]

-- Master E± Induction!
lemma rosser_E_bounds {y0 z : ℕ} (hy : 10000 ≤ y0) (_hyz : y0 ≤ z)
    (hV_ratio : ∀ w t : ℕ, y0 ≤ w → w ≤ t → t ≤ z →
      V_tail y0 w / V_tail y0 t ≤ η * (Real.log t / Real.log (w + 1 : ℕ)))
    (hV_y0 : ∀ t : ℕ, y0 ≤ t → t ≤ z →
      V_tail y0 y0 / V_tail y0 t ≤ η * (Real.log t / Real.log y0)) :
    ∀ t : ℕ, y0 ≤ t → t ≤ z → ∀ X : ℝ, (t : ℝ) ≤ X →
      E_plus y0 t X ≤ V_tail y0 t * A_bar (Real.log X / Real.log t) ∧
      E_minus y0 t X ≤ V_tail y0 t * B_bar (Real.log X / Real.log t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hyt htz X hXt
    have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hX_pos : 0 < X := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < t)) hXt
    have hlogX_pos : 0 < Real.log X := Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < t)) hXt)
    have hs1 : 1 ≤ Real.log X / Real.log t := by
      rw [one_le_div hlogt]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) hXt
    set s : ℝ := Real.log X / Real.log t
    constructor
    · -- Part A: E_plus y0 t X <= V_tail y0 t * A_bar s
      by_cases ht3 : (t : ℝ) ^ 3 ≤ X
      · -- s >= 3: use E_plus_rec_ge3 + sbp_barrier_step + A_bar_fixedpoint!
        have hs3 : 3 ≤ s := by
          rw [le_div_iff₀ hlogt]
          have h1 := Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < t) 3)
            (show ((t ^ 3 : ℕ) : ℝ) ≤ X by simpa using ht3)
          rw [Nat.cast_pow, Real.log_pow] at h1
          push_cast at h1; linarith
        have ht2 : (t : ℝ) ^ 2 ≤ X := by
          have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
          nlinarith
        rw [E_plus_rec_ge3 (by omega) hyt X ht3]
        have hsum_le : ∑ p ∈ oddPrimesIoc y0 t, E_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) ≤
            ∑ p ∈ oddPrimesIoc y0 t,
              (V_tail y0 (p - 1) / ((p : ℝ) - 1)) * B_bar (Real.log X / Real.log p - 1) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.2.pos
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
            linarith
          have hp_le_t : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
          have hXp_ge : ((p - 1 : ℕ) : ℝ) ≤ X / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
            have hp2 : (p : ℝ) ^ 2 ≤ X := by
              have : (p : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
              linarith
            nlinarith
          have hIH := (ih (p - 1) (by omega) (by omega) (by omega) (X / (p : ℝ)) hXp_ge).2
          have hlogpm1 : 0 < Real.log (p - 1 : ℕ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
          have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.2.2.one_lt)
          have hs_comp : Real.log X / Real.log p - 1 ≤ Real.log (X / (p : ℝ)) / Real.log (p - 1 : ℕ) := by
            rw [Real.log_div hX_pos.ne' hp_pos.ne']
            have hsub_nn : 0 ≤ Real.log X - Real.log p := by
              have : (p : ℝ) ≤ X := by nlinarith [show (1 : ℝ) ≤ p by linarith]
              linarith [Real.log_le_log hp_pos this]
            have hlog_le : Real.log (p - 1 : ℕ) ≤ Real.log p :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < p - 1)) (by exact_mod_cast Nat.sub_le p 1)
            calc Real.log X / Real.log p - 1
                = (Real.log X - Real.log p) / Real.log p := by field_simp [hlogp.ne']
              _ ≤ (Real.log X - Real.log p) / Real.log (p - 1 : ℕ) :=
                div_le_div_of_nonneg_left hsub_nn hlogpm1 hlog_le
          have hB_mono : B_bar (Real.log (X / (p : ℝ)) / Real.log (p - 1 : ℕ)) ≤
              B_bar (Real.log X / Real.log p - 1) := by
            have hpos1 : 0 < Real.log X / Real.log p - 1 := by
              have : 3 ≤ Real.log X / Real.log p :=
                hs3.trans (div_le_div_of_nonneg_left hlogX_pos.le
                  hlogp (Real.log_le_log hp_pos hp_le_t))
              linarith
            exact B_bar_anti hpos1 (lt_of_lt_of_le hpos1 hs_comp) hs_comp
          have hstep : E_minus y0 (p - 1) (X / (p : ℝ)) ≤
              V_tail y0 (p - 1) * B_bar (Real.log X / Real.log p - 1) :=
            hIH.trans (mul_le_mul_of_nonneg_left hB_mono (V_tail_pos y0 (p - 1)).le)
          rw [← mul_div_right_comm]
          exact div_le_div_of_nonneg_right hstep hp1_pos.le
        have hsbp := sbp_barrier_step (by omega) hyt ht2
          (fun k hk => hV_ratio k t (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2.le htz)
          (hV_y0 t hyt htz)
          (fun _ _ => B_bar_nonneg) B_bar_anti
          2 (by norm_num)
          (fun _ hr => GB_nonneg hr)
          (fun _ _ hr1 h12 => GB_step hr1 h12)
          (by linarith)
        have hfp := A_bar_fixedpoint hs3
        have hVt_pos : 0 < V_tail y0 t := V_tail_pos y0 t
        have hdiv_le : (∑ p ∈ oddPrimesIoc y0 t, E_minus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1)) / V_tail y0 t ≤
            A_bar s :=
          (div_le_div_of_nonneg_right hsum_le hVt_pos.le).trans (hsbp.trans hfp)
        rw [mul_comm (V_tail y0 t)]
        exact (div_le_iff₀ hVt_pos).mp hdiv_le
      · -- s < 3: handle t = y0 directly, otherwise cutoff at t₁ = max y0 ⌊X ^ (1/3)⌋₊
        by_cases hteq : t = y0
        · rw [hteq]
          have hE0 : E_plus y0 y0 X = 0 := by
            unfold E_plus M_plus
            rw [D_plus_eq y0 y0 X le_rfl]
            simp [oddPrimesIoc, V_tail_self]
          rw [hE0]
          exact mul_nonneg (V_tail_pos y0 y0).le (A_bar_nonneg (by linarith))
        have hy_lt : y0 < t := by omega
        have hs3 : s < 3 := by
          rw [div_lt_iff₀ hlogt]
          have hlt : X < ((t ^ 3 : ℕ) : ℝ) := by push_cast; linarith
          have h1 := Real.log_lt_log hX_pos hlt
          rw [Nat.cast_pow, Real.log_pow] at h1
          push_cast at h1; linarith
        let t₁ : ℕ := max y0 ⌊X ^ (1 / 3 : ℝ)⌋₊
        have ht₁_ge : y0 ≤ t₁ := le_max_left _ _
        have hpowX3 : (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        have ht₁_lt : t₁ < t := by
          have hfl_lt : ⌊X ^ (1 / 3 : ℝ)⌋₊ < t := by
            by_contra hge
            push Not at hge
            have hle : (t : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
              (Nat.cast_le.mpr hge).trans (Nat.floor_le (Real.rpow_nonneg hX_pos.le _))
            have h3 : (t : ℝ) ^ 3 ≤ (X ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
            rw [hpowX3] at h3
            exact ht3 h3
          exact max_lt hy_lt hfl_lt
        have hcut : ∀ p : ℕ, t₁ < p → ¬ (p : ℝ) ^ 3 ≤ X := by
          intro p hp hp3
          have hle : (p : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
            have h1 : ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hp3 (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
            norm_num at h1; exact h1
          have hfl : p ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor hle
          have : ⌊X ^ (1 / 3 : ℝ)⌋₊ ≤ t₁ := le_max_right _ _
          omega
        rw [E_plus_cutoff (by omega) ht₁_ge ht₁_lt.le X hcut]
        -- Bound E_plus y0 t₁ X <= V_tail y0 t₁ * a3!
        have hEt1 : E_plus y0 t₁ X ≤ V_tail y0 t₁ * a3 := by
          by_cases hEq : t₁ = y0
          · rw [hEq]
            have hE0 : E_plus y0 y0 X = 0 := by
              unfold E_plus M_plus
              rw [D_plus_eq y0 y0 X le_rfl]
              simp [oddPrimesIoc, V_tail_self]
            rw [hE0, V_tail_self, one_mul]
            unfold a3; norm_num
          · have hfl_gt : y0 < ⌊X ^ (1 / 3 : ℝ)⌋₊ := by
              by_contra hle; exact hEq (max_eq_left (by omega))
            have ht1_eq : t₁ = ⌊X ^ (1 / 3 : ℝ)⌋₊ := max_eq_right hfl_gt.le
            have ht1_3 : (t₁ : ℝ) ^ 3 ≤ X := by
              rw [ht1_eq]
              have hle := Nat.floor_le (Real.rpow_nonneg hX_pos.le (1 / 3 : ℝ))
              have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
              rw [hpowX3] at h3; exact h3
            have ht1_leX : (t₁ : ℝ) ≤ X := by
              have h1 : (1 : ℝ) ≤ t₁ := by exact_mod_cast (by omega : 1 ≤ t₁)
              have h2 : (t₁ : ℝ) ≤ (t₁ : ℝ) ^ 2 := by nlinarith
              have h3 : (t₁ : ℝ) ^ 2 ≤ (t₁ : ℝ) ^ 3 := by nlinarith
              linarith
            have hIH := (ih t₁ ht₁_lt ht₁_ge (ht₁_lt.le.trans htz) X ht1_leX).1
            have hs_t1 : 3 ≤ Real.log X / Real.log t₁ := by
              have hlt1 : 0 < Real.log t₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))
              rw [le_div_iff₀ hlt1]
              have h1 := Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < t₁) 3)
                (show ((t₁ ^ 3 : ℕ) : ℝ) ≤ X by simpa using ht1_3)
              rw [Nat.cast_pow, Real.log_pow] at h1; push_cast at h1; linarith
            have hA_le : A_bar (Real.log X / Real.log t₁) ≤ a3 := by
              have h1 := A_bar_anti (by norm_num : (0 : ℝ) < 3)
                (show (0 : ℝ) < Real.log X / Real.log t₁ by linarith) hs_t1
              have h3 : A_bar 3 = a3 := by
                unfold A_bar; simp [show (3 : ℝ) < 4 by norm_num]
              linarith
            exact hIH.trans (mul_le_mul_of_nonneg_left hA_le (V_tail_pos y0 t₁).le)
        -- Bound V_tail y0 t₁ / V_tail y0 t <= η * (3 / s)
        have hVt1_ratio : V_tail y0 t₁ / V_tail y0 t ≤ η * (3 / s) := by
          have h1 := hV_ratio t₁ t ht₁_ge ht₁_lt.le htz
          have hlt1p1 : Real.log X / 3 < Real.log (t₁ + 1 : ℕ) := by
            have hfl_le : ⌊X ^ (1 / 3 : ℝ)⌋₊ ≤ t₁ := le_max_right _ _
            have hlt_x : X ^ (1 / 3 : ℝ) < ((t₁ + 1 : ℕ) : ℝ) := by
              have := Nat.lt_floor_add_one (X ^ (1 / 3 : ℝ))
              have : (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ t₁ := by exact_mod_cast hfl_le
              push_cast; linarith
            have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) hlt_x
            rw [Real.log_rpow hX_pos] at hlog_lt
            linarith
          have hlog_div : Real.log t / Real.log (t₁ + 1 : ℕ) ≤ 3 / s := by
            have hlt1p1_pos : 0 < Real.log (t₁ + 1 : ℕ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < t₁ + 1))
            simp only [s]
            rw [div_div_eq_mul_div, div_le_div_iff₀ hlt1p1_pos hlogX_pos]
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left hlog_div (by unfold η; norm_num))
        have hVt_pos : 0 < V_tail y0 t := V_tail_pos y0 t
        have hA_eq : A_bar s = 3 * η * (a3 + 1) / s - 1 := by
          unfold A_bar K_bar; rw [if_pos hs3]
        rw [hA_eq]
        have hVt1_le : V_tail y0 t₁ ≤ V_tail y0 t * (η * (3 / s)) := by
          linarith [(div_le_iff₀ hVt_pos).mp hVt1_ratio]
        have hmul := mul_le_mul_of_nonneg_right hVt1_le (by unfold a3; norm_num : (0 : ℝ) ≤ a3 + 1)
        have hring : V_tail y0 t * (η * (3 / s)) * (a3 + 1) - V_tail y0 t =
            V_tail y0 t * (3 * η * (a3 + 1) / s - 1) := by ring
        linarith
    · -- Part B: E_minus y0 t X <= V_tail y0 t * B_bar s
      by_cases ht2 : (t : ℝ) ^ 2 ≤ X
      · -- s >= 2: use E_minus_rec + sbp_barrier_step + B_bar_fixedpoint!
        have hs2 : 2 ≤ s := by
          rw [le_div_iff₀ hlogt]
          have h1 := Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < t) 2)
            (show ((t ^ 2 : ℕ) : ℝ) ≤ X by simpa using ht2)
          rw [Nat.cast_pow, Real.log_pow] at h1
          push_cast at h1; linarith
        rw [E_minus_rec (by omega) hyt X ht2]
        have hsum_le : ∑ p ∈ oddPrimesIoc y0 t, E_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1) ≤
            ∑ p ∈ oddPrimesIoc y0 t,
              (V_tail y0 (p - 1) / ((p : ℝ) - 1)) * A_bar (Real.log X / Real.log p - 1) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.2.pos
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2.1
            linarith
          have hp_le_t : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
          have hXp_ge : ((p - 1 : ℕ) : ℝ) ≤ X / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
            have hp2 : (p : ℝ) ^ 2 ≤ X := by
              have : (p : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
              linarith
            nlinarith
          have hIH := (ih (p - 1) (by omega) (by omega) (by omega) (X / (p : ℝ)) hXp_ge).1
          have hlogpm1 : 0 < Real.log (p - 1 : ℕ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
          have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.2.2.one_lt)
          have hs_comp : Real.log X / Real.log p - 1 ≤ Real.log (X / (p : ℝ)) / Real.log (p - 1 : ℕ) := by
            rw [Real.log_div hX_pos.ne' hp_pos.ne']
            have hsub_nn : 0 ≤ Real.log X - Real.log p := by
              have : (p : ℝ) ≤ X := by nlinarith [show (1 : ℝ) ≤ p by linarith]
              linarith [Real.log_le_log hp_pos this]
            have hlog_le : Real.log (p - 1 : ℕ) ≤ Real.log p :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < p - 1)) (by exact_mod_cast Nat.sub_le p 1)
            calc Real.log X / Real.log p - 1
                = (Real.log X - Real.log p) / Real.log p := by field_simp [hlogp.ne']
              _ ≤ (Real.log X - Real.log p) / Real.log (p - 1 : ℕ) :=
                div_le_div_of_nonneg_left hsub_nn hlogpm1 hlog_le
          have hA_mono : A_bar (Real.log (X / (p : ℝ)) / Real.log (p - 1 : ℕ)) ≤
              A_bar (Real.log X / Real.log p - 1) := by
            have hpos1 : 0 < Real.log X / Real.log p - 1 := by
              have : 2 ≤ Real.log X / Real.log p :=
                hs2.trans (div_le_div_of_nonneg_left hlogX_pos.le
                  hlogp (Real.log_le_log hp_pos hp_le_t))
              linarith
            exact A_bar_anti hpos1 (lt_of_lt_of_le hpos1 hs_comp) hs_comp
          have hstep : E_plus y0 (p - 1) (X / (p : ℝ)) ≤
              V_tail y0 (p - 1) * A_bar (Real.log X / Real.log p - 1) :=
            hIH.trans (mul_le_mul_of_nonneg_left hA_mono (V_tail_pos y0 (p - 1)).le)
          rw [← mul_div_right_comm]
          exact div_le_div_of_nonneg_right hstep hp1_pos.le
        have hsbp := sbp_barrier_step (by omega) hyt ht2
          (fun k hk => hV_ratio k t (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2.le htz)
          (hV_y0 t hyt htz)
          (fun _ hr => A_bar_nonneg hr) A_bar_anti
          1 (by norm_num)
          (fun _ hr => GA_nonneg hr) (fun _ _ hr1 h12 => GA_step hr1 h12)
          (by linarith)
        have hfp := B_bar_fixedpoint hs2
        have hVt_pos : 0 < V_tail y0 t := V_tail_pos y0 t
        have hdiv_le : (∑ p ∈ oddPrimesIoc y0 t, E_plus y0 (p - 1) (X / (p : ℝ)) / ((p : ℝ) - 1)) / V_tail y0 t ≤
            B_bar s :=
          (div_le_div_of_nonneg_right hsum_le hVt_pos.le).trans (hsbp.trans hfp)
        rw [mul_comm (V_tail y0 t)]
        exact (div_le_iff₀ hVt_pos).mp hdiv_le
      · -- s < 2: E_minus = V_tail <= V_tail * d2 = V_tail * B_bar s!
        have hs2 : s < 2 := by
          rw [div_lt_iff₀ hlogt]
          have hlt : X < ((t ^ 2 : ℕ) : ℝ) := by push_cast; linarith
          have h1 := Real.log_lt_log hX_pos hlt
          rw [Nat.cast_pow, Real.log_pow] at h1
          push_cast at h1; linarith
        rw [E_minus_of_gt hyt X ht2]
        unfold B_bar; rw [if_pos hs2]
        obtain ⟨_, _, _, _, _, _, hd2_lo, _, _, _⟩ := barrier_const_bounds
        have hVt_pos : 0 < V_tail y0 t := V_tail_pos y0 t
        nlinarith

/- ## Part 5: Small-Prime Pre-Sifting Tensor & Assembly of OMA.solution -/

lemma B_form_2938_ub : B_form (2938 / 1000) ≤ 2147 / 10000 := by
  obtain ⟨_, _, _, hTA_hi, _, _, _, _, _, _⟩ := barrier_const_bounds
  have hl3_hi := Real.log_three_lt_d9
  have hl2_lo := Real.log_two_gt_d9
  have hK : K_bar = 3630363 / 1000000 := by unfold K_bar η a3; norm_num
  have hη : η = 10001 / 10000 := rfl
  have hlog_ub : Real.log (3 / (2938 / 1000 - 1)) ≤ (Real.log 3 - Real.log 2) + 31 / 969 := by
    have hdiv : (3 : ℝ) / (2938 / 1000 - 1) = (3 / 2) * (1000 / 969) := by norm_num
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 969 by norm_num)
    linarith
  unfold B_form
  rw [hK, hη]
  linarith

lemma prod_primes_props (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    let P := ∏ p ∈ S, p
    0 < P ∧ Odd P ∧ (∀ q : ℕ, q.Prime → q ∣ P → q ∈ S) ∧
    (∀ d ∈ P.divisors, |(μ d : ℝ)| ≤ 1) ∧
    (∀ m : ℕ, ∑ d ∈ P.divisors, (if d ∣ m then (μ d : ℝ) else 0) =
      if ∀ p ∈ S, ¬ p ∣ m then (1 : ℝ) else 0) ∧
    (∑ d ∈ P.divisors, (μ d : ℝ) / (d.totient : ℝ) =
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by norm_num, odd_one, ?_, ?_, ?_, ?_⟩
    · intro q hq hdvd; exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
    · intro d hd; simp only [Finset.prod_empty, Nat.divisors_one, Finset.mem_singleton] at hd
      subst hd; simp
    · intro m; simp
    · simp
  | @insert p s hp_not ih =>
    have hp_info := hS p (Finset.mem_insert_self p s)
    have hp_pr : p.Prime := hp_info.1
    have hp3 : 3 ≤ p := hp_info.2
    have hs_info : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨ih_pos, ih_odd, ih_pr, ih_mu, ih_sieve, ih_mass⟩ := ih hs_info
    set P_old : ℕ := ∏ q ∈ s, q
    have hP_eq : ∏ q ∈ insert p s, q = p * P_old := Finset.prod_insert hp_not
    dsimp only
    rw [hP_eq]
    have hp_odd : Odd p := by
      rcases hp_pr.eq_two_or_odd with h2 | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    have hcop_P : Nat.Coprime p P_old :=
      hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => hp_not (ih_pr p hp_pr hdvd))
    have hmul_ne : p * P_old ≠ 0 := Nat.mul_ne_zero hp_pr.ne_zero ih_pos.ne'
    have hdiv_eq : (p * P_old).divisors = P_old.divisors ∪ P_old.divisors.image (fun d => p * d) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨d', rfl⟩
          right
          refine ⟨d', ⟨(Nat.mul_dvd_mul_iff_left hp_pr.pos).mp hdvd, ih_pos.ne'⟩, rfl⟩
        · left
          have hcop_pd : Nat.Coprime d p := (hp_pr.coprime_iff_not_dvd.mpr hpd).symm
          exact ⟨hcop_pd.dvd_of_dvd_mul_left hdvd, ih_pos.ne'⟩
      · rintro (⟨hdvd, _⟩ | ⟨d', ⟨hdvd, _⟩, rfl⟩)
        · exact ⟨hdvd.trans (dvd_mul_left P_old p), hmul_ne⟩
        · exact ⟨mul_dvd_mul_left p hdvd, hmul_ne⟩
    have hdisj : Disjoint P_old.divisors (P_old.divisors.image (fun d => p * d)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨d', _, rfl⟩
      have hp_dvd : p ∣ P_old := (dvd_mul_right p d').trans (Nat.dvd_of_mem_divisors hd1)
      exact hp_not (ih_pr p hp_pr hp_dvd)
    have hinj : Set.InjOn (fun d => p * d) (P_old.divisors : Set ℕ) :=
      fun _ _ _ _ hab => Nat.eq_of_mul_eq_mul_left hp_pr.pos hab
    have hcop_d : ∀ d' ∈ P_old.divisors, Nat.Coprime p d' :=
      fun d' hd' => hcop_P.coprime_dvd_right (Nat.dvd_of_mem_divisors hd')
    have hmu_mul : ∀ d' ∈ P_old.divisors, (μ (p * d') : ℝ) = -(μ d' : ℝ) := by
      intro d' hd'
      have h1 : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_d d' hd'),
          ArithmeticFunction.moebius_apply_prime hp_pr]
        ring
      exact_mod_cast h1
    refine ⟨Nat.mul_pos hp_pr.pos ih_pos, hp_odd.mul ih_odd, ?_, ?_, ?_, ?_⟩
    · intro q hq hdvd
      rcases hq.dvd_mul.mp hdvd with hqp | hqP
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp]
        exact Finset.mem_insert_self p s
      · exact Finset.mem_insert_of_mem (ih_pr q hq hqP)
    · intro d hd
      rw [hdiv_eq, Finset.mem_union] at hd
      rcases hd with hd1 | hd2
      · exact ih_mu d hd1
      · rcases Finset.mem_image.mp hd2 with ⟨d', hd', rfl⟩
        rw [hmu_mul d' hd', abs_neg]
        exact ih_mu d' hd'
    · intro m
      rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image hinj]
      by_cases hpm : p ∣ m
      · have hneg : ∑ d' ∈ P_old.divisors, (if p * d' ∣ m then (μ (p * d') : ℝ) else 0) =
            -(∑ d' ∈ P_old.divisors, (if d' ∣ m then (μ d' : ℝ) else 0)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro d' hd'
          have hiff : p * d' ∣ m ↔ d' ∣ m :=
            ⟨fun h => (dvd_mul_left d' p).trans h, fun h => (hcop_d d' hd').mul_dvd_of_dvd_of_dvd hpm h⟩
          simp only [hiff]
          split_ifs
          · exact hmu_mul d' hd'
          · simp
        rw [hneg, add_neg_cancel, if_neg]
        intro hall
        exact hall p (Finset.mem_insert_self p s) hpm
      · have hzero : ∑ d' ∈ P_old.divisors, (if p * d' ∣ m then (μ (p * d') : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro d' _
          rw [if_neg (fun h => hpm ((dvd_mul_right p d').trans h))]
        rw [hzero, add_zero, ih_sieve m]
        have hiff : (∀ q ∈ s, ¬ q ∣ m) ↔ (∀ q ∈ insert p s, ¬ q ∣ m) := by
          constructor
          · intro hs q hq
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · exact hpm
            · exact hs q hqs
          · intro hall q hq
            exact hall q (Finset.mem_insert_of_mem hq)
        simp only [hiff]
    · rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.prod_insert hp_not]
      have hsec : ∑ d' ∈ P_old.divisors, (μ (p * d') : ℝ) / ((p * d').totient : ℝ) =
          -(1 / ((p : ℝ) - 1)) * ∑ d' ∈ P_old.divisors, (μ d' : ℝ) / (d'.totient : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d' hd'
        have hphi : ((p * d').totient : ℝ) = ((p : ℝ) - 1) * (d'.totient : ℝ) := by
          rw [Nat.totient_mul (hcop_d d' hd'), Nat.totient_prime hp_pr, Nat.cast_mul,
            Nat.cast_sub hp_pr.one_le, Nat.cast_one]
        rw [hmu_mul d' hd', hphi, neg_div, div_mul_eq_div_div]
        ring
      rw [hsec, ih_mass]
      ring

lemma log_P0_le (y0 : ℕ) :
    Real.log ((∏ p ∈ oddPrimesLE y0, p : ℕ) : ℝ) ≤ Real.log 4 * (y0 : ℝ) := by
  have hcast : ((∏ p ∈ oddPrimesLE y0, p : ℕ) : ℝ) = ∏ p ∈ oddPrimesLE y0, (p : ℝ) := by
    push_cast; rfl
  rw [hcast, Real.log_prod]
  · have hsub : oddPrimesLE y0 ⊆ Nat.primesLE y0 := by
      intro p hp
      simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.2, hp.2⟩
    have hle : ∑ p ∈ oddPrimesLE y0, Real.log p ≤ ∑ p ∈ Nat.primesLE y0, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    rw [← Chebyshev.theta_eq_sum_primesLE_log] at hle
    exact hle.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y0))
  · intro p hp
    simp only [oddPrimesLE, Finset.mem_filter] at hp
    exact_mod_cast hp.2.ne_zero

lemma rosser_abs_moebius_le_one (y0 : ℕ) (hy : 2 ≤ y0) :
    ∀ t : ℕ, y0 ≤ t → ∀ X : ℝ,
      (∀ d ∈ D_plus y0 t X, |(μ d : ℝ)| ≤ 1) ∧
      (∀ d ∈ D_minus y0 t X, |(μ d : ℝ)| ≤ 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht X
    constructor
    · intro d hd
      rw [D_plus_eq y0 t X ht] at hd
      rcases Finset.mem_insert.mp hd with rfl | hmem
      · simp
      · rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hdp⟩
        simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
        by_cases hp3 : (p : ℝ) ^ 3 ≤ X
        · rw [if_pos hp3] at hdp
          rcases Finset.mem_image.mp hdp with ⟨d', hd', rfl⟩
          have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).2 d' hd'
          have hcop : Nat.Coprime p d' := by
            rw [hp.2.2.coprime_iff_not_dvd]
            intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
          have hmu : (μ (p * d') : ℝ) = -(μ d' : ℝ) := by
            have h1 : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
              rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
                ArithmeticFunction.moebius_apply_prime hp.2.2]
              ring
            exact_mod_cast h1
          rw [hmu, abs_neg]
          exact (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).2 d' hd'
        · rw [if_neg hp3] at hdp; exact absurd hdp (Finset.notMem_empty _)
    · intro d hd
      rw [D_minus_eq y0 t X ht] at hd
      by_cases ht2 : (t : ℝ) ^ 2 ≤ X
      · rw [if_pos ht2] at hd
        rcases Finset.mem_insert.mp hd with rfl | hmem
        · simp
        · rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hdp⟩
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          rcases Finset.mem_image.mp hdp with ⟨d', hd', rfl⟩
          have hXp : 1 ≤ X / (p : ℝ) := by
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.2.pos
            rw [one_le_div hp_pos]
            have hpt : (p : ℝ) ≤ t := by exact_mod_cast hp.1.2
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.2.one_le
            nlinarith
          have hpr := (rosser_mem_props y0 hy (p - 1) (by omega) (X / (p : ℝ))).1 hXp d' hd'
          have hcop : Nat.Coprime p d' := by
            rw [hp.2.2.coprime_iff_not_dvd]
            intro hdvd; have := (hpr.2.2.2.2 p hp.2.2 hdvd).2; omega
          have hmu : (μ (p * d') : ℝ) = -(μ d' : ℝ) := by
            have h1 : (μ (p * d') : ℤ) = -(μ d' : ℤ) := by
              rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
                ArithmeticFunction.moebius_apply_prime hp.2.2]
              ring
            exact_mod_cast h1
          rw [hmu, abs_neg]
          exact (ih (p - 1) (by omega) (by omega) (X / (p : ℝ))).1 d' hd'
      · rw [if_neg ht2] at hd; exact absurd hd (Finset.notMem_empty _)

lemma v_tail_ratio_of_eta {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hM_ratio : ∀ w t : ℕ, 3 ≤ w → w ≤ t →
      V w / V t ≤ (Real.log t / Real.log w) * Real.exp (C₂ / Real.log w))
    {y0 z : ℕ} (hy0_ge : 10000 ≤ y0)
    (hη_bd : (1 + 1 / (y0 : ℝ)) * Real.exp (C₂ / Real.log (y0 : ℝ)) ≤ 10001 / 10000) :
    (∀ w t : ℕ, y0 ≤ w → w ≤ t → t ≤ z →
      V_tail y0 w / V_tail y0 t ≤ (10001 / 10000 : ℝ) * (Real.log t / Real.log (w + 1 : ℕ))) ∧
    (∀ t : ℕ, y0 ≤ t → t ≤ z →
      V_tail y0 y0 / V_tail y0 t ≤ (10001 / 10000 : ℝ) * (Real.log t / Real.log y0)) := by
  constructor
  · intro w t hyw hwt _
    rw [V_tail_div_eq hyw hwt]
    have hM := hM_ratio w t (by omega) hwt
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hwp1_pos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w + 1)
    have hy0_pos : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast (by omega : 0 < y0)
    have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
    have hlogwp1 : 0 < Real.log ((w + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w + 1))
    have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hlogy0 : 0 < Real.log (y0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y0))
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (w : ℝ) := by
      have : Real.exp 1 ≤ (w : ℝ) := by
        have he1 := Real.exp_one_lt_d9
        have hw3 : (3 : ℝ) ≤ w := by exact_mod_cast (by omega : 3 ≤ w)
        linarith
      have h := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at h
    have hlog_diff : Real.log ((w + 1 : ℕ) : ℝ) - Real.log (w : ℝ) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div hwp1_pos.ne' hw_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hwp1_pos hw_pos)
      have heq : ((w + 1 : ℕ) : ℝ) / (w : ℝ) - 1 = 1 / (w : ℝ) := by
        push_cast; field_simp [hw_pos.ne']; ring
      linarith
    have hlog_rat : Real.log ((w + 1 : ℕ) : ℝ) / Real.log (w : ℝ) ≤ 1 + 1 / (y0 : ℝ) := by
      have hw_ge_y0 : (y0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hyw
      have hinv_le : 1 / (w : ℝ) ≤ 1 / (y0 : ℝ) :=
        one_div_le_one_div_of_le hy0_pos hw_ge_y0
      have hdiv_le : (Real.log ((w + 1 : ℕ) : ℝ) - Real.log (w : ℝ)) / Real.log (w : ℝ) ≤ 1 / (y0 : ℝ) := by
        calc (Real.log ((w + 1 : ℕ) : ℝ) - Real.log (w : ℝ)) / Real.log (w : ℝ)
            ≤ (1 / (w : ℝ)) / Real.log (w : ℝ) := div_le_div_of_nonneg_right hlog_diff hlogw.le
          _ ≤ (1 / (w : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog_ge1
          _ = 1 / (w : ℝ) := div_one _
          _ ≤ 1 / (y0 : ℝ) := hinv_le
      have heq : Real.log ((w + 1 : ℕ) : ℝ) / Real.log (w : ℝ) =
          1 + (Real.log ((w + 1 : ℕ) : ℝ) - Real.log (w : ℝ)) / Real.log (w : ℝ) := by
        field_simp [hlogw.ne']; ring
      linarith
    have hexp_le : Real.exp (C₂ / Real.log (w : ℝ)) ≤ Real.exp (C₂ / Real.log (y0 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_left hC₂_pos.le hlogy0
        (Real.log_le_log hy0_pos (by exact_mod_cast hyw))
    have hprod_le : (Real.log ((w + 1 : ℕ) : ℝ) / Real.log (w : ℝ)) * Real.exp (C₂ / Real.log (w : ℝ)) ≤
        10001 / 10000 :=
      (mul_le_mul hlog_rat hexp_le (Real.exp_pos _).le (by positivity)).trans hη_bd
    have hrew : (Real.log t / Real.log w) * Real.exp (C₂ / Real.log w) =
        (Real.log t / Real.log (w + 1 : ℕ)) *
          ((Real.log (w + 1 : ℕ) / Real.log w) * Real.exp (C₂ / Real.log w)) := by
      field_simp [hlogw.ne', hlogwp1.ne']
    rw [hrew] at hM
    exact hM.trans (by
      rw [mul_comm (10001 / 10000 : ℝ)]
      exact mul_le_mul_of_nonneg_left hprod_le (div_nonneg hlogt.le hlogwp1.le))
  · intro t hyt _
    rw [V_tail_div_eq le_rfl hyt]
    have hM := hM_ratio y0 t (by omega) hyt
    have hexp_le : Real.exp (C₂ / Real.log (y0 : ℝ)) ≤ 10001 / 10000 := by
      have h1 : (1 : ℝ) ≤ 1 + 1 / (y0 : ℝ) := le_add_of_nonneg_right (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (C₂ / Real.log (y0 : ℝ))).le
      linarith
    have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
    have hlogy0 : 0 ≤ Real.log (y0 : ℝ) := Real.log_natCast_nonneg y0
    exact hM.trans (by
      rw [mul_comm (10001 / 10000 : ℝ)]
      exact mul_le_mul_of_nonneg_left hexp_le (div_nonneg hlogt hlogy0))

end
end Erdos287H1

open Filter Finset Real Erdos287H1
open scoped Classical Topology BigOperators ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R2.H1
  obtain ⟨C₂, hC₂_pos, hM_ratio⟩ := mertens_V_ratio
  let Qfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊
  let zfn : ℕ → ℕ := fun N => ⌊((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ)⌋₊
  let y0fn : ℕ → ℕ := fun N => ⌊(1 / 10000 : ℝ) * Real.log (N : ℝ)⌋₊
  have hlogN_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy0_top : Tendsto y0fn atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hlogN_top.eventually_ge_atTop (10000 * (M : ℝ))] with N hN
    exact Nat.le_floor (by linarith)
  have hz_top : Tendsto zfn atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [eventually_ge_atTop (M ^ 6)] with N hN
    apply Nat.le_floor
    have h1 : (M : ℝ) ^ (6 : ℕ) ≤ ((2 * N : ℕ) : ℝ) := by
      have hle : M ^ 6 ≤ 2 * N := by omega
      exact_mod_cast hle
    have h2 : ((M : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M),
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hV_lb_ev : ∀ᶠ N : ℕ in atTop, (732 / 1000 : ℝ) ≤ V (zfn N) * Real.log (zfn N) :=
    hz_top.eventually mertens_third_V_lb
  have hη_ev_y0 : ∀ᶠ y0 : ℕ in atTop,
      (1 + 1 / (y0 : ℝ)) * Real.exp (C₂ / Real.log (y0 : ℝ)) ≤ 10001 / 10000 := by
    have h1 : Tendsto (fun y0 : ℕ => (1 : ℝ) + 1 / (y0 : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun y0 : ℕ => (1 : ℝ) / (y0 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      rwa [add_zero] at hadd
    have h2 : Tendsto (fun y0 : ℕ => Real.exp (C₂ / Real.log (y0 : ℝ))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun y0 : ℕ => C₂ / Real.log (y0 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
    have hmul : Tendsto (fun y0 : ℕ => (1 + 1 / (y0 : ℝ)) * Real.exp (C₂ / Real.log (y0 : ℝ)))
        atTop (𝓝 1) := by
      simpa using h1.mul h2
    filter_upwards [hmul.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 10001 / 10000))] with y0 hy0
    exact hy0.le
  have hη_ev : ∀ᶠ N : ℕ in atTop,
      (1 + 1 / (y0fn N : ℝ)) * Real.exp (C₂ / Real.log (y0fn N : ℝ)) ≤ 10001 / 10000 :=
    hy0_top.eventually hη_ev_y0
  filter_upwards [hlogN_top.eventually_ge_atTop (100000000 : ℝ), hV_lb_ev, hη_ev] with N hlogN hV_lb hη_bd
  set Q : ℕ := Qfn N
  set z : ℕ := zfn N
  set y0 : ℕ := y0fn N
  set P0 : ℕ := ∏ p ∈ oddPrimesLE y0, p
  set X : ℝ := (Q : ℝ) / (P0 : ℝ)
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hlogN
  have hN_pos : (0 : ℝ) < N := by positivity
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hy0_ge : 10000 ≤ y0 := Nat.le_floor (by linarith)
  have hy0_le_real : (y0 : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (N : ℝ) :=
    Nat.floor_le (by linarith)
  -- Show y0 <= z directly via log u <= u - 1 applied to u = (2*N)^(1/6)
  have hz_ge_y0 : y0 ≤ z := by
    have hu_pos : 0 < ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos h2N_pos _
    have hlog_u : Real.log (((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by
      rw [Real.log_rpow h2N_pos]
    have hlog_le : (1 / 6 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) - 1 := by
      rw [← hlog_u]; exact Real.log_le_sub_one_of_pos hu_pos
    have hlog2N_ge : Real.log (N : ℝ) ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast (by omega : N ≤ 2 * N))
    have hy_le_u : (y0 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by linarith
    exact Nat.le_floor hy_le_u
  have hz_ge : 10000 ≤ z := hy0_ge.trans hz_ge_y0
  -- P0 properties from prod_primes_props
  have hodd_info : ∀ p ∈ oddPrimesLE y0, p.Prime ∧ 3 ≤ p := by
    intro p hp
    simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, hp.1.1⟩
  obtain ⟨hP0_pos, hP0_odd, hP0_pr, hP0_mu, hP0_sieve, hP0_mass⟩ := prod_primes_props (oddPrimesLE y0) hodd_info
  have hP0_rpos : (0 : ℝ) < P0 := by exact_mod_cast hP0_pos
  -- Bound log z <= (10001 / 60000) * log N
  have hl2_hi := Real.log_two_lt_d9
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_ub : Real.log (z : ℝ) ≤ (10001 / 60000 : ℝ) * Real.log (N : ℝ) := by
    have hz_le : (z : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg h2N_pos.le _)
    have h1 : Real.log (z : ℝ) ≤ (1 / 6 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) hz_le
      rw [Real.log_rpow h2N_pos] at h; linarith
    have h2 : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN_pos.ne']
    linarith
  -- Bound log Q >= (49 / 100) * log N - log 2 and log P0 <= (14 / 100000) * log N
  have hQ_lb : (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 100 : ℝ) ≤ (Q : ℝ) := by
    have hpow_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (49 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have := Real.add_one_le_exp (Real.log (N : ℝ) * (49 / 100 : ℝ))
      linarith
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (49 / 100 : ℝ))
    change (N : ℝ) ^ (49 / 100 : ℝ) < (Q : ℝ) + 1 at hlt
    linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    linarith
  have hlogQ_lb : (49 / 100 : ℝ) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (Q : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hQ_lb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_rpow hN_pos, one_div, Real.log_inv] at h1
    linarith
  have hlogP0_ub : Real.log (P0 : ℝ) ≤ (14 / 100000 : ℝ) * Real.log (N : ℝ) := by
    have h1 := log_P0_le y0
    have hl4 : Real.log 4 ≤ 14 / 10 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have h2 : Real.log 4 * (y0 : ℝ) ≤ (14 / 10 : ℝ) * ((1 / 10000 : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul hl4 hy0_le_real (Nat.cast_nonneg y0) (by norm_num)
    linarith
  have hX_pos : 0 < X := div_pos hQ_pos hP0_rpos
  have hlogX_lb : (48985 / 100000 : ℝ) * Real.log (N : ℝ) ≤ Real.log X := by
    have hdiv : Real.log X = Real.log (Q : ℝ) - Real.log (P0 : ℝ) :=
      Real.log_div hQ_pos.ne' hP0_rpos.ne'
    linarith
  have hs_ge : (2938 / 1000 : ℝ) ≤ Real.log X / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos]
    have h1 : (2938 / 1000 : ℝ) * Real.log (z : ℝ) ≤ (2938 / 1000 : ℝ) * ((10001 / 60000 : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogz_ub (by norm_num)
    linarith
  have hz_le_X : (z : ℝ) ≤ X := by
    have hz2_le_X : (z : ℝ) ^ 2 ≤ X := by
      have hlog2 : Real.log ((z : ℝ) ^ 2) ≤ Real.log X := by
        rw [Real.log_pow]; push_cast
        have h := (le_div_iff₀ hlogz_pos).mp hs_ge
        linarith
      exact (Real.log_le_log_iff (by positivity) hX_pos).mp hlog2
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    nlinarith
  -- Verify V_tail ratio hypotheses and apply rosser_E_bounds at t = z!
  obtain ⟨hV_ratio, hV_y0⟩ := v_tail_ratio_of_eta hC₂_pos hM_ratio hy0_ge hη_bd
  have hEm_ub := (rosser_E_bounds hy0_ge hz_ge_y0 hV_ratio hV_y0 z hz_ge_y0 le_rfl X hz_le_X).2
  -- Witness D = tensor product of P0.divisors and D_minus y0 z X, w = μ!
  let D : Finset ℕ := (P0.divisors ×ˢ D_minus y0 z X).image (fun ab => ab.1 * ab.2)
  let w : ℕ → ℝ := fun d => (μ d : ℝ)
  -- Shared coprimality & injectivity helper for (a, b) ∈ P0.divisors ×ˢ D_minus y0 z X
  have hcop_pair : ∀ a ∈ P0.divisors, ∀ b ∈ D_minus y0 z X, Nat.Coprime a b := by
    intro a ha b hb
    have hbm := (rosser_mem_props y0 (by omega) z hz_ge_y0 X).2 b hb
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hmin_pr : (Nat.gcd a b).minFac.Prime := Nat.minFac_prime hne
    have hmin_a : (Nat.gcd a b).minFac ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
    have hmin_b : (Nat.gcd a b).minFac ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
    have hle_y0 : (Nat.gcd a b).minFac ≤ y0 := by
      have hmem := hP0_pr _ hmin_pr (hmin_a.trans (Nat.dvd_of_mem_divisors ha))
      simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hmem
      exact hmem.1.2
    have hgt_y0 : y0 < (Nat.gcd a b).minFac := (hbm.2.2.2.2 _ hmin_pr hmin_b).1
    omega
  have hinj_D : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) ((P0.divisors ×ˢ D_minus y0 z X : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    dsimp only at heq
    have hc12 : Nat.Coprime a1 b2 := hcop_pair a1 h1.1 b2 h2.2
    have hc21 : Nat.Coprime a2 b1 := hcop_pair a2 h2.1 b1 h1.2
    have ha1_dvd : a1 ∣ a2 := hc12.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
    have ha2_dvd : a2 ∣ a1 := hc21.dvd_of_dvd_mul_right ⟨b2, heq⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm ha1_dvd ha2_dvd
    subst ha_eq
    have ha_pos : 0 < a1 := Nat.pos_of_mem_divisors h1.1
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha_pos heq
    exact Prod.ext rfl hb_eq
  refine ⟨D, w, ?_, ?_, ?_⟩
  -- Conjunct 1: Support, oddness, and |w d| <= 1
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_product] at hab
    have hbm := (rosser_mem_props y0 (by omega) z hz_ge_y0 X).2 b hab.2
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors hab.1
    have ha_le : a ≤ P0 := Nat.le_of_dvd hP0_pos (Nat.dvd_of_mem_divisors hab.1)
    have ha_odd : Odd a := hP0_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hab.1)
    have hab_le_Q : a * b ≤ Q := by
      have hreal : ((a * b : ℕ) : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.cast_mul]
        calc (a : ℝ) * (b : ℝ)
            ≤ (P0 : ℝ) * X := mul_le_mul (by exact_mod_cast ha_le) hbm.2.1 (Nat.cast_nonneg b) hP0_rpos.le
          _ = (Q : ℝ) := mul_div_cancel₀ (Q : ℝ) hP0_rpos.ne'
      exact_mod_cast hreal
    have hcop := hcop_pair a hab.1 b hab.2
    have hmu_le : |(μ (a * b) : ℝ)| ≤ 1 := by
      have hmul : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmul, abs_mul]
      have h1 := hP0_mu a hab.1
      have h2 := (rosser_abs_moebius_le_one y0 (by omega) z hz_ge_y0 X).2 b hab.2
      exact mul_le_one₀ h1 (abs_nonneg _) h2
    exact ⟨⟨Nat.mul_pos ha_pos hbm.1, hab_le_Q⟩, ha_odd.mul hbm.2.2.1, hmu_le⟩
  -- Conjunct 2: Sieve inequality for every prime q
  · intro q hq
    set m : ℕ := 2 * q - 1
    have hm_odd : Odd m := by
      have hq2 : 2 ≤ q := hq.two_le
      refine ⟨q - 1, ?_⟩
      omega
    have hsum_fact : ∑ d ∈ D, (if d ∣ m then w d else 0) =
        (∑ a ∈ P0.divisors, if a ∣ m then (μ a : ℝ) else 0) *
        (∑ b ∈ D_minus y0 z X, if b ∣ m then (μ b : ℝ) else 0) := by
      simp only [D, w]
      rw [Finset.sum_image hinj_D, Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hcop := hcop_pair a ha b hb
      have hiff : a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
        ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
         fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
      have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      by_cases ha_m : a ∣ m <;> by_cases hb_m : b ∣ m <;> simp [hiff, ha_m, hb_m, hmu]
    rw [hsum_fact, hP0_sieve m]
    change (if ∀ p ∈ oddPrimesLE y0, ¬ p ∣ m then (1 : ℝ) else 0) * S_minus y0 z X m ≤ _
    have hsieve := (rosser_sieve_valid y0 (by omega) m z hz_ge_y0 X).1
    have hnn : 0 ≤ (if ∀ p ∈ oddPrimesLE y0, ¬ p ∣ m then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hle := mul_le_mul_of_nonneg_left hsieve hnn
    refine hle.trans (le_of_eq ?_)
    unfold I_tail
    have hcond : ((∀ p ∈ oddPrimesLE y0, ¬ p ∣ m) ∧ (∀ p ∈ oddPrimesIoc y0 z, ¬ p ∣ m)) ↔
        (∀ r : ℕ, r.Prime → r ^ 6 ≤ 2 * N → ¬ r ∣ m) := by
      constructor
      · rintro ⟨h1, h2⟩ r hr hr6
        rcases hr.eq_two_or_odd with rfl | hrodd
        · intro h2m
          rcases hm_odd with ⟨k, hk⟩
          rcases h2m with ⟨t, ht⟩
          omega
        · have hr3 : 3 ≤ r := by
            have := hr.two_le; omega
          have hrz : r ≤ z := by
            apply Nat.le_floor
            have hr6_r : ((r : ℝ) ^ (6 : ℕ)) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hr6
            have hpow := Real.rpow_le_rpow (by positivity) hr6_r (by norm_num : (0 : ℝ) ≤ 1 / 6)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r),
              show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
            exact hpow
          by_cases hry : r ≤ y0
          · exact h1 r (by simp [oddPrimesLE, hr3, hry, hr])
          · exact h2 r (by simp [oddPrimesIoc, hr3, hrz, hr]; omega)
      · intro hall
        constructor
        · intro p hp
          simp only [oddPrimesLE, Finset.mem_filter, Finset.mem_Icc] at hp
          have hpz : p ≤ z := hp.1.2.trans hz_ge_y0
          have hp6 : p ^ 6 ≤ 2 * N := by
            have h1 : (p : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
              (Nat.cast_le.mpr hpz).trans (Nat.floor_le (Real.rpow_nonneg h2N_pos.le _))
            have h2 := pow_le_pow_left₀ (Nat.cast_nonneg p) h1 6
            have hpow : (((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = ((2 * N : ℕ) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
            rw [hpow] at h2
            exact_mod_cast h2
          exact hall p hp.2 hp6
        · intro p hp
          simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp6 : p ^ 6 ≤ 2 * N := by
            have h1 : (p : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
              (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.rpow_nonneg h2N_pos.le _))
            have h2 := pow_le_pow_left₀ (Nat.cast_nonneg p) h1 6
            have hpow : (((2 * N : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = ((2 * N : ℕ) : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
            rw [hpow] at h2
            exact_mod_cast h2
          exact hall p hp.2.2 hp6
    by_cases hA : ∀ p ∈ oddPrimesLE y0, ¬ p ∣ m
    · by_cases hB : ∀ p ∈ oddPrimesIoc y0 z, ¬ p ∣ m
      · rw [if_pos hA, if_pos hB, mul_one, if_pos (hcond.mp ⟨hA, hB⟩)]
      · rw [if_pos hA, if_neg hB, mul_zero, if_neg (fun h => hB (hcond.mpr h).2)]
    · rw [if_neg hA, zero_mul, if_neg (fun h => hA (hcond.mpr h).1)]
  -- Conjunct 3: Mass lower bound >= 341140 / 100000
  · have hmass_fact : ∑ d ∈ D, w d / (d.totient : ℝ) = V y0 * M_minus y0 z X := by
      simp only [D, w, M_minus]
      rw [Finset.sum_image hinj_D, Finset.sum_product]
      have h1 : ∑ a ∈ P0.divisors, ∑ b ∈ D_minus y0 z X, (μ (a * b) : ℝ) / ((a * b).totient : ℝ) =
          (∑ a ∈ P0.divisors, (μ a : ℝ) / (a.totient : ℝ)) *
          (∑ b ∈ D_minus y0 z X, (μ b : ℝ) / (b.totient : ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        have hcop := hcop_pair a ha b hb
        have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
          exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        have hphi : ((a * b).totient : ℝ) = (a.totient : ℝ) * (b.totient : ℝ) := by
          rw [Nat.totient_mul hcop, Nat.cast_mul]
        rw [hmu, hphi]
        ring
      rw [h1, hP0_mass]; rfl
    rw [hmass_fact]
    have hB_le : B_bar (Real.log X / Real.log (z : ℝ)) ≤ 2147 / 10000 := by
      have hanti := B_bar_anti (by norm_num : (0 : ℝ) < 2938 / 1000)
        (show (0 : ℝ) < Real.log X / Real.log (z : ℝ) by linarith only [hs_ge]) hs_ge
      have hBeq : B_bar (2938 / 1000) = B_form (2938 / 1000) := by
        unfold B_bar; norm_num
      linarith only [hanti, hBeq, B_form_2938_ub]
    have hMm_lb : V_tail y0 z * (7853 / 10000 : ℝ) ≤ M_minus y0 z X := by
      have hVt_pos : 0 < V_tail y0 z := V_tail_pos y0 z
      have hEm_def : E_minus y0 z X = V_tail y0 z - M_minus y0 z X := rfl
      have hmul : V_tail y0 z * B_bar (Real.log X / Real.log (z : ℝ)) ≤ V_tail y0 z * (2147 / 10000) :=
        mul_le_mul_of_nonneg_left hB_le hVt_pos.le
      linarith only [hEm_ub, hEm_def, hmul]
    have hVy0_Mm : V z * (7853 / 10000 : ℝ) ≤ V y0 * M_minus y0 z X := by
      have h1 := mul_le_mul_of_nonneg_left hMm_lb (V_pos y0).le
      rw [← mul_assoc, V_mul_V_tail hz_ge_y0] at h1
      exact h1
    have hVz_logN : (732 / 1000 : ℝ) * (60000 / 10001 : ℝ) ≤ V z * Real.log (N : ℝ) := by
      have hlogN_ge_z : (60000 / 10001 : ℝ) * Real.log (z : ℝ) ≤ Real.log (N : ℝ) := by
        linarith only [hlogz_ub]
      have h1 : V z * ((60000 / 10001 : ℝ) * Real.log (z : ℝ)) ≤ V z * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN_ge_z (V_pos z).le
      have h2 := mul_le_mul_of_nonneg_right hV_lb (by norm_num : (0 : ℝ) ≤ 60000 / 10001)
      have hring : V z * ((60000 / 10001 : ℝ) * Real.log (z : ℝ)) =
          (V z * Real.log (z : ℝ)) * (60000 / 10001 : ℝ) := by ring
      linarith only [h1, h2, hring]
    have htot_lb : (732 / 1000 : ℝ) * (60000 / 10001 : ℝ) * (7853 / 10000 : ℝ) ≤
        (V y0 * M_minus y0 z X) * Real.log (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hVy0_Mm (by linarith only [hlogN] : (0 : ℝ) ≤ Real.log (N : ℝ))
      have h2 := mul_le_mul_of_nonneg_right hVz_logN (by norm_num : (0 : ℝ) ≤ 7853 / 10000)
      have hring : (V z * (7853 / 10000 : ℝ)) * Real.log (N : ℝ) =
          (V z * Real.log (N : ℝ)) * (7853 / 10000 : ℝ) := by ring
      linarith only [h1, h2, hring]
    have hnum : (341140 / 100000 : ℝ) ≤ (732 / 1000 : ℝ) * (60000 / 10001 : ℝ) * (7853 / 10000 : ℝ) := by
      norm_num
    linarith only [hnum, htot_lb]
