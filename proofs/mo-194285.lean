import OMAStatements.S_mo_194285
import Mathlib

private lemma primeCounting_le_six_mul_div_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpi := Chebyshev.pi_le_log4_mul_div hn1
  rw [Nat.floor_natCast] at hpi
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_gt1 : 1 < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt (by simpa using hn1)
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt (n : ℝ)) := Real.log_pos hsqrt_gt1
  have hlog_sqrt_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) := by
    rw [le_div_iff₀ hlog_sqrt_pos]
    calc Real.sqrt (n : ℝ) * Real.log (Real.sqrt (n : ℝ))
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_sqrt_le hsqrt_pos.le
      _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have hlog_sqrt_eq : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 :=
    Real.log_sqrt (by linarith)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  calc (Nat.primeCounting n : ℝ)
      ≤ Real.log 4 * (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) := hpi
    _ ≤ Real.log 4 * (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) +
          (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) := by linarith
    _ = 2 * (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
          rw [hlog_sqrt_eq]
          field_simp
    _ ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlog_pos.le
          nlinarith

private lemma sum_union_le_of_nonneg (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

private lemma pow_length_le_prod (c : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, c ≤ a) → c ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (pow_length_le_prod c l fun b hb => h b (by simp [hb]))

private lemma sum_inv_primes_Ioc_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc (2 ^ (4 * k)) (2 ^ (20 * k))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      48 / Real.log 2 := by
  set P := (Finset.Ioc (2 ^ (4 * k)) (2 ^ (20 * k))).filter Nat.Prime
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsub : P ⊆ (Finset.Ico (4 * k) (20 * k)).biUnion
      (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩
    have hpow_ge1 : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
    have hp1_ne : p - 1 ≠ 0 := by omega
    set j := Nat.log 2 (p - 1)
    have hj_lo : 4 * k ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ (4 * k) ≤ p - 1)
    have hj_hi : j < 20 * k := Nat.log_lt_of_lt_pow hp1_ne (by omega : p - 1 < 2 ^ (20 * k))
    have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_ne
    have h2 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hp_prime⟩
  have hstep1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Finset.Ico (4 * k) (20 * k),
        ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ico (4 * k) (20 * k)).biUnion
            (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := sum_biUnion_le_of_nonneg _ _ _ fun _ => by positivity
  have hstep2 : ∀ j ∈ Finset.Ico (4 * k) (20 * k),
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        12 / ((4 * (k : ℝ)) * Real.log 2) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    set Ij := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have h_each : ∀ p ∈ Ij, (1 : ℝ) / (p : ℝ) ≤ 1 / (2 : ℝ) ^ j := by
      intro p hp
      simp only [Ij, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hle : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hp.1.1.le
      exact one_div_le_one_div_of_le (by positivity) hle
    have hsum_le : ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ≤ (Ij.card : ℝ) * (1 / (2 : ℝ) ^ j) := by
      calc ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Ij, (1 : ℝ) / (2 : ℝ) ^ j := Finset.sum_le_sum h_each
        _ = (Ij.card : ℝ) * (1 / (2 : ℝ) ^ j) := by simp
    have hcard_le : Ij.card ≤ Nat.primeCounting (2 ^ (j + 1)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      simp only [Ij, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
    have hpow2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpi := primeCounting_le_six_mul_div_log (2 ^ (j + 1)) hpow2
    have hpi' : (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤
        12 * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
      calc (Nat.primeCounting (2 ^ (j + 1)) : ℝ)
          ≤ 6 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := hpi
        _ = 12 * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, pow_succ]
              ring
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hcard_real : (Ij.card : ℝ) ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) := by
      exact_mod_cast hcard_le
    calc ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ)
        ≤ (Ij.card : ℝ) * (1 / (2 : ℝ) ^ j) := hsum_le
      _ ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) * (1 / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ ≤ (12 * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) * Real.log 2)) * (1 / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hpi' (by positivity)
      _ = 12 / (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
            field_simp
      _ ≤ 12 / ((4 * (k : ℝ)) * Real.log 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            have hjk : 4 * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 4 * k ≤ j + 1)
            exact mul_le_mul_of_nonneg_right hjk hlog2.le
  have hstep3 : ∑ j ∈ Finset.Ico (4 * k) (20 * k),
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        48 / Real.log 2 := by
    calc ∑ j ∈ Finset.Ico (4 * k) (20 * k),
            ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _j ∈ Finset.Ico (4 * k) (20 * k), (12 / ((4 * (k : ℝ)) * Real.log 2)) :=
          Finset.sum_le_sum hstep2
      _ = ((Finset.Ico (4 * k) (20 * k)).card : ℝ) * (12 / ((4 * (k : ℝ)) * Real.log 2)) := by
          simp
      _ = (16 * (k : ℝ)) * (12 / ((4 * (k : ℝ)) * Real.log 2)) := by
          rw [Nat.card_Ico]
          have hsub_eq : 20 * k - 4 * k = 16 * k := by omega
          rw [hsub_eq]
          push_cast
          ring
      _ = 48 / Real.log 2 := by
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp
          ring
  exact hstep1.trans hstep3

private lemma card_rough_le (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.Icc 2 (2 ^ (20 * k))).filter
        (fun n => ∀ p ≤ n, p.Prime → p ∣ n → 2 ^ (4 * k) < p)).card : ℝ) ≤
      (3 / (2 * Real.log 2)) *
        (1 + 48 / Real.log 2 + (48 / Real.log 2) ^ 2 + (48 / Real.log 2) ^ 3) *
        ((2 : ℝ) ^ (20 * k) / (k : ℝ)) := by
  set N := 2 ^ (20 * k)
  set Y := 2 ^ (4 * k)
  set P := (Finset.Ioc Y N).filter Nat.Prime
  set S_rough := (Finset.Icc 2 N).filter (fun n => ∀ p ≤ n, p.Prime → p ∣ n → Y < p)
  set M₀ : Finset ℕ := {1}
  set M₁ : Finset ℕ := P
  set M₂ : Finset ℕ := (P ×ˢ P).image (fun x => x.1 * x.2)
  set M₃ : Finset ℕ := ((P ×ˢ P) ×ˢ P).image (fun x => x.1.1 * x.1.2 * x.2)
  set M : Finset ℕ := (M₀ ∪ M₁ ∪ M₂ ∪ M₃).filter (fun m => 1 ≤ m ∧ m * Y ≤ N)
  have hY5 : Y ^ 5 = N := by
    show (2 ^ (4 * k)) ^ 5 = 2 ^ (20 * k)
    rw [← pow_mul]
    congr 1
    omega
  have hY_ge2 : 2 ≤ Y := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsub : S_rough ⊆
      M.biUnion (fun m => (P.filter (fun p => m * p ≤ N)).image (fun p => m * p)) := by
    intro n hn
    simp only [S_rough, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn2, hnN⟩, hrough⟩
    have hn0 : n ≠ 0 := by omega
    have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
    have hmemP : ∀ p ∈ n.primeFactorsList, p ∈ P := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
      have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
      have hp_le : p ≤ N := hp_le_n.trans hnN
      have hp_gt : Y < p := hrough p hp_le_n hp_prime hp_dvd
      simp only [P, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp_gt, hp_le⟩, hp_prime⟩
    have hlen_le : n.primeFactorsList.length ≤ 4 := by
      by_contra hlt
      push Not at hlt
      have h5 : 5 ≤ n.primeFactorsList.length := hlt
      have hge : ∀ a ∈ n.primeFactorsList, Y + 1 ≤ a := by
        intro a ha
        have haP := hmemP a ha
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at haP
        omega
      have h1 : (Y + 1) ^ 5 ≤ (Y + 1) ^ n.primeFactorsList.length :=
        Nat.pow_le_pow_right (by omega) h5
      have h2 : (Y + 1) ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
        pow_length_le_prod (Y + 1) n.primeFactorsList hge
      have h3 : Y ^ 5 < (Y + 1) ^ 5 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    have hP_pos : ∀ p ∈ P, 1 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.one_le
    have hP_gtY : ∀ p ∈ P, Y ≤ p := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    rw [Finset.mem_biUnion]
    match hL : n.primeFactorsList with
    | [] =>
      rw [hL, List.prod_nil] at hprod
      omega
    | [p] =>
      rw [hL, List.prod_singleton] at hprod
      have hpP : p ∈ P := hmemP p (by rw [hL]; simp)
      refine ⟨1, ?_, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, by omega⟩, by omega⟩⟩
      simp only [M, M₀, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      exact ⟨Or.inl (Or.inl (Or.inl trivial)), le_refl 1, by have := hP_gtY p hpP; omega⟩
    | [p₁, p] =>
      rw [hL, List.prod_cons, List.prod_singleton] at hprod
      have hp₁P : p₁ ∈ P := hmemP p₁ (by rw [hL]; simp)
      have hpP : p ∈ P := hmemP p (by rw [hL]; simp)
      refine ⟨p₁, ?_, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hprod ▸ hnN⟩, hprod⟩⟩
      simp only [M, M₁, Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inl (Or.inl (Or.inr hp₁P)), hP_pos p₁ hp₁P, ?_⟩
      exact (Nat.mul_le_mul_left p₁ (hP_gtY p hpP)).trans (hprod ▸ hnN)
    | [p₁, p₂, p] =>
      rw [hL, List.prod_cons, List.prod_cons, List.prod_singleton] at hprod
      have hp₁P : p₁ ∈ P := hmemP p₁ (by rw [hL]; simp)
      have hp₂P : p₂ ∈ P := hmemP p₂ (by rw [hL]; simp)
      have hpP : p ∈ P := hmemP p (by rw [hL]; simp)
      have hm_eq : p₁ * p₂ * p = n := by rw [mul_assoc]; exact hprod
      refine ⟨p₁ * p₂, ?_,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hm_eq ▸ hnN⟩, hm_eq⟩⟩
      simp only [M, M₂, Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inl (Or.inr (Finset.mem_image.mpr
        ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁P, hp₂P⟩, rfl⟩)), ?_, ?_⟩
      · exact Nat.mul_le_mul (hP_pos p₁ hp₁P) (hP_pos p₂ hp₂P)
      · exact (Nat.mul_le_mul_left (p₁ * p₂) (hP_gtY p hpP)).trans (hm_eq ▸ hnN)
    | [p₁, p₂, p₃, p] =>
      rw [hL, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_singleton] at hprod
      have hp₁P : p₁ ∈ P := hmemP p₁ (by rw [hL]; simp)
      have hp₂P : p₂ ∈ P := hmemP p₂ (by rw [hL]; simp)
      have hp₃P : p₃ ∈ P := hmemP p₃ (by rw [hL]; simp)
      have hpP : p ∈ P := hmemP p (by rw [hL]; simp)
      have hm_eq : p₁ * p₂ * p₃ * p = n := by simp only [mul_assoc]; exact hprod
      refine ⟨p₁ * p₂ * p₃, ?_,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hm_eq ▸ hnN⟩, hm_eq⟩⟩
      simp only [M, M₃, Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inr (Finset.mem_image.mpr
        ⟨((p₁, p₂), p₃), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hp₁P, hp₂P⟩, hp₃P⟩, rfl⟩), ?_, ?_⟩
      · exact Nat.mul_le_mul (Nat.mul_le_mul (hP_pos p₁ hp₁P) (hP_pos p₂ hp₂P)) (hP_pos p₃ hp₃P)
      · exact (Nat.mul_le_mul_left (p₁ * p₂ * p₃) (hP_gtY p hpP)).trans (hm_eq ▸ hnN)
    | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hL] at hlen_le
      simp only [List.length_cons] at hlen_le
      omega
  have hcard_nat : S_rough.card ≤
      ∑ m ∈ M, ((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ m ∈ M,
      (((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card : ℝ) ≤
        ((3 / (2 * Real.log 2)) * ((N : ℝ) / (k : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    simp only [M, Finset.mem_filter] at hm
    rcases hm with ⟨_, hm1, hmY⟩
    have hm_pos : 0 < m := by omega
    have hdiv_geY : Y ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hmY)
    have hdiv_ge2 : 2 ≤ N / m := hY_ge2.trans hdiv_geY
    have hcard_le_pi : ((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card ≤
        Nat.primeCounting (N / m) := by
      refine Finset.card_image_le.trans ?_
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      refine Nat.mem_primesLE.mpr ⟨?_, hp.1.2⟩
      exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hp.2)
    have hpi := primeCounting_le_six_mul_div_log (N / m) hdiv_ge2
    have hdiv_cast : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hlog_ge : (4 * (k : ℝ)) * Real.log 2 ≤ Real.log ((N / m : ℕ) : ℝ) := by
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hY_le : (Y : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hdiv_geY
      calc (4 * (k : ℝ)) * Real.log 2
          = Real.log ((2 : ℝ) ^ (4 * k)) := by rw [Real.log_pow]; push_cast; ring
        _ = Real.log (Y : ℝ) := by simp [Y]
        _ ≤ Real.log ((N / m : ℕ) : ℝ) := Real.log_le_log hY_pos hY_le
    have hcard_real : (((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card : ℝ) ≤
        (Nat.primeCounting (N / m) : ℝ) := by exact_mod_cast hcard_le_pi
    calc (((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card : ℝ)
        ≤ (Nat.primeCounting (N / m) : ℝ) := hcard_real
      _ ≤ 6 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ) := hpi
      _ ≤ 6 * ((N : ℝ) / (m : ℝ)) / Real.log ((N / m : ℕ) : ℝ) := by
            have hlog_pos : 0 < Real.log ((N / m : ℕ) : ℝ) :=
              lt_of_lt_of_le (by positivity) hlog_ge
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_cast (by norm_num)) hlog_pos.le
      _ ≤ 6 * ((N : ℝ) / (m : ℝ)) / ((4 * (k : ℝ)) * Real.log 2) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
      _ = ((3 / (2 * Real.log 2)) * ((N : ℝ) / (k : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by
            have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
            have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
            have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
            field_simp
            ring
  set SP : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hSP_nonneg : 0 ≤ SP := Finset.sum_nonneg fun _ _ => by positivity
  have hSP_le : SP ≤ 48 / Real.log 2 := sum_inv_primes_Ioc_le k hk
  have hM_sum : ∑ m ∈ M, (1 : ℝ) / (m : ℝ) ≤ 1 + SP + SP ^ 2 + SP ^ 3 := by
    have hM_sub : M ⊆ M₀ ∪ M₁ ∪ M₂ ∪ M₃ := Finset.filter_subset _ _
    have h0 : ∑ m ∈ M₀, (1 : ℝ) / (m : ℝ) = 1 := by simp [M₀]
    have h1 : ∑ m ∈ M₁, (1 : ℝ) / (m : ℝ) = SP := rfl
    have h2 : ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ) ≤ SP ^ 2 := by
      calc ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ)
          ≤ ∑ x ∈ P ×ˢ P, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P, ((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Nat.cast_mul, one_div_mul_one_div]
        _ = SP ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
            rfl
    have h3 : ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ) ≤ SP ^ 3 := by
      calc ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ)
          ≤ ∑ x ∈ (P ×ˢ P) ×ˢ P, (1 : ℝ) / ((x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = ∑ x ∈ P ×ˢ P, ∑ p₃ ∈ P,
              (((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) * ((1 : ℝ) / (p₃ : ℝ)) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p₃ _ => ?_
            rw [Nat.cast_mul, Nat.cast_mul, one_div_mul_one_div, one_div_mul_one_div]
        _ = (∑ x ∈ P ×ˢ P, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) * SP := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rfl
        _ = (SP * SP) * SP := by
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rfl
        _ = SP ^ 3 := by ring
    have hunion : ∑ m ∈ M₀ ∪ M₁ ∪ M₂ ∪ M₃, (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ M₀, (1 : ℝ) / (m : ℝ) + ∑ m ∈ M₁, (1 : ℝ) / (m : ℝ) +
          ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ) + ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ) := by
      have ha := sum_union_le_of_nonneg (M₀ ∪ M₁ ∪ M₂) M₃ (fun m => (1 : ℝ) / (m : ℝ))
        fun _ => by positivity
      have hb := sum_union_le_of_nonneg (M₀ ∪ M₁) M₂ (fun m => (1 : ℝ) / (m : ℝ))
        fun _ => by positivity
      have hc := sum_union_le_of_nonneg M₀ M₁ (fun m => (1 : ℝ) / (m : ℝ))
        fun _ => by positivity
      linarith
    calc ∑ m ∈ M, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ M₀ ∪ M₁ ∪ M₂ ∪ M₃, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hM_sub fun _ _ _ => by positivity
      _ ≤ 1 + SP + SP ^ 2 + SP ^ 3 := by linarith
  have hpoly : 1 + SP + SP ^ 2 + SP ^ 3 ≤
      1 + 48 / Real.log 2 + (48 / Real.log 2) ^ 2 + (48 / Real.log 2) ^ 3 := by
    have hsq : SP ^ 2 ≤ (48 / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ hSP_nonneg hSP_le 2
    have hcb : SP ^ 3 ≤ (48 / Real.log 2) ^ 3 :=
      pow_le_pow_left₀ hSP_nonneg hSP_le 3
    linarith
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (20 * k) := by simp [N]
  calc (S_rough.card : ℝ)
      ≤ ∑ m ∈ M, (((P.filter (fun p => m * p ≤ N)).image (fun p => m * p)).card : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ m ∈ M, ((3 / (2 * Real.log 2)) * ((N : ℝ) / (k : ℝ))) * ((1 : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((3 / (2 * Real.log 2)) * ((N : ℝ) / (k : ℝ))) * ∑ m ∈ M, (1 : ℝ) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((3 / (2 * Real.log 2)) * ((N : ℝ) / (k : ℝ))) *
          (1 + 48 / Real.log 2 + (48 / Real.log 2) ^ 2 + (48 / Real.log 2) ^ 3) := by
        exact mul_le_mul_of_nonneg_left (hM_sum.trans hpoly) (by positivity)
    _ = (3 / (2 * Real.log 2)) *
          (1 + 48 / Real.log 2 + (48 / Real.log 2) ^ 2 + (48 / Real.log 2) ^ 3) *
          ((2 : ℝ) ^ (20 * k) / (k : ℝ)) := by
        rw [hN_cast]
        ring

private lemma card_filter_dvd_le (S : Finset ℕ) (p : ℕ) (hp : p.Prime) (M E : ℝ)
    (h_tot : (S.card : ℝ) - M ≤ E)
    (h_mod : ∀ a : ℕ, Nat.Coprime a p →
      M / (Nat.totient p : ℝ) - ((S.filter (fun n => n % p = a % p)).card : ℝ) ≤ E) :
    ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ (p : ℝ) * E := by
  have hpart : S.filter (fun n => ¬ p ∣ n) =
      (Finset.Ico 1 p).biUnion (fun a => S.filter (fun n => n % p = a % p)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hnS, hndvd⟩
      refine ⟨n % p, ⟨?_, Nat.mod_lt n hp.pos⟩, hnS, ?_⟩
      · have hne : n % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd
        omega
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt n hp.pos)]
    · rintro ⟨a, ⟨ha1, hap⟩, hnS, hmod⟩
      refine ⟨hnS, ?_⟩
      rw [Nat.mod_eq_of_lt hap] at hmod
      intro hdvd
      have h0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 p : Set ℕ)
      (fun a => S.filter (fun n => n % p = a % p)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [Finset.mem_filter] at hna hnb
    rw [Nat.mod_eq_of_lt ha.2] at hna
    rw [Nat.mod_eq_of_lt hb.2] at hnb
    exact hab (hna.2.symm.trans hnb.2)
  have hcard_not_dvd : (S.filter (fun n => ¬ p ∣ n)).card =
      ∑ a ∈ Finset.Ico 1 p, (S.filter (fun n => n % p = a % p)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hsum_lb : ∑ a ∈ Finset.Ico 1 p, (M / (Nat.totient p : ℝ) - E) ≤
      ((S.filter (fun n => ¬ p ∣ n)).card : ℝ) := by
    rw [hcard_not_dvd, Nat.cast_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hndvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) ha.2
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    linarith [h_mod a hcop]
  have htot_eq : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hp2 : 2 ≤ p := hp.two_le
  have htot_ne : (Nat.totient p : ℝ) ≠ 0 := by
    rw [htot_eq]
    exact_mod_cast (by omega : p - 1 ≠ 0)
  have hsum_eval : ∑ _a ∈ Finset.Ico 1 p, (M / (Nat.totient p : ℝ) - E) =
      M - ((p - 1 : ℕ) : ℝ) * E := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← htot_eq, mul_sub]
    rw [mul_div_cancel₀ M htot_ne, htot_eq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun n => p ∣ n)
  have hsplit_real : ((S.filter (fun n => p ∣ n)).card : ℝ) +
      ((S.filter (fun n => ¬ p ∣ n)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsplit
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hp_sub] at hsum_eval
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194285.main) := by
  rintro ⟨A, hA⟩
  obtain ⟨C, X, hC, hX, hAX⟩ := hA ((1 : ℝ) / 20) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set K₀ : ℝ := (3 / (2 * Real.log 2)) *
    (1 + 48 / Real.log 2 + (48 / Real.log 2) ^ 2 + (48 / Real.log 2) ^ 3)
  have hK₀_pos : 0 < K₀ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max 1 X) ((20 * Real.log 2) * (2 + 2 * C + K₀) ^ 2))
  have hk1_real : (1 : ℝ) < (k : ℝ) := (le_trans (le_max_left 1 X) (le_max_left _ _)).trans_lt hk
  have hk1 : 1 ≤ k := by
    have : 1 < k := by exact_mod_cast hk1_real
    omega
  have hkX : X < (k : ℝ) := (le_trans (le_max_right 1 X) (le_max_left _ _)).trans_lt hk
  have hk_big : (20 * Real.log 2) * (2 + 2 * C + K₀) ^ 2 < (k : ℝ) :=
    (le_max_right _ _).trans_lt hk
  set N : ℕ := 2 ^ (20 * k)
  set Y : ℕ := 2 ^ (4 * k)
  set x : ℝ := (2 : ℝ) ^ (20 * k)
  have hx_cast : x = (N : ℝ) := by simp [x, N]
  have hx_ge_X : X ≤ x := by
    have h1 : (k : ℝ) ≤ (20 * k : ℝ) := by linarith
    have h2 : (20 * k : ℕ) ≤ N := (Nat.lt_two_pow_self (n := 20 * k)).le
    have h3 : ((20 * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    rw [hx_cast]
    push_cast at h3
    linarith
  obtain ⟨h_tot_abs, h_mod_abs⟩ := hAX x hx_ge_X
  have hrpow : x ^ ((1 : ℝ) / 2 + 1 / 20) = (2 : ℝ) ^ (11 * k) := by
    show ((2 : ℝ) ^ (20 * k)) ^ ((1 : ℝ) / 2 + 1 / 20) = (2 : ℝ) ^ (11 * k)
    rw [← Real.rpow_natCast (2 : ℝ) (20 * k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((20 * k : ℕ) : ℝ) * ((1 : ℝ) / 2 + 1 / 20) = ((11 * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hrpow] at h_tot_abs h_mod_abs
  set S : Finset ℕ := OMA.S_mo_194285.below A x
  set M_val : ℝ := x / Real.sqrt (Real.log x)
  set E_val : ℝ := C * (2 : ℝ) ^ (11 * k)
  have hE_nonneg : 0 ≤ E_val := by positivity
  have h_tot_ub : (S.card : ℝ) - M_val ≤ E_val := (abs_le.mp h_tot_abs).2
  have h_tot_lb : M_val - E_val ≤ (S.card : ℝ) := by linarith [(abs_le.mp h_tot_abs).1]
  have hS_le : ∀ n ∈ S, n ≤ N := by
    intro n hn
    change n ∈ OMA.S_mo_194285.below A x at hn
    rw [hx_cast] at hn
    unfold OMA.S_mo_194285.below at hn
    simp only [Finset.mem_filter, Finset.mem_range, Nat.floor_natCast] at hn
    omega
  set S_smooth : Finset ℕ := (Nat.primesLE Y).biUnion (fun p => S.filter (fun n => p ∣ n))
  set S_rough : Finset ℕ :=
    (Finset.Icc 2 N).filter (fun n => ∀ p ≤ n, p.Prime → p ∣ n → Y < p)
  have hS_cover : S ⊆ Finset.range 2 ∪ S_smooth ∪ S_rough := by
    intro n hn
    have hnN : n ≤ N := hS_le n hn
    by_cases hn2 : n < 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hn2))
    · by_cases hsm : ∃ p, p.Prime ∧ p ∣ n ∧ p ≤ Y
      · rcases hsm with ⟨p, hp, hdvd, hpY⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        exact ⟨p, Nat.mem_primesLE.mpr ⟨hpY, hp⟩, Finset.mem_filter.mpr ⟨hn, hdvd⟩⟩
      · push Not at hsm
        refine Finset.mem_union_right _ ?_
        simp only [S_rough, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hnN⟩, fun p _ hp hdvd => hsm p hp hdvd⟩
  have hS_card_split : (S.card : ℝ) ≤ 2 + (S_smooth.card : ℝ) + (S_rough.card : ℝ) := by
    have h1 : S.card ≤ (Finset.range 2 ∪ S_smooth ∪ S_rough).card := Finset.card_le_card hS_cover
    have h2 : (Finset.range 2 ∪ S_smooth ∪ S_rough).card ≤
        (Finset.range 2 ∪ S_smooth).card + S_rough.card := Finset.card_union_le _ _
    have h3 : (Finset.range 2 ∪ S_smooth).card ≤ (Finset.range 2).card + S_smooth.card :=
      Finset.card_union_le _ _
    have h4 : (Finset.range 2).card = 2 := Finset.card_range 2
    have hnat : S.card ≤ 2 + S_smooth.card + S_rough.card := by omega
    exact_mod_cast hnat
  have hsmooth_le : (S_smooth.card : ℝ) ≤ C * (2 : ℝ) ^ (19 * k) := by
    have hcard_bi : S_smooth.card ≤ ∑ p ∈ Nat.primesLE Y, (S.filter (fun n => p ∣ n)).card :=
      Finset.card_biUnion_le
    have h_each_p : ∀ p ∈ Nat.primesLE Y, ((S.filter (fun n => p ∣ n)).card : ℝ) ≤
        (Y : ℝ) * E_val := by
      intro p hp
      have hp_le : p ≤ Y := (Nat.mem_primesLE.mp hp).1
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
      have hdvd_le : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ (p : ℝ) * E_val := by
        apply card_filter_dvd_le S p hp_prime M_val E_val h_tot_ub
        intro a hcop
        have hma := h_mod_abs p a hp_prime.pos hcop
        have hdiv : M_val / (Nat.totient p : ℝ) =
            x / ((Nat.totient p : ℝ) * Real.sqrt (Real.log x)) := by
          simp only [M_val]
          ring
        rw [hdiv]
        linarith [(abs_le.mp hma).1]
      exact hdvd_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_le) hE_nonneg)
    have hprimes_card : (Nat.primesLE Y).card ≤ Y := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      calc ((Finset.Icc 1 Y).filter Nat.Prime).card ≤ (Finset.Icc 1 Y).card :=
            Finset.card_filter_le _ _
        _ = Y := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel Y 1
    have hY_cast : (Y : ℝ) = (2 : ℝ) ^ (4 * k) := by simp [Y]
    calc (S_smooth.card : ℝ)
        ≤ ∑ p ∈ Nat.primesLE Y, ((S.filter (fun n => p ∣ n)).card : ℝ) := by
          exact_mod_cast hcard_bi
      _ ≤ ∑ _p ∈ Nat.primesLE Y, ((Y : ℝ) * E_val) := Finset.sum_le_sum h_each_p
      _ = ((Nat.primesLE Y).card : ℝ) * ((Y : ℝ) * E_val) := by simp
      _ ≤ (Y : ℝ) * ((Y : ℝ) * E_val) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hprimes_card) (by positivity)
      _ = C * (2 : ℝ) ^ (19 * k) := by
          simp only [E_val, hY_cast]
          have hpow : (2 : ℝ) ^ (4 * k) * ((2 : ℝ) ^ (4 * k) * (2 : ℝ) ^ (11 * k)) =
              (2 : ℝ) ^ (19 * k) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc (2 : ℝ) ^ (4 * k) * ((2 : ℝ) ^ (4 * k) * (C * (2 : ℝ) ^ (11 * k)))
              = C * ((2 : ℝ) ^ (4 * k) * ((2 : ℝ) ^ (4 * k) * (2 : ℝ) ^ (11 * k))) := by ring
            _ = C * (2 : ℝ) ^ (19 * k) := by rw [hpow]
  have hrough_le : (S_rough.card : ℝ) ≤ K₀ * (x / (k : ℝ)) := card_rough_le k hk1
  have hmain_ineq : M_val ≤ 2 + E_val + C * (2 : ℝ) ^ (19 * k) + K₀ * (x / (k : ℝ)) := by
    linarith
  have hx_pos : 0 < x := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogx : Real.log x = (20 * (k : ℝ)) * Real.log 2 := by
    show Real.log ((2 : ℝ) ^ (20 * k)) = (20 * (k : ℝ)) * Real.log 2
    rw [Real.log_pow]
    push_cast
    ring
  have hdiv_x : 1 / Real.sqrt ((20 * (k : ℝ)) * Real.log 2) ≤ (2 + 2 * C + K₀) / (k : ℝ) := by
    have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h2k_le_9k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (9 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k_le_20k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (20 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 2 / x ≤ 2 / (k : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hk_pos (hk_le_2k.trans h2k_le_20k)
    have hterm2 : E_val / x ≤ C / (k : ℝ) := by
      have heq : E_val / x = C / (2 : ℝ) ^ (9 * k) := by
        simp only [E_val, x]
        have hpow : (2 : ℝ) ^ (20 * k) = (2 : ℝ) ^ (11 * k) * (2 : ℝ) ^ (9 * k) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left hC.le hk_pos (hk_le_2k.trans h2k_le_9k)
    have hterm3 : C * (2 : ℝ) ^ (19 * k) / x ≤ C / (k : ℝ) := by
      have heq : C * (2 : ℝ) ^ (19 * k) / x = C / (2 : ℝ) ^ k := by
        simp only [x]
        have hpow : (2 : ℝ) ^ (20 * k) = (2 : ℝ) ^ (19 * k) * (2 : ℝ) ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left hC.le hk_pos hk_le_2k
    have hterm4 : K₀ * (x / (k : ℝ)) / x = K₀ / (k : ℝ) := by
      field_simp
    have hM_div : M_val / x = 1 / Real.sqrt ((20 * (k : ℝ)) * Real.log 2) := by
      simp only [M_val, hlogx]
      field_simp
    have hdiv := div_le_div_of_nonneg_right hmain_ineq hx_pos.le
    rw [hM_div] at hdiv
    have hsplit_rhs : (2 + E_val + C * (2 : ℝ) ^ (19 * k) + K₀ * (x / (k : ℝ))) / x =
        2 / x + E_val / x + C * (2 : ℝ) ^ (19 * k) / x + K₀ * (x / (k : ℝ)) / x := by
      ring
    rw [hsplit_rhs, hterm4] at hdiv
    have hadd : 2 / (k : ℝ) + C / (k : ℝ) + C / (k : ℝ) + K₀ / (k : ℝ) =
        (2 + 2 * C + K₀) / (k : ℝ) := by ring
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((20 * (k : ℝ)) * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  have hk_le_prod : (k : ℝ) ≤ (2 + 2 * C + K₀) * Real.sqrt ((20 * (k : ℝ)) * Real.log 2) := by
    have h1 := mul_le_mul_of_nonneg_right hdiv_x (mul_pos hk_pos hsqrt_pos).le
    have hL : (1 / Real.sqrt ((20 * (k : ℝ)) * Real.log 2)) *
        ((k : ℝ) * Real.sqrt ((20 * (k : ℝ)) * Real.log 2)) = (k : ℝ) := by
      field_simp
    have hR : ((2 + 2 * C + K₀) / (k : ℝ)) *
        ((k : ℝ) * Real.sqrt ((20 * (k : ℝ)) * Real.log 2)) =
        (2 + 2 * C + K₀) * Real.sqrt ((20 * (k : ℝ)) * Real.log 2) := by
      field_simp
    linarith
  have hsq : (k : ℝ) ^ 2 ≤
      ((2 + 2 * C + K₀) * Real.sqrt ((20 * (k : ℝ)) * Real.log 2)) ^ 2 :=
    pow_le_pow_left₀ hk_pos.le hk_le_prod 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith
