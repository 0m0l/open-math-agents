import OMAStatements.S_mo_103716

open Filter Topology

private lemma aux_pow_bound (k : ℕ) (hk : 6 ≤ k) : 4 * k + 5 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h16 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    calc 4 * (k + 1) + 5 = (4 * k + 5) + 4 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h16
      _ = 2 ^ (k + 1) := by ring

private lemma nat_necklace_bound (p : ℕ) (hp : 12 ≤ p) :
    4 * (∑ d ∈ p.divisors, Nat.totient d * 2 ^ (p / d)) ≤ 6 * (2 ^ p - 1) := by
  have hp0 : 0 < p := by omega
  have h1mem : 1 ∈ p.divisors := Nat.one_mem_divisors.mpr hp0.ne'
  have hsplit : ∑ d ∈ p.divisors, Nat.totient d * 2 ^ (p / d) =
      2 ^ p + ∑ d ∈ p.divisors.erase 1, Nat.totient d * 2 ^ (p / d) := by
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp
  have hsum_le : ∑ d ∈ p.divisors.erase 1, Nat.totient d * 2 ^ (p / d) ≤ p * 2 ^ (p / 2) := by
    calc ∑ d ∈ p.divisors.erase 1, Nat.totient d * 2 ^ (p / d)
        ≤ ∑ d ∈ p.divisors.erase 1, Nat.totient d * 2 ^ (p / 2) := by
          apply Finset.sum_le_sum
          intro d hd
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right (by norm_num)
          have hd_mem := Finset.mem_erase.mp hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem.2
          have hd2 : 2 ≤ d := by omega
          exact Nat.div_le_div_left hd2 (by norm_num)
      _ = (∑ d ∈ p.divisors.erase 1, Nat.totient d) * 2 ^ (p / 2) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ p.divisors, Nat.totient d) * 2 ^ (p / 2) := by
          apply Nat.mul_le_mul_right
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset 1 p.divisors)
      _ = p * 2 ^ (p / 2) := by rw [Nat.sum_totient]
  have hhk : 6 ≤ p / 2 := by omega
  have haux := aux_pow_bound (p / 2) hhk
  have hp_le : 2 * p + 3 ≤ 2 ^ (p / 2) := by omega
  have hpow2 : 2 * p * 2 ^ (p / 2) + 3 ≤ 2 ^ p := by
    have h1 : 2 * p * 2 ^ (p / 2) + 3 ≤ (2 * p + 3) * 2 ^ (p / 2) := by
      have hpos : 1 ≤ 2 ^ (p / 2) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have h2 : (2 * p + 3) * 2 ^ (p / 2) ≤ 2 ^ (p / 2) * 2 ^ (p / 2) :=
      Nat.mul_le_mul_right _ hp_le
    have h3 : 2 ^ (p / 2) * 2 ^ (p / 2) ≤ 2 ^ p := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2p1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
  have h2c : 2 * (p * 2 ^ (p / 2)) = 2 * p * 2 ^ (p / 2) := by ring
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro hmain
  have h2 := hmain 2 (by norm_num)
  let f : ℕ → ℝ := fun n =>
    (∏ p ∈ Finset.Icc 1 n, OMA.S_mo_103716.N p 2) /
      ((2 : ℝ) ^ n / (n.factorial : ℝ) *
        ∏ p ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)))
  have hfactor_pos : ∀ p : ℕ, 1 ≤ p → 0 < (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)) := by
    intro p hp
    have hp1 : (1 : ℝ) < (2 : ℝ) ^ p := by
      exact_mod_cast (show 1 < 2 ^ p from Nat.one_lt_pow (by omega) (by norm_num))
    have : (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)) = (2 : ℝ) ^ p - 1 := by ring
    linarith
  have hN_nonneg : ∀ p : ℕ, 0 ≤ OMA.S_mo_103716.N p 2 := by
    intro p
    unfold OMA.S_mo_103716.N
    positivity
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp [f]
    apply div_nonneg
    · exact Finset.prod_nonneg fun p _ => hN_nonneg p
    · apply mul_nonneg
      · positivity
      · exact Finset.prod_nonneg fun p hp => (hfactor_pos p (Finset.mem_Icc.mp hp).1).le
  have hf_succ : ∀ n : ℕ,
      f (n + 1) = f n * (((n + 1 : ℝ) * OMA.S_mo_103716.N (n + 1) 2) /
        (2 * ((2 : ℝ) ^ (n + 1) - 1))) := by
    intro n
    dsimp [f]
    have hprod1 : ∏ p ∈ Finset.Icc 1 (n + 1), OMA.S_mo_103716.N p 2 =
        (∏ p ∈ Finset.Icc 1 n, OMA.S_mo_103716.N p 2) * OMA.S_mo_103716.N (n + 1) 2 :=
      Finset.prod_Icc_succ_top (by omega) _
    have hprod2 : ∏ p ∈ Finset.Icc 1 (n + 1), (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)) =
        (∏ p ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ))) *
          ((1 - (2 : ℝ) ^ (n + 1)) / (1 - (2 : ℝ))) :=
      Finset.prod_Icc_succ_top (by omega) _
    have hden_ne : (∏ p ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hfactor_pos p (Finset.mem_Icc.mp hp).1).ne'
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2n1_pos : 0 < (2 : ℝ) ^ (n + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast (show 1 < 2 ^ (n + 1) from Nat.one_lt_pow (by omega) (by norm_num))
      linarith
    have h2n1_ne : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := h2n1_pos.ne'
    have hrew : (1 - (2 : ℝ) ^ (n + 1)) / (1 - (2 : ℝ)) = (2 : ℝ) ^ (n + 1) - 1 := by ring
    rw [hprod1, hprod2, hrew]
    have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    have hfact_succ : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hpow_succ, hfact_succ]
    field_simp
  have hratio : ∀ p : ℕ, 12 ≤ p →
      ((p : ℝ) * OMA.S_mo_103716.N p 2) / (2 * ((2 : ℝ) ^ p - 1)) ≤ 3 / 4 := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hN : (p : ℝ) * OMA.S_mo_103716.N p 2 =
        ∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (2 : ℝ) ^ (p / d) := by
      unfold OMA.S_mo_103716.N
      field_simp
      norm_num
    have hbound : 4 * ((p : ℝ) * OMA.S_mo_103716.N p 2) ≤ 6 * ((2 : ℝ) ^ p - 1) := by
      rw [hN]
      have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
      have hnat := nat_necklace_bound p hp
      have hreal : (4 : ℝ) * (∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (2 : ℝ) ^ (p / d)) ≤
          6 * ((2 : ℝ) ^ p - 1) := by
        have hcast : ((4 * (∑ d ∈ p.divisors, Nat.totient d * 2 ^ (p / d)) : ℕ) : ℝ) ≤
            ((6 * (2 ^ p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [h1] at hcast
        exact hcast
      exact hreal
    have hpos : 0 < 2 * ((2 : ℝ) ^ p - 1) := by
      have : (1 : ℝ) < (2 : ℝ) ^ p := by
        exact_mod_cast (show 1 < 2 ^ p from Nat.one_lt_pow (by omega) (by norm_num))
      linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hf_step : ∀ k : ℕ, f (11 + k) ≤ (3 / 4 : ℝ) ^ k * f 11 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h12 : 12 ≤ 11 + k + 1 := by omega
      have hr : ((↑(11 + k) + 1) * OMA.S_mo_103716.N (11 + k + 1) 2) /
          (2 * ((2 : ℝ) ^ (11 + k + 1) - 1)) ≤ 3 / 4 := by
        simpa [Nat.cast_add] using hratio (11 + k + 1) h12
      have hle : f (11 + k + 1) ≤ (3 / 4 : ℝ) * f (11 + k) := by
        rw [hf_succ (11 + k)]
        have := mul_le_mul_of_nonneg_left hr (hf_nonneg (11 + k))
        exact this.trans_eq (mul_comm _ _)
      calc f (11 + (k + 1)) = f (11 + k + 1) := by rw [Nat.add_assoc]
        _ ≤ (3 / 4 : ℝ) * f (11 + k) := hle
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ k * f 11) := by
            apply mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (k + 1) * f 11 := by ring
  have ht1 : Tendsto (fun k : ℕ => f (11 + k)) atTop (𝓝 1) := by
    convert h2.comp (tendsto_add_atTop_nat 11) using 1
    ext k
    simp [f, Nat.add_comm]
  have ht0 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k * f 11) atTop (𝓝 (0 * f 11)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (f 11)
  have hle0 : (1 : ℝ) ≤ 0 * f 11 :=
    le_of_tendsto_of_tendsto' ht1 ht0 hf_step
  linarith
