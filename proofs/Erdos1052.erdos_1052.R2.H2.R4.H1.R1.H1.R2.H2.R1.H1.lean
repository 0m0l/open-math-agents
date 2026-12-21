import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1

/-! Multiplicative expansion identity for the odd-prime successor map `T`. -/

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2.H2.R1
-- Credit: @ordinarybob

open scoped BigOperators

private lemma prod_odd_mul (f : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∏ p ∈ (x * y).primeFactors.erase 2, f p ^ (x * y).factorization p) =
      (∏ p ∈ x.primeFactors.erase 2, f p ^ x.factorization p) *
      (∏ p ∈ y.primeFactors.erase 2, f p ^ y.factorization p) := by
  have hfac : ∀ p ∈ (x * y).primeFactors.erase 2,
      f p ^ (x * y).factorization p = f p ^ x.factorization p * f p ^ y.factorization p := by
    intro p _
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply, pow_add]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hx_sub : x.primeFactors.erase 2 ⊆ (x * y).primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp2, hpx⟩ := Finset.mem_erase.mp hp
    rw [Finset.mem_erase, Nat.primeFactors_mul hx hy, Finset.mem_union]
    exact ⟨hp2, Or.inl hpx⟩
  have hy_sub : y.primeFactors.erase 2 ⊆ (x * y).primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp2, hpy⟩ := Finset.mem_erase.mp hp
    rw [Finset.mem_erase, Nat.primeFactors_mul hx hy, Finset.mem_union]
    exact ⟨hp2, Or.inr hpy⟩
  have hpx_eq : (∏ p ∈ (x * y).primeFactors.erase 2, f p ^ x.factorization p) =
      ∏ p ∈ x.primeFactors.erase 2, f p ^ x.factorization p := by
    refine (Finset.prod_subset hx_sub (fun p hp hnot => ?_)).symm
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hnotpf : p ∉ x.primeFactors := fun h => hnot (Finset.mem_erase.mpr ⟨hp2, h⟩)
    rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
  have hpy_eq : (∏ p ∈ (x * y).primeFactors.erase 2, f p ^ y.factorization p) =
      ∏ p ∈ y.primeFactors.erase 2, f p ^ y.factorization p := by
    refine (Finset.prod_subset hy_sub (fun p hp hnot => ?_)).symm
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hnotpf : p ∉ y.primeFactors := fun h => hnot (Finset.mem_erase.mpr ⟨hp2, h⟩)
    rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
  rw [hpx_eq, hpy_eq]

private lemma prod_odd_prime (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∏ q ∈ p.primeFactors.erase 2, f q ^ p.factorization q) = f p := by
  have hpf : p.primeFactors = {p} := hp.primeFactors
  have hne : p ≠ 2 := by omega
  have herase : p.primeFactors.erase 2 = {p} := by
    rw [hpf]
    ext q
    simp only [Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hne, h⟩⟩
  rw [herase, Finset.prod_singleton, hp.factorization_self, pow_one]

private lemma prod_odd_two (f : ℕ → ℕ) :
    (∏ q ∈ (2 : ℕ).primeFactors.erase 2, f q ^ (2 : ℕ).factorization q) = 1 := by
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
  rw [hpf, Finset.erase_singleton, Finset.prod_empty]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  intro T hT2 hTp
  have hmul_step : ∀ {a b : ℕ}, 0 < T a → 0 < T b →
      a * (∏ p ∈ (T a).primeFactors.erase 2, (p + 1) ^ (T a).factorization p) =
        2 ^ (T a).factorization 2 *
          (∏ p ∈ (T a).primeFactors.erase 2, p ^ (T a).factorization p) →
      b * (∏ p ∈ (T b).primeFactors.erase 2, (p + 1) ^ (T b).factorization p) =
        2 ^ (T b).factorization 2 *
          (∏ p ∈ (T b).primeFactors.erase 2, p ^ (T b).factorization p) →
      0 < T (a * b) ∧
      (a * b) * (∏ p ∈ (T (a * b)).primeFactors.erase 2, (p + 1) ^ (T (a * b)).factorization p) =
        2 ^ (T (a * b)).factorization 2 *
          (∏ p ∈ (T (a * b)).primeFactors.erase 2, p ^ (T (a * b)).factorization p) := by
    intro a b hTa hTb ha hb
    have hTab : T (a * b) = T a * T b := map_mul T a b
    refine ⟨by rw [hTab]; exact Nat.mul_pos hTa hTb, ?_⟩
    rw [hTab, prod_odd_mul (fun p => p + 1) hTa.ne' hTb.ne',
      prod_odd_mul (fun p => p) hTa.ne' hTb.ne',
      Nat.factorization_mul hTa.ne' hTb.ne', Finsupp.add_apply, pow_add]
    calc (a * b) * ((∏ p ∈ (T a).primeFactors.erase 2, (p + 1) ^ (T a).factorization p) *
            (∏ p ∈ (T b).primeFactors.erase 2, (p + 1) ^ (T b).factorization p))
        = (a * (∏ p ∈ (T a).primeFactors.erase 2, (p + 1) ^ (T a).factorization p)) *
          (b * (∏ p ∈ (T b).primeFactors.erase 2, (p + 1) ^ (T b).factorization p)) := by ring
      _ = (2 ^ (T a).factorization 2 *
            (∏ p ∈ (T a).primeFactors.erase 2, p ^ (T a).factorization p)) *
          (2 ^ (T b).factorization 2 *
            (∏ p ∈ (T b).primeFactors.erase 2, p ^ (T b).factorization p)) := by rw [ha, hb]
      _ = 2 ^ (T a).factorization 2 * 2 ^ (T b).factorization 2 *
          ((∏ p ∈ (T a).primeFactors.erase 2, p ^ (T a).factorization p) *
           (∏ p ∈ (T b).primeFactors.erase 2, p ^ (T b).factorization p)) := by ring
  have htwo : 0 < T 2 ∧
      2 * (∏ p ∈ (T 2).primeFactors.erase 2, (p + 1) ^ (T 2).factorization p) =
        2 ^ (T 2).factorization 2 *
          (∏ p ∈ (T 2).primeFactors.erase 2, p ^ (T 2).factorization p) := by
    rw [hT2, prod_odd_two (fun p => p + 1), prod_odd_two (fun p => p)]
    simp [Nat.prime_two.factorization_self]
  have hstrong : ∀ n : ℕ, 0 < n →
      0 < T n ∧
      n * (∏ p ∈ (T n).primeFactors.erase 2, (p + 1) ^ (T n).factorization p) =
        2 ^ (T n).factorization 2 *
          (∏ p ∈ (T n).primeFactors.erase 2, p ^ (T n).factorization p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1
        rw [map_one]
        simp
      by_cases h2 : n = 2
      · subst h2
        exact htwo
      by_cases hpr : n.Prime
      · have hn3 : 3 ≤ n := by
          have := hpr.two_le
          omega
        have hodd : n % 2 = 1 := by
          rcases hpr.eq_two_or_odd with h | h
          · omega
          · exact h
        let m := (1 + n) / 2
        have h1n : 1 + n = 2 * m := by omega
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        obtain ⟨hTm_pos, hTm_eq⟩ := ih m hm_lt hm_pos
        obtain ⟨hT1n_pos, hT1n_eq⟩ := hmul_step htwo.1 hTm_pos htwo.2 hTm_eq
        rw [← h1n] at hT1n_pos hT1n_eq
        have hTn : T n = n * T (1 + n) := hTp n hpr hn3
        have hp2_zero : n.factorization 2 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          omega
        refine ⟨by rw [hTn]; exact Nat.mul_pos (by omega) hT1n_pos, ?_⟩
        rw [hTn, prod_odd_mul (fun q => q + 1) (by omega) hT1n_pos.ne',
          prod_odd_mul (fun q => q) (by omega) hT1n_pos.ne',
          prod_odd_prime (fun q => q + 1) hpr hn3,
          prod_odd_prime (fun q => q) hpr hn3,
          Nat.factorization_mul (by omega) hT1n_pos.ne', Finsupp.add_apply, hp2_zero, zero_add]
        calc n * ((n + 1) * ∏ p ∈ (T (1 + n)).primeFactors.erase 2,
                (p + 1) ^ (T (1 + n)).factorization p)
            = n * ((1 + n) * ∏ p ∈ (T (1 + n)).primeFactors.erase 2,
                (p + 1) ^ (T (1 + n)).factorization p) := by ring
          _ = n * (2 ^ (T (1 + n)).factorization 2 *
                ∏ p ∈ (T (1 + n)).primeFactors.erase 2, p ^ (T (1 + n)).factorization p) := by
              rw [hT1n_eq]
          _ = 2 ^ (T (1 + n)).factorization 2 *
                (n * ∏ p ∈ (T (1 + n)).primeFactors.erase 2, p ^ (T (1 + n)).factorization p) := by
              ring
      · let p := n.minFac
        have hp_pr : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        have hp_lt : p < n := lt_of_le_of_ne (Nat.minFac_le hn) (fun heq => hpr (heq ▸ hp_pr))
        let q := n / p
        have hnq : p * q = n := Nat.mul_div_cancel' hp_dvd
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hp_dvd) hp_pr.pos
        have hq_lt : q < n := by
          have := hp_pr.two_le
          exact Nat.div_lt_self hn (by omega)
        obtain ⟨hTp_pos, hTp_eq⟩ := ih p hp_lt hp_pr.pos
        obtain ⟨hTq_pos, hTq_eq⟩ := ih q hq_lt hq_pos
        simpa only [hnq] using hmul_step hTp_pos hTq_pos hTp_eq hTq_eq
  intro n hn
  exact (hstrong n hn).2
