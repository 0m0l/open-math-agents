import OMAReductions.R_oeis_a217016_R1

-- Reduction oeis-a217016.R1.H1.R1 of step oeis-a217016.R1.H1
-- Credit: @Deathtr0yer

open scoped BigOperators

namespace OMA.R_oeis_a217016_R1_H1_R1

open OMA.S_oeis_a217016 OMA.R_oeis_a217016_R1

private lemma nth_prime_le11 :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧
    Nat.nth Nat.Prime 2 = 5 ∧ Nat.nth Nat.Prime 3 = 7 ∧
    Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
    Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧
    Nat.nth Nat.Prime 8 = 23 ∧ Nat.nth Nat.Prime 9 = 29 ∧
    Nat.nth Nat.Prime 10 = 31 ∧ Nat.nth Nat.Prime 11 = 37 := by
  have h : ∀ k p : ℕ, p.Prime → Nat.count Nat.Prime p = k → Nat.nth Nat.Prime k = p := by
    intro k p hp hc
    have h0 := Nat.nth_count hp
    rwa [hc] at h0
  have hstep : ∀ n c : ℕ, Nat.count Nat.Prime n = c →
      Nat.count Nat.Prime (n + 1) = c + if n.Prime then 1 else 0 := by
    intro n c hc; rw [Nat.count_succ, hc]
  have hcp : ∀ a b c : ℕ, a + 1 = b → Nat.count Nat.Prime a = c → a.Prime →
      Nat.count Nat.Prime b = c + 1 := fun a b c hab hc hp => by
    subst hab; rw [hstep a c hc, if_pos hp]
  have hcn : ∀ a b c : ℕ, a + 1 = b → Nat.count Nat.Prime a = c → ¬ a.Prime →
      Nat.count Nat.Prime b = c := fun a b c hab hc hp => by
    subst hab; rw [hstep a c hc, if_neg hp, Nat.add_zero]
  have c6 : Nat.count Nat.Prime 6 = 3 :=
    hcp 5 6 2 rfl (hcn 4 5 2 rfl (hcp 3 4 1 rfl (hcp 2 3 0 rfl (hcn 1 2 0 rfl (hcn 0 1 0 rfl (Nat.count_zero Nat.Prime) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have c7 : Nat.count Nat.Prime 7 = 3 := hcn 6 7 3 rfl c6 (by norm_num)
  have c11 : Nat.count Nat.Prime 11 = 4 := hcn 10 11 4 rfl (hcn 9 10 4 rfl (hcn 8 9 4 rfl (hcp 7 8 3 rfl c7 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have c13 : Nat.count Nat.Prime 13 = 5 := hcn 12 13 5 rfl (hcp 11 12 4 rfl c11 (by norm_num)) (by norm_num)
  have c17 : Nat.count Nat.Prime 17 = 6 := hcn 16 17 6 rfl (hcn 15 16 6 rfl (hcn 14 15 6 rfl (hcp 13 14 5 rfl c13 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have c19 : Nat.count Nat.Prime 19 = 7 := hcn 18 19 7 rfl (hcp 17 18 6 rfl c17 (by norm_num)) (by norm_num)
  have c23 : Nat.count Nat.Prime 23 = 8 := hcn 22 23 8 rfl (hcn 21 22 8 rfl (hcn 20 21 8 rfl (hcp 19 20 7 rfl c19 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have c29 : Nat.count Nat.Prime 29 = 9 := hcn 28 29 9 rfl (hcn 27 28 9 rfl (hcn 26 27 9 rfl (hcn 25 26 9 rfl (hcn 24 25 9 rfl (hcp 23 24 8 rfl c23 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have c31 : Nat.count Nat.Prime 31 = 10 := hcn 30 31 10 rfl (hcp 29 30 9 rfl c29 (by norm_num)) (by norm_num)
  have c37 : Nat.count Nat.Prime 37 = 11 := hcn 36 37 11 rfl (hcn 35 36 11 rfl (hcn 34 35 11 rfl (hcn 33 34 11 rfl (hcn 32 33 11 rfl (hcp 31 32 10 rfl c31 (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  exact ⟨Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five,
    h 3 7 (by norm_num) c7,
    h 4 11 (by norm_num) c11,
    h 5 13 (by norm_num) c13,
    h 6 17 (by norm_num) c17,
    h 7 19 (by norm_num) c19,
    h 8 23 (by norm_num) c23,
    h 9 29 (by norm_num) c29,
    h 10 31 (by norm_num) c31,
    h 11 37 (by norm_num) c37⟩

private lemma primorial_comp {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k).Prime := by
  intro hp
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h2dvd : 2 ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
    simpa [Nat.nth_prime_zero_eq_two] using
      Finset.dvd_prod_of_mem (fun k => Nat.nth Nat.Prime k) h0
  rcases (Nat.dvd_prime hp).mp h2dvd with h1 | heq
  · omega
  · have h1m : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h3dvd : 3 ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
      simpa [Nat.nth_prime_one_eq_three] using
        Finset.dvd_prod_of_mem (fun k => Nat.nth Nat.Prime k) h1m
    omega

private lemma witness_840_mem_S5 : 840 ∈ S 5 := by
  have hp5 : prime 5 = 11 := by
    have h4 := nth_prime_le11.2.2.2.2.1
    exact h4
  refine ⟨by norm_num, fun p q hp hq hpq hsum hsm => ?_⟩
  let d : ℕ := 840 - p
  have hq_eq : q = 840 + d := by omega
  have hp_eq : p = 840 - d := by omega
  have hdiff_eq : q - p = 2 * d := by omega
  by_cases hd0 : d = 0
  · have : p = 840 := by omega
    rw [this] at hp; norm_num at hp
  · have hnot_small : ∀ ℓ ∈ ([2, 3, 5, 7] : List ℕ), ¬ ℓ ∣ d := by
      intro ℓ hℓ hℓd
      have hℓ840 : ℓ ∣ 840 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl <;> norm_num
      have hℓq : ℓ ∣ q := by rw [hq_eq]; exact dvd_add hℓ840 hℓd
      have hℓ_le : ℓ ≤ 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl <;> omega
      have hℓ_ge2 : 2 ≤ ℓ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl <;> omega
      rcases (Nat.dvd_prime hq).mp hℓq with h1 | heq
      · omega
      · omega
    have honly11 : ∀ m : ℕ, 1 ≤ m →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ≤ 11) →
        (∀ ℓ ∈ ([2, 3, 5, 7] : List ℕ), ¬ ℓ ∣ m) →
        ∃ k : ℕ, m = 11 ^ k := by
      intro m hm hle hns
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases h1 : m = 1
        · exact ⟨0, by simp [h1]⟩
        · obtain ⟨ℓ, hℓp, hℓm⟩ := Nat.exists_prime_and_dvd h1
          have hℓ_le11 : ℓ ≤ 11 := hle ℓ hℓp hℓm
          have hℓ_ge2 : 2 ≤ ℓ := hℓp.two_le
          have hℓ11 : ℓ = 11 := by
            by_contra hne
            have hmem : ℓ ∈ ([2, 3, 5, 7] : List ℕ) := by
              have : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by
                interval_cases ℓ <;> norm_num at hℓp <;> omega
              simp [this]
            exact hns ℓ hmem hℓm
          subst hℓ11
          rcases hℓm with ⟨m', hm'⟩
          have hm'_pos : 1 ≤ m' := by omega
          have hm'_lt : m' < 11 * m' := by omega
          have ⟨k, hk⟩ := ih m' (by rw [hm']; exact hm'_lt) hm'_pos
            (fun r hr hrd => hle r hr (hrd.trans ⟨11, by rw [hm']; ring⟩))
            (fun r hrm hrd => hns r hrm (hrd.trans ⟨11, by rw [hm']; ring⟩))
          exact ⟨k + 1, by rw [hm', hk, pow_succ']⟩
    have hd_sm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ℓ ≤ 11 := by
      intro ℓ hℓ hℓd
      rcases hsm with h0 | hb
      · omega
      · have := hb ℓ hℓ (dvd_trans hℓd ⟨2, by omega⟩)
        rwa [hp5] at this
    obtain ⟨k, hk⟩ := honly11 d (by omega) hd_sm hnot_small
    have hd_lt : d < 840 := by have := hp.two_le; omega
    have hk_le2 : k ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ k := by omega
      have hpow : 11 ^ 3 ≤ 11 ^ k := Nat.pow_le_pow_right (by norm_num) h3
      rw [← hk] at hpow
      omega
    interval_cases k
    · norm_num at hk; rw [hk] at hq_eq; rw [hq_eq] at hq; norm_num at hq
    · norm_num at hk; rw [hk] at hq_eq; rw [hq_eq] at hq; norm_num at hq
    · norm_num at hk; rw [hk] at hq_eq; rw [hq_eq] at hq; norm_num at hq

private lemma exists_witness_le_12 {n : ℕ} (h4 : 4 ≤ n) (h12 : n ≤ 12) :
    ∃ r ∈ S n, r ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
  rcases nth_prime_le11 with ⟨h0, h1, h2, h3, h4p, h5p, h6p, h7p, h8p, h9p, h10p, h11p⟩
  have hP_step : ∀ m : ℕ, (∏ k ∈ Finset.range (m + 1), Nat.nth Nat.Prime k) =
      (∏ k ∈ Finset.range m, Nat.nth Nat.Prime k) * Nat.nth Nat.Prime m :=
    fun m => Finset.prod_range_succ _ m
  have hP4 : (∏ k ∈ Finset.range 4, Nat.nth Nat.Prime k) = 210 := by
    simp [Finset.prod_range_succ, h0, h1, h2, h3]
  have hP5 : (∏ k ∈ Finset.range 5, Nat.nth Nat.Prime k) = 2310 := by
    rw [hP_step 4, hP4, h4p]
  have hP6 : (∏ k ∈ Finset.range 6, Nat.nth Nat.Prime k) = 30030 := by
    rw [hP_step 5, hP5, h5p]
  have hP7 : (∏ k ∈ Finset.range 7, Nat.nth Nat.Prime k) = 510510 := by
    rw [hP_step 6, hP6, h6p]
  have hP8 : (∏ k ∈ Finset.range 8, Nat.nth Nat.Prime k) = 9699690 := by
    rw [hP_step 7, hP7, h7p]
  have hP9 : (∏ k ∈ Finset.range 9, Nat.nth Nat.Prime k) = 223092870 := by
    rw [hP_step 8, hP8, h8p]
  have hP10 : (∏ k ∈ Finset.range 10, Nat.nth Nat.Prime k) = 6469693230 := by
    rw [hP_step 9, hP9, h9p]
  have hP11 : (∏ k ∈ Finset.range 11, Nat.nth Nat.Prime k) = 200560490130 := by
    rw [hP_step 10, hP10, h10p]
  have hP12 : (∏ k ∈ Finset.range 12, Nat.nth Nat.Prime k) = 7420738134810 := by
    rw [hP_step 11, hP11, h11p]
  have hself : ∀ (m P : ℕ), 2 ≤ m → (∏ k ∈ Finset.range m, Nat.nth Nat.Prime k) = P →
      ¬ ((P - 1).Prime ∧ (P + 1).Prime) →
      ∃ r ∈ S m, r ≤ ∏ k ∈ Finset.range m, Nat.nth Nat.Prime k := by
    intro m P hm hP hnt
    refine ⟨P, ?_, by rw [hP]⟩
    have hPc : ¬ P.Prime := hP ▸ primorial_comp hm
    have hPgt : 1 < P := by
      have := two_le_primorial (n := m) (by omega); omega
    exact mem_S_of_primorial_dvd (by omega) hPgt hPc (by rw [hP]) hnt
  interval_cases n
  · exact hself 4 210 (by omega) hP4 (fun ⟨hp, _⟩ => by
      have : (209 : ℕ) = 11 * 19 := by norm_num
      have hd : 11 ∣ 209 := ⟨19, this⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact ⟨840, witness_840_mem_S5, by rw [hP5]; norm_num⟩
  · exact hself 6 30030 (by omega) hP6 (fun ⟨_, hp⟩ => by
      have hd : 59 ∣ 30031 := ⟨509, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 7 510510 (by omega) hP7 (fun ⟨hp, _⟩ => by
      have hd : 61 ∣ 510509 := ⟨8369, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 8 9699690 (by omega) hP8 (fun ⟨hp, _⟩ => by
      have hd : 53 ∣ 9699689 := ⟨183013, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 9 223092870 (by omega) hP9 (fun ⟨hp, _⟩ => by
      have hd : 37 ∣ 223092869 := ⟨6029537, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 10 6469693230 (by omega) hP10 (fun ⟨hp, _⟩ => by
      have hd : 79 ∣ 6469693229 := ⟨81894851, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 11 200560490130 (by omega) hP11 (fun ⟨hp, _⟩ => by
      have hd : 228737 ∣ 200560490129 := ⟨876817, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)
  · exact hself 12 7420738134810 (by omega) hP12 (fun ⟨hp, _⟩ => by
      have hd : 229 ∣ 7420738134809 := ⟨32404970021, by norm_num⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)

/-- Twin-prime primorial witness existence for `n ≥ 13` with `prime n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → prime n % 4 = 1 →
    let P := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
    (P - 1).Prime → (P + 1).Prime → ∃ r ∈ S n, r < P

/-- Twin-prime primorial witness existence for `n ≥ 13` with `prime n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → prime n % 4 = 3 →
    let P := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
    (P - 1).Prime → (P + 1).Prime → ∃ r ∈ S n, r < P

/-- Certify all `4 ≤ n ≤ 12` unconditionally (`840 ∈ S 5`, primorials for `n ≠ 5`),
close every non-twin-prime primorial `P n` unconditionally via `mem_S_of_primorial_dvd`,
and split the remaining twin-prime primorials `n ≥ 13` by `prime n mod 4`. -/
theorem main : H1 → H2 → OMA.R_oeis_a217016_R1.H1 := by
  intro h1 h2 n hn
  by_cases h12 : n ≤ 12
  · exact exists_witness_le_12 hn h12
  · have h13 : 13 ≤ n := by omega
    let P : ℕ := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
    by_cases htw : (P - 1).Prime ∧ (P + 1).Prime
    · have hpn_prime : (prime n).Prime := Nat.prime_nth_prime (n - 1)
      have hpn_ge3 : 3 ≤ prime n := by
        have hmono : StrictMono (Nat.nth Nat.Prime) :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime
        have := hmono.monotone (show 1 ≤ n - 1 by omega)
        simpa [Nat.nth_prime_one_eq_three, prime] using this
      have hpn_odd : prime n % 2 = 1 := hpn_prime.eq_two_or_odd.resolve_left (by omega)
      have hmod4 : prime n % 4 = 1 ∨ prime n % 4 = 3 := by omega
      rcases hmod4 with hm1 | hm3
      · obtain ⟨r, hr, hlt⟩ := h1 n h13 hm1 htw.1 htw.2
        exact ⟨r, hr, le_of_lt hlt⟩
      · obtain ⟨r, hr, hlt⟩ := h2 n h13 hm3 htw.1 htw.2
        exact ⟨r, hr, le_of_lt hlt⟩
    · refine ⟨P, ?_, le_rfl⟩
      have hPgt : 1 < P := by
        have := two_le_primorial (n := n) (by omega); omega
      exact mem_S_of_primorial_dvd (by omega) hPgt (primorial_comp (by omega)) dvd_rfl htw

end OMA.R_oeis_a217016_R1_H1_R1
