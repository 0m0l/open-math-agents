import OMAReductions.R_oeis_a217016_R1

-- Reduction oeis-a217016.R1.H2.R1 of step oeis-a217016.R1.H2
-- Credit: @Deathtr0yer

open scoped BigOperators

namespace OMA.R_oeis_a217016_R1_H2_R1

open OMA.S_oeis_a217016 OMA.R_oeis_a217016_R1

private lemma prime_4_eq_7 : prime 4 = 7 := small_prime_values.2.2.2

private lemma prime_5_eq_11 : prime 5 = 11 := by
  have hcp : ∀ a b c : ℕ, a + 1 = b → Nat.count Nat.Prime a = c → a.Prime →
      Nat.count Nat.Prime b = c + 1 := fun a b c hab hc hp => by
    subst hab; rw [Nat.count_succ, hc, if_pos hp]
  have hcn : ∀ a b c : ℕ, a + 1 = b → Nat.count Nat.Prime a = c → ¬ a.Prime →
      Nat.count Nat.Prime b = c := fun a b c hab hc hp => by
    subst hab; rw [Nat.count_succ, hc, if_neg hp, Nat.add_zero]
  have hc : Nat.count Nat.Prime 11 = 4 :=
    hcn 10 11 4 rfl (hcn 9 10 4 rfl (hcn 8 9 4 rfl (hcp 7 8 3 rfl (hcn 6 7 3 rfl (hcp 5 6 2 rfl (hcn 4 5 2 rfl (hcp 3 4 1 rfl (hcp 2 3 0 rfl (hcn 1 2 0 rfl (hcn 0 1 0 rfl (Nat.count_zero Nat.Prime) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have h11 := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 11)
  change Nat.nth Nat.Prime 4 = 11
  rw [← hc]
  exact h11

private lemma witness_840_mem_S5 : 840 ∈ S 5 := by
  have hp5 : prime 5 = 11 := prime_5_eq_11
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

private def checkWits (ds7 primes235 : List ℕ) (r : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => ds7.contains d && Nat.blt d r && primes235.contains (r - d) && primes235.contains (r + d) && checkWits ds7 primes235 (r + 1) rest

private lemma checkWits_sound (ds7 primes235 : List ℕ) :
    ∀ (r0 : ℕ) (ws : List ℕ), checkWits ds7 primes235 r0 ws = true →
      ∀ i, i < ws.length →
        let r := r0 + i
        let d := ws.getD i 0
        d ∈ ds7 ∧ d < r ∧ (r - d) ∈ primes235 ∧ (r + d) ∈ primes235 := by
  intro r0 ws hok
  induction ws generalizing r0 with
  | nil => intro i hi; simp at hi
  | cons d rest ih =>
    intro i hi
    dsimp only [checkWits] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at hok
    cases i with
    | zero => exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2⟩
    | succ i =>
      have h := ih (r0 + 1) hok.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

set_option maxRecDepth 2000 in
private lemma not_mem_S4_lt_210 {r : ℕ} (hr1 : 1 < r) (hr210 : r < 210) : r ∉ S 4 := by
  let primes235 : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
     149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
     229, 233]
  have hprimes235 : ∀ p ∈ primes235, p.Prime := by
    intro p hp
    simp only [primes235, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsm_mul : ∀ {x y : ℕ}, 0 < x → 0 < y →
      SmoothDiff 7 x → SmoothDiff 7 y → SmoothDiff 7 (x * y) := by
    intro x y hx hy hx7 hy7
    right
    intro q hq hqxy
    rcases hq.dvd_mul.mp hqxy with hqx | hqy
    · rcases hx7 with h0 | hl
      · omega
      · exact hl q hq hqx
    · rcases hy7 with h0 | hl
      · omega
      · exact hl q hq hqy
  have hsm_p : ∀ {p : ℕ}, p.Prime → p ≤ 7 → SmoothDiff 7 p := by
    intro p hp hl
    right
    intro q hq hqp
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  let ds7 : List ℕ :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 24, 25, 27, 45]
  have hsm7 : ∀ d ∈ ds7, SmoothDiff 7 (2 * d) := by
    intro d hd
    have h2 : SmoothDiff 7 2 := hsm_p (by norm_num) (by omega)
    have h3 : SmoothDiff 7 3 := hsm_p (by norm_num) (by omega)
    have h5 : SmoothDiff 7 5 := hsm_p (by norm_num) (by omega)
    have h7 : SmoothDiff 7 7 := hsm_p (by norm_num) (by omega)
    have h4 : SmoothDiff 7 4 := hsm_mul (by omega) (by omega) h2 h2
    have h6 : SmoothDiff 7 6 := hsm_mul (by omega) (by omega) h2 h3
    have h8 : SmoothDiff 7 8 := hsm_mul (by omega) (by omega) h2 h4
    have h9 : SmoothDiff 7 9 := hsm_mul (by omega) (by omega) h3 h3
    have h10 : SmoothDiff 7 10 := hsm_mul (by omega) (by omega) h2 h5
    have h14 : SmoothDiff 7 14 := hsm_mul (by omega) (by omega) h2 h7
    have h15 : SmoothDiff 7 15 := hsm_mul (by omega) (by omega) h3 h5
    simp only [ds7, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simpa using h2
    · exact h4
    · exact h6
    · exact h8
    · exact h10
    · exact hsm_mul (by omega) (by omega) h2 h6
    · exact h14
    · exact hsm_mul (by omega) (by omega) h2 h8
    · exact hsm_mul (by omega) (by omega) h2 h9
    · exact hsm_mul (by omega) (by omega) h2 h10
    · exact show SmoothDiff 7 (4 * 6) from hsm_mul (by omega) (by omega) h4 h6
    · exact hsm_mul (by omega) (by omega) h2 h14
    · exact hsm_mul (by omega) (by omega) h2 h15
    · exact show SmoothDiff 7 (4 * 8) from hsm_mul (by omega) (by omega) h4 h8
    · exact show SmoothDiff 7 (4 * 9) from hsm_mul (by omega) (by omega) h4 h9
    · exact show SmoothDiff 7 (6 * 7) from hsm_mul (by omega) (by omega) h6 h7
    · exact show SmoothDiff 7 (6 * 8) from hsm_mul (by omega) (by omega) h6 h8
    · exact show SmoothDiff 7 (10 * 5) from hsm_mul (by omega) (by omega) h10 h5
    · exact show SmoothDiff 7 (6 * 9) from hsm_mul (by omega) (by omega) h6 h9
    · exact show SmoothDiff 7 (6 * 15) from hsm_mul (by omega) (by omega) h6 h15
  let wits : List ℕ :=
    [0, 0, 1, 0, 1, 0, 3, 2, 3, 0, 1, 0, 3, 2, 3, 0, 1, 0, 3, 2, 9, 0, 5, 6, 3, 4,
     9, 0, 1, 0, 9, 4, 3, 6, 5, 0, 9, 2, 3, 0, 1, 0, 3, 2, 15, 0, 5, 12, 3, 8, 9, 0,
     7, 12, 3, 4, 15, 0, 1, 0, 9, 4, 3, 6, 5, 0, 15, 2, 3, 0, 1, 0, 15, 4, 3, 6, 5, 0,
     9, 2, 15, 0, 5, 12, 3, 14, 9, 0, 7, 12, 9, 4, 15, 6, 7, 0, 9, 2, 3, 0, 1, 0, 3, 2,
     3, 0, 1, 0, 3, 2, 15, 0, 25, 12, 15, 10, 9, 12, 7, 18, 9, 14, 15, 12, 25, 0, 21, 2,
     21, 0, 5, 6, 3, 4, 27, 0, 1, 0, 9, 10, 15, 6, 5, 6, 45, 10, 9, 0, 1, 0, 15, 4,
     3, 18, 7, 0, 9, 8, 3, 12, 5, 0, 15, 2, 15, 0, 5, 12, 3, 8, 9, 0, 7, 18, 3, 4,
     15, 0, 1, 0, 9, 10, 27, 6, 5, 6, 9, 8, 9, 0, 1, 0, 3, 2, 3, 0, 1, 0, 27, 10,
     9, 24, 7, 6, 27, 16, 15, 18]
  have hcheck_b : checkWits ds7 primes235 2 wits = true := by rfl
  have h := checkWits_sound ds7 primes235 2 wits hcheck_b (r - 2) (by
    have hlen : wits.length = 208 := by rfl
    omega)
  dsimp only at h
  have hr_eq : 2 + (r - 2) = r := by omega
  rw [hr_eq] at h
  rcases h with ⟨hd, hdr, hp, hq⟩
  exact not_mem_S_of_smooth_diff hdr (hprimes235 _ hp) (hprimes235 _ hq)
    (by rw [prime_4_eq_7]; exact hsm7 _ hd)

/-- Incomplete-primorial rough descent for even composite non-twin-neighbor `r` with
`n ≥ 5`, `r ≤ P n ^ (2 * (prime (n + 1) - 1))`, and `r < 840` when `n = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ r ∈ S n,
    2 ∣ r → ¬ r.Prime → ¬ ((r - 1).Prime ∧ (r + 1).Prime) →
    ¬ ((∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r) →
    (∃ q : ℕ, q.Prime ∧ q ∣ r ∧ prime n < q) →
    r ≤ (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ^ (2 * (Nat.nth Nat.Prime n - 1)) →
    (n = 5 → r < 840) →
    ∃ r' ∈ S n, r' < r

/-- Incomplete-primorial rough descent for odd composite non-twin-neighbor `r` with
`n ≥ 5`, `r ≤ P n ^ (2 * (prime (n + 1) - 1))`, and `r < 840` when `n = 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ r ∈ S n,
    ¬ (2 ∣ r) → ¬ r.Prime → ¬ ((r - 1).Prime ∧ (r + 1).Prime) →
    ¬ ((∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r) →
    (∃ q : ℕ, q.Prime ∧ q ∣ r ∧ prime n < q) →
    r ≤ (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ^ (2 * (Nat.nth Nat.Prime n - 1)) →
    (n = 5 → r < 840) →
    ∃ r' ∈ S n, r' < r

/-- Close `n = 4` completely (`210 ∈ S 4` and no `r < 210` lies in `S 4`), cap `n = 5` at
`840` (`840 ∈ S 5`), cap every `n ≥ 5` at `P n ^ (2 * (p_{n+1} - 1))`, enforce
compositeness and non-twin-neighbor status, and split the remainder on the parity of `r`. -/
theorem main : H1 → H2 → OMA.R_oeis_a217016_R1.H2 := by
  intro h1 h2 n hn r hr hnotP hrough
  have hnot_prime : ¬ r.Prime := not_prime_of_mem_S hr
  have hnot_twin : ¬ ((r - 1).Prime ∧ (r + 1).Prime) := by
    rintro ⟨hp, hq⟩
    have h2sm : SmoothDiff (prime n) 2 := by
      right
      intro q hqp hq2
      have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hq2
      have hmono : StrictMono (Nat.nth Nat.Prime) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have h2le : 2 ≤ prime n := by
        simpa [Nat.nth_prime_zero_eq_two, prime] using hmono.monotone (Nat.zero_le (n - 1))
      omega
    have hr1 : 1 < r := hr.1
    exact not_mem_S_of_smooth_diff (n := n) (r := r) (d := 1) (by omega) hp hq
      (by simpa using h2sm) hr
  by_cases hn4 : n = 4
  · subst hn4
    have h210 : 210 ∈ S 4 := small_a_certified.2.2.2
    by_cases hgt : 210 < r
    · exact ⟨210, h210, hgt⟩
    · by_cases heq : r = 210
      · exfalso
        apply hnotP
        rcases small_prime_values with ⟨hp1, hp2, hp3, hp4⟩
        have hP4 : (∏ k ∈ Finset.range 4, Nat.nth Nat.Prime k) = 210 := by
          have h0 : Nat.nth Nat.Prime 0 = 2 := hp1
          have h1' : Nat.nth Nat.Prime 1 = 3 := hp2
          have h2' : Nat.nth Nat.Prime 2 = 5 := hp3
          have h3' : Nat.nth Nat.Prime 3 = 7 := hp4
          simp [Finset.prod_range_succ, h0, h1', h2', h3']
        rw [hP4, heq]
      · exact absurd hr (not_mem_S4_lt_210 hr.1 (by omega))
  · have hn5 : 5 ≤ n := by omega
    let ub : ℕ :=
      (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ^ (2 * (Nat.nth Nat.Prime n - 1))
    by_cases hub : ub < r
    · exact ⟨ub, (S_nonempty_unconditional n (by omega)).1, hub⟩
    · have hle_ub : r ≤ ub := by omega
      by_cases h5cap : n = 5 ∧ 840 ≤ r
      · rcases h5cap with ⟨rfl, hr840⟩
        by_cases heq : r = 840
        · exfalso
          rcases hrough with ⟨q, hqp, hqr, hqgt⟩
          rw [heq] at hqr
          rw [prime_5_eq_11] at hqgt
          have h840 : (840 : ℕ) = 2 ^ 3 * 3 * 5 * 7 := by norm_num
          rw [h840] at hqr
          rcases hqp.dvd_mul.mp hqr with h235 | h7
          · rcases hqp.dvd_mul.mp h235 with h23 | h5
            · rcases hqp.dvd_mul.mp h23 with h2 | h3
              · have := Nat.le_of_dvd (by omega) (hqp.dvd_of_dvd_pow h2); omega
              · have := Nat.le_of_dvd (by omega) h3; omega
            · have := Nat.le_of_dvd (by omega) h5; omega
          · have := Nat.le_of_dvd (by omega) h7; omega
        · exact ⟨840, witness_840_mem_S5, by omega⟩
      · have h5lt : n = 5 → r < 840 := fun h => by
          by_contra hge
          exact h5cap ⟨h, by omega⟩
        by_cases hev : 2 ∣ r
        · exact h1 n hn5 r hr hev hnot_prime hnot_twin hnotP hrough hle_ub h5lt
        · exact h2 n hn5 r hr hev hnot_prime hnot_twin hnotP hrough hle_ub h5lt

end OMA.R_oeis_a217016_R1_H2_R1
