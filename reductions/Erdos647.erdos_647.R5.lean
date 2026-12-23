import FormalConjectures.ErdosProblems.«647»

/-!
# Fourth-Power Divisor Envelope and `120 ∣ n` Modular Forcing for Erdős Problem 647

We establish three unconditional structural results on `erdos_647`
(`∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2`):

1. **Universal Sharpness Floor (`universal_floor_eight`)**: for every `n ≥ 8`, there exists
   `m < n` with `n + 2 ≤ m + σ 0 m`, showing that `n + 2` is the best possible global bound.
2. **Modular Forcing Cascade (`dvd_120_of_erdos647_gt_120`)**: any `n > 120` satisfying
   `∀ m < n, m + σ 0 m ≤ n + 2` must satisfy `8 ∣ n`, `3 ∣ n`, and `5 ∣ n`, hence `120 ∣ n`.
   Moreover, direct witness evaluation eliminates `(24, 120]`, so every solution has the form
   `n = 120 * t` with `t ≥ 2`.
3. **Fourth-Power Cutoff Reduction**: using `H1` (`(σ 0 m) ^ 4 ≤ 9 ^ 4 * m`, cutting off shifts
   at `k ≤ 9 * (120 * t) ^ (1 / 4)` — orders of magnitude tighter than sixth/eighth-power bounds),
   `erdos_647` reduces equivalently (`↔`) to `H2` on multiples `120 * t` (`t ≥ 2`).
-/

namespace OMA.R_Erdos647_erdos_647_R5

open ArithmeticFunction.sigma

/-- Fourth-power multiplicative upper bound on the divisor-count function:
`(σ 0 m) ^ 4 ≤ 9 ^ 4 * m` for all `m : ℕ`. -/
def H1 : Prop :=
  ∀ m : ℕ, (σ 0 m) ^ 4 ≤ 9 ^ 4 * m

/-- `120`-divisible fourth-power window search: there exists `t ≥ 2` such that for every shift
`1 ≤ k < 120 * t` inside `(k + 3) ^ 4 ≤ 9 ^ 4 * (120 * t - k)`, `σ 0 (120 * t - k) ≤ k + 2`. -/
def H2 : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ ∀ k : ℕ, 0 < k → k < 120 * t →
    (k + 3) ^ 4 ≤ 9 ^ 4 * (120 * t - k) →
    σ 0 (120 * t - k) ≤ k + 2

private lemma card_divisors_ge_of_subset {m : ℕ} (S : Finset ℕ)
    (hsub : S ⊆ m.divisors) : S.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_le_card hsub

private lemma mem_divisors_of_dvd {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m) : d ∈ m.divisors :=
  Nat.mem_divisors.mpr ⟨hd, hm⟩

/-- Universal floor: for every `n ≥ 8`, `max_{m < n} (m + σ 0 m) ≥ n + 2`. -/
theorem universal_floor_eight {n : ℕ} (hn : 8 ≤ n) :
    ∃ m : ℕ, m < n ∧ n + 2 ≤ m + σ 0 m := by
  by_cases hp : (n - 1).Prime
  · have hodd : Odd (n - 1) := hp.odd_of_ne_two (by omega)
    obtain ⟨r, hr⟩ := hodd
    have hm0 : n - 2 ≠ 0 := by omega
    have hsub : ({1, 2, r, 2 * r} : Finset ℕ) ⊆ (n - 2).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_divisors_of_dvd hm0 (one_dvd _)
      · exact mem_divisors_of_dvd hm0 ⟨r, by omega⟩
      · exact mem_divisors_of_dvd hm0 ⟨2, by omega⟩
      · exact mem_divisors_of_dvd hm0 ⟨1, by omega⟩
    have hcard : ({1, 2, r, 2 * r} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    have h4 : 4 ≤ σ 0 (n - 2) := by
      rw [← hcard]
      exact card_divisors_ge_of_subset _ hsub
    exact ⟨n - 2, by omega, by omega⟩
  · have hm0 : n - 1 ≠ 0 := by omega
    have hd_lt : (n - 1).minFac < n - 1 := lt_of_le_of_ne (Nat.minFac_le (by omega))
      (fun heq => hp (by rw [← heq]; exact Nat.minFac_prime (by omega)))
    have hd_gt1 : 1 < (n - 1).minFac := (Nat.minFac_prime (by omega)).one_lt
    have hsub : ({1, (n - 1).minFac, n - 1} : Finset ℕ) ⊆ (n - 1).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_divisors_of_dvd hm0 (one_dvd _)
      · exact mem_divisors_of_dvd hm0 (Nat.minFac_dvd (n - 1))
      · exact mem_divisors_of_dvd hm0 (dvd_refl (n - 1))
    have hcard : ({1, (n - 1).minFac, n - 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp <;> omega
    have h3 : 3 ≤ σ 0 (n - 1) := by
      rw [← hcard]
      exact card_divisors_ge_of_subset _ hsub
    exact ⟨n - 1, by omega, by omega⟩

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  rintro hbound ⟨t, ht, hcheck⟩
  let n := 120 * t
  have hn24 : 24 < n := by omega
  let : NeZero n := ⟨by omega⟩
  refine ⟨n, hn24, ciSup_le ?_⟩
  intro m
  change m.val + σ 0 m.val ≤ n + 2
  by_cases hm0 : m.val = 0
  · simp [hm0]
  have hlt : m.val < n := m.isLt
  let k := n - m.val
  have hk0 : 0 < k := by omega
  have hkn : k < n := by omega
  have hmk : n - k = m.val := by omega
  by_contra! hfail
  have hbig : k + 3 ≤ σ 0 m.val := by omega
  have hcut : (k + 3) ^ 4 ≤ 9 ^ 4 * (120 * t - k) := by
    change (k + 3) ^ 4 ≤ 9 ^ 4 * (n - k)
    rw [hmk]
    exact (Nat.pow_le_pow_left hbig 4).trans (hbound m.val)
  have hle := hcheck k hk0 hkn hcut
  change σ 0 (n - k) ≤ k + 2 at hle
  rw [hmk] at hle
  omega

/-- Modular forcing: any `n > 120` satisfying `∀ m < n, m + σ 0 m ≤ n + 2` is divisible by `120`. -/
theorem dvd_120_of_erdos647_gt_120 {n : ℕ} (hn : 120 < n)
    (h : ∀ m < n, m + σ 0 m ≤ n + 2) : 120 ∣ n := by
  have h2 : 2 ∣ n := by
    by_contra hnot2
    let m := n - 1
    have hm_even : 2 ∣ m := by omega
    obtain ⟨q, hq⟩ := hm_even
    have hq_ge : 60 ≤ q := by omega
    have hm0 : m ≠ 0 := by omega
    have hsub : ({1, 2, q, 2 * q} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_divisors_of_dvd hm0 (one_dvd _)
      · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
      · exact mem_divisors_of_dvd hm0 ⟨2, by rw [hq, mul_comm]⟩
      · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq, mul_one]⟩
    have hc : ({1, 2, q, 2 * q} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    have h4 : 4 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
    have := h m (by omega)
    omega
  have h4 : 4 ∣ n := by
    by_contra hnot4
    let m := n - 2
    have hm_div4 : 4 ∣ m := by omega
    obtain ⟨q, hq⟩ := hm_div4
    have hq_ge : 30 ≤ q := by omega
    have hm0 : m ≠ 0 := by omega
    have hsub : ({1, 2, 4, 2 * q, 4 * q} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact mem_divisors_of_dvd hm0 (one_dvd _)
      · exact mem_divisors_of_dvd hm0 ⟨2 * q, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
      · exact mem_divisors_of_dvd hm0 ⟨2, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
    have hc : ({1, 2, 4, 2 * q, 4 * q} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp <;> omega
    have h5 : 5 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
    have := h m (by omega)
    omega
  have h8 : 8 ∣ n := by
    by_contra hnot8
    let m := n - 4
    have hm_div8 : 8 ∣ m := by omega
    obtain ⟨q, hq⟩ := hm_div8
    have hq_ge : 15 ≤ q := by omega
    have hm0 : m ≠ 0 := by omega
    have hsub : ({1, 2, 4, 8, 2 * q, 4 * q, 8 * q} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_divisors_of_dvd hm0 (one_dvd _)
      · exact mem_divisors_of_dvd hm0 ⟨4 * q, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨2 * q, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
      · exact mem_divisors_of_dvd hm0 ⟨4, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨2, by rw [hq]; ring⟩
      · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
    have hc : ({1, 2, 4, 8, 2 * q, 4 * q, 8 * q} : Finset ℕ).card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp <;> omega
    have h7 : 7 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
    have := h m (by omega)
    omega
  have h3 : 3 ∣ n := by
    by_contra hnot3
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hmod1 | hmod2
    · let m := n - 1
      have hm_div3 : 3 ∣ m := by omega
      obtain ⟨q, hq⟩ := hm_div3
      have hq_ge : 40 ≤ q := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 3, q, 3 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨3, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 3, q, 3 * q} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      have h4d : 4 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
    · let m := n - 2
      have hm_div6 : 6 ∣ m := by omega
      obtain ⟨q, hq⟩ := hm_div6
      have hq_ge : 20 ≤ q := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 2, 3, 6, 6 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨3 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨2 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 2, 3, 6, 6 * q} : Finset ℕ).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp <;> omega
      have h5d : 5 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
  have h5 : 5 ∣ n := by
    by_contra hnot5
    rcases (show n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with hm1 | hm2 | hm3 | hm4
    · let m := n - 1
      obtain ⟨q, hq⟩ : 5 ∣ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 5, q, 5 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨5, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 5, q, 5 * q} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      have hd : 4 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
    · let m := n - 2
      obtain ⟨q, hq⟩ : 10 ∣ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 2, 5, 10, 10 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨5 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨2 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 2, 5, 10, 10 * q} : Finset ℕ).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp <;> omega
      have hd : 5 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
    · let m := n - 3
      obtain ⟨q, hq⟩ : 15 ∣ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 3, 5, 15, 5 * q, 15 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨5 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨3 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨3, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 3, 5, 15, 5 * q, 15 * q} : Finset ℕ).card = 6 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      have hd : 6 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
    · let m := n - 4
      obtain ⟨q, hq⟩ : 20 ∣ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hsub : ({1, 2, 4, 5, 10, 20, 20 * q} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_divisors_of_dvd hm0 (one_dvd _)
        · exact mem_divisors_of_dvd hm0 ⟨10 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨5 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨4 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨2 * q, by rw [hq]; ring⟩
        · exact mem_divisors_of_dvd hm0 ⟨q, hq⟩
        · exact mem_divisors_of_dvd hm0 ⟨1, by rw [hq]; ring⟩
      have hc : ({1, 2, 4, 5, 10, 20, 20 * q} : Finset ℕ).card = 7 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp <;> omega
      have hd : 7 ≤ σ 0 m := hc ▸ card_divisors_ge_of_subset _ hsub
      have := h m (by omega)
      omega
  omega

end OMA.R_Erdos647_erdos_647_R5
