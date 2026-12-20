import OMAReductions.R_oeis_a262922_R3_H1_R2

-- Reduction oeis-a262922.R3.H1.R2.H1.R1 of step oeis-a262922.R3.H1.R2.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H1_R2_H1_R1

open OMA.S_oeis_a262922

/-- Under `no-AA` and `gcd(a n, n + 2) ≤ 2` for all `n ≥ M`, every odd modulus adds
and every even modulus divides by `2`, forcing `4 * e(k+1) = e(k)` where
`e(k) = a(n_k) - m_k - (R - 4)`. Hence `e(k) = 0` eventually, giving
`a(n_k) = m_k + R - 4`, `a(n_k+1) = 2(m_k+1) + 2(R-3)`, and `a(n_k+3) = 2(m_k+3) + 2(R-3)`,
which always hits `gcd ≥ 3` (via `m_k` when `R = 4`, an odd prime factor of `R - 3` when
`R - 3` is not a power of `2`, or `4` when `R - 3` is an even power of `2`). -/
private theorem no_eventually_gcd_le_2 {R u N M : ℕ} (hR : 4 ≤ R) (hNM : N ≤ M)
    (hnoAA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1))
    (hle2 : ∀ n ≥ M, (sequence R u n).gcd (n + 2) ≤ 2) :
    False := by
  have hodd_add : ∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1 := by
    intro n hn hodd
    have hpos : 0 < (sequence R u n).gcd (n + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle := hle2 n hn
    have hne2 : (sequence R u n).gcd (n + 2) ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ n + 2 := by
        have h := Nat.gcd_dvd_right (sequence R u n) (n + 2)
        rwa [h2] at h
      obtain ⟨t, ht⟩ := hodd
      obtain ⟨s, hs⟩ := h2dvd
      omega
    omega
  have heven_div2 : ∀ n ≥ M + 1, Even (n + 2) → (sequence R u n).gcd (n + 2) = 2 := by
    intro n hn heven
    have hprev_odd : Odd ((n - 1) + 2) := by
      obtain ⟨t, ht⟩ := heven
      exact ⟨t - 1, by omega⟩
    have hprev_add : (sequence R u (n - 1)).gcd ((n - 1) + 2) = 1 :=
      hodd_add (n - 1) (by omega) hprev_odd
    have hstep := hnoAA (n - 1) (by omega)
    have hle_next : sequence R u (n + 1) ≤ sequence R u n := by
      rcases hstep with hne | hle
      · exact absurd hprev_add hne
      · have h1 : (n - 1) + 2 = n + 1 := by omega
        have h2 : (n - 1) + 1 = n := by omega
        rwa [h1, h2] at hle
    have hne1 : (sequence R u n).gcd (n + 2) ≠ 1 := by
      intro hg1
      have hinc : sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
        rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_pos hg1]
      omega
    have hpos : 0 < (sequence R u n).gcd (n + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle := hle2 n (by omega)
    omega
  -- Choose base odd index `n0 = 2 * k0 + 1 ≥ M` so `m k = n0 + 4 * k + 2` is odd.
  let n0 : ℕ := 2 * (M / 2 + 1) + 1
  have hn0_ge : M ≤ n0 := by dsimp [n0]; omega
  let nk : ℕ → ℕ := fun k => n0 + 4 * k
  let m : ℕ → ℕ := fun k => nk k + 2
  have hm_odd : ∀ k, Odd (m k) := fun k => ⟨M / 2 + 1 + 2 * k + 1, by dsimp [m, nk, n0]; omega⟩
  have hstep1 : ∀ k, sequence R u (nk k + 1) = sequence R u (nk k) + m k + R := by
    intro k
    have hg := hodd_add (nk k) (by dsimp [nk]; omega) (hm_odd k)
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (nk k), if_pos hg]
  have hstep2 : ∀ k, 2 * sequence R u (nk k + 2) = sequence R u (nk k + 1) := by
    intro k
    have hev : Even ((nk k + 1) + 2) := ⟨M / 2 + 1 + 2 * k + 2, by dsimp [nk, n0]; omega⟩
    have hg := heven_div2 (nk k + 1) (by dsimp [nk]; omega) hev
    have hdvd : 2 ∣ sequence R u (nk k + 1) := hg ▸ Nat.gcd_dvd_left _ _
    have hval : sequence R u (nk k + 2) = sequence R u (nk k + 1) / 2 := by
      have : nk k + 2 = (nk k + 1) + 1 := by omega
      rw [this, OMA.S_oeis_a262922.sequence.eq_2 R u (nk k + 1), if_neg (by omega), hg]
    rw [hval]
    exact Nat.mul_div_cancel' hdvd
  have hstep3 : ∀ k, sequence R u (nk k + 3) = sequence R u (nk k + 2) + (m k + 2) + R := by
    intro k
    have hodd' : Odd ((nk k + 2) + 2) := ⟨M / 2 + 1 + 2 * k + 2, by dsimp [nk, n0]; omega⟩
    have hg := hodd_add (nk k + 2) (by dsimp [nk]; omega) hodd'
    have : nk k + 3 = (nk k + 2) + 1 := by omega
    rw [this, OMA.S_oeis_a262922.sequence.eq_2 R u (nk k + 2), if_pos hg]
  have hstep4 : ∀ k, 2 * sequence R u (nk (k + 1)) = sequence R u (nk k + 3) := by
    intro k
    have hev : Even ((nk k + 3) + 2) := ⟨M / 2 + 1 + 2 * k + 3, by dsimp [nk, n0]; omega⟩
    have hg := heven_div2 (nk k + 3) (by dsimp [nk]; omega) hev
    have hdvd : 2 ∣ sequence R u (nk k + 3) := hg ▸ Nat.gcd_dvd_left _ _
    have hval : sequence R u (nk (k + 1)) = sequence R u (nk k + 3) / 2 := by
      have : nk (k + 1) = (nk k + 3) + 1 := by dsimp [nk]; omega
      rw [this, OMA.S_oeis_a262922.sequence.eq_2 R u (nk k + 3), if_neg (by omega), hg]
    rw [hval]
    exact Nat.mul_div_cancel' hdvd
  let e : ℕ → ℤ := fun k => (sequence R u (nk k) : ℤ) - (m k : ℤ) - ((R : ℤ) - 4)
  have hrec : ∀ k, 4 * e (k + 1) = e k := by
    intro k
    have h1 := hstep1 k
    have h2 := hstep2 k
    have h3 := hstep3 k
    have h4 := hstep4 k
    have hm_inc : m (k + 1) = m k + 4 := by dsimp [m, nk]; omega
    dsimp [e]
    omega
  have hpow : ∀ k, (4 : ℤ) ^ k * e k = e 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (4 : ℤ) ^ (k + 1) * e (k + 1)
          = (4 : ℤ) ^ k * (4 * e (k + 1)) := by ring
        _ = (4 : ℤ) ^ k * e k := by rw [hrec k]
        _ = e 0 := ih
  have he_zero : ∀ k, (e 0).natAbs < 4 ^ k → e k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 1 ≤ (e k).natAbs := Nat.pos_of_ne_zero (fun h => hne (Int.natAbs_eq_zero.mp h))
    have habs : 4 ^ k * (e k).natAbs = (e 0).natAbs := by
      have := congrArg Int.natAbs (hpow k)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have : 4 ^ k ≤ (e 0).natAbs := by
      calc 4 ^ k = 4 ^ k * 1 := by ring
        _ ≤ 4 ^ k * (e k).natAbs := Nat.mul_le_mul_left _ hpos
        _ = (e 0).natAbs := habs
    omega
  let K : ℕ := (e 0).natAbs + 1
  have hge_K : ∀ k ≥ K, e k = 0 := by
    intro k hk
    apply he_zero k
    have hlt : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    omega
  have ha_eq : ∀ k ≥ K, sequence R u (nk k) = m k + (R - 4) := by
    intro k hk
    have := hge_K k hk
    dsimp [e] at this
    omega
  have ha1_eq : ∀ k ≥ K, sequence R u (nk k + 1) = 2 * (m k + 1) + 2 * (R - 3) := by
    intro k hk
    rw [hstep1 k, ha_eq k hk]
    omega
  have ha3_eq : ∀ k ≥ K, sequence R u (nk k + 3) = 2 * (m k + 3) + 2 * (R - 3) := by
    intro k hk
    have h1 := ha1_eq k hk
    have h2 := hstep2 k
    rw [hstep3 k]
    omega
  by_cases hR4 : R = 4
  · have hg := hodd_add (nk K) (by dsimp [nk]; omega) (hm_odd K)
    have haK : sequence R u (nk K) = m K := by rw [ha_eq K le_rfl, hR4]
    rw [haK] at hg
    have : m K = 1 := by simp [m] at hg
    dsimp [m, nk, n0] at this
    omega
  · have hS_ge2 : 2 ≤ R - 3 := by omega
    by_cases hpow2 : ∃ t : ℕ, R - 3 = 2 ^ t
    · obtain ⟨t, ht⟩ := hpow2
      have ht1 : 1 ≤ t := by
        cases t with
        | zero => simp at ht; omega
        | succ t' => omega
      have h4_dvd_2R : 4 ∣ 2 * (R - 3) := by
        rw [ht]
        refine ⟨2 ^ (t - 1), ?_⟩
        calc 2 * 2 ^ t = 2 * (2 * 2 ^ (t - 1)) := by
              congr 1; conv_lhs => rw [show t = (t - 1) + 1 by omega]; rw [pow_succ']
          _ = 4 * 2 ^ (t - 1) := by ring
      have hmod4 : (m K + 1) % 4 = 0 ∨ (m K + 3) % 4 = 0 := by
        have := hm_odd K
        obtain ⟨s, hs⟩ := this
        omega
      rcases hmod4 with h0 | h0
      · have h4m : 4 ∣ (nk K + 1) + 2 := by
          have heq1 : (nk K + 1) + 2 = m K + 1 := Nat.add_right_comm (nk K) 1 2
          rw [heq1]; exact ⟨(m K + 1) / 4, by omega⟩
        have h4a : 4 ∣ sequence R u (nk K + 1) := by
          rw [ha1_eq K le_rfl]
          have hm1 : 4 ∣ m K + 1 := by
            have heq1 : (nk K + 1) + 2 = m K + 1 := Nat.add_right_comm (nk K) 1 2
            rwa [← heq1]
          exact dvd_add (dvd_mul_of_dvd_right hm1 2) h4_dvd_2R
        have h4g : 4 ∣ (sequence R u (nk K + 1)).gcd ((nk K + 1) + 2) := Nat.dvd_gcd h4a h4m
        have hpos : 0 < (sequence R u (nk K + 1)).gcd ((nk K + 1) + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have h1 := Nat.le_of_dvd hpos h4g
        have h2 := hle2 (nk K + 1) (by dsimp [nk]; omega)
        omega
      · have h4m : 4 ∣ (nk K + 3) + 2 := by
          have heq3 : (nk K + 3) + 2 = m K + 3 := Nat.add_right_comm (nk K) 3 2
          rw [heq3]; exact ⟨(m K + 3) / 4, by omega⟩
        have h4a : 4 ∣ sequence R u (nk K + 3) := by
          rw [ha3_eq K le_rfl]
          have hm3 : 4 ∣ m K + 3 := by
            have heq3 : (nk K + 3) + 2 = m K + 3 := Nat.add_right_comm (nk K) 3 2
            rwa [← heq3]
          exact dvd_add (dvd_mul_of_dvd_right hm3 2) h4_dvd_2R
        have h4g : 4 ∣ (sequence R u (nk K + 3)).gcd ((nk K + 3) + 2) := Nat.dvd_gcd h4a h4m
        have hpos : 0 < (sequence R u (nk K + 3)).gcd ((nk K + 3) + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have h1 := Nat.le_of_dvd hpos h4g
        have h2 := hle2 (nk K + 3) (by dsimp [nk]; omega)
        omega
    · -- `R - 3` is not a power of `2`, so it has an odd prime factor `p ≥ 3`.
      have hex_odd_prime : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (R - 3) := by
        by_contra hnone
        push Not at hnone
        have hall2 : ∀ p : ℕ, p.Prime → p ∣ (R - 3) → p = 2 := by
          intro p hp hd
          by_contra hne2
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          exact hnone p hp hp3 hd
        have : ∃ t : ℕ, R - 3 = 2 ^ t := by
          refine ⟨(R - 3).factorization 2, ?_⟩
          have hne0 : R - 3 ≠ 0 := by omega
          have hprod := Nat.prod_factorization_pow_eq_self hne0
          rw [Finsupp.prod] at hprod
          have hsupp : (R - 3).factorization.support ⊆ {2} := by
            intro p hp
            rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
            simp [hall2 p hp.1 hp.2.1]
          by_cases h2mem : 2 ∈ (R - 3).factorization.support
          · have hseq : (R - 3).factorization.support = {2} :=
              Finset.Subset.antisymm hsupp (Finset.singleton_subset_iff.mpr h2mem)
            rw [hseq, Finset.prod_singleton] at hprod
            exact hprod.symm
          · have hemp : (R - 3).factorization.support = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have := hsupp hp
              simp at this
              exact h2mem (this ▸ hp)
            rw [hemp, Finset.prod_empty] at hprod
            omega
        exact hpow2 this
      obtain ⟨p, hp, hp3, hp_dvd⟩ := hex_odd_prime
      let h := (p + 1) / 2
      have h2h : 2 * h = p + 1 := by
        have := hp.eq_two_or_odd.resolve_left (by omega)
        dsimp [h]; omega
      let r : ℕ := (m K + 1) % p
      let j : ℕ := (h * h) * (p - r)
      have hpdvd : p ∣ m (K + j) + 1 := by
        have hm_eq : m (K + j) + 1 = (m K + 1) + 4 * j := by dsimp [m, nk]; omega
        rw [hm_eq]
        have h4hh : 4 * (h * h) = (p + 1) * (p + 1) := by
          calc 4 * (h * h) = (2 * h) * (2 * h) := by ring
            _ = (p + 1) * (p + 1) := by rw [h2h]
        have h4j : 4 * j = (p * (p + 2) + 1) * (p - r) := by
          dsimp [j]; rw [← Nat.mul_assoc, h4hh]; ring
        set q := (m K + 1) / p
        have hdm : m K + 1 = p * q + r := (Nat.div_add_mod (m K + 1) p).symm
        have hr_le : r ≤ p := le_of_lt (Nat.mod_lt _ hp.pos)
        refine ⟨q + (p + 2) * (p - r) + 1, ?_⟩
        calc m K + 1 + 4 * j
            = p * q + r + (p * (p + 2) + 1) * (p - r) := by rw [h4j, hdm]
          _ = p * q + p * ((p + 2) * (p - r)) + (r + (p - r)) := by ring
          _ = p * q + p * ((p + 2) * (p - r)) + p := by rw [Nat.add_sub_of_le hr_le]
          _ = p * (q + (p + 2) * (p - r) + 1) := by ring
      have hpm : p ∣ (nk (K + j) + 1) + 2 := by
        have : (nk (K + j) + 1) + 2 = m (K + j) + 1 := Nat.add_right_comm (nk (K + j)) 1 2
        rwa [this]
      have hpa : p ∣ sequence R u (nk (K + j) + 1) := by
        rw [ha1_eq (K + j) (by omega)]
        exact dvd_add (dvd_mul_of_dvd_right hpdvd 2) (dvd_mul_of_dvd_right hp_dvd 2)
      have hpg : p ∣ (sequence R u (nk (K + j) + 1)).gcd ((nk (K + j) + 1) + 2) :=
        Nat.dvd_gcd hpa hpm
      have hpos : 0 < (sequence R u (nk (K + j) + 1)).gcd ((nk (K + j) + 1) + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have h1 := Nat.le_of_dvd hpos hpg
      have h2 := hle2 (nk (K + j) + 1) (by dsimp [nk]; omega)
      omega

/-- In a no-AA tail, odd moduli divide (`gcd ≥ 3`) infinitely often. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ M ≥ N, ∃ n ≥ M, Odd (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)) →
    False

/-- In a no-AA tail where all sufficiently large odd moduli add (so all even moduli
divide), even moduli hit `gcd ≥ 3` infinitely often. -/
def H2 : Prop :=
  ∀ (R u N M : ℕ), 4 ≤ R → 0 < u → N ≤ M →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    (∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1) →
    (∀ M' ≥ M, ∃ n ≥ M', Even (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2.H1 := by
  intro h1 h2 R u N hR hu hnoAA
  by_cases hodd_io : ∀ M ≥ N, ∃ n ≥ M, Odd (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)
  · exact h1 R u N hR hu hnoAA hodd_io
  · push Not at hodd_io
    obtain ⟨M, hNM, hM_odd⟩ := hodd_io
    have hodd_add : ∀ n ≥ M, Odd (n + 2) → (sequence R u n).gcd (n + 2) = 1 := by
      intro n hn hodd
      have hpos : 0 < (sequence R u n).gcd (n + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
      have hlt3 := hM_odd n hn hodd
      have hne2 : (sequence R u n).gcd (n + 2) ≠ 2 := by
        intro h2eq
        have h2dvd : 2 ∣ n + 2 := by
          have h := Nat.gcd_dvd_right (sequence R u n) (n + 2)
          rwa [h2eq] at h
        obtain ⟨t, ht⟩ := hodd; obtain ⟨s, hs⟩ := h2dvd; omega
      omega
    by_cases heven_io : ∀ M' ≥ M, ∃ n ≥ M', Even (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)
    · exact h2 R u N M hR hu hNM hnoAA hodd_add heven_io
    · push Not at heven_io
      obtain ⟨M', hMM', hM'_even⟩ := heven_io
      have hle2 : ∀ n ≥ M', (sequence R u n).gcd (n + 2) ≤ 2 := by
        intro n hn
        rcases Nat.even_or_odd (n + 2) with hev | hodd
        · have := hM'_even n hn hev; omega
        · rw [hodd_add n (by omega) hodd]; norm_num
      exact no_eventually_gcd_le_2 hR (by omega) hnoAA hle2

end OMA.R_oeis_a262922_R3_H1_R2_H1_R1
