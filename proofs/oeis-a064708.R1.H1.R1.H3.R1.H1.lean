import OMAReductions.R_oeis_a064708_R1_H1_R1_H3_R1

namespace A064708PerfectPower

open Finset

private theorem signedOddPrime {x : ℤ} {u v p : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hx : 2 ≤ x.natAbs) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (x ^ p - 1).natAbs = 2 ^ u * 3 ^ v) : False := by
  have h2 : (2 : ℤ) ∣ x ^ p - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h3 : (3 : ℤ) ∣ x ^ p - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hx2 : (2 : ℤ) ∣ x - 1 := by
    by_contra hnot
    have hzero : x ≡ 0 [ZMOD 2] := by
      change x % 2 = 0 % 2
      omega
    have hone : 1 ≡ x ^ p [ZMOD 2] := Int.modEq_iff_dvd.mpr h2
    have hbad : 1 ≡ 0 [ZMOD 2] := by
      simpa [zero_pow hp.ne_zero] using hone.trans (hzero.pow p)
    exact (by decide : ¬ (1 ≡ 0 [ZMOD 2])) hbad
  have hx3 : (3 : ℤ) ∣ x - 1 := by
    by_contra hnot
    have hone : 1 ≡ x ^ p [ZMOD 3] := Int.modEq_iff_dvd.mpr h3
    by_cases hzero : x ≡ 0 [ZMOD 3]
    · have hbad : 1 ≡ 0 [ZMOD 3] := by
        simpa [zero_pow hp.ne_zero] using hone.trans (hzero.pow p)
      exact (by decide : ¬ (1 ≡ 0 [ZMOD 3])) hbad
    · have hneg : x ≡ -1 [ZMOD 3] := by
        change x % 3 ≠ 0 % 3 at hzero
        change x % 3 = (-1 : ℤ) % 3
        omega
      have hbad : 1 ≡ -1 [ZMOD 3] := by
        simpa [(hp.odd_of_ne_two hp2).neg_one_pow] using hone.trans (hneg.pow p)
      exact (by decide : ¬ (1 ≡ -1 [ZMOD 3])) hbad
  -- The geometric quotient is odd and all its prime factors are 3.
  let q : ℤ := ∑ i ∈ range p, x ^ i
  have hq : q * (x - 1) = x ^ p - 1 := geom_sum_mul x p
  have hqdiv (d : ℤ) (hd : d ∣ x - 1) : d ∣ q ↔ d ∣ (p : ℤ) := by
    simpa [q] using dvd_geom_sum₂_iff_of_dvd_sub (n := p) (y := (1 : ℤ)) hd
  have hqodd : ¬ 2 ∣ q.natAbs := by
    intro hd
    have hdi : (2 : ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp hd
    have hdp : 2 ∣ p := by exact_mod_cast (hqdiv 2 hx2).mp hdi
    exact hp2 ((Nat.dvd_prime hp).mp hdp |>.resolve_left (by decide)).symm
  have hq3 : q.natAbs ∣ 3 ^ v := by
    apply ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hqodd).symm.pow_right u
      |>.dvd_of_dvd_mul_left
    exact h ▸ Int.natAbs_dvd_natAbs.mpr ⟨x - 1, hq.symm⟩
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hq3
  -- A factor 9 would force p = 3, but the quotient at p = 3 is 3 modulo 9.
  have hsmall : q.natAbs ≤ 3 := by
    have hrlt : r < 2 := by
      by_contra! hlarge
      have hdiv9 : 9 ∣ q.natAbs := by
        rw [hr]
        exact pow_dvd_pow 3 hlarge
      have hdiv3 : (3 : ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp
        (dvd_trans (by decide : 3 ∣ 9) hdiv9)
      have hdp : 3 ∣ p := by exact_mod_cast (hqdiv 3 hx3).mp hdiv3
      have hp3 : p = 3 := ((Nat.dvd_prime hp).mp hdp |>.resolve_left (by decide)).symm
      have hcube : q = x ^ 2 + x + 1 := by
        change ∑ i ∈ range p, x ^ i = _
        rw [hp3]
        norm_num [Finset.sum_range_succ]
        ring
      have h9 : (9 : ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp hdiv9
      obtain ⟨z, hz⟩ := hx3
      have hxz : x = 3 * z + 1 := by omega
      rw [hcube, hxz, show (3 * z + 1) ^ 2 + (3 * z + 1) + 1 = 9 * (z ^ 2 + z) + 3 by ring] at h9
      omega
    rw [hr]
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (show r ≤ 1 by omega)
  have hxodd : ¬ 2 ∣ x.natAbs := by
    intro hd
    have hdi : (2 : ℤ) ∣ x := Int.natAbs_dvd_natAbs.mp hd
    omega
  have hxlarge : 3 ≤ x.natAbs := by
    by_contra! hlt
    have heq : x.natAbs = 2 := by omega
    exact hxodd (heq ▸ dvd_rfl)
  -- If |q| ≤ 3, then |x|^p ≤ 3 (|x| + 1) + 1, impossible for |x| ≥ 3.
  have hpre : x.natAbs ^ p ≤ (x ^ p - 1).natAbs + 1 := by
    rw [← Int.natAbs_pow]
    simpa using Int.natAbs_add_le (x ^ p - 1) 1
  have hdiff : (x - 1).natAbs ≤ x.natAbs + 1 := by
    simpa using Int.natAbs_sub_le x 1
  have hupper : x.natAbs ^ p ≤ 3 * (x.natAbs + 1) + 1 := by
    apply hpre.trans
    rw [← hq, Int.natAbs_mul]
    gcongr
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlower : 9 * x.natAbs ≤ x.natAbs ^ p := calc
    9 * x.natAbs ≤ x.natAbs ^ 2 * x.natAbs :=
      Nat.mul_le_mul_right _ (pow_le_pow_left' hxlarge 2)
    _ = x.natAbs ^ 3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) hp3
  omega

private theorem oddPrime_minus {u v m p : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : 2 ≤ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : 2 ^ u * 3 ^ v - 1 = m ^ p) : False := by
  apply signedOddPrime (x := -(m : ℤ)) hu hv (by simpa) hp hp2
  have hnat : m ^ p + 1 = 2 ^ u * 3 ^ v := by
    have hpos : 0 < 2 ^ u * 3 ^ v := by positivity
    omega
  rw [(hp.odd_of_ne_two hp2).neg_pow, ← neg_add', Int.natAbs_neg]
  exact_mod_cast hnat

private theorem oddPrime_plus {u v m p : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : 2 ≤ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : 2 ^ u * 3 ^ v + 1 = m ^ p) : False := by
  apply signedOddPrime (x := (m : ℤ)) hu hv (by simpa) hp hp2
  have hint : (2 : ℤ) ^ u * 3 ^ v + 1 = (m : ℤ) ^ p := by exact_mod_cast h
  rw [← hint, add_sub_cancel_right]
  simp [Int.natAbs_mul, Int.natAbs_pow]

private theorem excludePower {n m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k)
    (hn : n = m ^ k) (hsq : ∀ y : ℕ, y ^ 2 ≠ n)
    (hodd : ∀ y p : ℕ, 2 ≤ y → p.Prime → p ≠ 2 → n = y ^ p → False) : False := by
  obtain ⟨p, hp, j, hj⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hj0 : j ≠ 0 := by
    intro h
    simp [h] at hj
    omega
  have hbase : 2 ≤ m ^ j := one_lt_pow₀ (show 1 < m by omega) hj0
  have hpow : n = (m ^ j) ^ p := by
    rw [hn, hj, mul_comm p j, pow_mul]
  by_cases hp2 : p = 2
  · subst p
    exact hsq _ hpow.symm
  · exact hodd _ _ hbase hp hp2 hpow

end A064708PerfectPower

open OMA.R_oeis_a064708_R1_H1_R1_H3_R1 A064708PerfectPower in
theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H3_R1.H1 := by
  intro a b ha hb _ _ _ _
  rintro ⟨m, k, hm, hk, h | h | h | h | h⟩
  · exact excludePower hm hk h (fun y hy => not_square_minus (by omega) hy)
      (fun y p hy hp hp2 he => oddPrime_minus (by omega) (by omega) hy hp hp2 he)
  · exact excludePower hm hk h (fun y hy => not_square_plus (by omega) (by omega) hy)
      (fun y p hy hp hp2 he => oddPrime_plus (by omega) (by omega) hy hp hp2 he)
  · exact excludePower hm hk h (fun y hy => not_square_minus (by omega) hy)
      (fun y p hy hp hp2 he => oddPrime_minus (by omega) (by omega) hy hp hp2 he)
  · exact excludePower hm hk h (fun y hy => not_square_plus (by omega) (by omega) hy)
      (fun y p hy hp hp2 he => oddPrime_plus (by omega) (by omega) hy hp hp2 he)
  · exact excludePower hm hk h (fun y hy => not_square_minus (by omega) hy)
      (fun y p hy hp hp2 he => oddPrime_minus (by omega) (by omega) hy hp hp2 he)
