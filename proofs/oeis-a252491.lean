import OMAStatements.S_oeis_a252491

namespace OMA.A252491

open Finset Nat OMA.S_oeis_a252491

/-- A prime geometric sum with ratio `10^p` and length `q ≥ 2` forces `q ∣ p`. -/
lemma length_dvd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hprime : (∑ i ∈ range q, (10 ^ p) ^ i).Prime) : q ∣ p := by
  let S := ∑ i ∈ range q, (10 ^ p) ^ i
  change S.Prime at hprime
  have lead : 10 ^ (p * (q - 1)) ≤ S := by
    rw [pow_mul]
    exact single_le_sum (fun i _ => Nat.zero_le ((10 ^ p) ^ i)) (mem_range.mpr (by omega))
  have hq' : q ≤ p * (q - 1) :=
    (show q ≤ 2 * (q - 1) by omega).trans (Nat.mul_le_mul_right _ hp)
  have htop : 10 ^ q ≤ S := (Nat.pow_le_pow_right (by decide) hq').trans lead
  have hone : 1 < (10 : ℕ) ^ q := one_lt_pow₀ (by decide) (by omega)
  have hsmall : 10 ^ q - 1 < S := by omega
  have hc : Nat.Coprime (10 ^ q - 1) S :=
    (hprime.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.sub_pos_of_lt hone) h))).symm
  have hd : 10 ^ q - 1 ∣ 10 ^ (p * q) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one 10 (dvd_mul_left q p)
  rw [pow_mul, ← geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by decide : 0 < (10 : ℕ))) q] at hd
  have hbase : 10 ^ q - 1 ∣ 10 ^ p - 1 := hc.dvd_of_dvd_mul_left hd
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 10 q p
  rw [Nat.gcd_eq_left hbase] at hg
  have he : q = q.gcd p := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (10 : ℕ))
    change (10 : ℕ) ^ q = 10 ^ (q.gcd p)
    omega
  simpa only [← he] using Nat.gcd_dvd_right q p

-- The conversion from decimal concatenation follows the existing proof on main.
lemma candidate (p r : ℕ) (hp : 1 ≤ p) :
    10 ^ (p - 1) * (∑ i ∈ range r, (10 ^ p) ^ i) * 10 + 1 =
      ∑ i ∈ range (r + 1), (10 ^ p) ^ i := by
  rw [Finset.sum_range_succ']
  have h : 10 ^ (p - 1) * 10 = (10 : ℕ) ^ p := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [pow_succ, ← Finset.sum_mul, pow_zero]
  rw [mul_comm (10 ^ (p - 1)), mul_assoc, h]

end OMA.A252491

open Finset OMA.A252491 OMA.S_oeis_a252491 in
theorem OMA.solution : type_of% @OMA.S_oeis_a252491.main := by
  intro p hp ha
  have hd : (Nat.digits 10 (10 ^ (p - 1))).length = p := by
    rw [Nat.length_digits 10 _ (by decide) (by positivity), Nat.log_pow (by decide)]
    have := hp.one_lt
    omega
  unfold repetitionCount
  rw [if_neg (by positivity), hd]
  convert Nat.sInf_empty
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr hprime
  rw [candidate p r hp.one_lt.le] at hprime
  have hq : 2 ≤ r + 1 := by omega
  have he := Nat.dvd_prime_two_le hp hq |>.mp (length_dvd hp.two_le hq hprime)
  rw [he] at hprime
  apply ha
  have h10 : (10 : ℕ) ≤ 10 ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hp.one_lt.le
  unfold a
  rw [sq, pow_mul, ← Nat.geomSum_eq (by omega : 2 ≤ (10 : ℕ) ^ p)]
  exact hprime
