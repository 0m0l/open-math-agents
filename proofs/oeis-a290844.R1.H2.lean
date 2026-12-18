import OMAReductions.R_oeis_a290844_R1
-- An even number of terms is split at its midpoint. If the midpoint is
-- even, opposite squares agree modulo twice that midpoint. If it is odd,
-- exactly an odd number of terms have odd powers.
open Finset

private theorem pairParity (h k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range (2*h), i^k) % 2 = h % 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1) = (2*h+1)+1 by omega, sum_range_succ, sum_range_succ,
      Nat.add_mod, Nat.add_mod (∑ i ∈ range (2*h), i^k), ih]
    have he : (2*h)^k % 2 = 0 := by rw [Nat.pow_mod]; simp [Nat.zero_pow hk]
    have ho : (2*h+1)^k % 2 = 1 := by rw [Nat.pow_mod]; simp [Nat.add_mod]
    rw [he,ho]; omega

private theorem noEvenDivisor (m k : ℕ) (hm : 0 < m) (he : Even m)
    (hk : 0 < k) (hke : Even k) : ¬ m ∣ ∑ i ∈ range m, i ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨h,rfl⟩ := he
    intro hd
    by_cases hpar : Even h
    · have ih' := ih h (by omega) (by omega) hpar
      apply ih'
      have hs (i : ℕ) : (h+i)^k ≡ i^k [MOD h+h] := by
        obtain ⟨j,hj⟩ := hke
        have h2 : (h+i)^2 ≡ i^2 [MOD h+h] := by
          apply Nat.ModEq.symm
          apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (show i ≤ h+i by omega) 2)).2
          obtain ⟨a,rfl⟩ := hpar
          use a+i
          have hh : (a+a+i)^2 = i^2 + (a+a+(a+a))*(a+i) := by ring
          omega
        rw [show k = 2*j by omega, pow_mul,pow_mul]
        exact h2.pow j
      rw [sum_range_add] at hd
      have hc := (Nat.ModEq.sum (s := range h) (fun i _ => hs i)).add_left (∑ i ∈ range h, i^k)
      have hz := hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
      have hz' := Nat.modEq_zero_iff_dvd.mp hz
      rw [← two_mul,← two_mul] at hz'
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hz'
    · have hd2 : 2 ∣ ∑ i ∈ range (h+h), i^k := dvd_trans (by use h; omega) hd
      rw [← two_mul] at hd2
      have eq0 := Nat.mod_eq_zero_of_dvd hd2
      rw [pairParity h k hk] at eq0
      exact hpar (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero eq0))

theorem OMA.solution : OMA.R_oeis_a290844_R1.H2 := by
  intro n k hn hk he ho eqn
  have heven : Even (n+1) := by obtain ⟨t,ht⟩ := ho; exact ⟨t+1, by omega⟩
  apply noEvenDivisor (n+1) k (by omega) heven (by omega) he
  have hsum : (∑ i ∈ range (n+1), i^k) = ∑ i ∈ Icc 1 n, i^k := by
    rw [sum_range_eq_add_Ico (fun i : ℕ => i^k) (show 1 ≤ n+1 by omega)]
    simp [Ico_add_one_right_eq_Icc,zero_pow (by omega : k ≠ 0)]
  rw [hsum,eqn]
  exact dvd_pow_self _ (by omega)
