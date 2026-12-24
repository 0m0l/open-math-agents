import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R2

-- Credit: @MacChan1203
-- A signed factorial digit test for Erdős 1108, part (i).
-- The two valuation lemmas below are from the imported parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/Erdos1108.erdos_1108.parts.i.R2.lean (via LTS Wiki)

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R2_H2_R1

open OMA.R_Erdos1108_erdos_1108_parts_i_R2 (sq_dvd_factorial not_sq_dvd_factorial)

/-- Strip one digit, including a missing one. -/
lemma split_digit (S : Finset ℕ) (r : ℕ) :
    (∑ i ∈ S, (i.factorial : ℤ)) = (if r ∈ S then (1 : ℤ) else 0) * r.factorial +
      ∑ i ∈ S.erase r, (i.factorial : ℤ) := by
  by_cases h : r ∈ S
  · rw [if_pos h, one_mul, Finset.add_sum_erase S (fun i => (i.factorial : ℤ)) h]
  · rw [if_neg h, zero_mul, zero_add, Finset.erase_eq_of_notMem h]

/-- Work down from 2p-1 to r. The multiplier r+1 is congruent to -e mod p,
where r+e+1 = 2p. Since p divides r!, the error is a multiple of p².
The signed coefficient is small even when the upper digits are arbitrarily large. -/
lemma signed_digits {p : ℕ} (hp : p.Prime) (e r : ℕ) (S : Finset ℕ)
    (hpr : p ≤ r) (he : r + e + 1 = 2*p) (hmin : ∀ i ∈ S, r ≤ i) :
    ∃ z : ℤ, (p : ℤ)^2 ∣ (∑ i ∈ S, (i.factorial : ℤ)) - z * r.factorial ∧
      |z| < 2 * (e.factorial : ℤ) ∧
      (e : ℤ) ∣ z - (if r ∈ S then (1 : ℤ) else 0) := by
  induction e generalizing r S with
  | zero =>
    refine ⟨if r ∈ S then 1 else 0, ?_, ?_, by simp⟩
    · rw [split_digit S r, add_sub_cancel_left]
      apply Finset.dvd_sum
      intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      have hd := sq_dvd_factorial hp (n := i) (by have := hmin i hmem; omega)
      exact_mod_cast hd
    · split <;> norm_num
  | succ e ih =>
    have hnext : ∀ i ∈ S.erase r, r + 1 ≤ i := by
      intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have := hmin i hmem
      omega
    obtain ⟨y, hy, hbound, hres⟩ :=
      ih (r+1) (S.erase r) (by omega) (by omega) hnext
    let b : ℤ := if r ∈ S then 1 else 0
    refine ⟨b - ((e+1 : ℕ) : ℤ) * y, ?_, ?_, ?_⟩
    · have hf : (p : ℤ) ∣ (r.factorial : ℤ) := by
        exact_mod_cast Nat.dvd_factorial hp.pos hpr
      have ha : (p : ℤ) ∣ ((r+1 : ℕ) : ℤ) + ((e+1 : ℕ) : ℤ) := by
        refine ⟨2, ?_⟩
        omega
      have hm : (p : ℤ)^2 ∣
          (((r+1 : ℕ) : ℤ) + ((e+1 : ℕ) : ℤ)) * (r.factorial : ℤ) * y := by
        rw [pow_two]
        exact (mul_dvd_mul ha hf).mul_right _
      rw [Nat.factorial_succ, Nat.cast_mul] at hy
      rw [split_digit S r]
      change (p : ℤ)^2 ∣ b * _ + _ - _
      obtain ⟨u, hu⟩ := dvd_add hy hm
      refine ⟨u, ?_⟩
      rw [← hu]
      ring
    · have hb : b = 0 ∨ b = 1 := by unfold b; split <;> simp
      by_cases h0 : e = 0
      · subst e
        have hy01 : y = 0 ∨ y = 1 := by
          simp only [Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hres
          rw [hres]
          split <;> simp
        rcases hb with hb | hb <;> rcases hy01 with hy' | hy' <;>
          norm_num [hb, hy']
      · rw [Nat.factorial_succ, Nat.cast_mul]
        have hb' : |b| ≤ 1 := by rcases hb with h | h <;> simp [h]
        have hi : (2 : ℤ) ≤ ((e+1 : ℕ) : ℤ) := by omega
        have hu : |y| + 1 ≤ 2 * (e.factorial : ℤ) := by omega
        apply lt_of_le_of_lt (abs_sub _ _)
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((e+1 : ℕ) : ℤ))]
        nlinarith [mul_le_mul_of_nonneg_left hu (by omega : (0 : ℤ) ≤ ((e+1 : ℕ) : ℤ))]
    · refine ⟨-y, ?_⟩
      change b - _ - b = _
      ring

lemma power_sum_sq {p r m k : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpr : p ≤ r) (hmin : ∀ i ∈ S, r ≤ i)
    (hk : 2 ≤ k) (hm : m ^ k = ∑ i ∈ S, i.factorial) :
    p ^ 2 ∣ ∑ i ∈ S, i.factorial := by
  have hd : p ∣ m ^ k := by
    rw [hm]
    exact Finset.dvd_sum fun i hi => Nat.dvd_factorial hp.pos (hpr.trans (hmin i hi))
  rw [← hm]
  exact dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2) (Nat.pow_dvd_pow m hk)

/-- For any sum divisible by p² the signed coefficient is a multiple of p.
If it vanishes, the congruence z = 1 mod e forces e = 1. -/
lemma coefficient_test {p r e : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpr : p ≤ r) (he : r + e + 1 = 2*p)
    (hr : r ∈ S) (hmin : ∀ i ∈ S, r ≤ i)
    (hsq : p ^ 2 ∣ ∑ i ∈ S, i.factorial) :
    e = 1 ∨ (p < 2 * e.factorial ∧
      ∃ z : ℤ, (p : ℤ) ∣ z ∧ (e : ℤ) ∣ z - 1 ∧ (p : ℤ) ≤ |z| ∧
        |z| < 2 * (e.factorial : ℤ)) := by
  obtain ⟨z, hz, hb, hc⟩ := signed_digits hp e r S hpr he hmin
  rw [if_pos hr] at hc
  have hsum : (p : ℤ)^2 ∣ ∑ i ∈ S, (i.factorial : ℤ) := by exact_mod_cast hsq
  have hx := dvd_sub hsum hz
  rw [sub_sub_cancel] at hx
  have hfac : (p : ℤ) ∣ (r.factorial : ℤ) := by
    exact_mod_cast Nat.dvd_factorial hp.pos hpr
  obtain ⟨u, hu⟩ := hfac
  rw [hu, pow_two, ← mul_assoc, mul_comm z, mul_assoc] at hx
  have hpp := Nat.prime_iff_prime_int.mp hp
  have hzdiv : (p : ℤ) ∣ z := by
    rcases hpp.dvd_or_dvd (Int.dvd_of_mul_dvd_mul_left hpp.ne_zero hx) with h | h
    · exact h
    · have hbad : (p : ℤ)^2 ∣ (r.factorial : ℤ) := by
        rw [pow_two, hu]
        exact mul_dvd_mul_left _ h
      exact (not_sq_dvd_factorial hp hpr (by omega) (by exact_mod_cast hbad)).elim
  by_cases hzero : z = 0
  · left
    rw [hzero, zero_sub, dvd_neg] at hc
    exact Nat.dvd_one.mp (by exact_mod_cast hc)
  · right
    have hpos : 0 < |z| := abs_pos.mpr hzero
    have hle := Int.le_of_dvd hpos (show (p : ℤ) ∣ |z| from (by rw [← Int.natCast_natAbs]; exact Int.dvd_natAbs.mpr hzdiv))
    exact ⟨by exact_mod_cast hle.trans_lt hb, z, hzdiv, hc, hle, hb⟩

/-- At the exceptional index 2p-2, the next digit must be present. -/
lemma next_digit {p r : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpr : p ≤ r) (he : r+2 = 2*p)
    (hr : r ∈ S) (hmin : ∀ i ∈ S, r ≤ i)
    (hsq : p ^ 2 ∣ ∑ i ∈ S, i.factorial) : r+1 ∈ S := by
  by_contra hn
  have ht : p^2 ∣ ∑ i ∈ S.erase r, i.factorial := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    have hh : i ≠ r+1 := by rintro rfl; contradiction
    exact sq_dvd_factorial hp (by have := hmin i hmem; omega)
  rw [← Finset.add_sum_erase S (fun i => i.factorial) hr] at hsq
  have hf := Nat.dvd_sub hsq ht
  rw [Nat.add_sub_cancel_right] at hf
  exact not_sq_dvd_factorial hp hpr (by omega) hf

/-- A whole interval is excluded, except for a mandatory adjacent pair.
The only arithmetic input on the sum is divisibility by p², so the test
applies to powerful numbers as well as perfect powers. -/
theorem exclusion_window {p r D : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpr : p ≤ r) (hlt : r < 2*p)
    (hD : 2 * D.factorial ≤ p) (hnear : 2*p ≤ r + D + 1)
    (hr : r ∈ S) (hmin : ∀ i ∈ S, r ≤ i)
    (hsq : p ^ 2 ∣ ∑ i ∈ S, i.factorial) :
    r + 2 = 2*p ∧ r + 1 ∈ S := by
  let e := 2*p - (r+1)
  have he : r + e + 1 = 2*p := by unfold e; omega
  rcases coefficient_test hp hpr he hr hmin hsq with h | ⟨h,_⟩
  · have hpair : r + 2 = 2*p := by omega
    exact ⟨hpair, next_digit hp hpr hpair hr hmin hsq⟩
  · have hfac : e.factorial ≤ D.factorial := Nat.factorial_le (by omega)
    omega

/-- The forced pair r!, (r+1)! collapses to 2p times r!.
The remaining digits start at 2p. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | (∃ m k : ℕ, 2 ≤ k ∧ m ^ k = a) ∧
    ∃ (p : ℕ) (T : Finset ℕ), p.Prime ∧ (∀ i ∈ T, 2*p ≤ i) ∧
      a = 2*p * (2*p-2).factorial + ∑ i ∈ T, i.factorial}

/-- In the other family the least digit must pass a test for every prime
in the upper half of [1,r]. Both the size and the residue tests depend only on r. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | (∃ m k : ℕ, 2 ≤ k ∧ m ^ k = a) ∧
    ∃ (r : ℕ) (S : Finset ℕ), 2 ≤ r ∧ r ∈ S ∧ (∀ i ∈ S, r ≤ i) ∧
      a = ∑ i ∈ S, i.factorial ∧
      ∀ p e : ℕ, p.Prime → p ≤ r → r + e + 1 = 2*p →
        p < 2 * e.factorial ∧ ∃ z : ℤ, (p : ℤ) ∣ z ∧ (e : ℤ) ∣ z - 1 ∧
          (p : ℤ) ≤ |z| ∧ |z| < 2 * (e.factorial : ℤ)}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R2.H2 := by
  intro h1 h2
  refine Set.Finite.subset (h1.union h2) ?_
  rintro a ⟨_, m, k, hk, hm, S, _, ⟨r, hr, hmin, s, _, hrs, hsr⟩, ha⟩
  have hr2 : 2 ≤ r := by omega
  have hm' : m ^ k = ∑ i ∈ S, i.factorial := hm.trans ha
  by_cases hex : ∃ p : ℕ, p.Prime ∧ r + 2 = 2*p
  · left
    obtain ⟨p, hp, he⟩ := hex
    have hpr : p ≤ r := by omega
    have hd := next_digit hp hpr he hr hmin (power_sum_sq hp hpr hmin hk hm')
    have hd' : r+1 ∈ S.erase r := Finset.mem_erase.mpr ⟨by omega, hd⟩
    refine ⟨⟨m, k, hk, hm⟩, p, (S.erase r).erase (r+1), hp, ?_, ?_⟩
    · intro i hi
      obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
      obtain ⟨hne', hiS⟩ := Finset.mem_erase.mp hi'
      have := hmin i hiS
      omega
    · rw [ha, ← Finset.add_sum_erase S (fun i => i.factorial) hr,
        ← Finset.add_sum_erase (S.erase r) (fun i => i.factorial) hd',
        Nat.factorial_succ, ← he, Nat.add_sub_cancel]
      ring
  · right
    refine ⟨⟨m, k, hk, hm⟩, r, S, hr2, hr, hmin, ha, ?_⟩
    intro p e hp hpr he
    exact (coefficient_test hp hpr he hr hmin (power_sum_sq hp hpr hmin hk hm')).resolve_left
      (fun h => hex ⟨p, hp, by omega⟩)

end OMA.R_Erdos1108_erdos_1108_parts_i_R2_H2_R1
