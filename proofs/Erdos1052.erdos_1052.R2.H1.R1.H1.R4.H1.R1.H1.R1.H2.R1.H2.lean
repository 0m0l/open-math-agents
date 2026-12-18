import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1
/- References:
Left to Solve contributors, Balance and supplier forest bounds for Erdős 1052, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R4.H1.R1.H1.R1.lean
Left to Solve contributors, Supplier weights in the repeated-prime 257 case of Erdős 1052, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.lean
-/

/-! # The branch with eleven supplying three -/

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1

private def supplierWeight (p : ℕ) : ℚ :=
  if p = 3 then 256 / 171 else
  if p = 7 then 512 / 411 else
  if p = 11 then 64 / 57 else
  if p = 13 then 448 / 411 else
  if p = 31 then 256 / 243 else
  if p = 43 then 7568 / 7353 else
  if p = 61 then 248 / 243 else
  if p = 103 then 416 / 411 else
  if p = 127 then 512 / 507 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem supplierWeight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ supplierWeight p ∧
      supplierWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [supplierWeight]
  by_cases h7 : p = 7
  · subst p
    norm_num [supplierWeight]
  by_cases h11 : p = 11
  · subst p
    norm_num [supplierWeight]
  by_cases h13 : p = 13
  · subst p
    norm_num [supplierWeight]
  by_cases h31 : p = 31
  · subst p
    norm_num [supplierWeight]
  by_cases h43 : p = 43
  · subst p
    norm_num [supplierWeight]
  by_cases h61 : p = 61
  · subst p
    norm_num [supplierWeight]
  by_cases h103 : p = 103
  · subst p
    norm_num [supplierWeight]
  by_cases h127 : p = 127
  · subst p
    norm_num [supplierWeight]
  simpa [supplierWeight, h3, h7, h11, h13, h31, h43, h61, h103, h127] using
    And.intro (one_add_le_B hp)
      (le_refl (((p : ℚ) + 1) / ((p : ℚ) - 1)))

private theorem supplier_residue {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : 13 ≤ c) (hd : c ∣ p + 1) (hu : 3 ∣ p + 1 → p = 11) :
    p % 6 = 1 := by
  have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hnzero : ¬ 3 ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hnone : ¬ 3 ∣ p + 1 := by
    intro h
    have he := hu h
    omega
  have hm0 : p % 3 ≠ 0 := fun h => hnzero (Nat.dvd_of_mod_eq_zero h)
  have hm1 : (p + 1) % 3 ≠ 0 := fun h => hnone (Nat.dvd_of_mod_eq_zero h)
  rw [Nat.add_mod p 1 3] at hm1
  norm_num at hm1
  have hmod3 : p % 3 = 1 := by omega
  have h2 : (p % 6) % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
  have h3 : (p % 6) % 3 = 1 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1.H2 := by
  refine ⟨10 ^ 10, ?_⟩
  intro n q hn S R a k _ hR ha hq hq2 hk hseed _ _ _ hbig _ _ _ _
    h7 h11 h13 _ h43 hu
  obtain ⟨hS, E⟩ := balance_of_H1 hn hR ha hq hq2
  obtain ⟨_, _, unique, _, _, _, _⟩ := facts_S hS hq hq2 E
  have singleSupplier {p c r : ℕ} (hp : p ∈ S) (hc : c ∈ S) (hr : r ∈ S)
      (hd : c ∣ p + 1) (hrd : c ∣ r + 1) : p = r :=
    unique c (hS c hc).1 (hS c hc).2.1 (hS c hc).2.2 p hp r hr hd hrd
  exfalso
  refine master_q hS hq hq2 hk hbig hseed E supplierWeight
    (fun p hp => supplierWeight_bounds (hS p hp).1.two_le) ?_
    (by norm_num [supplierWeight]) (by norm_num [supplierWeight])
  intro p hp c hc hd _ hmodified
  have hpPrime := (hS p hp).1
  have upper := (supplierWeight_bounds hpPrime.two_le).2
  have cap {c t : ℕ} (ht : 2 ≤ t) (htp : t ≤ p) (hcpos : 0 < c)
      (hcalc : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤
        supplierWeight c) : (1 + 1 / (c : ℚ)) * supplierWeight p ≤ supplierWeight c :=
    step_ge ht htp upper hcalc hcpos
  have residue (hle : 13 ≤ c) : p % 6 = 1 :=
    supplier_residue hpPrime (hS p hp).2.1 hle hd (hu p hp).mp
  by_cases hc3 : c = 3
  · subst c
    obtain rfl := (hu p hp).mp hd
    norm_num [supplierWeight]
  by_cases hc7 : c = 7
  · subst c
    obtain rfl := singleSupplier hp h7 h13 hd (by norm_num)
    norm_num [supplierWeight]
  by_cases hc11 : c = 11
  · subst c
    obtain rfl := singleSupplier hp h11 h43 hd (by norm_num)
    norm_num [supplierWeight]
  by_cases hc13 : c = 13
  · subst c
    by_cases hp103 : p = 103
    · subst p
      norm_num [supplierWeight]
    have ht : 181 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      by_contra! hlt
      have he : p = 25 := by omega
      have hprime : Nat.Prime 25 := he ▸ hpPrime
      have hbad := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp
        (by norm_num)
      omega
    exact cap (by norm_num : 2 ≤ 181) ht (by norm_num) (by norm_num [supplierWeight])
  by_cases hc31 : c = 31
  · subst c
    by_cases hp61 : p = 61
    · subst p
      norm_num [supplierWeight]
    have ht : 247 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      omega
    exact cap (by norm_num : 2 ≤ 247) ht (by norm_num) (by norm_num [supplierWeight])
  by_cases hc43 : c = 43
  · subst c
    have ht : 343 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      by_contra! hlt
      have he : p = 85 := by omega
      have hprime : Nat.Prime 85 := he ▸ hpPrime
      have hbad := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp
        (by norm_num)
      omega
    exact cap (by norm_num : 2 ≤ 343) ht (by norm_num) (by norm_num [supplierWeight])
  by_cases hc61 : c = 61
  · subst c
    have ht : 487 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      by_contra! hlt
      have he : p = 121 := by omega
      have hprime : Nat.Prime 121 := he ▸ hpPrime
      have hbad := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hprime).mp
        (by norm_num)
      omega
    exact cap (by norm_num : 2 ≤ 487) ht (by norm_num) (by norm_num [supplierWeight])
  by_cases hc103 : c = 103
  · subst c
    have ht : 823 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      by_contra! hlt
      have he : p = 205 := by omega
      have hprime : Nat.Prime 205 := he ▸ hpPrime
      have hbad := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp
        (by norm_num)
      omega
    exact cap (by norm_num : 2 ≤ 823) ht (by norm_num) (by norm_num [supplierWeight])
  by_cases hc127 : c = 127
  · subst c
    have ht : 1015 ≤ p := by
      have hmod := residue (by norm_num)
      obtain ⟨j, hj⟩ := hd
      by_contra! hlt
      have he : p = 253 := by omega
      have hprime : Nat.Prime 253 := he ▸ hpPrime
      have hbad := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hprime).mp
        (by norm_num)
      omega
    exact cap (by norm_num : 2 ≤ 1015) ht (by norm_num) (by norm_num [supplierWeight])
  exact (hmodified (by simp [supplierWeight, hc3, hc7, hc11, hc13, hc31, hc43, hc61, hc103, hc127])).elim
