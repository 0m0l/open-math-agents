import OMAReductions.R_oeis_a139490_R1

-- Step oeis-a139490.R1.H4: hypothesis H4 of reduction oeis-a139490.R1
-- Credit: @para1lel

namespace OEISA139490H4

open OMA.S_oeis_a139490

/-! ### Section 1: Forward directions (representation implies local genus conditions) -/

private lemma mod8_imag_table :
    ∀ m8 x8 y8 : Fin 8,
      (x8.val ^ 2 + m8.val * y8.val ^ 2) % 2 = 1 →
      (x8.val ^ 2 + m8.val * y8.val ^ 2) % 8 ∈
        (if m8.val % 2 = 1 then
          if m8.val % 4 = 3 then ({1, 3, 5, 7} : Finset ℕ) else {1, 5}
        else {1, (m8.val + 1) % 8}) := by
  decide

private lemma mod8_real_table :
    ∀ n8 x8 y8 : Fin 8,
      (x8.val ^ 2 + n8.val * x8.val * y8.val + y8.val ^ 2) % 2 = 1 →
      (x8.val ^ 2 + n8.val * x8.val * y8.val + y8.val ^ 2) % 8 ∈
        (if n8.val % 2 = 1 then ({1, 3, 5, 7} : Finset ℕ)
        else if n8.val % 4 = 0 then {1, 5} else {1}) := by
  decide

private lemma int_emod_eight_lt (z : ℤ) : (z % 8).toNat < 8 := by
  have h1 : 0 ≤ z % 8 := Int.emod_nonneg z (by decide)
  have h2 : z % 8 < 8 := Int.emod_lt_of_pos z (by decide)
  omega

private lemma repB_fwd {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * m) (hrep : repB m p) :
    p % 8 ∈ (if m % 2 = 1 then
      if m % 4 = 3 then ({1, 3, 5, 7} : Finset ℕ) else {1, 5}
    else {1, (m + 1) % 8}) ∧
    ∀ l ∈ m.primeFactors.erase 2, IsSquare (p : ZMod l) := by
  rcases hrep with ⟨x, y, hxy⟩
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := fun h => hnd (h ▸ dvd_mul_right 2 m)
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left hne2
  constructor
  · let m8 : Fin 8 := ⟨m % 8, Nat.mod_lt _ (by decide)⟩
    let x8 : Fin 8 := ⟨(x % 8).toNat, int_emod_eight_lt x⟩
    let y8 : Fin 8 := ⟨(y % 8).toNat, int_emod_eight_lt y⟩
    have hx8 : (x8.val : ℤ) = x % 8 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
    have hy8 : (y8.val : ℤ) = y % 8 := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))
    have hcong : ((x8.val ^ 2 + m8.val * y8.val ^ 2 : ℕ) : ℤ) % 8 = (p : ℤ) % 8 := by
      have h1 : (x ^ 2 + (m : ℤ) * y ^ 2) % 8 = (p : ℤ) % 8 := congrArg (· % 8) hxy
      rw [← h1]
      push_cast [m8]
      rw [hx8, hy8]
      simp [Int.add_emod, Int.mul_emod, sq]
    have hcongN : (x8.val ^ 2 + m8.val * y8.val ^ 2) % 8 = p % 8 := by omega
    have hodd : (x8.val ^ 2 + m8.val * y8.val ^ 2) % 2 = 1 := by omega
    have hmem := mod8_imag_table m8 x8 y8 hodd
    rw [hcongN] at hmem
    have hm2 : m8.val % 2 = m % 2 := by dsimp [m8]; omega
    have hm4 : m8.val % 4 = m % 4 := by dsimp [m8]; omega
    have hm1 : (m8.val + 1) % 8 = (m + 1) % 8 := by dsimp [m8]; omega
    simpa only [hm2, hm4, hm1] using hmem
  · intro l hl
    have hl_mem := Finset.mem_erase.mp hl
    have hdvd : l ∣ m := Nat.dvd_of_mem_primeFactors hl_mem.2
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hxy
    simp only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast] at hcast
    have hm0 : (m : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff m l).mpr hdvd
    rw [hm0, zero_mul, add_zero] at hcast
    exact ⟨(x : ZMod l), by rw [← hcast, sq]⟩

private lemma repA_fwd {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hnd : ¬ p ∣ 2 * (n ^ 2 - 4)) (hrep : repA n p) :
    p % 8 ∈ (if n % 2 = 1 then ({1, 3, 5, 7} : Finset ℕ)
      else if n % 4 = 0 then {1, 5} else {1}) ∧
    ∀ l ∈ (n ^ 2 - 4).primeFactors.erase 2, IsSquare (p : ZMod l) := by
  rcases hrep with ⟨x, y, hxy⟩
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := fun h => by subst h; exact hnd (dvd_mul_right 2 _)
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left hne2
  constructor
  · let n8 : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
    let x8 : Fin 8 := ⟨(x % 8).toNat, int_emod_eight_lt x⟩
    let y8 : Fin 8 := ⟨(y % 8).toNat, int_emod_eight_lt y⟩
    have hx8 : (x8.val : ℤ) = x % 8 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
    have hy8 : (y8.val : ℤ) = y % 8 := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))
    have hcong : ((x8.val ^ 2 + n8.val * x8.val * y8.val + y8.val ^ 2 : ℕ) : ℤ) % 8 =
        (p : ℤ) % 8 := by
      have h1 : (x ^ 2 + (n : ℤ) * x * y + y ^ 2) % 8 = (p : ℤ) % 8 := congrArg (· % 8) hxy
      rw [← h1]
      push_cast [n8]
      rw [hx8, hy8]
      simp [Int.add_emod, Int.mul_emod, sq]
    have hcongN : (x8.val ^ 2 + n8.val * x8.val * y8.val + y8.val ^ 2) % 8 = p % 8 := by omega
    have hodd : (x8.val ^ 2 + n8.val * x8.val * y8.val + y8.val ^ 2) % 2 = 1 := by omega
    have hmem := mod8_real_table n8 x8 y8 hodd
    rw [hcongN] at hmem
    have hn2 : n8.val % 2 = n % 2 := by dsimp [n8]; omega
    have hn4 : n8.val % 4 = n % 4 := by dsimp [n8]; omega
    simpa only [hn2, hn4] using hmem
  · intro l hl
    have hl_mem := Finset.mem_erase.mp hl
    have hl_ne2 : l ≠ 2 := hl_mem.1
    have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl_mem.2
    have hdvd : l ∣ n ^ 2 - 4 := Nat.dvd_of_mem_primeFactors hl_mem.2
    have : Fact l.Prime := ⟨hl_prime⟩
    have h4le : 4 ≤ n ^ 2 := by nlinarith
    have hid : 4 * (p : ℤ) = (2 * x + (n : ℤ) * y) ^ 2 - ((n ^ 2 - 4 : ℕ) : ℤ) * y ^ 2 := by
      rw [Nat.cast_sub h4le]
      push_cast
      linear_combination -4 * hxy
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hid
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, Int.cast_pow,
      Int.cast_add] at hcast
    have hD0 : ((n ^ 2 - 4 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ l).mpr hdvd
    rw [hD0, zero_mul, sub_zero] at hcast
    have h2ne : (2 : ZMod l) ≠ 0 := by
      intro h2
      have h2dvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) h2dvd
      have := hl_prime.two_le
      omega
    refine ⟨(2 : ZMod l)⁻¹ * (2 * (x : ZMod l) + (n : ZMod l) * (y : ZMod l)), ?_⟩
    have h4 : (4 : ZMod l) = (2 : ZMod l) * (2 : ZMod l) := by norm_num
    rw [h4] at hcast
    calc
      (p : ZMod l) = (2 : ZMod l)⁻¹ * (2 : ZMod l)⁻¹ *
          ((2 : ZMod l) * (2 : ZMod l) * (p : ZMod l)) := by
        rw [← mul_assoc, ← mul_assoc]
        field_simp [h2ne]
      _ = (2 : ZMod l)⁻¹ * (2 : ZMod l)⁻¹ * (2 * (x : ZMod l) + (n : ZMod l) * (y : ZMod l)) ^ 2 := by
        rw [← hcast]
      _ = _ := by ring

/-! ### Section 2: Quadratic reciprocity via Jacobi symbols -/

private lemma jacobiSym_eq_one_of_odd_primes {p t : ℕ} (hp : p.Prime)
    (ht : Odd t) (hpt : ¬ p ∣ t)
    (hsq : ∀ l ∈ t.primeFactors, IsSquare (p : ZMod l)) :
    jacobiSym (p : ℤ) t = 1 := by
  unfold jacobiSym
  apply List.prod_eq_one
  intro z hz
  rcases List.mem_pmap.mp hz with ⟨l, hl, rfl⟩
  have hl_prime : l.Prime := Nat.prime_of_mem_primeFactorsList hl
  have hl_dvd : l ∣ t := Nat.dvd_of_mem_primeFactorsList hl
  have ht0 : t ≠ 0 := ht.pos.ne'
  have hl_mem : l ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hl_prime, hl_dvd, ht0⟩
  have : Fact l.Prime := ⟨hl_prime⟩
  have hp_ne : ((p : ℤ) : ZMod l) ≠ 0 := by
    intro h0
    have hd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp (by simpa using h0)
    have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl_prime hp).mp hd
    exact hpt (hlp ▸ hl_dvd)
  exact (legendreSym.eq_one_iff l hp_ne).mpr (by simpa using hsq l hl_mem)

private lemma jacobiSym_reciprocity_of_one {t p : ℕ} (ht : Odd t) (hp : Odd p)
    (hpt : jacobiSym (p : ℤ) t = 1) :
    jacobiSym (t : ℤ) p = if p % 4 = 3 ∧ t % 4 = 3 then -1 else 1 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have ht2 : t % 2 = 1 := Nat.odd_iff.mp ht
  by_cases hp3 : p % 4 = 3
  · by_cases ht3 : t % 4 = 3
    · rw [if_pos ⟨hp3, ht3⟩, jacobiSym.quadratic_reciprocity_three_mod_four ht3 hp3, hpt]
    · rw [if_neg (by tauto)]
      have ht1 : t % 4 = 1 := by omega
      rw [jacobiSym.quadratic_reciprocity_one_mod_four ht1 hp, hpt]
  · rw [if_neg (by tauto)]
    have hp1 : p % 4 = 1 := by omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ht hp1, hpt]

private lemma chi4_of_mod8 {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ (p : ℕ) = if p % 4 = 1 then 1 else -1 := by
  by_cases h1 : p % 4 = 1
  · rw [if_pos h1, ZMod.χ₄_nat_one_mod_four h1]
  · rw [if_neg h1, ZMod.χ₄_nat_three_mod_four (by omega)]

private lemma chi8_of_mod8 {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₈ (p : ℕ) = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]

private lemma chi8_sq {p : ℕ} (hp : p % 2 = 1) : (ZMod.χ₈ (p : ℕ)) ^ 2 = 1 := by
  rw [chi8_of_mod8 hp]
  split_ifs <;> norm_num

private lemma qr_imag {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ 2 * m)
    (h8 : p % 8 ∈ (if m % 2 = 1 then
      if m % 4 = 3 then ({1, 3, 5, 7} : Finset ℕ) else {1, 5}
    else {1, (m + 1) % 8}))
    (hsq : ∀ l ∈ m.primeFactors.erase 2, IsSquare (p : ZMod l)) :
    IsSquare ((-m : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply ZMod.isSquare_of_jacobiSym_eq_one
  have hp_odd_nat : p % 2 = 1 := by
    have hne2 : p ≠ 2 := fun h => hnd (h ▸ dvd_mul_right 2 m)
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left hne2
  have hp_odd : Odd p := Nat.odd_iff.mpr hp_odd_nat
  obtain ⟨e, t, ht_odd, hme⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ht_dvd : t ∣ m := ⟨2 ^ e, by rw [hme, mul_comm]⟩
  have hpt_nd : ¬ p ∣ t := fun h => hnd (h.trans (ht_dvd.trans (dvd_mul_left m 2)))
  have hsq_t : ∀ l ∈ t.primeFactors, IsSquare (p : ZMod l) := by
    intro l hl
    apply hsq l
    have hl_p := Nat.prime_of_mem_primeFactors hl
    have hl_d := Nat.dvd_of_mem_primeFactors hl
    have hl_ne2 : l ≠ 2 := fun h => by
      subst h
      have := Nat.odd_iff.mp ht_odd
      omega
    exact Finset.mem_erase.mpr ⟨hl_ne2, Nat.mem_primeFactors.mpr ⟨hl_p, hl_d.trans ht_dvd, hm.ne'⟩⟩
  have hJpt : jacobiSym (p : ℤ) t = 1 := jacobiSym_eq_one_of_odd_primes hp ht_odd hpt_nd hsq_t
  have hJtp : jacobiSym (t : ℤ) p = if p % 4 = 3 ∧ t % 4 = 3 then -1 else 1 :=
    jacobiSym_reciprocity_of_one ht_odd hp_odd hJpt
  have hcast : (-m : ℤ) = (-1) * ((2 : ℤ) ^ e * (t : ℤ)) := by
    have : (m : ℤ) = (2 : ℤ) ^ e * (t : ℤ) := by exact_mod_cast hme
    linarith
  rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd, hJtp,
    chi4_of_mod8 hp_odd_nat, chi8_of_mod8 hp_odd_nat]
  have ht_mod2 : t % 2 = 1 := Nat.odd_iff.mp ht_odd
  rcases e with _ | _ | _ | e'
  · simp only [pow_zero, one_mul] at hme ⊢
    rw [hme] at h8
    rw [if_pos ht_mod2] at h8
    by_cases ht3 : t % 4 = 3
    · rw [if_pos ht3] at h8
      by_cases hp1 : p % 4 = 1
      · simp [hp1]
      · have hp3 : p % 4 = 3 := by omega
        simp [hp3, ht3]
    · rw [if_neg ht3] at h8
      simp only [Finset.mem_insert, Finset.mem_singleton] at h8
      have hp1 : p % 4 = 1 := by omega
      simp [hp1]
  · have hm2 : m = 2 * t := by simpa using hme
    rw [pow_one]
    rw [if_neg (by omega : ¬ m % 2 = 1)] at h8
    simp only [Finset.mem_insert, Finset.mem_singleton] at h8
    rcases h8 with hp8 | hp8
    · simp [hp8, show p % 4 = 1 by omega]
    · by_cases ht3 : t % 4 = 3
      · have hp7 : p % 8 = 7 := by omega
        simp [hp7, ht3, show p % 4 = 3 by omega]
      · have ht1 : t % 4 = 1 := by omega
        have hp3 : p % 8 = 3 := by omega
        simp [hp3, ht1, show p % 4 ≠ 1 by omega]
  · have hm4 : m = 4 * t := by simpa using hme
    rw [if_neg (by omega : ¬ m % 2 = 1)] at h8
    simp only [Finset.mem_insert, Finset.mem_singleton] at h8
    have hm8 : m % 8 = 4 := by omega
    have hp14 : p % 4 = 1 := by omega
    have hsq2 : (if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [hsq2]
    simp [hp14]
  · have hm8 : 8 ∣ m := ⟨2 ^ e' * t, by rw [hme]; ring⟩
    rw [if_neg (by omega : ¬ m % 2 = 1)] at h8
    simp only [Finset.mem_insert, Finset.mem_singleton] at h8
    have hp8 : p % 8 = 1 := by omega
    simp [hp8, show p % 4 = 1 by omega]

private lemma qr_real {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hnd : ¬ p ∣ 2 * (n ^ 2 - 4))
    (h8 : p % 8 ∈ (if n % 2 = 1 then ({1, 3, 5, 7} : Finset ℕ)
      else if n % 4 = 0 then {1, 5} else {1}))
    (hsq : ∀ l ∈ (n ^ 2 - 4).primeFactors.erase 2, IsSquare (p : ZMod l)) :
    IsSquare (((n ^ 2 - 4 : ℕ) : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply ZMod.isSquare_of_jacobiSym_eq_one
  have hp_odd_nat : p % 2 = 1 := by
    have hne2 : p ≠ 2 := fun h => by subst h; exact hnd (dvd_mul_right 2 _)
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left hne2
  have hp_odd : Odd p := Nat.odd_iff.mpr hp_odd_nat
  have hDpos : 0 < n ^ 2 - 4 := by
    have : 5 ≤ n ^ 2 := by nlinarith
    omega
  obtain ⟨e, t, ht_odd, hDe⟩ := Nat.exists_eq_two_pow_mul_odd hDpos.ne'
  have ht_dvd : t ∣ n ^ 2 - 4 := ⟨2 ^ e, by rw [hDe, mul_comm]⟩
  have hpt_nd : ¬ p ∣ t := fun h => hnd (h.trans (ht_dvd.trans (dvd_mul_left _ 2)))
  have hsq_t : ∀ l ∈ t.primeFactors, IsSquare (p : ZMod l) := by
    intro l hl
    apply hsq l
    have hl_p := Nat.prime_of_mem_primeFactors hl
    have hl_d := Nat.dvd_of_mem_primeFactors hl
    have hl_ne2 : l ≠ 2 := fun h => by
      subst h
      have := Nat.odd_iff.mp ht_odd
      omega
    exact Finset.mem_erase.mpr ⟨hl_ne2, Nat.mem_primeFactors.mpr ⟨hl_p, hl_d.trans ht_dvd, hDpos.ne'⟩⟩
  have hJpt : jacobiSym (p : ℤ) t = 1 := jacobiSym_eq_one_of_odd_primes hp ht_odd hpt_nd hsq_t
  have hJtp : jacobiSym (t : ℤ) p = if p % 4 = 3 ∧ t % 4 = 3 then -1 else 1 :=
    jacobiSym_reciprocity_of_one ht_odd hp_odd hJpt
  have hcast : ((n ^ 2 - 4 : ℕ) : ℤ) = (2 : ℤ) ^ e * (t : ℤ) := by exact_mod_cast hDe
  rw [hcast, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hp_odd, hJtp,
    chi8_of_mod8 hp_odd_nat]
  by_cases hn2 : n % 2 = 1
  · have hD4 : (n ^ 2 - 4) % 4 = 1 := by
      have : n = 2 * (n / 2) + 1 := by omega
      have hsq' : n ^ 2 = 4 * (n / 2) ^ 2 + 4 * (n / 2) + 1 := by
        calc n ^ 2 = (2 * (n / 2) + 1) ^ 2 := by rw [← this]
          _ = _ := by ring
      omega
    have he0 : e = 0 := by
      rcases e with _ | e'
      · rfl
      · have : 2 ∣ n ^ 2 - 4 := ⟨2 ^ e' * t, by rw [hDe]; ring⟩
        omega
    subst he0
    simp only [pow_zero, Nat.one_mul] at hDe ⊢
    have ht4 : t % 4 = 1 := by omega
    simp [show t % 4 ≠ 3 by omega]
  · rw [if_neg hn2] at h8
    by_cases hn4 : n % 4 = 0
    · rw [if_pos hn4] at h8
      simp only [Finset.mem_insert, Finset.mem_singleton] at h8
      have hp14 : p % 4 = 1 := by omega
      have hD8 : (n ^ 2 - 4) % 8 = 4 := by
        have : n = 4 * (n / 4) := by omega
        have hsq' : n ^ 2 = 16 * (n / 4) ^ 2 := by
          calc n ^ 2 = (4 * (n / 4)) ^ 2 := by rw [← this]
            _ = _ := by ring
        omega
      have he2 : e = 2 := by
        rcases e with _ | _ | _ | e'
        · have := Nat.odd_iff.mp ht_odd; simp at hDe; omega
        · have := Nat.odd_iff.mp ht_odd; simp at hDe; omega
        · rfl
        · have : 8 ∣ n ^ 2 - 4 := ⟨2 ^ e' * t, by rw [hDe]; ring⟩
          omega
      subst he2
      have hsq2 : (if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      rw [hsq2]
      simp [show p % 4 ≠ 3 by omega]
    · rw [if_neg hn4] at h8
      simp only [Finset.mem_singleton] at h8
      simp [h8, show p % 4 ≠ 3 by omega]

/-! ### Section 3: Binary quadratic forms and SL(2, Z) reduction -/

private def Q (a b c x y : ℤ) : ℤ := a * x ^ 2 + b * x * y + c * y ^ 2

private def Rep (a b c v : ℤ) : Prop := ∃ x y : ℤ, Q a b c x y = v

private def Prim (a b c : ℤ) : Prop :=
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1

private lemma prim_iff (a b c : ℤ) :
    Prim a b c ↔ ∀ d : ℕ, d ∣ a.natAbs → d ∣ b.natAbs → d ∣ c.natAbs → d = 1 := by
  unfold Prim
  constructor
  · intro h d ha hb hc
    have hd : d ∣ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
    rw [h] at hd
    exact Nat.dvd_one.mp hd
  · intro h
    exact h _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)

private lemma prim_dvd_int_iff {d : ℕ} {z : ℤ} : d ∣ z.natAbs ↔ (d : ℤ) ∣ z :=
  Int.natCast_dvd.symm

private lemma shift_disc (a b c k : ℤ) :
    (b + 2 * k * a) ^ 2 - 4 * a * (a * k ^ 2 + b * k + c) = b ^ 2 - 4 * a * c := by
  ring

private lemma shift_rep {a b c v : ℤ} (k : ℤ) (h : Rep a b c v) :
    Rep a (b + 2 * k * a) (a * k ^ 2 + b * k + c) v := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨x - k * y, y, ?_⟩
  unfold Q at hxy ⊢
  linear_combination hxy

private lemma shift_prim {a b c : ℤ} (k : ℤ) (h : Prim a b c) :
    Prim a (b + 2 * k * a) (a * k ^ 2 + b * k + c) := by
  rw [prim_iff] at h ⊢
  intro d ha hb hc
  rw [prim_dvd_int_iff] at ha hb hc
  have hb' : (d : ℤ) ∣ b := by
    have : b = (b + 2 * k * a) - 2 * k * a := by ring
    rw [this]
    exact dvd_sub hb (dvd_mul_of_dvd_right ha _)
  have hc' : (d : ℤ) ∣ c := by
    have : c = (a * k ^ 2 + b * k + c) - a * k ^ 2 - b * k := by ring
    rw [this]
    exact dvd_sub (dvd_sub hc (dvd_mul_of_dvd_left ha _)) (dvd_mul_of_dvd_left hb' _)
  exact h d (prim_dvd_int_iff.mpr ha) (prim_dvd_int_iff.mpr hb') (prim_dvd_int_iff.mpr hc')

private lemma swap_disc (a b c : ℤ) : (-b) ^ 2 - 4 * c * a = b ^ 2 - 4 * a * c := by
  ring

private lemma swap_rep {a b c v : ℤ} (h : Rep a b c v) : Rep c (-b) a v := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨y, -x, ?_⟩
  unfold Q at hxy ⊢
  linear_combination hxy

private lemma swap_prim {a b c : ℤ} (h : Prim a b c) : Prim c (-b) a := by
  rw [prim_iff] at h ⊢
  intro d hc hb ha
  rw [Int.natAbs_neg] at hb
  exact h d ha hb hc

private lemma flip_rep {a b c v : ℤ} (h : Rep a b c v) : Rep a (-b) c v := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨x, -y, ?_⟩
  unfold Q at hxy ⊢
  linear_combination hxy

private lemma flip_prim {a b c : ℤ} (h : Prim a b c) : Prim a (-b) c := by
  unfold Prim at h ⊢
  simpa only [Int.natAbs_neg] using h

private lemma exists_shift_centered (a b : ℤ) (ha : a ≠ 0) :
    ∃ k : ℤ, -|a| < b + 2 * k * a ∧ b + 2 * k * a ≤ |a| := by
  let m : ℤ := 2 * |a|
  have hm : 0 < m := by dsimp [m]; positivity
  let r : ℤ := (|a| - b) % m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hrm : r < m := Int.emod_lt_of_pos _ hm
  let q : ℤ := (|a| - b) / m
  have hdiv : m * q + r = |a| - b := Int.mul_ediv_add_emod (|a| - b) m
  by_cases ha0 : 0 < a
  · refine ⟨q, ?_, ?_⟩
    · have habs : |a| = a := abs_of_pos ha0
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith
    · have habs : |a| = a := abs_of_pos ha0
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith
  · refine ⟨-q, ?_, ?_⟩
    · have habs : |a| = -a := abs_of_neg (by omega)
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith
    · have habs : |a| = -a := abs_of_neg (by omega)
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith

private lemma exists_shift_below (a b s : ℤ) (ha : a ≠ 0) :
    ∃ k : ℤ, s - 2 * |a| < b + 2 * k * a ∧ b + 2 * k * a ≤ s := by
  let m : ℤ := 2 * |a|
  have hm : 0 < m := by dsimp [m]; positivity
  let r : ℤ := (s - b) % m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hrm : r < m := Int.emod_lt_of_pos _ hm
  let q : ℤ := (s - b) / m
  have hdiv : m * q + r = s - b := Int.mul_ediv_add_emod (s - b) m
  by_cases ha0 : 0 < a
  · refine ⟨q, ?_, ?_⟩
    · have habs : |a| = a := abs_of_pos ha0
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith
    · have habs : |a| = a := abs_of_pos ha0
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm
      linarith
  · refine ⟨-q, ?_, ?_⟩
    · have habs : |a| = -a := abs_of_neg (by omega)
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm ⊢
      linarith
    · have habs : |a| = -a := abs_of_neg (by omega)
      dsimp [m] at hdiv hrm
      rw [habs] at hdiv hrm
      linarith

/-- Gauss reduction for positive-definite forms of discriminant `-4 * m`. -/
private lemma imag_reduce {m : ℕ} (hm : 0 < m) {v : ℤ}
    (a b c : ℤ) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -4 * (m : ℤ))
    (hprim : Prim a b c) (hrep : Rep a b c v) :
    ∃ a' t' c' : ℕ, 1 ≤ a' ∧ 3 * a' * a' ≤ 4 * m ∧ 2 * t' ≤ a' ∧ a' ≤ c' ∧
      a' * c' = t' * t' + m ∧
      Nat.gcd (Nat.gcd a' (2 * t')) c' = 1 ∧
      Rep (a' : ℤ) (2 * (t' : ℤ)) (c' : ℤ) v := by
  obtain ⟨k, hb1, hb2⟩ := exists_shift_centered a b ha.ne'
  have habs : |a| = a := abs_of_pos ha
  rw [habs] at hb1 hb2
  let b1 := b + 2 * k * a
  let c1 := a * k ^ 2 + b * k + c
  have hd1 : b1 ^ 2 - 4 * a * c1 = -4 * (m : ℤ) := by
    dsimp [b1, c1]; rw [shift_disc, hdisc]
  have hp1 : Prim a b1 c1 := shift_prim k hprim
  have hr1 : Rep a b1 c1 v := shift_rep k hrep
  have hc1_pos : 0 < c1 := by
    have : 4 * a * c1 = b1 ^ 2 + 4 * (m : ℤ) := by linarith
    nlinarith [sq_nonneg b1]
  by_cases hca : c1 < a
  · have hlt : c1.natAbs < a.natAbs := by omega
    exact imag_reduce hm c1 (-b1) a hc1_pos (by rw [swap_disc, hd1]) (swap_prim hp1) (swap_rep hr1)
  · have hac : a ≤ c1 := by omega
    have hb_even : 2 ∣ b1 := by
      have hsq_even : (b1 * b1) % 2 = 0 := by
        have : b1 * b1 = 2 * (2 * a * c1 - 2 * (m : ℤ)) := by linear_combination hd1
        rw [this]; exact Int.mul_emod_right 2 _
      have h1 : (b1 % 2) * (b1 % 2) % 2 = 0 := by rwa [← Int.mul_emod]
      have h0 := Int.emod_nonneg b1 (by decide : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos b1 (by decide : (0 : ℤ) < 2)
      have hb0 : b1 % 2 = 0 := by
        rcases (show b1 % 2 = 0 ∨ b1 % 2 = 1 by omega) with h | h
        · exact h
        · rw [h] at h1; norm_num at h1
      exact Int.dvd_of_emod_eq_zero hb0
    obtain ⟨t0, ht0⟩ := hb_even
    have ht_eq : a * c1 = t0 ^ 2 + (m : ℤ) := by
      rw [ht0] at hd1
      linarith
    have ht_abs : 2 * |t0| ≤ a := by
      change -a < b1 at hb1
      change b1 ≤ a at hb2
      rw [ht0] at hb1 hb2
      have : -a ≤ 2 * t0 ∧ 2 * t0 ≤ a := ⟨by omega, hb2⟩
      have := abs_le.mpr this
      rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at this
      exact this
    have hrep_abs : Rep a (2 * |t0|) c1 v := by
      by_cases h0 : 0 ≤ t0
      · rwa [abs_of_nonneg h0, ← ht0]
      · rw [abs_of_neg (by omega), mul_neg, ← ht0]
        exact flip_rep hr1
    have hprim_abs : Prim a (2 * |t0|) c1 := by
      by_cases h0 : 0 ≤ t0
      · rwa [abs_of_nonneg h0, ← ht0]
      · rw [abs_of_neg (by omega), mul_neg, ← ht0]
        exact flip_prim hp1
    refine ⟨a.toNat, |t0|.toNat, c1.toNat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · have h3a : 3 * a * a ≤ 4 * (m : ℤ) := by
        have hb_sq : b1 ^ 2 ≤ a ^ 2 := by nlinarith
        nlinarith
      have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      zify
      rw [ha_eq]
      exact h3a
    · have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      have ht_eq' : (|t0|.toNat : ℤ) = |t0| := Int.toNat_of_nonneg (abs_nonneg _)
      omega
    · omega
    · have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      have hc_eq : (c1.toNat : ℤ) = c1 := Int.toNat_of_nonneg hc1_pos.le
      have ht_eq' : (|t0|.toNat : ℤ) = |t0| := Int.toNat_of_nonneg (abs_nonneg _)
      zify
      rw [ha_eq, hc_eq, ht_eq', ← sq, sq_abs]
      linarith
    · unfold Prim at hprim_abs
      have ha_n : a.natAbs = a.toNat := by omega
      have hc_n : c1.natAbs = c1.toNat := by omega
      have ht_n : (2 * |t0|).natAbs = 2 * |t0|.toNat := by
        rw [Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hta : |t0|.natAbs = |t0|.toNat := by
          have h1 : (|t0|.natAbs : ℤ) = |t0| := by rw [Int.natCast_natAbs, abs_abs]
          have h2 : (|t0|.toNat : ℤ) = |t0| := Int.toNat_of_nonneg (abs_nonneg _)
          exact_mod_cast h1.trans h2.symm
        rw [h2, hta]
      rwa [ha_n, hc_n, ht_n] at hprim_abs
    · have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      have hc_eq : (c1.toNat : ℤ) = c1 := Int.toNat_of_nonneg hc1_pos.le
      have ht_eq' : (|t0|.toNat : ℤ) = |t0| := Int.toNat_of_nonneg (abs_nonneg _)
      rwa [ha_eq, hc_eq, ht_eq']
termination_by a.natAbs

/-- Phase 1 of indefinite reduction: shrink `|a|` until `2 * |a| ≤ n - 1`. -/
private lemma real_reduce_phase1 {n : ℕ} (hn : 3 ≤ n) {v : ℤ}
    (a b c : ℤ) (hdisc : b ^ 2 - 4 * a * c = (n : ℤ) ^ 2 - 4)
    (hprim : Prim a b c) (hrep : Rep a b c v) :
    ∃ a1 b1 c1 : ℤ, a1 ≠ 0 ∧ 2 * |a1| ≤ (n : ℤ) - 1 ∧
      b1 ^ 2 - 4 * a1 * c1 = (n : ℤ) ^ 2 - 4 ∧ Prim a1 b1 c1 ∧ Rep a1 b1 c1 v := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul, sub_zero] at hdisc
    have h1 : (|b| : ℤ) ^ 2 = (n : ℤ) ^ 2 - 4 := by rw [sq_abs]; exact hdisc
    have hlt1 : (|b| : ℤ) < n := by nlinarith [abs_nonneg b]
    have hgt1 : (n : ℤ) - 1 < |b| := by nlinarith [abs_nonneg b]
    omega
  obtain ⟨k, hb1, hb2⟩ := exists_shift_centered a b ha0
  let b1 := b + 2 * k * a
  let c1 := a * k ^ 2 + b * k + c
  have hd1 : b1 ^ 2 - 4 * a * c1 = (n : ℤ) ^ 2 - 4 := by
    dsimp [b1, c1]; rw [shift_disc, hdisc]
  have hp1 : Prim a b1 c1 := shift_prim k hprim
  have hr1 : Rep a b1 c1 v := shift_rep k hrep
  by_cases hca : c1.natAbs < a.natAbs
  · exact real_reduce_phase1 hn c1 (-b1) a (by rw [swap_disc, hd1]) (swap_prim hp1) (swap_rep hr1)
  · refine ⟨a, b1, c1, ha0, ?_, hd1, hp1, hr1⟩
    have hac : |a| ≤ |c1| := by
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_not_lt hca
    have hb_sq : b1 ^ 2 ≤ |a| ^ 2 := by
      have : |b1| ≤ |a| := abs_le.mpr ⟨by linarith, hb2⟩
      nlinarith [abs_nonneg b1, abs_nonneg a, sq_abs b1]
    have h4ac : 4 * |a| ^ 2 ≤ |4 * a * c1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)]
      nlinarith [abs_nonneg a]
    have hD_pos : (0 : ℤ) < (n : ℤ) ^ 2 - 4 := by nlinarith
    have hb_lt_D : b1 ^ 2 < (n : ℤ) ^ 2 - 4 := by
      by_contra hge
      push Not at hge
      have heq : 4 * a * c1 = b1 ^ 2 - ((n : ℤ) ^ 2 - 4) := by linarith
      have hnn : 0 ≤ 4 * a * c1 := by linarith
      rw [abs_of_nonneg hnn] at h4ac
      nlinarith [sq_abs a]
    have hneg : 4 * a * c1 ≤ 0 := by linarith
    have habs_4ac : |4 * a * c1| = (n : ℤ) ^ 2 - 4 - b1 ^ 2 := by
      rw [abs_of_nonpos hneg]
      linarith
    have hsq_lt : (2 * |a|) ^ 2 < (n : ℤ) ^ 2 := by nlinarith [sq_nonneg b1]
    have hlt : 2 * |a| < (n : ℤ) := by nlinarith [abs_nonneg a]
    omega
termination_by a.natAbs

/-- Phase 2 of indefinite reduction: one shift puts `b` into `(s - 2|a|, s]`. -/
private lemma real_reduce {n : ℕ} (hn : 3 ≤ n) {v : ℤ} {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = (n : ℤ) ^ 2 - 4) (hprim : Prim a b c) (hrep : Rep a b c v) :
    ∃ (aa b' cc : ℕ) (posSign : Bool),
      1 ≤ b' ∧ b' ≤ n - 1 ∧ b' % 2 = n % 2 ∧
      1 ≤ aa ∧ 2 * aa ≤ n - 1 ∧ n - 1 - b' < 2 * aa ∧
      4 * aa * cc = n ^ 2 - 4 - b' ^ 2 ∧
      Nat.gcd (Nat.gcd aa b') cc = 1 ∧
      Rep (if posSign then (aa : ℤ) else -(aa : ℤ)) (b' : ℤ)
          (if posSign then -(cc : ℤ) else (cc : ℤ)) v := by
  obtain ⟨a1, b1, c1, ha1, h2a1, hd1, hp1, hr1⟩ := real_reduce_phase1 hn a b c hdisc hprim hrep
  obtain ⟨k, hb_lo, hb_hi⟩ := exists_shift_below a1 b1 ((n : ℤ) - 1) ha1
  let b2 := b1 + 2 * k * a1
  let c2 := a1 * k ^ 2 + b1 * k + c1
  have hd2 : b2 ^ 2 - 4 * a1 * c2 = (n : ℤ) ^ 2 - 4 := by
    dsimp [b2, c2]; rw [shift_disc, hd1]
  have hp2 : Prim a1 b2 c2 := shift_prim k hp1
  have hr2 : Rep a1 b2 c2 v := shift_rep k hr1
  have hb2_pos : 0 < b2 := by linarith
  have hb2_le : b2 ≤ (n : ℤ) - 1 := hb_hi
  have hb2_sq_lt : b2 ^ 2 < (n : ℤ) ^ 2 - 4 := by nlinarith
  have h4ac_neg : 4 * a1 * c2 < 0 := by linarith
  have hc2_ne : c2 ≠ 0 := by intro h0; rw [h0, mul_zero] at h4ac_neg; omega
  have ha1_abs_pos : 1 ≤ a1.natAbs := by omega
  have ha1_abs_eq : (a1.natAbs : ℤ) = |a1| := Int.natCast_natAbs a1
  have hb2_eq : (b2.toNat : ℤ) = b2 := Int.toNat_of_nonneg hb2_pos.le
  have hb2_mod : b2.toNat % 2 = n % 2 := by
    have hpar : (b2 ^ 2 - (n : ℤ) ^ 2) % 2 = 0 := by
      have : b2 ^ 2 - (n : ℤ) ^ 2 = 2 * (2 * a1 * c2 - 2) := by linarith
      rw [this]; exact Int.mul_emod_right 2 _
    have this : (b2 * b2 - (n : ℤ) * n) % 2 = 0 := by simpa [sq] using hpar
    have h1 : b2 % 2 = (n : ℤ) % 2 := by
      have hm1 := Int.emod_nonneg b2 (by decide : (2 : ℤ) ≠ 0)
      have hm2 := Int.emod_lt_of_pos b2 (by decide : (0 : ℤ) < 2)
      have hn1 := Int.emod_nonneg (n : ℤ) (by decide : (2 : ℤ) ≠ 0)
      have hn2 := Int.emod_lt_of_pos (n : ℤ) (by decide : (0 : ℤ) < 2)
      have hb_sq : (b2 * b2) % 2 = (b2 % 2) * (b2 % 2) % 2 := by rw [Int.mul_emod]
      have hn_sq : ((n : ℤ) * n) % 2 = ((n : ℤ) % 2) * ((n : ℤ) % 2) % 2 := by rw [Int.mul_emod]
      have hsub : (b2 * b2 - (n : ℤ) * n) % 2 = ((b2 * b2) % 2 - ((n : ℤ) * n) % 2) % 2 := by
        rw [Int.sub_emod]
      rw [hsub, hb_sq, hn_sq] at this
      rcases (show b2 % 2 = 0 ∨ b2 % 2 = 1 by omega) with h | h <;>
        rcases (show (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 by omega) with h' | h' <;>
        simp [h, h'] at this ⊢
    omega
  refine ⟨a1.natAbs, b2.toNat, c2.natAbs, decide (0 < a1), ?_, ?_, hb2_mod, ha1_abs_pos, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · have hb_lo' : (n : ℤ) - 1 - 2 * |a1| < b2 := hb_lo
    omega
  · have h4eq : 4 * (a1.natAbs : ℤ) * (c2.natAbs : ℤ) = (n : ℤ) ^ 2 - 4 - b2 ^ 2 := by
      have : |4 * a1 * c2| = 4 * (a1.natAbs : ℤ) * (c2.natAbs : ℤ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4), Int.natCast_natAbs,
          Int.natCast_natAbs]
      rw [← this, abs_of_neg h4ac_neg]
      linarith
    have hle1 : 4 ≤ n ^ 2 := by nlinarith
    have hle2 : b2.toNat ^ 2 ≤ n ^ 2 - 4 := by
      zify [hle1]
      rw [hb2_eq]
      linarith
    zify [hle1, hle2]
    rw [hb2_eq]
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at h4eq
    linarith
  · unfold Prim at hp2
    have hbn : b2.natAbs = b2.toNat := by omega
    rwa [hbn] at hp2
  · by_cases hpos : 0 < a1
    · have hc_neg : c2 < 0 := by nlinarith
      simp only [decide_eq_true_eq.mpr hpos, ↓reduceIte]
      have ha_eq : (a1.natAbs : ℤ) = a1 := by omega
      have hc_eq : -(c2.natAbs : ℤ) = c2 := by omega
      rwa [ha_eq, hb2_eq, hc_eq]
    · have ha_neg : a1 < 0 := by omega
      have hc_pos : 0 < c2 := by nlinarith
      simp only [decide_eq_false_iff_not.mpr hpos, Bool.false_eq_true, ↓reduceIte]
      have ha_eq : -(a1.natAbs : ℤ) = a1 := by omega
      have hc_eq : (c2.natAbs : ℤ) = c2 := by omega
      rwa [ha_eq, hb2_eq, hc_eq]

/-! ### Section 4: Computable local obstruction checkers and soundness -/

private def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => f lo && allRange f (lo + 1) n

private lemma allRange_sound {f : ℕ → Bool} {lo n : ℕ}
    (h : allRange f lo n = true) {k : ℕ} (h1 : lo ≤ k) (h2 : k < lo + n) : f k = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hk : k = lo
    · subst hk; exact h.1
    · exact ih h.2 (by omega) (by omega)

private def allImagA (m : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | a, 0 => !(3 * a * a ≤ 4 * m)
  | a, fuel + 1 =>
    if 3 * a * a ≤ 4 * m then f a && allImagA m f (a + 1) fuel else true

private lemma allImagA_sound {m : ℕ} {f : ℕ → Bool} {a0 fuel : ℕ}
    (h : allImagA m f a0 fuel = true) {a : ℕ} (h1 : a0 ≤ a) (h2 : 3 * a * a ≤ 4 * m) :
    f a = true := by
  induction fuel generalizing a0 with
  | zero =>
    simp only [allImagA, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have : 3 * a0 * a0 ≤ 3 * a * a := by nlinarith
    omega
  | succ fuel ih =>
    unfold allImagA at h
    split_ifs at h with hle
    · simp only [Bool.and_eq_true] at h
      by_cases ha : a = a0
      · subst ha; exact h.1
      · exact ih h.2 (by omega)
    · have : 3 * a0 * a0 ≤ 3 * a * a := by nlinarith
      omega

private def powMod (base : ℕ) : ℕ → ℕ → ℕ
  | 0, mod => 1 % mod
  | e + 1, mod => (base * powMod base e mod) % mod

private lemma powMod_cast (a e l : ℕ) :
    ((powMod a e l : ℕ) : ZMod l) = (a : ZMod l) ^ e := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private lemma smallOddPrimes_spec : ∀ l ∈ smallOddPrimes, l.Prime ∧ l ≠ 2 := by
  decide

private def obstructedMod8 (a b c : ℤ) (u8 : ℕ → Bool) : Bool :=
  let a8 := (a % 8).toNat
  let b8 := (b % 8).toNat
  let c8 := (c % 8).toNat
  allRange (fun x => allRange (fun y =>
    !(u8 ((a8 * x * x + b8 * x * y + c8 * y * y) % 8))) 0 8) 0 8

private lemma obstructedMod8_sound {a b c : ℤ} {u8 : ℕ → Bool} {p : ℕ}
    (hobs : obstructedMod8 a b c u8 = true) (hrep : Rep a b c (p : ℤ)) :
    u8 (p % 8) = false := by
  rcases hrep with ⟨x, y, hxy⟩
  unfold obstructedMod8 at hobs
  let x8 := (x % 8).toNat
  let y8 := (y % 8).toNat
  have hx8_lt : x8 < 8 := int_emod_eight_lt x
  have hy8_lt : y8 < 8 := int_emod_eight_lt y
  have h1 := allRange_sound hobs (Nat.zero_le x8) (by omega)
  have h2 := allRange_sound h1 (Nat.zero_le y8) (by omega)
  simp only [Bool.not_eq_true'] at h2
  have hmod : (((a % 8).toNat * x8 * x8 + (b % 8).toNat * x8 * y8 +
      (c % 8).toNat * y8 * y8) % 8 : ℕ) = p % 8 := by
    have ha8 : ((a % 8).toNat : ZMod 8) = (a : ZMod 8) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg a (by decide))]
      exact ZMod.intCast_mod a 8
    have hb8 : ((b % 8).toNat : ZMod 8) = (b : ZMod 8) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg b (by decide))]
      exact ZMod.intCast_mod b 8
    have hc8 : ((c % 8).toNat : ZMod 8) = (c : ZMod 8) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c (by decide))]
      exact ZMod.intCast_mod c 8
    have hx8' : (x8 : ZMod 8) = (x : ZMod 8) := by
      dsimp [x8]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]
      exact ZMod.intCast_mod x 8
    have hy8' : (y8 : ZMod 8) = (y : ZMod 8) := by
      dsimp [y8]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))]
      exact ZMod.intCast_mod y 8
    have hqz : (((a % 8).toNat * x8 * x8 + (b % 8).toNat * x8 * y8 +
        (c % 8).toNat * y8 * y8 : ℕ) : ZMod 8) = (p : ZMod 8) := by
      push_cast
      rw [ha8, hb8, hc8, hx8', hy8']
      have hcast := congrArg (Int.cast : ℤ → ZMod 8) hxy
      simp only [Q, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hcast
      rw [← hcast]
      ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ 8).mp hqz
  rwa [hmod] at h2

private def obstructedModL (a c : ℤ) (l : ℕ) : Bool :=
  let val := if a % (l : ℤ) != 0 then a else c
  let r := (val % (l : ℤ)).toNat
  r != 0 && powMod r ((l - 1) / 2) l == l - 1

private lemma not_isSquare_of_euler {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) {r : ℕ}
    (hr0 : r ≠ 0) (hrlt : r < l) (heul : powMod r ((l - 1) / 2) l = l - 1) :
    ¬ IsSquare (r : ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  rintro ⟨u, hu⟩
  have hr_ne : (r : ZMod l) ≠ 0 := by
    intro h0
    have hd : l ∣ r := (ZMod.natCast_eq_zero_iff r l).mp h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd
    omega
  have hu_ne : u ≠ 0 := by
    intro h0; subst h0; simp at hu; exact hr_ne hu
  have hodd : l % 2 = 1 := Nat.Prime.eq_two_or_odd hl |>.resolve_left hl2
  have hdiv : 2 * ((l - 1) / 2) = l - 1 := by omega
  have hpow1 : (r : ZMod l) ^ ((l - 1) / 2) = 1 := by
    rw [hu, ← sq, ← pow_mul, hdiv]
    exact ZMod.pow_card_sub_one_eq_one hu_ne
  have hpow2 : (r : ZMod l) ^ ((l - 1) / 2) = -1 := by
    rw [← powMod_cast, heul]
    have hl1 : 1 ≤ l := hl.one_lt.le
    rw [Nat.cast_sub hl1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h1neg1 : (1 : ZMod l) = -1 := hpow1.symm.trans hpow2
  have h2zero : (2 : ZMod l) = 0 := by
    rw [← one_add_one_eq_two]
    nth_rw 2 [h1neg1]
    exact add_neg_cancel 1
  have hd2 : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h2zero)
  have := Nat.le_of_dvd (by decide) hd2
  have := hl.two_le
  omega

private lemma obstructedModL_sound {a b c : ℤ} {l p : ℕ}
    (hl : l.Prime) (hl2 : l ≠ 2)
    (hD : (l : ℤ) ∣ b ^ 2 - 4 * a * c)
    (hrep : Rep a b c (p : ℤ))
    (hp_ne : (p : ZMod l) ≠ 0)
    (hsq_p : IsSquare (p : ZMod l))
    (hobs : obstructedModL a c l = true) : False := by
  have : Fact l.Prime := ⟨hl⟩
  rcases hrep with ⟨x, y, hxy⟩
  rcases hsq_p with ⟨s, hs⟩
  have hs_ne : s ≠ 0 := by intro h0; subst h0; simp at hs; exact hp_ne hs
  let val : ℤ := if a % (l : ℤ) != 0 then a else c
  let r : ℕ := (val % (l : ℤ)).toNat
  unfold obstructedModL at hobs
  change (r != 0 && powMod r ((l - 1) / 2) l == l - 1) = true at hobs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hobs
  obtain ⟨hr0, heul⟩ := hobs
  have hl_pos : (0 : ℤ) < l := by exact_mod_cast hl.pos
  have hr_lt : r < l := by
    have h1 := Int.emod_nonneg val hl_pos.ne'
    have h2 := Int.emod_lt_of_pos val hl_pos
    omega
  have hr_cast : (r : ZMod l) = (val : ZMod l) := by
    have h1 : (r : ℤ) = val % (l : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg val hl_pos.ne')
    rw [← Int.cast_natCast, h1]
    exact ZMod.intCast_mod val l
  have hnot_sq : ¬ IsSquare (val : ZMod l) := by
    rw [← hr_cast]
    exact not_isSquare_of_euler hl hl2 hr0 hr_lt heul
  apply hnot_sq
  by_cases ha0 : a % (l : ℤ) = 0
  · have hval : val = c := by simp [val, ha0]
    rw [hval]
    have ha_z : (a : ZMod l) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_of_emod_eq_zero ha0
    have hD_z : ((b ^ 2 - 4 * a * c : ℤ) : ZMod l) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, ha_z, mul_zero,
      zero_mul, sub_zero] at hD_z
    have hb_z : (b : ZMod l) = 0 := eq_zero_of_pow_eq_zero hD_z
    have hq_z := congrArg (Int.cast : ℤ → ZMod l) hxy
    simp only [Q, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ha_z, hb_z,
      zero_mul, zero_add] at hq_z
    have hy_ne : (y : ZMod l) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), mul_zero] at hq_z
      exact hp_ne hq_z.symm
    refine ⟨(y : ZMod l)⁻¹ * s, ?_⟩
    calc
      (c : ZMod l) = (y : ZMod l)⁻¹ * (y : ZMod l)⁻¹ * ((c : ZMod l) * (y : ZMod l) ^ 2) := by
        field_simp [hy_ne]
      _ = (y : ZMod l)⁻¹ * (y : ZMod l)⁻¹ * (s * s) := by rw [hq_z, hs]
      _ = _ := by ring
  · have hval : val = a := by simp [val, ha0]
    rw [hval]
    have hid : 4 * a * (p : ℤ) = (2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2 := by
      unfold Q at hxy
      linear_combination -4 * a * hxy
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hid
    have hD_z : ((b ^ 2 - 4 * a * c : ℤ) : ZMod l) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, Int.cast_pow,
      Int.cast_add, hD_z, zero_mul, sub_zero] at hcast
    have h2ne : (2 : ZMod l) ≠ 0 := by
      intro h2
      have hd2 : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hd2
      have := hl.two_le
      omega
    have h2s_ne : (2 : ZMod l) * s ≠ 0 := mul_ne_zero h2ne hs_ne
    refine ⟨((2 : ZMod l) * s)⁻¹ * (2 * (a : ZMod l) * (x : ZMod l) + (b : ZMod l) * (y : ZMod l)), ?_⟩
    have h4 : (4 : ZMod l) * (a : ZMod l) * (p : ZMod l) =
        ((2 : ZMod l) * s) * ((2 : ZMod l) * s) * (a : ZMod l) := by
      rw [hs]; ring
    rw [h4] at hcast
    calc
      (a : ZMod l) = ((2 : ZMod l) * s)⁻¹ * ((2 : ZMod l) * s)⁻¹ *
          (((2 : ZMod l) * s) * ((2 : ZMod l) * s) * (a : ZMod l)) := by
        field_simp [h2s_ne]
      _ = ((2 : ZMod l) * s)⁻¹ * ((2 : ZMod l) * s)⁻¹ *
          (2 * (a : ZMod l) * (x : ZMod l) + (b : ZMod l) * (y : ZMod l)) ^ 2 := by
        rw [hcast]
      _ = _ := by ring

private def obstructedAnyPrime (K : ℕ) (a c : ℤ) : Bool :=
  smallOddPrimes.any (fun l => K % l == 0 && obstructedModL a c l)

private lemma obstructedAnyPrime_sound {K p : ℕ} {a b c : ℤ}
    (hKpos : 0 < K) (hp : p.Prime) (hnd : ¬ p ∣ 2 * K)
    (hD : (K : ℤ) ∣ b ^ 2 - 4 * a * c)
    (hrep : Rep a b c (p : ℤ))
    (hsq : ∀ l ∈ K.primeFactors.erase 2, IsSquare (p : ZMod l))
    (hobs : obstructedAnyPrime K a c = true) : False := by
  unfold obstructedAnyPrime at hobs
  rw [List.any_eq_true] at hobs
  rcases hobs with ⟨l, hl_mem, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hdvd_mod, hl_obs⟩ := hcond
  obtain ⟨hl_prime, hl_ne2⟩ := smallOddPrimes_spec l hl_mem
  have hl_dvd : l ∣ K := Nat.dvd_of_mod_eq_zero hdvd_mod
  have hl_pf : l ∈ K.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hl_ne2, Nat.mem_primeFactors.mpr ⟨hl_prime, hl_dvd, hKpos.ne'⟩⟩
  have hD_l : (l : ℤ) ∣ b ^ 2 - 4 * a * c := (Int.natCast_dvd_natCast.mpr hl_dvd).trans hD
  have hp_ne : (p : ZMod l) ≠ 0 := by
    intro h0
    have hd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h0
    have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl_prime hp).mp hd
    exact hnd ((hlp ▸ hl_dvd).trans (dvd_mul_left K 2))
  exact obstructedModL_sound hl_prime hl_ne2 hD_l hrep hp_ne (hsq l hl_pf) hl_obs

/-! ### Section 5: Finite genus verification for the 65 imaginary and 48 real parameters -/

private def imagU8B (m r : ℕ) : Bool :=
  if m % 2 = 1 then
    if m % 4 = 3 then r == 1 || r == 3 || r == 5 || r == 7 else r == 1 || r == 5
  else r == 1 || r == (m + 1) % 8

private lemma imagU8B_of_mem {m r : ℕ}
    (h : r ∈ (if m % 2 = 1 then
      if m % 4 = 3 then ({1, 3, 5, 7} : Finset ℕ) else {1, 5}
    else {1, (m + 1) % 8})) : imagU8B m r = true := by
  unfold imagU8B
  split_ifs at h ⊢
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp

private def checkImagM (m : ℕ) : Bool :=
  allImagA m (fun a =>
    allRange (fun t =>
      if (t * t + m) % a == 0 then
        let c := (t * t + m) / a
        if a ≤ c && Nat.gcd (Nat.gcd a (2 * t)) c == 1 && !(a == 1 && t == 0) then
          obstructedMod8 (a : ℤ) (2 * (t : ℤ)) (c : ℤ) (imagU8B m) ||
            obstructedAnyPrime m (a : ℤ) (c : ℤ)
        else true
      else true) 0 (a / 2 + 1)) 1 50

private def imagList1 : List ℕ :=
  [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232]

private def imagList2 : List ℕ :=
  [58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma imagList1_ok : imagList1.all checkImagM = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma imagList2_ok : imagList2.all checkImagM = true := by decide

private lemma imagList_all_pos : (imagList1 ++ imagList2).all (fun m => decide (0 < m)) = true := by
  decide

private lemma repB_of_checkImagM {m p : ℕ} (hm : 0 < m) (hchk : checkImagM m = true)
    (hp : p.Prime) (hnd : ¬ p ∣ 2 * m)
    (h8 : p % 8 ∈ (if m % 2 = 1 then
      if m % 4 = 3 then ({1, 3, 5, 7} : Finset ℕ) else {1, 5}
    else {1, (m + 1) % 8}))
    (hsq : ∀ l ∈ m.primeFactors.erase 2, IsSquare (p : ZMod l)) : repB m p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := qr_imag hm hp hnd h8 hsq
  have hdiv : (p : ℤ) ∣ (r.val : ℤ) ^ 2 + (m : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [Int.cast_neg, Int.cast_natCast] at hr
    rw [sq, ← hr, neg_add_cancel]
  obtain ⟨c0, hc0⟩ := hdiv
  have hdisc0 : (2 * (r.val : ℤ)) ^ 2 - 4 * (p : ℤ) * c0 = -4 * (m : ℤ) := by linarith
  have hprim0 : Prim (p : ℤ) (2 * (r.val : ℤ)) c0 := by
    rw [prim_iff]
    intro d hdp hdr hdc
    by_contra hd1
    obtain ⟨q, hq_prime, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqp : q ∣ p := hqd.trans (by simpa using hdp)
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp
    rw [hq_eq] at hqd
    have hp_2r : p ∣ (2 * (r.val : ℤ)).natAbs := hqd.trans hdr
    have hp_2r' : p ∣ 2 * r.val := by
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast] at hp_2r
      exact hp_2r
    have hp_ne2 : p ≠ 2 := fun h => by subst h; exact hnd (dvd_mul_right 2 m)
    have hp_r : p ∣ r.val := (hp.dvd_mul.mp hp_2r').resolve_left (fun h =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hp_m : (p : ℤ) ∣ (m : ℤ) := by
      have hr2 : (p : ℤ) ∣ (r.val : ℤ) ^ 2 :=
        (Int.natCast_dvd_natCast.mpr hp_r).trans (dvd_pow_self _ (by decide))
      have : (m : ℤ) = (p : ℤ) * c0 - (r.val : ℤ) ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) hr2
    exact hnd ((Int.natCast_dvd_natCast.mp hp_m).trans (dvd_mul_left m 2))
  have hrep0 : Rep (p : ℤ) (2 * (r.val : ℤ)) c0 (p : ℤ) := ⟨1, 0, by unfold Q; ring⟩
  obtain ⟨a', t', c', ha1, h3a, h2t, hac, hact, hgcd, hrep'⟩ :=
    imag_reduce hm (p : ℤ) (2 * (r.val : ℤ)) c0 (by exact_mod_cast hp.pos) hdisc0 hprim0 hrep0
  by_cases hprin : a' = 1 ∧ t' = 0
  · obtain ⟨rfl, rfl⟩ := hprin
    have hc_eq : c' = m := by omega
    subst hc_eq
    rcases hrep' with ⟨x, y, hxy⟩
    refine ⟨x, y, ?_⟩
    unfold Q at hxy
    linear_combination hxy
  · exfalso
    unfold checkImagM at hchk
    have hA := allImagA_sound hchk ha1 h3a
    have hmod : (t' * t' + m) % a' = 0 := by rw [← hact, Nat.mul_mod_right]
    have hdiv_eq : (t' * t' + m) / a' = c' := by rw [← hact, Nat.mul_div_right _ (by omega)]
    have hcond : (decide (a' ≤ c') && (Nat.gcd (Nat.gcd a' (2 * t')) c' == 1) &&
        !(a' == 1 && t' == 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨hac, hgcd⟩, ?_⟩
      by_cases ha1' : a' = 1
      · exact Or.inr (fun ht0 => hprin ⟨ha1', ht0⟩)
      · exact Or.inl ha1'
    have hT' : (obstructedMod8 (a' : ℤ) (2 * (t' : ℤ)) (c' : ℤ) (imagU8B m) ||
        obstructedAnyPrime m (a' : ℤ) (c' : ℤ)) = true := by
      have hT0 := allRange_sound hA (Nat.zero_le t') (by omega)
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv_eq, hcond] at hT0
      exact hT0
    rcases Bool.or_eq_true_iff.mp hT' with hobs8 | hobsp
    · have hfalse := obstructedMod8_sound hobs8 hrep'
      have htrue := imagU8B_of_mem h8
      rw [htrue] at hfalse
      exact Bool.false_ne_true hfalse.symm
    · have hD_m : (m : ℤ) ∣ (2 * (t' : ℤ)) ^ 2 - 4 * (a' : ℤ) * (c' : ℤ) := by
        refine ⟨-4, ?_⟩
        have hactZ : (a' : ℤ) * (c' : ℤ) = (t' : ℤ) * (t' : ℤ) + (m : ℤ) := by exact_mod_cast hact
        linarith
      exact obstructedAnyPrime_sound hm hp hnd hD_m hrep' hsq hobsp

private def realU8B (n r : ℕ) : Bool :=
  if n % 2 = 1 then r == 1 || r == 3 || r == 5 || r == 7
  else if n % 4 = 0 then r == 1 || r == 5
  else r == 1

private lemma realU8B_of_mem {n r : ℕ}
    (h : r ∈ (if n % 2 = 1 then ({1, 3, 5, 7} : Finset ℕ)
      else if n % 4 = 0 then {1, 5} else {1})) : realU8B n r = true := by
  unfold realU8B
  split_ifs at h ⊢
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  · simp only [Finset.mem_singleton] at h
    subst h; decide

private def checkRealN (n : ℕ) : Bool :=
  let s := n - 1
  let D := n * n - 4
  let u8 := realU8B n
  allRange (fun k =>
    let b := if n % 2 = 1 then 2 * k + 1 else 2 * k + 2
    if b ≤ s then
      let N := (D - b * b) / 4
      let lo := (s - b) / 2 + 1
      let cnt := s / 2 + 1 - lo
      allRange (fun aa =>
        if N % aa == 0 then
          let cc := N / aa
          if Nat.gcd (Nat.gcd aa b) cc == 1 then
            let okPos := (aa == 1 && b == n - 2) ||
              obstructedMod8 (aa : ℤ) (b : ℤ) (-(cc : ℤ)) u8 ||
              obstructedAnyPrime D (aa : ℤ) (-(cc : ℤ))
            let okNeg := (aa == n - 2 && b == n - 2) ||
              obstructedMod8 (-(aa : ℤ)) (b : ℤ) (cc : ℤ) u8 ||
              obstructedAnyPrime D (-(aa : ℤ)) (cc : ℤ)
            okPos && okNeg
          else true
        else true) lo cnt
    else true) 0 ((s + 1) / 2)

private def realList1 : List ℕ := [6,10,14,4,18,3,22,38,8,7,26,16]
private def realList2 : List ℕ := [5,46,12,11,42,9,54,58,82,23,24,13]
private def realList3 : List ℕ := [28,86,32,17,19,21,122,44,138,154,166,31]
private def realList4 : List ℕ := [33,68,72,37,262,49,53,112,67,89,93,163]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma realList1_ok : realList1.all checkRealN = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma realList2_ok : realList2.all checkRealN = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma realList3_ok : realList3.all checkRealN = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma realList4_ok : realList4.all checkRealN = true := by decide

private lemma realList_ge3 :
    (realList1 ++ realList2 ++ realList3 ++ realList4).all (fun n => decide (3 ≤ n)) = true := by
  decide

private lemma repA_of_checkRealN {n p : ℕ} (hn : 3 ≤ n) (hchk : checkRealN n = true)
    (hp : p.Prime) (hnd : ¬ p ∣ 2 * (n ^ 2 - 4))
    (h8 : p % 8 ∈ (if n % 2 = 1 then ({1, 3, 5, 7} : Finset ℕ)
      else if n % 4 = 0 then {1, 5} else {1}))
    (hsq : ∀ l ∈ (n ^ 2 - 4).primeFactors.erase 2, IsSquare (p : ZMod l)) : repA n p := by
  have : Fact p.Prime := ⟨hp⟩
  let D : ℕ := n ^ 2 - 4
  have hDpos : 0 < D := by
    dsimp [D]
    have : 5 ≤ n ^ 2 := by nlinarith
    omega
  have h4le : 4 ≤ n ^ 2 := by nlinarith
  have hD_int : (D : ℤ) = (n : ℤ) ^ 2 - 4 := by
    dsimp [D]; rw [Nat.cast_sub h4le]; push_cast; ring
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := fun h => by subst h; exact hnd (dvd_mul_right 2 _)
    exact Nat.Prime.eq_two_or_odd hp |>.resolve_left hne2
  obtain ⟨r, hr⟩ := qr_real hn hp hnd h8 hsq
  let u : ℤ := if (r.val : ℤ) % 2 = (D : ℤ) % 2 then (r.val : ℤ) else (r.val : ℤ) + (p : ℤ)
  have hu_modp : (p : ℤ) ∣ u ^ 2 - (D : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu_cast : (u : ZMod p) = r := by
      dsimp [u]
      split_ifs <;> simp
    simp only [Int.cast_sub, Int.cast_pow, hu_cast, Int.cast_natCast]
    have hr' : (D : ZMod p) = r * r := by simpa [D] using hr
    rw [sq, ← hr', sub_self]
  have hu_par : u % 2 = (D : ℤ) % 2 := by
    dsimp [u]
    split_ifs with h
    · exact h
    · omega
  have hD_mod4 : D % 4 = 0 ∨ D % 4 = 1 := by
    dsimp [D]
    have hsq4 : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
      have : n = 2 * (n / 2) + n % 2 := by omega
      have hsq' : n ^ 2 = 4 * (n / 2) ^ 2 + 4 * (n / 2) * (n % 2) + (n % 2) ^ 2 := by
        calc n ^ 2 = (2 * (n / 2) + n % 2) ^ 2 := by rw [← this]
          _ = _ := by ring
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
      · rw [h0] at hsq'; omega
      · rw [h1] at hsq'; omega
    omega
  have hu_mod4 : (4 : ℤ) ∣ u ^ 2 - (D : ℤ) := by
    have h1 : (u ^ 2 - (D : ℤ)) % 4 = 0 := by
      have hq : u = 2 * (u / 2) + u % 2 := (Int.mul_ediv_add_emod u 2).symm
      have hsq' : u ^ 2 = 4 * (u / 2) ^ 2 + 4 * (u / 2) * (u % 2) + (u % 2) ^ 2 := by
        calc u ^ 2 = (2 * (u / 2) + u % 2) ^ 2 := by rw [← hq]
          _ = _ := by ring
      have hu01 : u % 2 = 0 ∨ u % 2 = 1 := by
        have := Int.emod_nonneg u (by decide : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 2)
        omega
      rcases hu01 with h0 | h1
      · rw [h0] at hsq' hu_par
        omega
      · rw [h1] at hsq' hu_par
        omega
    exact Int.dvd_of_emod_eq_zero h1
  have hcop4p : IsCoprime (4 : ℤ) (p : ℤ) := by
    have hnat : Nat.Coprime 4 p := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow_left 2
    exact_mod_cast hnat.isCoprime
  have h4p_dvd : (4 * (p : ℤ)) ∣ u ^ 2 - (D : ℤ) := hcop4p.mul_dvd hu_mod4 hu_modp
  obtain ⟨c0, hc0⟩ := h4p_dvd
  have hdisc0 : u ^ 2 - 4 * (p : ℤ) * c0 = (n : ℤ) ^ 2 - 4 := by rw [← hD_int]; linarith
  have hprim0 : Prim (p : ℤ) u c0 := by
    rw [prim_iff]
    intro d hdp hdu hdc
    by_contra hd1
    obtain ⟨q, hq_prime, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqp : q ∣ p := hqd.trans (by simpa using hdp)
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp
    rw [hq_eq] at hqd
    have hp_u : (p : ℤ) ∣ u := prim_dvd_int_iff.mp (hqd.trans hdu)
    have hp_D : (p : ℤ) ∣ (D : ℤ) := by
      have : (D : ℤ) = u ^ 2 - 4 * (p : ℤ) * c0 := by linarith
      rw [this]
      exact dvd_sub (hp_u.trans (dvd_pow_self _ (by decide))) ⟨4 * c0, by ring⟩
    exact hnd ((Int.natCast_dvd_natCast.mp hp_D).trans (dvd_mul_left D 2))
  have hrep0 : Rep (p : ℤ) u c0 (p : ℤ) := ⟨1, 0, by unfold Q; ring⟩
  obtain ⟨aa, b', cc, posSign, hb1, hbs, hbpar, ha1, h2a, hsb, h4ac, hgcd, hrep'⟩ :=
    real_reduce hn hdisc0 hprim0 hrep0
  let s := n - 1
  let k := if n % 2 = 1 then (b' - 1) / 2 else (b' - 2) / 2
  have hk_lt : k < (s + 1) / 2 := by dsimp [k, s]; split_ifs <;> omega
  have hb_eq : (if n % 2 = 1 then 2 * k + 1 else 2 * k + 2) = b' := by
    dsimp [k]; split_ifs <;> omega
  have hD_eq : n * n - 4 = D := by dsimp [D]; rw [sq]
  have hN_div : (D - b' * b') / 4 = aa * cc := by
    have h1 : 4 * (aa * cc) = D - b' * b' := by simpa [D, sq, mul_assoc] using h4ac
    rw [← h1, Nat.mul_div_right _ (by decide)]
  have hN_mod : (D - b' * b') / 4 % aa = 0 := by rw [hN_div, Nat.mul_mod_right]
  have hN_quot : (D - b' * b') / 4 / aa = cc := by rw [hN_div, Nat.mul_div_right _ (by omega)]
  unfold checkRealN at hchk
  have hK := allRange_sound hchk (Nat.zero_le k) (by simpa [s] using hk_lt)
  simp only [hb_eq, hbs, ↓reduceIte, hD_eq] at hK
  have haa_lo : (s - b') / 2 + 1 ≤ aa := by dsimp [s]; omega
  have haa_hi : aa < (s - b') / 2 + 1 + (s / 2 + 1 - ((s - b') / 2 + 1)) := by dsimp [s]; omega
  have hA := allRange_sound hK haa_lo haa_hi
  simp only [hN_mod, beq_self_eq_true, ↓reduceIte, hN_quot, hgcd, Bool.and_eq_true] at hA
  obtain ⟨hokPos, hokNeg⟩ := hA
  have hsub_n2 : n ^ 2 - 4 - (n - 2) ^ 2 = 4 * (n - 2) := by
    have h2 : (n - 2 + 2) ^ 2 = (n - 2) ^ 2 + 4 * (n - 2) + 4 := by ring
    have h3 : n - 2 + 2 = n := by omega
    rw [h3] at h2
    omega
  have hle_b2_D : b' ^ 2 ≤ D := by
    have h1 : b' ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left hbs 2
    have h2 : (n - 1) ^ 2 + 4 ≤ (n - 1 + 1) ^ 2 := by
      have : (n - 1 + 1) ^ 2 = (n - 1) ^ 2 + 2 * (n - 1) + 1 := by ring
      omega
    have h3 : n - 1 + 1 = n := by omega
    rw [h3] at h2
    dsimp [D]
    omega
  have h4Z_shared : 4 * (aa : ℤ) * (cc : ℤ) = (D : ℤ) - (b' : ℤ) ^ 2 := by
    have h4' : 4 * aa * cc + b' ^ 2 = D := by omega
    have h4'' : ((4 * aa * cc + b' ^ 2 : ℕ) : ℤ) = (D : ℤ) := by exact_mod_cast h4'
    push_cast at h4''
    linarith
  cases posSign
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrep'
    clear hchk hK hokPos
    rcases Bool.or_eq_true_iff.mp hokNeg with h12 | hobsp
    · rcases Bool.or_eq_true_iff.mp h12 with hprin | hobs8
      · simp only [Bool.and_eq_true, beq_iff_eq] at hprin
        obtain ⟨haa_eq, hb_eq'⟩ := hprin
        have hcc_eq : cc = 1 := by
          have : 4 * (n - 2) * cc = n ^ 2 - 4 - (n - 2) ^ 2 := by rwa [haa_eq, hb_eq'] at h4ac
          rw [hsub_n2] at this
          have hpos : 0 < 4 * (n - 2) := by omega
          exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
        clear hokNeg h12 hN_mod hN_div hN_quot haa_lo haa_hi hsb hgcd h4ac h4Z_shared hle_b2_D
        subst haa_eq hb_eq' hcc_eq
        rcases hrep' with ⟨x, y, hxy⟩
        refine ⟨y - x, x, ?_⟩
        unfold Q at hxy
        have h2n : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [h2n] at hxy
        linear_combination hxy
      · exfalso
        have hfalse := obstructedMod8_sound hobs8 hrep'
        have htrue := realU8B_of_mem h8
        rw [htrue] at hfalse
        exact Bool.false_ne_true hfalse.symm
    · exfalso
      have hD_dvd : (D : ℤ) ∣ (b' : ℤ) ^ 2 - 4 * (-(aa : ℤ)) * (cc : ℤ) :=
        ⟨1, by linarith only [h4Z_shared]⟩
      exact obstructedAnyPrime_sound hDpos hp hnd hD_dvd hrep' hsq hobsp
  · simp only [↓reduceIte] at hrep'
    clear hchk hK hokNeg
    rcases Bool.or_eq_true_iff.mp hokPos with h12 | hobsp
    · rcases Bool.or_eq_true_iff.mp h12 with hprin | hobs8
      · simp only [Bool.and_eq_true, beq_iff_eq] at hprin
        obtain ⟨haa_eq, hb_eq'⟩ := hprin
        have hcc_eq : cc = n - 2 := by
          have : 4 * 1 * cc = n ^ 2 - 4 - (n - 2) ^ 2 := by rwa [haa_eq, hb_eq'] at h4ac
          rw [hsub_n2] at this
          omega
        clear hokPos h12 hN_mod hN_div hN_quot haa_lo haa_hi hsb hgcd h4ac h4Z_shared hle_b2_D
        subst haa_eq hb_eq' hcc_eq
        rcases hrep' with ⟨x, y, hxy⟩
        refine ⟨x - y, y, ?_⟩
        unfold Q at hxy
        have h2n : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [h2n] at hxy
        linear_combination hxy
      · exfalso
        have hfalse := obstructedMod8_sound hobs8 hrep'
        have htrue := realU8B_of_mem h8
        rw [htrue] at hfalse
        exact Bool.false_ne_true hfalse.symm
    · exfalso
      have hD_dvd : (D : ℤ) ∣ (b' : ℤ) ^ 2 - 4 * (aa : ℤ) * (-(cc : ℤ)) :=
        ⟨1, by linarith only [h4Z_shared]⟩
      exact obstructedAnyPrime_sound hDpos hp hnd hD_dvd hrep' hsq hobsp

private lemma realList_eq :
    realList1 ++ realList2 ++ realList3 ++ realList4 =
      [6,10,14,4,18,3,22,38,8,7,26,16,5,46,12,11,42,9,54,58,82,23,24,13,28,86,32,17,19,21,122,44,138,154,166,31,33,68,72,37,262,49,53,112,67,89,93,163] :=
  rfl

private lemma imagList_eq :
    imagList1 ++ imagList2 =
      [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365] :=
  rfl

end OEISA139490H4

theorem OMA.solution : OMA.R_oeis_a139490_R1.H4 := by
  dsimp only [OMA.R_oeis_a139490_R1.H4]
  constructor
  · intro n hn p hp hnd
    rw [← OEISA139490H4.realList_eq] at hn
    have hn3 : 3 ≤ n := of_decide_eq_true (List.all_eq_true.mp OEISA139490H4.realList_ge3 n hn)
    have hchk : OEISA139490H4.checkRealN n = true := by
      simp only [List.mem_append] at hn
      rcases hn with ((h1 | h2) | h3) | h4
      · exact List.all_eq_true.mp OEISA139490H4.realList1_ok n h1
      · exact List.all_eq_true.mp OEISA139490H4.realList2_ok n h2
      · exact List.all_eq_true.mp OEISA139490H4.realList3_ok n h3
      · exact List.all_eq_true.mp OEISA139490H4.realList4_ok n h4
    exact ⟨OEISA139490H4.repA_fwd hn3 hp hnd,
      fun h => OEISA139490H4.repA_of_checkRealN hn3 hchk hp hnd h.1 h.2⟩
  · intro m hm p hp hnd
    rw [← OEISA139490H4.imagList_eq] at hm
    have hmpos : 0 < m :=
      of_decide_eq_true (List.all_eq_true.mp OEISA139490H4.imagList_all_pos m hm)
    have hchk : OEISA139490H4.checkImagM m = true := by
      simp only [List.mem_append] at hm
      rcases hm with h1 | h2
      · exact List.all_eq_true.mp OEISA139490H4.imagList1_ok m h1
      · exact List.all_eq_true.mp OEISA139490H4.imagList2_ok m h2
    exact ⟨OEISA139490H4.repB_fwd hp hnd,
      fun h => OEISA139490H4.repB_of_checkImagM hmpos hchk hp hnd h.1 h.2⟩
