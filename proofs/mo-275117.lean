import OMAStatements.S_mo_275117

namespace OMA.S_mo_275117_Proof

private lemma zpow_mod {M d : ℕ} {x : ZMod M} (hd : x ^ d = 1) (e : ℕ) :
    x ^ e = x ^ (e % d) := by
  conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hd, one_pow, one_mul]

private lemma mod_of_zmod {p M r : ℕ} [NeZero M] (hr : r < M) (h : (p : ZMod M) = r) : p % M = r := by
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using congrArg ZMod.val h

private lemma totient_ne_68 (m : ℕ) : m.totient ≠ 68 := by
  intro hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h17 : 17 ∣ m.totient := ⟨4, hm⟩
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod,
    (by decide : Nat.Prime 17).prime.dvd_finsetProd_iff] at h17
  obtain ⟨p, hpS, h17p⟩ := h17
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hpS)
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Nat.support_factorization m ▸ hpS)
  rcases (by decide : Nat.Prime 17).dvd_mul.mp h17p with hpow | hsub
  · have hp17 : p = 17 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
      ((by decide : Nat.Prime 17).dvd_of_dvd_pow hpow)).symm
    subst hp17
    have hk2 : 2 ≤ m.factorization 17 := by
      by_contra h
      have h0 : m.factorization 17 - 1 = 0 := by omega
      rw [h0, pow_zero] at hpow; omega
    have hsq : (17 ^ 2).totient ∣ m.totient :=
      Nat.totient_dvd_of_dvd ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm0).mpr hk2)
    rw [Nat.totient_prime_pow (by decide) (by decide : 0 < 2), hm] at hsq
    norm_num at hsq
  · have hdvd : p - 1 ∣ 68 := by
      rw [← hm, ← Nat.totient_prime hp]; exact Nat.totient_dvd_of_dvd hpm
    obtain ⟨t, ht⟩ := hsub
    have ht4 : t ∣ 4 := (mul_dvd_mul_iff_left (by decide : 17 ≠ 0)).mp (by simpa [ht] using hdvd)
    have htle : t ≤ 4 := Nat.le_of_dvd (by decide) ht4
    have hp2 : 2 ≤ p := hp.two_le
    have hpc : p = 18 ∨ p = 35 ∨ p = 52 ∨ p = 69 := by omega
    rcases hpc with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

private lemma totient_mod4_eq_two {m : ℕ} (hmod : m.totient % 4 = 2) (hgt : 2 < m.totient) :
    ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ m.totient = p ^ e * (p - 1) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmod
  set S := m.primeFactors.erase 2
  have h2S : 2 ^ S.card ∣ ∏ p ∈ S, p ^ (m.factorization p - 1) * (p - 1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpm : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have hodd : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hpm).eq_two_or_odd.resolve_left
      (Finset.ne_of_mem_erase hp)
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p - 1) _
  have hfac : m.totient = (if 2 ∈ m.primeFactors then 2 ^ (m.factorization 2 - 1) else 1) *
      ∏ p ∈ S, p ^ (m.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
    by_cases h2 : 2 ∈ m.primeFactors
    · rw [if_pos h2, ← Finset.mul_prod_erase _ _ h2]; simp [S]
    · rw [if_neg h2, one_mul, show S = m.primeFactors from Finset.erase_eq_of_notMem h2]
  have hcard : S.card = 1 := by
    have hle : S.card ≤ 1 := by
      by_contra h
      have h4 : 4 ∣ m.totient := by
        rw [hfac]
        exact dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ S.card)) h2S) _
      omega
    have hne : S.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, mul_one] at hfac
      split_ifs at hfac with h2
      · have : m.factorization 2 - 1 < 2 := by
          by_contra hg
          have : 4 ∣ m.totient := hfac ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ m.factorization 2 - 1)
          omega
        interval_cases (m.factorization 2 - 1) <;> simp_all
      · omega
    omega
  obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ S := hpS ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp_mem
  have h2fac : (if 2 ∈ m.primeFactors then 2 ^ (m.factorization 2 - 1) else 1) = 1 := by
    split_ifs with h2
    · have : m.factorization 2 - 1 = 0 := by
        by_contra hne
        have h4 : 4 ∣ m.totient := by
          rw [hfac, if_pos h2]
          exact Nat.mul_dvd_mul (dvd_pow_self 2 hne) (by simpa [hcard] using h2S)
        omega
      simp [this]
    · rfl
  refine ⟨p, m.factorization p - 1, hp, hp2, ?_⟩
  rw [hfac, h2fac, one_mul, hpS, Finset.prod_singleton]

private lemma zmod_checks :
    (∀ (x : ZMod 5) (r : Fin 4), r.1 % 2 = 1 → x ≠ 0 → x ^ r.1 * (x - 1) + 2 = 0 → x = 2) ∧
    (∀ x : ZMod 8, x.val % 4 = 3 → x * (x - 1) + 2 = 0 → x = 3) ∧
    (∀ (x : ZMod 9) (r : Fin 6), x.val % 3 = 2 → r.1 % 2 = 1 → x ^ r.1 * (x - 1) + 2 = 7 → r.1 % 3 ≠ 1) ∧
    (∀ (y : ZMod 7) (r : Fin 3), y ≠ 0 → r.1 ≠ 1 → (y * y) ^ r.1 * (y * y - 1) + 2 ≠ 0) ∧
    (∀ y : ZMod 5, y * y ≠ 2) ∧
    (∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1) ∧
    (∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1) ∧
    (∀ x : ZMod 9, x.val % 3 = 2 → x ^ 6 = 1) ∧
    (∀ y : ZMod 7, y ≠ 0 → (y * y) ^ 3 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma main_proof : ∀ l m : ℕ, Nat.totient m ≠ 7 * 10 ^ (l + 1) - 2 := by
  intro l m hm
  rcases l with _ | l
  · exact totient_ne_68 m (by simpa using hm)
  have hm0 : m.totient = 7 * 10 ^ (l + 2) - 2 := by simpa [Nat.add_assoc] using hm
  have h10 : 100 ≤ 10 ^ (l + 2) := le_trans (by norm_num : 100 ≤ 10 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm' : m.totient + 2 = 7 * 10 ^ (l + 2) := by omega
  obtain ⟨k4, hk4⟩ : 4 ∣ 7 * 10 ^ (l + 2) := dvd_mul_of_dvd_right
    (dvd_trans (by decide : 4 ∣ 10 ^ 2) (Nat.pow_dvd_pow 10 (by omega))) 7
  obtain ⟨p, e, hp, hp2, hpe⟩ := totient_mod4_eq_two (m := m) (by omega) (by omega)
  have heq : p ^ e * (p - 1) + 2 = 7 * 10 ^ (l + 2) := hpe ▸ hm'
  have hcast (M : ℕ) : (p : ZMod M) ^ e * ((p : ZMod M) - 1) + 2 = 7 * (10 : ZMod M) ^ (l + 2) := by
    simpa [Nat.cast_sub hp.one_le] using congrArg (Nat.cast (R := ZMod M)) heq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp4 : p % 4 = 3 := by
    have h4' := hcast 4
    have hz : (10 : ZMod 4) ^ (l + 2) = 0 := by
      rw [show l + 2 = 2 + l by omega, pow_add]; simp [show (10 : ZMod 4) ^ 2 = 0 by decide]
    rw [hz, mul_zero] at h4'
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h1 | h3
    · have : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h1]; rfl
      rw [this] at h4'; simp at h4'; exact absurd h4' (by decide)
    · exact h3
  have hp3_he : p % 3 = 2 ∧ e % 2 = 1 := by
    have h3 := hcast 3
    rw [show (10 : ZMod 3) = 1 by decide, one_pow, mul_one] at h3
    have hx : (p : ZMod 3) = 2 := by
      have hlt : p % 3 < 3 := Nat.mod_lt p (by decide)
      rw [← ZMod.natCast_mod p 3] at h3 ⊢
      interval_cases hpm3 : p % 3
      · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
          (Nat.dvd_of_mod_eq_zero hpm3)).symm
        have hene : e ≠ 0 := by rintro rfl; subst hp3; omega
        simp [zero_pow hene] at h3; exact absurd h3 (by decide)
      · simp at h3; exact absurd h3 (by decide)
      · rfl
    rw [hx, zpow_mod (by decide : (2 : ZMod 3) ^ 2 = 1) e] at h3
    have he2 : e % 2 = 1 := by
      have : e % 2 < 2 := Nat.mod_lt e (by decide)
      interval_cases e % 2
      · exact absurd h3 (by decide)
      · rfl
    exact ⟨mod_of_zmod (by decide) hx, he2⟩
  have hp5 : (p : ZMod 5) = 2 := by
    have h5 := hcast 5
    rw [show (10 : ZMod 5) = 0 by decide, zero_pow (by omega), mul_zero] at h5
    have hne : (p : ZMod 5) ≠ 0 := by intro h0; rw [h0, zero_pow (by omega), zero_mul] at h5; exact absurd h5 (by decide)
    rw [zpow_mod (zmod_checks.2.2.2.2.2.1 _ hne) e] at h5
    exact zmod_checks.1 _ ⟨e % 4, Nat.mod_lt _ (by decide)⟩ (show (e % 4) % 2 = 1 by omega) hne h5
  have hp5m : p % 5 = 2 := mod_of_zmod (by decide) hp5
  rcases l with _ | l
  · have h47 : 47 ≤ p := by omega
    have hpe1 : p ≤ p ^ e := le_trans (pow_one p).symm.le (Nat.pow_le_pow_right hp.pos (by omega))
    have : 47 * 46 ≤ p ^ e * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have heq' : p ^ e * (p - 1) + 2 = 7 * 10 ^ (l + 3) := by simpa [Nat.add_assoc] using heq
  have hcast' (M : ℕ) : (p : ZMod M) ^ e * ((p : ZMod M) - 1) + 2 = 7 * (10 : ZMod M) ^ (l + 3) := by
    simpa [Nat.cast_sub hp.one_le] using congrArg (Nat.cast (R := ZMod M)) heq'
  have hp8 : p % 8 = 3 := by
    have h8 := hcast' 8
    have hz : (10 : ZMod 8) ^ (l + 3) = 0 := by
      rw [show l + 3 = 3 + l by omega, pow_add]; simp [show (10 : ZMod 8) ^ 3 = 0 by decide]
    rw [hz, mul_zero, zpow_mod (zmod_checks.2.2.2.2.2.2.1 _ (by simp [ZMod.val_natCast]; omega)) e,
      hp3_he.2, pow_one] at h8
    have hx := zmod_checks.2.1 _ (by simp [ZMod.val_natCast]; omega) h8
    exact mod_of_zmod (by decide) hx
  have he3 : e % 3 ≠ 1 := by
    have h9 := hcast' 9
    rw [show (10 : ZMod 9) = 1 by decide, one_pow, mul_one] at h9
    have hx3 : (p : ZMod 9).val % 3 = 2 := by simp [ZMod.val_natCast]; omega
    rw [zpow_mod (zmod_checks.2.2.2.2.2.2.2.1 _ hx3) e] at h9
    have h6 := zmod_checks.2.2.1 _ ⟨e % 6, Nat.mod_lt _ (by decide)⟩ hx3
      (show (e % 6) % 2 = 1 by omega) h9
    change (e % 6) % 3 ≠ 1 at h6
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hleg2 : legendreSym p 2 = -1 := by
    rw [legendreSym.eq_neg_one_iff p]; norm_cast; rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have hleg5 : legendreSym p 5 = -1 := by
    change legendreSym p (5 : ℕ) = -1
    rw [legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2,
      legendreSym.mod 5 (p : ℤ), show (p : ℤ) % (5 : ℕ) = 2 by exact_mod_cast hp5m,
      legendreSym.eq_neg_one_iff 5]
    rintro ⟨y, hy⟩; exact zmod_checks.2.2.2.2.1 y hy.symm
  have hleg7p : legendreSym 7 p = 1 := by
    have hcp : ((7 * (10 : ℤ) ^ (l + 3) : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) := by
      have := hcast' p
      rw [CharP.cast_eq_zero (ZMod p) p, zero_pow (by omega), zero_mul, zero_add] at this
      push_cast; exact this.symm
    have hleg_eq : legendreSym p (7 * (10 : ℤ) ^ (l + 3)) = legendreSym p 2 := by
      simp only [legendreSym, hcp]
    have hleg10 : legendreSym p (10 : ℤ) = 1 := by
      rw [show (10 : ℤ) = 2 * 5 by norm_num, legendreSym.mul, hleg2, hleg5]; norm_num
    have hleg7 : legendreSym p 7 = -1 := by
      rw [legendreSym.mul, show legendreSym p ((10 : ℤ) ^ (l + 3)) = (legendreSym p 10) ^ (l + 3)
        from map_pow (legendreSym.hom p) 10 (l + 3), hleg10, one_pow, mul_one, hleg2] at hleg_eq
      exact hleg_eq
    rw [legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 7) hp4 (by decide)]
    change -legendreSym p 7 = 1; rw [hleg7]; norm_num
  have hp7_ne : (p : ZMod 7) ≠ 0 := by
    intro h0; rw [legendreSym, show ((p : ℤ) : ZMod 7) = 0 by exact_mod_cast h0] at hleg7p; simp at hleg7p
  obtain ⟨y7, hy7⟩ : IsSquare (p : ZMod 7) := by
    have := (legendreSym.eq_one_iff 7 (by exact_mod_cast hp7_ne : ((p : ℤ) : ZMod 7) ≠ 0)).mp hleg7p
    exact_mod_cast this
  have hy7_ne : y7 ≠ 0 := fun h0 => hp7_ne (by simp [hy7, h0])
  have h7 := hcast' 7
  rw [show (7 : ZMod 7) = 0 from ZMod.natCast_self 7, zero_mul, hy7,
    zpow_mod (zmod_checks.2.2.2.2.2.2.2.2 y7 hy7_ne) e] at h7
  exact zmod_checks.2.2.2.1 y7 ⟨e % 3, Nat.mod_lt _ (by decide)⟩ hy7_ne he3 h7

end OMA.S_mo_275117_Proof

theorem OMA.solution : type_of% @OMA.S_mo_275117.main :=
  OMA.S_mo_275117_Proof.main_proof
