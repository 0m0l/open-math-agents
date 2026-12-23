import OMAReductions.R_oeis_a305058_R1

-- Step oeis-a305058.R1.H1: hypothesis H1 of reduction oeis-a305058.R1
-- Credit: @survexman

namespace OMA.A305H1

theorem cls (m : ℕ) (hm : m.totient % 4 = 2) :
    m = 4 ∨ ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (m = p^(a+1) ∨ m = 2*p^(a+1)) ∧
      m.totient = p^a*(p-1) := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨e, n, hn2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 2 (by norm_num)
  have hn0 : n ≠ 0 := by rintro rfl; simp at m0
  have cop : Nat.Coprime (2^e) n :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hn2)
  rw [Nat.totient_mul cop] at hm ⊢
  by_cases hn1 : n = 1
  · subst hn1
    left
    rcases e with _ | _ | _ | e
    · simp at hm
    · simp at hm
    · rfl
    · exfalso
      rw [Nat.totient_prime_pow_succ Nat.prime_two] at hm
      simp only [Nat.totient_one, mul_one, show 2 - 1 = 1 from rfl, pow_succ] at hm
      omega
  · right
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp2 : p ≠ 2 := by rintro rfl; exact hn2 hpn
    obtain ⟨f, r, hpr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.one_lt.ne'
    have f0 : f ≠ 0 := by
      rintro rfl
      simp at hpn
      exact hpr hpn
    have cop2 : Nat.Coprime (p^f) r :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpr)
    rw [Nat.totient_mul cop2] at hm ⊢
    obtain ⟨g, rfl⟩ : ∃ g, f = g+1 := ⟨f-1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp] at hm ⊢
    obtain ⟨x, hx⟩ := hp.even_sub_one hp2
    have r_le : r ≤ 2 := by
      by_contra h
      obtain ⟨y, hy⟩ := Nat.totient_even (not_le.mp h)
      rw [hx, hy] at hm
      have : (2^e).totient * (p^g*(x+x)*(y+y)) = 4 * ((2^e).totient * p^g*x*y) := by ring
      rw [this] at hm
      omega
    have r2 : r ≠ 2 := by
      rintro rfl
      exact hn2 (Dvd.intro_left _ rfl)
    have r1 : r = 1 := by
      have : r ≠ 0 := by rintro rfl; simp at hn0
      omega
    subst r1
    have e_le : e ≤ 1 := by
      by_contra h
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e-2, by omega⟩
      rw [Nat.totient_prime_pow_succ Nat.prime_two, hx] at hm
      have : 2 ^ (k+1) * (2-1) * (p ^ g * (x + x) * Nat.totient 1) = 4 * (2^k*p^g*x) := by
        simp; ring
      rw [this] at hm
      omega
    refine ⟨p, g, hp, hp2, ?_, ?_⟩
    · interval_cases e <;> simp
    · interval_cases e <;> simp

theorem uniq (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : p^(a+1)*(p-1) = q^(b+1)*(q-1)) : p = q ∧ a = b := by
  have key : ∀ p q a b : ℕ, p.Prime → q.Prime → p^(a+1)*(p-1) = q^(b+1)*(q-1) → p ≠ q →
      p < q := by
    intro p q a b hp hq h hne
    have hd : p ∣ q^(b+1)*(q-1) := h ▸ Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h1)) hne
    · have := Nat.le_of_dvd (by have := hq.two_le; omega) h1
      omega
  by_cases hne : p = q
  · subst hne
    refine ⟨rfl, ?_⟩
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have := Nat.eq_of_mul_eq_mul_right hp1 h
    have := Nat.pow_right_injective hp.two_le this
    omega
  · exact absurd (key q p b a hq hp h.symm (Ne.symm hne)) (by have := key p q a b hp hq h hne; omega)

theorem fiber_sub (t : ℕ) (ht : t % 4 = 2) (t2 : t ≠ 2) (m : ℕ) (hm : m.totient = t) :
    m = t + 1 ∨ m = 2 * (t + 1) ∨ ∃ p a, p.Prime ∧ p ≠ 2 ∧ p^(a+1)*(p-1) = t ∧
      (m = p^(a+2) ∨ m = 2*p^(a+2)) := by
  rcases cls m (hm ▸ ht) with rfl | ⟨p, a, hp, hp2, hmm, hphi⟩
  · exact absurd (by rw [← hm]; decide) t2
  · rcases a with _ | a
    · simp at hphi
      have : p = t + 1 := by have := hp.two_le; omega
      subst this
      rcases hmm with h | h <;> simp_all
    · right; right
      exact ⟨p, a, hp, hp2, by rw [← hm, hphi], by simpa using hmm⟩

end OMA.A305H1

theorem OMA.solution : OMA.R_oeis_a305058_R1.H1 := by
  unfold OMA.R_oeis_a305058_R1.H1
  intro t ht h4
  obtain ⟨tpos, hcard⟩ := ht
  have tmem : t ∈ t.divisors := Nat.mem_divisors_self t tpos.ne'
  rcases Nat.even_or_odd t with he | ho
  · have t42 : t % 4 = 2 := by obtain ⟨k, hk⟩ := he; omega
    by_cases t2 : t = 2
    · subst t2
      exfalso
      have hS : {m : ℕ | 0 < m ∧ m.totient = 2} = (({3, 4, 6} : Finset ℕ) : Set ℕ) := by
        ext m
        simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, hm⟩
          rcases OMA.A305H1.cls m (by omega) with h | ⟨p, a, hp, hp2, hmm, hphi⟩
          · right; left; exact h
          · rw [hm] at hphi
            have hp3 : 3 ≤ p := by have := hp.two_le; omega
            have hd : p - 1 ∣ 2 := Dvd.intro_left _ hphi.symm
            have := Nat.le_of_dvd (by norm_num) hd
            have p3 : p = 3 := by omega
            subst p3
            have : 3^a = 1 := by omega
            have a0 : a = 0 := by
              rcases a with _ | a
              · rfl
              · rw [pow_succ] at this; omega
            subst a0
            rcases hmm with h | h <;> simp [h]
        · rintro (rfl | rfl | rfl) <;> decide
      rw [hS, Set.ncard_coe_finset] at hcard
      revert hcard
      decide
    by_cases t6 : t = 6
    · exact t6
    exfalso
    have t6' : 6 ≤ t := by omega
    by_cases hex : ∃ p a, p.Prime ∧ p ≠ 2 ∧ p^(a+1)*(p-1) = t
    · obtain ⟨p0, a0, hp0, hp02, hpt⟩ := hex
      have hsub : {m : ℕ | 0 < m ∧ m.totient = t} ⊆
          (({t+1, 2*(t+1), p0^(a0+2), 2*p0^(a0+2)} : Finset ℕ) : Set ℕ) := by
        intro m ⟨_, hm⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases OMA.A305H1.fiber_sub t t42 t2 m hm with h | h | ⟨p, a, hp, hp2, hpt', hmm⟩
        · left; exact h
        · right; left; exact h
        · obtain ⟨rfl, rfl⟩ := OMA.A305H1.uniq p p0 a a0 hp hp0 (hpt'.trans hpt.symm)
          rcases hmm with h | h
          · right; right; left; exact h
          · right; right; right; exact h
      have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at hle
      have h4' := hle.trans Finset.card_le_four
      have hp3 : 3 ≤ p0 := by have := hp0.two_le; omega
      have hpdvd : p0 ∣ t := hpt ▸ Dvd.dvd.mul_right (dvd_pow_self p0 (by omega)) _
      have h2pdvd : 2 * p0 ∣ t := by
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · exact (Nat.coprime_primes Nat.prime_two hp0).2 (Ne.symm hp02)
        · exact even_iff_two_dvd.1 he
        · exact hpdvd
      have hne : t ≠ 2 * p0 := by
        intro h
        apply t6
        have h' : p0 * (p0^a0*(p0-1)) = p0 * 2 := by rw [← mul_assoc, ← pow_succ']; omega
        have h'' := Nat.eq_of_mul_eq_mul_left (by omega) h'
        have hd : p0 - 1 ∣ 2 := Dvd.intro_left _ h''
        have := Nat.le_of_dvd (by norm_num) hd
        have p3 : p0 = 3 := by omega
        omega
      have hlt : 2 * p0 < t := lt_of_le_of_ne (Nat.le_of_dvd tpos h2pdvd) (Ne.symm hne)
      have hsub2 : ({1, 2, p0, 2*p0, t} : Finset ℕ) ⊆ t.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_divisors]
        refine ⟨?_, tpos.ne'⟩
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact even_iff_two_dvd.1 he
        · exact hpdvd
        · exact h2pdvd
        · exact dvd_rfl
      have h5 : ({1, 2, p0, 2*p0, t} : Finset ℕ).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
        rfl
      have := Finset.card_le_card hsub2
      omega
    · have hsub : {m : ℕ | 0 < m ∧ m.totient = t} ⊆ (({t+1, 2*(t+1)} : Finset ℕ) : Set ℕ) := by
        intro m ⟨_, hm⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases OMA.A305H1.fiber_sub t t42 t2 m hm with h | h | ⟨p, a, hp, hp2, hpt', hmm⟩
        · left; exact h
        · right; exact h
        · exact absurd ⟨p, a, hp, hp2, hpt'⟩ hex
      have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at hle
      have h2 := hle.trans (Finset.card_le_two)
      have hsub2 : ({1, 2, t} : Finset ℕ) ⊆ t.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_divisors]
        refine ⟨?_, tpos.ne'⟩
        rcases hx with rfl | rfl | rfl
        · exact one_dvd _
        · exact even_iff_two_dvd.1 he
        · exact dvd_rfl
      have h3 : ({1, 2, t} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
        rfl
      have := Finset.card_le_card hsub2
      omega
  · exfalso
    by_cases t1 : t = 1
    · subst t1
      have hS : {m : ℕ | 0 < m ∧ m.totient = 1} = (({1, 2} : Finset ℕ) : Set ℕ) := by
        ext m
        simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Nat.totient_eq_one_iff]
        omega
      rw [hS, Set.ncard_coe_finset] at hcard
      revert hcard
      decide
    · have hS : {m : ℕ | 0 < m ∧ m.totient = t} = ∅ := by
        ext m
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hm
        by_cases h : 2 < m
        · have := Nat.totient_even h
          rw [hm] at this
          exact (Nat.not_even_iff_odd.2 ho) this
        · interval_cases m <;> simp at hm <;> omega
      rw [hS, Set.ncard_empty, Finset.card_eq_zero] at hcard
      rw [hcard] at tmem
      simp at tmem
