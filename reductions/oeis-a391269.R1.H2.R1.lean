import OMAReductions.R_oeis_a391269_R1

-- Credit: @minimumnz
namespace OMA.R_oeis_a391269_R1_H2_R1

open OMA.S_oeis_a391269

/-- Four consecutive primes in the chain p, 2p+1, 4p+3, 8p+7.
It suffices for the last prime to return to or below the first. -/
def H1 : Prop := ∀ p : ℕ, 3 < p → p.Prime → (2*p+1).Prime → (4*p+3).Prime →
    (8*p+7).Prime → ∃ j : ℕ, g^[j] (8*p+7) ≤ p

/-- Two consecutive exact splittings with small cofactors, first 5 and then 3.
Only the surviving prime r needs to return to or below p. -/
def H2 : Prop := ∀ p q r : ℕ, 3 < p → p.Prime → (2*p+1).Prime → (4*p+3).Prime →
    q.Prime → r.Prime → 8*p+7 = 5*q → 2*q+1 = 3*r → ∃ j : ℕ, g^[j] r ≤ p

lemma factor_spec {m : ℕ} (hm : 1 < m) : (gpf m).Prime ∧ gpf m ∣ m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hs := Finset.sup_mem_of_nonempty (f := id) (s := m.primeFactors) ⟨p,hmem⟩
  obtain ⟨r,hr,he⟩ := hs
  change r = gpf m at he
  subst r
  exact ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩

lemma at_prime {m : ℕ} (hm : m.Prime) : gpf m = m := by
  simp [gpf, hm.primeFactors]

lemma return_le {p : ℕ} (hp : p.Prime) (hl : 3 < p) (first : H1) (split : H2) :
    ∃ k : ℕ, 0 < k ∧ g^[k] p ≤ p := by
  have hs := factor_spec (m := 2*p+1) (by omega)
  obtain ⟨d,hd⟩ := hs.2
  by_cases h : (2*p+1).Prime
  · have e1 : g p = 2*p+1 := at_prime h
    have e2a : g^[2] p = gpf (4*p+3) := by
      change g (g p) = _
      rw [e1]; unfold g; congr 1; ring
    have hs2 := factor_spec (m := 4*p+3) (by omega)
    obtain ⟨b,hb⟩ := hs2.2
    by_cases h2 : (4*p+3).Prime
    · have e2 := e2a.trans (at_prime h2)
      have e3 : g^[3] p = gpf (8*p+7) := by
        change g (g^[2] p) = _
        rw [e2]; unfold g; congr 1; ring
      have lift (j : ℕ) (hret : g^[j] (gpf (8*p+7)) ≤ p) :
          ∃ k : ℕ, 0 < k ∧ g^[k] p ≤ p := by
        exact ⟨j+3, by omega, by rwa [Function.iterate_add_apply, e3]⟩
      by_cases h3 : (8*p+7).Prime
      · obtain ⟨j,hj⟩ := first p hl hp h h2 h3
        exact lift j (by rwa [at_prime h3])
      · obtain ⟨hq, c, hc⟩ := factor_spec (m := 8*p+7) (by omega)
        have nc7 : c ≠ 7 := by
          rintro rfl
          have dv : 7 ∣ p := by omega
          rcases (Nat.dvd_prime hp).mp dv with he | he
          · omega
          · have : p = 7 := by omega
            subst p
            exact (by decide : ¬ Nat.Prime 15) h
        by_cases small : c = 5
        · subst c
          let q := gpf (8*p+7)
          change 8*p+7 = q*5 at hc
          have hmod : p % 3 = 2 := by
            by_contra hbad
            have alt : 3 ∣ p ∨ 3 ∣ 2*p+1 := by omega
            rcases alt with dv | dv
            · rcases (Nat.dvd_prime hp).mp dv with he | he <;> omega
            · rcases (Nat.dvd_prime h).mp dv with he | he <;> omega
          have three : 3 ∣ 2*q+1 := by omega
          obtain ⟨hr, d', hd'⟩ := factor_spec (m := 2*q+1) (by omega)
          have step (j : ℕ) (hj : g^[j] (g q) ≤ p) :
              ∃ k : ℕ, 0 < k ∧ g^[k] p ≤ p := by
            exact lift (j+1) (by rwa [Function.iterate_succ_apply])
          by_cases exactThree : d' = 3
          · subst d'
            obtain ⟨j,hj⟩ := split p q _ hl hp h h2 hq hr (by omega) (by omega)
            exact step j hj
          · have ge : 4 ≤ d' := by
              by_contra! hlt
              interval_cases d' <;> first | omega | skip
              have hh : (2*q+1).Prime := by
                simp only [Nat.mul_one] at hd'
                rw [hd']
                exact hr
              rcases (Nat.dvd_prime hh).mp three with he | he <;> omega
            exact step 0 (by
              change gpf (2*q+1) ≤ p
              nlinarith [Nat.mul_le_mul_left (gpf (2*q+1)) ge])
        · have nc1 : c ≠ 1 := by rintro rfl; simp at hc; exact h3 (hc ▸ hq)
          have nc3 : c ≠ 3 := by
            rintro rfl
            have dv : 3 ∣ 2*p+1 := by omega
            rcases (Nat.dvd_prime h).mp dv with he | he <;> omega
          have hlarge : 8 ≤ c := by
            by_contra! hlt
            interval_cases c <;> omega
          exact lift 0 (by
            change gpf (8*p+7) ≤ p
            nlinarith [Nat.mul_le_mul_left (gpf (8*p+7)) hlarge])
    · have nb1 : b ≠ 1 := by rintro rfl; simp at hb; exact h2 (hb ▸ hs2.1)
      have nb3 : b ≠ 3 := by
        rintro rfl
        have dv : 3 ∣ p := by omega
        rcases (Nat.dvd_prime hp).mp dv with he | he <;> omega
      have hlarge : 4 ≤ b := by
        by_contra! hlt
        interval_cases b <;> omega
      exact ⟨2, by decide, by rw [e2a]; nlinarith [Nat.mul_le_mul_left (gpf (4*p+3)) hlarge]⟩
  · have nd1 : d ≠ 1 := by rintro rfl; simp at hd; exact h (hd ▸ hs.1)
    have hlarge : 2 ≤ d := by
      by_contra! hlt
      interval_cases d <;> omega
    exact ⟨1, by decide, by
      change gpf (2*p+1) ≤ p
      nlinarith [Nat.mul_le_mul_left (gpf (2*p+1)) hlarge]⟩

lemma prime_iter (n : ℕ) (hn : n.Prime) (j : ℕ) : (g^[j] n).Prime := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (factor_spec (m := 2 * g^[j] n + 1) (by have := ih.pos; omega)).1

lemma small_values : g 2 = 5 ∧ g 3 = 7 ∧ g 7 = 5 ∧ g 5 = 11 ∧ g 11 = 23 ∧ g 23 = 47 ∧ g 47 = 19 ∧ g 19 = 13 ∧ g 13 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact at_prime (by decide : Nat.Prime 5)
  · exact at_prime (by decide : Nat.Prime 7)
  · change gpf (3*5) = 5
    unfold gpf
    rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  · exact at_prime (by decide : Nat.Prime 11)
  · exact at_prime (by decide : Nat.Prime 23)
  · exact at_prime (by decide : Nat.Prime 47)
  · change gpf (5*19) = 19
    unfold gpf
    rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 19).primeFactors]
    decide
  · change gpf (3*13) = 13
    unfold gpf
    rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 13).primeFactors]
    decide
  · change gpf (3^3) = 3
    unfold gpf
    rw [Nat.primeFactors_prime_pow (by decide : (3 : ℕ) ≠ 0) Nat.prime_three]
    decide

lemma periodic_prime (first : H1) (split : H2) (p : ℕ) (hp : p.Prime) :
    ∃ j k : ℕ, 0 < k ∧ 0 < g^[j] p ∧ g^[k] (g^[j] p) = g^[j] p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hl : 3 < p
    · obtain ⟨k,hk,hret⟩ := return_le hp hl first split
      rcases hret.lt_or_eq with lt | eq
      · obtain ⟨j,t,ht,hpos,he⟩ := ih _ lt (prime_iter _ hp k)
        exact ⟨j+k,t,ht,by rwa [Function.iterate_add_apply],by rwa [Function.iterate_add_apply g j k]⟩
      · exact ⟨0,k,hk,hp.pos,eq⟩
    · have hp2 := hp.two_le
      have cases : p = 2 ∨ p = 3 := by omega
      obtain ⟨e2,e3,e7,e5,e11,e23,e47,e19,e13⟩ := small_values
      rcases cases with rfl | rfl
      · refine ⟨1,8,by decide,?_,?_⟩ <;> norm_num [Function.iterate_succ_apply, e2,e3,e7,e5,e11,e23,e47,e19,e13]
      · exact ⟨0,8,by decide,by decide,by norm_num [Function.iterate_succ_apply, e3,e7,e5,e11,e23,e47,e19,e13]⟩

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1.H2 := by
  intro first split n hn
  have hp : (g n).Prime := (factor_spec (m := 2*n+1) (by omega)).1
  obtain ⟨j,k,hk,hpos,he⟩ := periodic_prime first split _ hp
  exact ⟨j+1,k,hk,by rwa [Function.iterate_succ_apply],by rwa [Function.iterate_succ_apply g j]⟩

end OMA.R_oeis_a391269_R1_H2_R1
