import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R2

/-!
The prime set is recovered as the closure under odd prime divisors of `1 + p`
outside the fixed odd part. To bound the exponent, it suffices to bound the
closure primes dividing `1 + 2 ^ a`.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1

noncomputable section

def H1 : Prop := by
  classical
  exact
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ B : ℕ, ∀ a : ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        let R := (Finset.Icc 3 u).filter fun p =>
          ∀ T : Set ℕ,
            (∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ u → q ∈ T) →
            (∀ r ∈ T, ∀ q : ℕ,
              q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ 1 + r → q ∈ T) →
            p ∈ T
        let v := u * ∏ p ∈ R, (1 + p)
        5 ≤ a → a % 2 = 0 → 4 ≤ R.card →
        (∀ q : ℕ, q.Prime → q ≠ 2 →
          v.factorization q = c.factorization q + (if q ∈ R then 1 else 0)) →
        v.factorization 2 = a + 1 →
        ∀ p ∈ R, p ∣ 1 + 2 ^ a → p ≤ B

def H2 : Prop := by
  classical
  exact
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ B : ℕ, ∀ a : ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        let R := (Finset.Icc 3 u).filter fun p =>
          ∀ T : Set ℕ,
            (∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ u → q ∈ T) →
            (∀ r ∈ T, ∀ q : ℕ,
              q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ 1 + r → q ∈ T) →
            p ∈ T
        let v := u * ∏ p ∈ R, (1 + p)
        5 ≤ a → a % 2 = 1 → 4 ≤ R.card →
        (∀ q : ℕ, q.Prime → q ≠ 2 →
          v.factorization q = c.factorization q + (if q ∈ R then 1 else 0)) →
        v.factorization 2 = a + 1 →
        ∀ p ∈ R, p ∣ 1 + 2 ^ a → p ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  intro hEven hOdd
  unfold H1 at hEven
  unfold H2 at hOdd
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R2.H2
  intro c hc hcf
  obtain ⟨Be, he⟩ := hEven c hc hcf
  obtain ⟨Bo, ho⟩ := hOdd c hc hcf
  let F := (Finset.Icc 3 (max Be Bo)).filter Nat.Prime
  refine ⟨c * (∏ p ∈ F, p), ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hS heq
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let R := (Finset.Icc 3 u).filter fun p =>
    ∀ T : Set ℕ,
      (∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ u → q ∈ T) →
      (∀ r ∈ T, ∀ q : ℕ,
        q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ 1 + r → q ∈ T) →
      p ∈ T
  change S ⊆ Finset.Icc 3 u at hI
  change (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) at hS
  change u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) at heq

  have prime_dvd_prod (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (E : Finset ℕ) :
      p ∣ (∏ r ∈ E, f r) ↔ ∃ r ∈ E, p ∣ f r := by
    induction E using Finset.induction_on with
    | empty => simp [Nat.dvd_one, hp.ne_one]
    | @insert r E hr ih =>
      rw [Finset.prod_insert hr, hp.dvd_mul, ih]
      constructor
      · rintro (hd | ⟨q, hq, hd⟩)
        · exact ⟨r, Finset.mem_insert_self _ _, hd⟩
        · exact ⟨q, Finset.mem_insert_of_mem hq, hd⟩
      · rintro ⟨q, hq, hd⟩
        rcases Finset.mem_insert.mp hq with h | h
        · subst q
          exact Or.inl hd
        · exact Or.inr ⟨q, h, hd⟩

  have not_dvd_two (p : ℕ) (hp : 3 ≤ p) : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

  have forced (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hpb : ¬ p ∣ b)
      (hd : p ∣ u * (∏ r ∈ S, (1 + r))) : p ∈ S := by
    rw [heq] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h2 | hb
      · exact (not_dvd_two p hp3 h2).elim
      · exact (hpb hb).elim
    · obtain ⟨r, hr, hpr⟩ := (prime_dvd_prod p hp (fun x => x) S).mp h
      rcases (Nat.dvd_prime (hS r hr).1).mp hpr with h1 | hequal
      · exact (hp.ne_one h1).elim
      · subst p
        exact hr

  have source (p : ℕ) (hp : p ∈ S) :
      p ∣ u ∨ ∃ r ∈ S, p ∣ 1 + r := by
    have hpp := (hS p hp).1
    have hd : p ∣ (∏ r ∈ S, r) :=
      (prime_dvd_prod p hpp (fun x => x) S).mpr ⟨p, hp, dvd_refl p⟩
    have h : p ∣ (2 * b) * (∏ r ∈ S, r) :=
      hpp.dvd_mul.mpr (Or.inr hd)
    rw [← heq] at h
    rcases hpp.dvd_mul.mp h with hu | hprod
    · exact Or.inl hu
    · exact Or.inr ((prime_dvd_prod p hpp (fun x => 1 + x) S).mp hprod)

  have smaller (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
      (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hd : p ∣ 1 + r) : p < r := by
    have hnd : ¬ 2 ∣ r := by
      intro h
      rcases (Nat.dvd_prime hr).mp h with h' | h' <;> omega
    have hmod : r % 2 = 1 := by
      by_contra h
      exact hnd ⟨r / 2, by omega⟩
    have hhalf : 1 + r = 2 * ((1 + r) / 2) := by omega
    rw [hhalf] at hd
    have hdiv := (hp.dvd_mul.mp hd).resolve_left (not_dvd_two p hp3)
    have hle := Nat.le_of_dvd (by omega : 0 < (1 + r) / 2) hdiv
    omega

  have least (T : Set ℕ)
      (hroot : ∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ u → q ∈ T)
      (hstep : ∀ r ∈ T, ∀ q : ℕ,
        q.Prime → 3 ≤ q → ¬ q ∣ b → q ∣ 1 + r → q ∈ T) :
      ∀ p ∈ S, p ∈ T := by
    have descend (n : ℕ) : ∀ p ∈ S, u - p < n → p ∈ T := by
      induction n with
      | zero =>
        intro p hp hn
        omega
      | succ n ih =>
        intro p hp hn
        obtain ⟨hpp, hpb⟩ := hS p hp
        have hp3 := (Finset.mem_Icc.mp (hI hp)).1
        rcases source p hp with hu | ⟨r, hr, hpr⟩
        · exact hroot p hpp hp3 hpb hu
        · obtain ⟨hr3, hru⟩ := Finset.mem_Icc.mp (hI hr)
          have hlt := smaller p r hpp (hS r hr).1 hp3 hr3 hpr
          have hrn : u - r < n := by omega
          exact hstep r (ih r hr hrn) p hpp hp3 hpb hpr
    intro p hp
    exact descend (u - p + 1) p hp (by omega)

  have hR : R = S := by
    ext p
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨_, hclosed⟩
      refine hclosed (↑S : Set ℕ) ?_ ?_
      · intro q hq hq3 hqb hqu
        exact forced q hq hq3 hqb (hq.dvd_mul.mpr (Or.inl hqu))
      · intro r hr q hq hq3 hqb hqr
        change r ∈ S at hr
        have hd := (prime_dvd_prod q hq (fun x => 1 + x) S).mpr ⟨r, hr, hqr⟩
        exact forced q hq hq3 hqb (hq.dvd_mul.mpr (Or.inr hd))
    · intro hp
      refine ⟨hI hp, ?_⟩
      intro T hroot hstep
      exact least T hroot hstep p hp

  have prime_factorization (p : ℕ) (hp : p.Prime) :
      p.factorization = Finsupp.single p 1 := by
    first
    | exact hp.factorization
    | exact?

  have factorization_prod_primes (E : Finset ℕ) :
      (∀ r ∈ E, r.Prime) →
        (∏ r ∈ E, r) ≠ 0 ∧
          ∀ q : ℕ, (∏ r ∈ E, r).factorization q = if q ∈ E then 1 else 0 := by
    induction E using Finset.induction_on with
    | empty => simp [Nat.factorization_one]
    | @insert p E hp ih =>
      intro hE
      have hpp := hE p (Finset.mem_insert_self _ _)
      obtain ⟨hnz, hf⟩ := ih (fun r hr => hE r (Finset.mem_insert_of_mem hr))
      simp only [Finset.prod_insert hp]
      refine ⟨mul_ne_zero hpp.ne_zero hnz, ?_⟩
      intro q
      rw [Nat.factorization_mul hpp.ne_zero hnz, Finsupp.add_apply, hf q,
        prime_factorization p hpp]
      by_cases hqp : q = p
      · subst q
        simp [Finsupp.single_apply, hp]
      · simp [Finsupp.single_apply, Finset.mem_insert, hqp, Ne.symm hqp]

  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hc2 : c.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨k, hk⟩ := hc
    obtain ⟨l, hl⟩ := hd
    omega
  have hTwo0 : (2 : ℕ) ≠ 0 := by decide
  have hPow0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ hTwo0
  have hb0 : b ≠ 0 := mul_ne_zero hPow0 hc0
  obtain ⟨hProd0, hProdVal⟩ := factorization_prod_primes S (fun p hp => (hS p hp).1)

  have hval (q : ℕ) :
      (u * (∏ p ∈ S, (1 + p))).factorization q =
        (if q = 2 then a + 1 else c.factorization q) +
          (if q ∈ S then 1 else 0) := by
    rw [heq, Nat.factorization_mul (mul_ne_zero hTwo0 hb0) hProd0,
      Finsupp.add_apply, hProdVal q]
    dsimp only [b]
    rw [Nat.factorization_mul hTwo0 (mul_ne_zero hPow0 hc0),
      Nat.factorization_mul hPow0 hc0, Nat.factorization_pow,
      prime_factorization 2 Nat.prime_two]
    by_cases hq : q = 2
    · subst q
      simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
        nsmul_eq_mul, hc2] <;> omega
    · simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
        nsmul_eq_mul, hq, Ne.symm hq]

  have hTwoNot : 2 ∉ S := by
    intro h
    have hle := (Finset.mem_Icc.mp (hI h)).1
    omega
  have hTwoVal : (u * (∏ p ∈ R, (1 + p))).factorization 2 = a + 1 := by
    rw [hR]
    simpa [hTwoNot] using hval 2
  have hOddVal : ∀ q : ℕ, q.Prime → q ≠ 2 →
      (u * (∏ p ∈ R, (1 + p))).factorization q =
        c.factorization q + (if q ∈ R then 1 else 0) := by
    intro q _ hq
    rw [hR]
    simpa [hq] using hval q
  have hRcard : 4 ≤ R.card := by
    rw [hR]
    exact hcard
  have hRoot : ∀ p ∈ S, p ∣ 1 + 2 ^ a → p ≤ max Be Bo := by
    intro p hp hpd
    have hpR : p ∈ R := by simpa only [hR] using hp
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hpar | hpar
    · exact le_trans (he a ha hpar hRcard hOddVal hTwoVal p hpR hpd)
        (le_max_left _ _)
    · exact le_trans (ho a ha hpar hRcard hOddVal hTwoVal p hpR hpd)
        (le_max_right _ _)

  have two_dvd_pow (n : ℕ) (hn : 0 < n) : 2 ∣ (2 : ℕ) ^ n := by
    cases n with
    | zero => omega
    | succ n => exact ⟨2 ^ n, by rw [pow_succ, Nat.mul_comm]⟩
  have hTwoPow : 2 ∣ (2 : ℕ) ^ a := two_dvd_pow a (by omega)
  have hOddM : ¬ 2 ∣ 1 + 2 ^ a := by
    rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := hTwoPow
    omega
  have hTwoB : 2 ∣ b := by
    obtain ⟨k, hk⟩ := hTwoPow
    refine ⟨k * c, ?_⟩
    change 2 ^ a * c = 2 * (k * c)
    rw [hk, Nat.mul_assoc]
  have hTwoMem : 2 ∈ b.primeFactors := by
    first
    | exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hTwoB, hb0⟩
    | exact?
  have hbTwo : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul hPow0 hc0, Nat.factorization_pow,
      prime_factorization 2 Nat.prime_two]
    simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      nsmul_eq_mul, hc2]
  have hMu : 1 + 2 ^ a ∣ u := by
    change 1 + 2 ^ a ∣
      (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p))
    rw [← hbTwo]
    first
    | exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) hTwoMem
    | exact?
  have hMv : 1 + 2 ^ a ∣ u * (∏ r ∈ S, (1 + r)) := by
    obtain ⟨k, hk⟩ := hMu
    exact ⟨k * (∏ r ∈ S, (1 + r)), by rw [hk, Nat.mul_assoc]⟩
  have hv0 : u * (∏ r ∈ S, (1 + r)) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hTwo0 hb0) hProd0
  have hM0 : (1 + 2 ^ a : ℕ) ≠ 0 := by omega
  have hMvVal (q : ℕ) :
      (1 + 2 ^ a).factorization q ≤
        (u * (∏ r ∈ S, (1 + r))).factorization q := by
    obtain ⟨k, hk⟩ := hMv
    have hk0 : k ≠ 0 := by
      intro h
      apply hv0
      rw [hk, h, mul_zero]
    rw [hk, Nat.factorization_mul hM0 hk0, Finsupp.add_apply]
    omega

  obtain ⟨hF0, hFval⟩ := factorization_prod_primes F
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hN0 : c * (∏ p ∈ F, p) ≠ 0 := mul_ne_zero hc0 hF0
  have hFactorLE : (1 + 2 ^ a).factorization ≤
      (c * (∏ p ∈ F, p)).factorization := by
    intro q
    rw [Nat.factorization_mul hc0 hF0, Finsupp.add_apply, hFval q]
    by_cases hqm : q ∣ 1 + 2 ^ a
    · by_cases hqp : q.Prime
      · have hq2 : q ≠ 2 := by
          rintro rfl
          exact hOddM hqm
        have hQ := hMvVal q
        rw [hval q, if_neg hq2] at hQ
        by_cases hqs : q ∈ S
        · have hq3 := (Finset.mem_Icc.mp (hI hqs)).1
          have hqF : q ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq3, hRoot q hqs hqm⟩, hqp⟩
          simpa only [if_pos hqF, if_pos hqs] using hQ
        · simp only [if_neg hqs, Nat.add_zero] at hQ
          exact le_trans hQ (by omega)
      · have hz : (1 + 2 ^ a).factorization q = 0 := by
          first
          | exact Nat.factorization_eq_zero_of_not_prime hqp
          | exact?
        simpa only [hz] using
          (Nat.zero_le (c.factorization q + (if q ∈ F then 1 else 0)))
    · simpa only [Nat.factorization_eq_zero_of_not_dvd hqm] using
        (Nat.zero_le (c.factorization q + (if q ∈ F then 1 else 0)))
  have hdiv : 1 + 2 ^ a ∣ c * (∏ p ∈ F, p) := by
    first
    | exact (Nat.factorization_le_iff_dvd hM0 hN0).mp hFactorLE
    | exact (Nat.factorization_le_iff_dvd hM0 hN0).mpr hFactorLE
    | exact?
  have pow_lower (n : ℕ) : n ≤ (2 : ℕ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
      omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdiv
  have haPow := pow_lower a
  omega

end

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
