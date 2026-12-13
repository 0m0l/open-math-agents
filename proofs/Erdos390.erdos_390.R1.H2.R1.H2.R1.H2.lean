import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1_H2_R1

/-! A lower bound via the composite factors omitted from the interval above n. -/
open Nat Finset Filter
namespace Lower390

-- For q a prime power and x = floor(2n/q), the factorial ratio contributes
-- floor(x/3) + floor(x/12) - floor(x/6) - floor(x/4). Its positive
-- values occur only at x congruent to 3 modulo 12, where x is odd.
private lemma ratio (n P : ℕ) (hP : P ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → p ≤ n →
      (centralBinom n).factorization p = P.factorization p) :
    (2*n/3)! * (n/6)! ≤ (n/3)! * (n/2)! * P := by
  apply Nat.le_of_dvd (by positivity)
  apply (factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) hP,
      Finsupp.add_apply]
    by_cases h : p ≤ n
    · rw [← hv p hp h]
      have e := congrArg (fun x : ℕ => x.factorization p)
        (add_choose_mul_factorial_mul_factorial n n)
      rw [← two_mul, ← centralBinom_eq_two_mul_choose] at e
      simp only [Nat.factorization_mul (mul_ne_zero (centralBinom_ne_zero _) (factorial_ne_zero _))
        (factorial_ne_zero _), Nat.factorization_mul (centralBinom_ne_zero _) (factorial_ne_zero _),
        Finsupp.add_apply] at e
      suffices (2*n/3)!.factorization p + (n/6)!.factorization p +
          n.factorial.factorization p + n.factorial.factorization p ≤
          (n/3)!.factorization p + (n/2)!.factorization p + (2*n)!.factorization p by omega
      have leg (x : ℕ) (hx : x ≤ 2*n) :=
        factorization_factorial hp ((log_mono_right hx).trans_lt (Nat.lt_succ_self _))
      rw [leg _ (by omega), leg (n/6) (by omega), leg n (by omega),
        leg (n/3) (by omega), leg (n/2) (by omega), leg (2*n) le_rfl]
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have div (d : ℕ) : n / d / p^i = (2*n / p^i) / (2*d) := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show p^i*(2*d) = 2*(d*p^i) by ring,
          Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      rw [div 6, div 3, div 2, show n / p^i = (2*n / p^i) / 2 by simpa using div 1,
        Nat.div_div_eq_div_mul, mul_comm 3, ← Nat.div_div_eq_div_mul]
      omega
    · rw [factorization_factorial_eq_zero_of_lt (by omega : 2*n/3 < p),
        factorization_factorial_eq_zero_of_lt (by omega : n/6 < p)]
      omega
  · simp [factorization_eq_zero_of_not_prime _ hp]

-- Compare the central binomial coefficient at 2m with choose(3m,m), m = floor(n/6).
private lemma large (n P : ℕ) (hn : 24 ≤ n)
    (h : (2*n/3)! * (n/6)! ≤ (n/3)! * (n/2)! * P) :
    2^(n/6) < (2*n)^4 * P := by
  let m := n/6
  have hm : 4 ≤ m := by omega
  have a : (4*m)! * m.factorial ≤ (2*m+1)! * (3*m+2)! * P :=
    le_trans (Nat.mul_le_mul (factorial_le (by omega)) le_rfl)
      (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (factorial_le (by omega))
        (factorial_le (by omega)))))
  rw [factorial_succ, factorial_succ, factorial_succ] at a
  have b : centralBinom (2*m) ≤ (3*m).choose m * ((2*m+1)*(3*m+2)*(3*m+1)*P) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*m)! * (2*m)! * m.factorial by positivity)
    have e := add_choose_mul_factorial_mul_factorial (2*m) (2*m)
    rw [← two_mul, ← centralBinom_eq_two_mul_choose, show 2*(2*m) = 4*m by ring] at e
    have f := add_choose_mul_factorial_mul_factorial (2*m) m
    rw [show 2*m+m = 3*m by ring] at f
    calc
      _ = (4*m)! * m.factorial := by rw [← e]; ring
      _ ≤ _ := a
      _ = _ := by rw [← f]; ring
  have c := four_pow_lt_mul_centralBinom (2*m) (by omega)
  suffices 2^(3*m) * 2^(n/6) < 2^(3*m) * ((2*n)^4 * P) from Nat.lt_of_mul_lt_mul_left this
  calc
    _ = 4^(2*m) := by rw [← pow_add, show 4 = 2^2 by decide, ← pow_mul,
                           show 3*m+n/6 = 2*(2*m) by omega]
    _ < _ := c
    _ ≤ 2*m * (2^(3*m) * ((2*m+1)*(3*m+2)*(3*m+1)*P)) :=
      Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ (choose_le_two_pow _ _)))
    _ = 2^(3*m) * ((2*m*(2*m+1)*(3*m+2)*(3*m+1))*P) := by ring
    _ ≤ _ := by
      rw [show (2*n)^4 = 2*n*(2*n)*(2*n)*(2*n) by ring]
      gcongr <;> omega

private lemma growth (t : ℕ) (ht : 32 ≤ t) :
    12*(2*t+2)*(4+2^(t+1)*(2*t+2)) ≤ 2^t * 2^t := by
  have h : 12*(2*t+2)*(4+2*(2*t+2)) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih => rw [pow_succ]; nlinarith
  rw [pow_succ]
  have h1 : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 12*(2*t+2)*(4*2^t+2^t*2*(2*t+2)) := by gcongr; omega
    _ = 12*(2*t+2)*(4+2*(2*t+2))*2^t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

private lemma impossible (n : ℕ) (hn : 2^64 ≤ n) (S : Finset ℕ)
    (hs : ∀ x ∈ S, n < x ∧ x ≤ 2*n ∧ ¬ x.Prime)
    (hv : ∀ p : ℕ, p.Prime → p ≤ n →
      (centralBinom n).factorization p = (∏ x ∈ S, x).factorization p) : False := by
  have hn' : 24 ≤ n := by omega
  have hz : ∀ x ∈ S, x ≠ 0 := fun x hx => by have := hs x hx; omega
  have hl := large n _ hn' (ratio n _ (prod_ne_zero_iff.mpr hz) hv)
  let t := log 2 (2*n) / 2
  have ht : 32 ≤ t := by
    have := le_log_of_pow_le (by decide : 1 < 2) (show 2^64 ≤ 2*n by omega)
    omega
  have low : 2^t * 2^t ≤ 2*n := by
    rw [← pow_add]
    exact pow_le_of_le_log (by omega) (by omega)
  have high : 2*n ≤ 2^(2*t+2) :=
    (lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  let R := range (2^(t+1))
  -- Charge each composite to its least prime divisor. Kummer bounds each total.
  have hc : S.card ≤ 2^(t+1)*(2*t+2) := by
    calc
      _ = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, ∑ p ∈ R, x.factorization p := by
        apply sum_le_sum
        intro x hx
        obtain ⟨h1,h2,h3⟩ := hs x hx
        have hm : x.minFac ∈ R := by
          apply mem_range.mpr
          have hh := lt_pow_succ_log_self (by decide : 1 < 2) (2*n)
          have hlt : x.minFac ^ 2 < (2^(t+1))^2 := by
            rw [← pow_mul]
            exact (minFac_sq_le_self (by omega) h3).trans_lt
              (h2.trans_lt (hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
          exact lt_of_not_ge fun he => hlt.not_ge (Nat.pow_le_pow_left he _)
        exact le_trans ((minFac_prime (by omega : x ≠ 1)).factorization_pos_of_dvd
          (hz x hx) (minFac_dvd x)) (single_le_sum (f := fun p => x.factorization p)
            (fun _ _ => Nat.zero_le _) hm)
      _ = ∑ p ∈ R, (∏ x ∈ S, x).factorization p := by
        rw [sum_comm]; simp only [factorization_prod_apply hz]
      _ ≤ ∑ _p ∈ R, (2*t+2) := by
        apply sum_le_sum
        intro p hp
        by_cases h : p.Prime
        · have hs' : 2^(t+1) ≤ n := by
            rw [pow_succ]
            have h4 : 4 ≤ 2^t := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
            nlinarith
          rw [← hv p h ((mem_range.mp hp).le.trans hs'), centralBinom_eq_two_mul_choose]
          exact factorization_choose_le_log.trans ((log_anti_left (by decide : 1 < 2)
            h.two_le).trans (by omega))
        · simp [factorization_eq_zero_of_not_prime _ h]
      _ = _ := by simp [R]
  apply hl.not_ge
  calc
    _ ≤ (2*n)^4 * ∏ _x ∈ S, (2*n) :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun x hx => (hs x hx).2.1)
    _ = (2*n)^(4+S.card) := by rw [prod_const, pow_add]
    _ ≤ (2^(2*t+2))^(4+2^(t+1)*(2*t+2)) := by gcongr; omega
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := (growth t ht).trans low
      rw [mul_assoc 12] at this
      omega

end Lower390

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1.H2 := by
  filter_upwards [eventually_ge_atTop (2^64 : ℕ)] with n hn
  rintro b ⟨k,a,ha,h0,hb,hprod⟩
  by_contra! hlt
  let A := (range k).image a
  let I := Ico (n+1) (2*n+1)
  have sub : A ⊆ I := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have := ha.monotone (show i ≤ k-1 by omega)
    exact mem_Ico.mpr ⟨h0.trans_le (ha.monotone (Nat.zero_le i)), by omega⟩
  have prodA : ∏ x ∈ A, x = n.factorial := by
    unfold A
    rw [prod_image ha.injective.injOn]
    simpa only [Nat.Iio_eq_range] using hprod
  let T := I \ A
  have prodT : ∏ x ∈ T, x = centralBinom n := by
    apply Nat.eq_of_mul_eq_mul_right (factorial_pos n)
    apply Nat.eq_of_mul_eq_mul_left (factorial_pos n)
    have e := add_choose_mul_factorial_mul_factorial n n
    rw [← two_mul, ← centralBinom_eq_two_mul_choose] at e
    calc
      _ = n.factorial * ((∏ x ∈ T, x) * ∏ x ∈ A, x) := by rw [prodA]
      _ = n.factorial * ∏ x ∈ I, x := by rw [prod_sdiff sub]
      _ = (2*n)! := by
        rw [← prod_Ico_id_eq_factorial n, prod_Ico_consecutive (fun x => x)
          (by omega : 1 ≤ n+1) (by omega : n+1 ≤ 2*n+1), prod_Ico_id_eq_factorial]
      _ = _ := by rw [← e]; ring
  have ht : ∀ x ∈ T, n < x ∧ x ≤ 2*n := by
    intro x hx
    have := mem_Ico.mp (mem_sdiff.mp hx).1
    omega
  have hz : ∀ x ∈ T, x ≠ 0 := fun x hx => by have := ht x hx; omega
  apply Lower390.impossible n hn (T.filter fun x => ¬ x.Prime)
  · intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact ⟨(ht x hx).1,(ht x hx).2,hp⟩
  · intro p hp hpn
    rw [← prodT, factorization_prod_apply hz,
      factorization_prod_apply (fun x hx => hz x (mem_filter.mp hx).1)]
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hnx
    have hprime : x.Prime := by by_contra h; exact hnx (mem_filter.mpr ⟨hx,h⟩)
    apply factorization_eq_zero_of_not_dvd
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
    have := ht x hx
    omega
