import OMAReductions.R_oeis_a389148_R1

/- The two consecutive pairs leave at times c factorial after cancelling
the large prime twice. For c at least 13, a positive multiplier at most
c squared cannot make this factorial a square. For large c we bound the
central binomial coefficient using parity at primes above the square root. -/

private theorem sqPair (x z : ℕ) (hx : x ≠ 0) (hz : z ≠ 0) (sq : IsSquare (x * z^2))
    (q : ℕ) : x.factorization q % 2 = 0 := by
  obtain ⟨u,hu⟩ := sq.exists_sq
  have e := congrArg (fun m : ℕ => m.factorization q) hu
  simp only [Nat.factorization_mul hx (pow_ne_zero _ hz), Nat.factorization_pow,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  omega

private theorem factorForced (x y q : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (par : (x*y).factorization q % 2 = 0)
    (odd : y.factorization q % 2 = 1) : q ∣ x := by
  by_contra no
  rw [Nat.factorization_mul hx hy, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no] at par
  omega

private theorem onceInFact {q c : ℕ} (hq : q.Prime) (le : q ≤ c) (lt : c < 2*q) :
    c.factorial.factorization q = 1 := by
  have lg : Nat.log q c < 2 := by
    apply (Nat.log_lt_of_lt_pow (by omega : c ≠ 0))
    nlinarith [hq.two_le]
  have div : c / q = 1 := by
    have d := (Nat.div_lt_iff_lt_mul hq.pos).mpr lt
    have e : 1 ≤ c / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa)
    omega
  rw [Nat.factorization_factorial hq lg, show Finset.Ico 1 2 = {1} by decide]
  simpa using div

private theorem binomUpper (n z : ℕ) (hn : 0 < n) (hz : 0 < z)
    (par : ∀ q : ℕ, (z * n.centralBinom).factorization q % 2 = 0) :
    n.centralBinom ≤ (2*n) ^ (2*n).sqrt * z := by
  let f := fun q : ℕ => q ^ n.centralBinom.factorization q
  let P := n.centralBinom.primeFactors
  have prod : n.centralBinom = ∏ q ∈ P, f q :=
    Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
  rw [prod, ← Finset.prod_filter_mul_prod_filter_not P (· ≤ (2*n).sqrt)]
  apply Nat.mul_le_mul
  · have card : (P.filter (· ≤ (2*n).sqrt)).card ≤ (2*n).sqrt := by
      have sub : P.filter (· ≤ (2*n).sqrt) ⊆ Finset.Icc 1 (2*n).sqrt := by
        intro q hq
        obtain ⟨pq,le⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors pq).pos,le⟩
      simpa using Finset.card_le_card sub
    apply (Finset.prod_le_prod' (fun q _ => (show f q ≤ 2*n from
      Nat.pow_factorization_choose_le (by omega)))).trans
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (by omega) card
  · let T := P.filter (fun q => ¬ q ≤ (2*n).sqrt)
    have h : ∀ q ∈ T, n.centralBinom.factorization q = 1 := by
      intro q hq
      obtain ⟨pq,lt⟩ := Finset.mem_filter.mp hq
      have le : n.centralBinom.factorization q ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp lt))
      have pos := (Nat.prime_of_mem_primeFactors pq).factorization_pos_of_dvd
        (Nat.centralBinom_pos n).ne' (Nat.dvd_of_mem_primeFactors pq)
      omega
    have sub : T ⊆ z.primeFactors := by
      intro q hq
      have dv := factorForced z n.centralBinom q hz.ne' (Nat.centralBinom_pos n).ne'
        (par q) (by rw [h q hq])
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1,dv,hz.ne'⟩
    calc
      _ = ∏ q ∈ T, q := Finset.prod_congr rfl fun q hq => by unfold f; rw [h q hq,pow_one]
      _ ≤ ∏ q ∈ z.primeFactors, q := Finset.prod_le_prod_of_subset_of_one_le' sub
        fun q hq _ => (Nat.prime_of_mem_primeFactors hq).pos
      _ ≤ z := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)

private theorem expBound (n : ℕ) (hn : 512 ≤ n) : (2*n+1)^3 ≤ 4^(2*n/3) := by
  have low : (2*n+1)^3 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_trans (show (2*512+1)^3 ≤ 2^32 by decide) (Nat.pow_le_pow_right (by decide) (by decide))
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_left (n^2) hn, Nat.mul_le_mul_left n hn]
  exact low.trans (by
    rw [show 4 = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem smallFact (x c : ℕ) (hx : 0 < x) (le : x ≤ c^2) (hc : 13 ≤ c)
    (lt : c < 1024) (par : ∀ q, (x*c.factorial).factorization q % 2 = 0) : False := by
  have force : ∀ q : ℕ, q.Prime → q ≤ c → c < 2*q → q ∣ x := by
    intro q prime lo hi
    exact factorForced _ _ _ hx.ne' c.factorial_ne_zero (par q)
      (by rw [onceInFact prime lo hi])
  have use3 : ∀ u v w : ℕ, Nat.Coprime u v → Nat.Coprime (u*v) w →
      u ∣ x → v ∣ x → w ∣ x → c^2 < u*v*w → False := by
    intro u v w uv pw a b d big
    exact big.not_ge ((Nat.le_of_dvd hx
      (pw.mul_dvd_of_dvd_of_dvd (uv.mul_dvd_of_dvd_of_dvd a b) d)).trans le)
  by_cases low : 14 ≤ c ∧ c ≤ 16
  · have two : c.factorial.factorization 2 % 2 = 1 := by
      rw [Nat.factorization_factorial Nat.prime_two
        (Nat.log_lt_of_lt_pow (by omega : c ≠ 0) (show c < 2^5 by omega))]
      obtain ⟨cl,ch⟩ := low
      interval_cases c <;> decide
    exact use3 2 11 13 (by decide) (by decide)
      (factorForced _ _ _ hx.ne' c.factorial_ne_zero (par 2) two)
      (force 11 (by norm_num) (by omega) (by omega)) (force 13 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left low.2 2).trans_lt (by decide))
  by_cases z0 : c ≤ 13
  · exact use3 7 11 13 (by decide) (by decide)
      (force 7 (by norm_num) (by omega) (by omega))
      (force 11 (by norm_num) (by omega) (by omega))
      (force 13 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z0 2).trans_lt (by decide))
  by_cases z1 : c ≤ 21
  · exact use3 11 13 17 (by decide) (by decide)
      (force 11 (by norm_num) (by omega) (by omega))
      (force 13 (by norm_num) (by omega) (by omega))
      (force 17 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z1 2).trans_lt (by decide))
  by_cases z2 : c ≤ 25
  · exact use3 13 17 19 (by decide) (by decide)
      (force 13 (by norm_num) (by omega) (by omega))
      (force 17 (by norm_num) (by omega) (by omega))
      (force 19 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z2 2).trans_lt (by decide))
  by_cases z3 : c ≤ 33
  · exact use3 17 19 23 (by decide) (by decide)
      (force 17 (by norm_num) (by omega) (by omega))
      (force 19 (by norm_num) (by omega) (by omega))
      (force 23 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z3 2).trans_lt (by decide))
  by_cases z4 : c ≤ 45
  · exact use3 23 29 31 (by decide) (by decide)
      (force 23 (by norm_num) (by omega) (by omega))
      (force 29 (by norm_num) (by omega) (by omega))
      (force 31 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z4 2).trans_lt (by decide))
  by_cases z5 : c ≤ 73
  · exact use3 37 41 43 (by decide) (by decide)
      (force 37 (by norm_num) (by omega) (by omega))
      (force 41 (by norm_num) (by omega) (by omega))
      (force 43 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z5 2).trans_lt (by decide))
  by_cases z6 : c ≤ 133
  · exact use3 67 71 73 (by decide) (by decide)
      (force 67 (by norm_num) (by omega) (by omega))
      (force 71 (by norm_num) (by omega) (by omega))
      (force 73 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z6 2).trans_lt (by decide))
  by_cases z7 : c ≤ 225
  · exact use3 113 127 131 (by decide) (by decide)
      (force 113 (by norm_num) (by omega) (by omega))
      (force 127 (by norm_num) (by omega) (by omega))
      (force 131 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z7 2).trans_lt (by decide))
  by_cases z8 : c ≤ 397
  · exact use3 199 211 223 (by decide) (by decide)
      (force 199 (by norm_num) (by omega) (by omega))
      (force 211 (by norm_num) (by omega) (by omega))
      (force 223 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z8 2).trans_lt (by decide))
  by_cases z9 : c ≤ 765
  · exact use3 383 389 397 (by decide) (by decide)
      (force 383 (by norm_num) (by omega) (by omega))
      (force 389 (by norm_num) (by omega) (by omega))
      (force 397 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z9 2).trans_lt (by decide))
  by_cases z10 : c ≤ 1501
  · exact use3 751 757 761 (by decide) (by decide)
      (force 751 (by norm_num) (by omega) (by omega))
      (force 757 (by norm_num) (by omega) (by omega))
      (force 761 (by norm_num) (by omega) (by omega))
      ((Nat.pow_le_pow_left z10 2).trans_lt (by decide))
  omega

private theorem largeFact (x c : ℕ) (hx : 0 < x) (le : x ≤ c^2) (hc : 1024 ≤ c)
    (par : ∀ q, (x*c.factorial).factorization q % 2 = 0) : False := by
  let n := c / 2
  have hn : 512 ≤ n := by unfold n; omega
  have eq : ∃ z, 0 < z ∧ z ≤ (2*n+1)^3 ∧ x*c.factorial = z*(2*n).factorial := by
    rcases (show c = 2*n ∨ c = 2*n+1 by unfold n; omega) with e | e
    · refine ⟨x,hx,le.trans ?_,by rw [e]⟩
      exact (Nat.pow_le_pow_left (show c ≤ 2*n+1 by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    · refine ⟨x*c, Nat.mul_pos hx (by omega), ?_, ?_⟩
      · rw [← e, pow_succ]
        exact Nat.mul_le_mul_right _ le
      · rw [e, Nat.factorial_succ, mul_assoc]
  obtain ⟨z,hz,bound,he⟩ := eq
  have fac : (2*n).factorial = n.centralBinom * n.factorial * n.factorial := by
    unfold Nat.centralBinom
    rw [two_mul]
    exact (Nat.add_choose_mul_factorial_mul_factorial n n).symm
  have cb := Nat.centralBinom_pos n
  have p : ∀ q, (z*n.centralBinom).factorization q % 2 = 0 := by
    intro q
    have e := par q
    rw [he,fac,← mul_assoc,← mul_assoc,
        Nat.factorization_mul (by positivity) n.factorial_ne_zero,
        Nat.factorization_mul (by positivity) n.factorial_ne_zero] at e
    simp only [Finsupp.coe_add,Pi.add_apply] at e
    omega
  have up := binomUpper n z (by omega) hz p
  have low := Nat.four_pow_lt_mul_centralBinom n (by omega)
  apply low.not_ge
  calc
    _ ≤ n * ((2*n) ^ (2*n).sqrt * z) := Nat.mul_le_mul_left n up
    _ ≤ n * ((2*n) ^ (2*n).sqrt * 4^(2*n/3)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (bound.trans (expBound n hn)))
    _ ≤ 4^n := by rw [← mul_assoc]; exact bertrand_main_inequality hn

theorem OMA.solution : OMA.R_oeis_a389148_R1.H1 := by
  intro a p c b m d ha hp big lt cp bm low dn sq
  have hm : 0 < m := by omega
  have mf : m.factorial = m * b.factorial := by rw [← bm, Nat.factorial_succ]
  have nf : (a*p).factorial = a*p * d.factorial := by rw [← dn, Nat.factorial_succ]
  rw [mf,nf] at sq
  have ha0 := ha.pos
  have hp0 := hp.pos
  have lift : ∀ q, ((a*p*m)*c.factorial).factorization q % 2 = 0 := by
    apply sqPair _ (b.factorial*d.factorial) (by positivity) (by positivity)
    convert sq using 1
    ring
  have dv : p ∣ m := by
    by_contra no
    have e := lift p
    rw [Nat.factorization_mul (by positivity) c.factorial_ne_zero,
        Nat.factorization_mul (by positivity) hm.ne',
        Nat.factorization_mul ha.ne_zero hp.ne_zero] at e
    simp only [Finsupp.coe_add,Pi.add_apply, Nat.factorization_factorial_eq_zero_of_lt cp,
      Nat.factorization_eq_zero_of_not_dvd no, Nat.factorization_eq_zero_of_lt lt,
      hp.factorization_self] at e
    omega
  obtain ⟨t,mt⟩ := dv
  have ht : 0 < t := by by_contra! h; rw [show t = 0 by omega,mul_zero] at mt; omega
  have ta : t < a := by
    rw [mt, mul_comm p t] at low
    exact (Nat.mul_lt_mul_right hp0).mp low
  have par : ∀ q, (a*t*c.factorial).factorization q % 2 = 0 := by
    intro q
    have e := lift q
    rw [mt,show a*p*(p*t)*c.factorial = a*t*c.factorial * p^2 by ring,
        Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),
        Nat.factorization_pow] at e
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e
    omega
  have ac : a ≤ c := by
    by_contra! h
    have e := par a
    rw [Nat.factorization_mul (by positivity) c.factorial_ne_zero,
        Nat.factorization_mul ha.ne_zero ht.ne'] at e
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_factorial_eq_zero_of_lt h,
      Nat.factorization_eq_zero_of_lt ta, ha.factorization_self] at e
    omega
  have bound : a*t ≤ c^2 := by rw [pow_two]; exact Nat.mul_le_mul ac (by omega)
  rcases lt_or_ge c 1024 with h | h
  · exact smallFact _ _ (by positivity) bound (by omega) h par
  · exact largeFact _ _ (by positivity) bound h par
