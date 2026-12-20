import OMAReductions.R_oeis_a238643_R1

-- Step oeis-a238643.R1.H1: hypothesis H1 of reduction oeis-a238643.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → 0 < a n
-- Method: Certify exact primality below 1681 via gcd with the primorial P41 (primes < 41),
-- sweep k <= 727 incrementally to verify two 31-prime candidate lists (even and odd n) whose
-- 2*pi(p) +/- 1 are prime, and certify primality of p*n - (1 + n%2) < 1481^2 via sound
-- fuel-bounded Euclidean gcd against P41 and three primorial products covering primes < 1481.

namespace OMA_oeis_a238643_R1_H1

open OMA.S_oeis_a238643

private def gcdFast : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, 0, b => some b
  | f + 1, a, b => gcdFast f (b % a) a

private lemma gcdFast_eq : ∀ f a b g : ℕ, gcdFast f a b = some g → Nat.gcd a b = g
  | 0, _, _, _, h => by simp [gcdFast] at h
  | _ + 1, 0, b, g, h => by simp [gcdFast] at h; simpa using h
  | f + 1, a + 1, b, g, h => by
    have ih := gcdFast_eq f (b % (a + 1)) (a + 1) g h
    rwa [Nat.gcd_rec (a + 1) b]

private def primes41 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def P41 : ℕ := 7420738134810

private lemma P41_eq_prod : P41 = primes41.prod := by decide +kernel

private lemma primes41_bounds : ∀ p ∈ primes41, 0 < p ∧ p < 41 := by decide +kernel

private lemma dvd_P41_of_prime_lt_41 (q : ℕ) (hq : q.Prime) (hlt : q < 41) : q ∣ P41 := by
  have h : ∀ k : Fin 41, k.val.Prime → P41 % k.val = 0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (h ⟨q, hlt⟩ hq)

private lemma dvd_mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | q :: qs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨r, hr, hpr⟩ := dvd_mem_of_prime_dvd_prod hp qs hqs
      exact ⟨r, List.mem_cons_of_mem q hr, hpr⟩

private lemma prime_iff_gcd_P41 (q : ℕ) (h1 : 41 ≤ q) (h2 : q < 1681) :
    Nat.gcd q P41 = 1 ↔ q.Prime := by
  constructor
  · intro hg
    by_contra hq
    have hne1 : q ≠ 1 := by omega
    have hr : q.minFac.Prime := Nat.minFac_prime hne1
    have hrsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq
    have hrlt : q.minFac < 41 := by nlinarith
    have hdvd : q.minFac ∣ Nat.gcd q P41 :=
      Nat.dvd_gcd (Nat.minFac_dvd q) (dvd_P41_of_prime_lt_41 _ hr hrlt)
    rw [hg] at hdvd
    exact hr.ne_one (Nat.dvd_one.mp hdvd)
  · intro hq
    by_contra hg
    have hnc : ¬ Nat.Coprime q P41 := hg
    have hdvd : q ∣ P41 := by
      by_contra hnd
      exact hnc (hq.coprime_iff_not_dvd.mpr hnd)
    rw [P41_eq_prod] at hdvd
    obtain ⟨p, hp, hqp⟩ := dvd_mem_of_prime_dvd_prod hq primes41 hdvd
    have hpb := primes41_bounds p hp
    have hle : q ≤ p := Nat.le_of_dvd hpb.1 hqp
    omega

private def isPrime41 (q : ℕ) : Bool :=
  q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13 ||
  q == 17 || q == 19 || q == 23 || q == 29 || q == 31 || q == 37

private lemma isPrime41_iff : ∀ q : Fin 41, isPrime41 q.val = true ↔ q.val.Prime := by
  decide +kernel

private def isPrime1681 (q : ℕ) : Bool :=
  if q < 41 then isPrime41 q else gcdFast 16 q P41 == some 1

private def checkGcdP41 : ℕ → ℕ → Bool
  | _, 0 => true
  | q, c + 1 => (gcdFast 16 q P41).isSome && checkGcdP41 (q + 1) c

private lemma checkGcdP41_spec : ∀ c q,
    checkGcdP41 q c = true → ∀ k, q ≤ k → k < q + c → (gcdFast 16 k P41).isSome = true
  | 0, _, _, _, h1, h2 => by omega
  | c + 1, q, h, k, h1, h2 => by
    simp only [checkGcdP41, Bool.and_eq_true] at h
    by_cases heq : k = q
    · subst heq; exact h.1
    · exact checkGcdP41_spec c (q + 1) h.2 k (by omega) (by omega)

private lemma checkGcdP41_ok : checkGcdP41 41 1640 = true := by decide +kernel

private lemma isPrime1681_iff (q : ℕ) (hq : q < 1681) : isPrime1681 q = true ↔ q.Prime := by
  unfold isPrime1681
  split_ifs with hlt
  · exact isPrime41_iff ⟨q, hlt⟩
  · have hsome := checkGcdP41_spec 1640 41 checkGcdP41_ok q (by omega) (by omega)
    cases hgf : gcdFast 16 q P41 with
    | none => simp [hgf] at hsome
    | some g =>
      have hg := gcdFast_eq 16 q P41 g hgf
      simp only [beq_iff_eq, Option.some.injEq]
      rw [← hg, prime_iff_gcd_P41 q (by omega) hq]

private def M1 : ℕ :=
  347327462676282052538480315960667396718181217215468679358555792286868614754283976064681223099138826225103086315045355231548756639889393171230468313364973418546475786321579306452113886664146885313717632989845783

private def M2 : ℕ :=
  8333260547540864030726493967331423847746511229609733440923813928111510495621782722573985807867815885829009129632814246245429928145218723875792876545648259999511745138541478984952910548017172811740028347580941

private def M3 : ℕ :=
  427845167629094941344746787293662287082859766916514421104046246735310712545994238114738664299568245558806019074893672759273663839739241623753905091019512495578500600232935152572952438577

private def checkDivM : ℕ → ℕ → Bool
  | _, 0 => true
  | q, c + 1 =>
    (!isPrime1681 q || P41 % q == 0 || M1 % q == 0 || M2 % q == 0 || M3 % q == 0) &&
      checkDivM (q + 1) c

private lemma checkDivM_spec : ∀ c q,
    checkDivM q c = true →
    ∀ k, q ≤ k → k < q + c →
      isPrime1681 k = true → k ∣ P41 ∨ k ∣ M1 ∨ k ∣ M2 ∨ k ∣ M3
  | 0, _, _, _, h1, h2, _ => by omega
  | c + 1, q, h, k, h1, h2, hp => by
    simp only [checkDivM, Bool.and_eq_true] at h
    by_cases heq : k = q
    · subst heq
      have h1' := h.1
      simp only [hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1'
      rcases h1' with ((hm | hm) | hm) | hm
      · exact Or.inl (Nat.dvd_of_mod_eq_zero hm)
      · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hm))
      · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hm)))
      · exact Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero hm)))
    · exact checkDivM_spec c (q + 1) h.2 k (by omega) (by omega) hp

private lemma checkDivM_ok : checkDivM 0 1481 = true := by decide +kernel

private lemma prime_lt_1481_dvd (q : ℕ) (hq : q.Prime) (hlt : q < 1481) :
    q ∣ P41 ∨ q ∣ M1 ∨ q ∣ M2 ∨ q ∣ M3 :=
  checkDivM_spec 1481 0 checkDivM_ok q (Nat.zero_le q) hlt
    ((isPrime1681_iff q (by omega)).mpr hq)

private def isPrimeSound (a : ℕ) : Bool :=
  if a < 1681 then isPrime1681 a
  else if a % 3 == 0 || a % 5 == 0 || a % 7 == 0 || a % 11 == 0 || a % 13 == 0 then false
  else if gcdFast 35 a P41 == some 1 then
    if gcdFast 35 a M1 == some 1 then
      if gcdFast 35 a M2 == some 1 then
        gcdFast 35 a M3 == some 1
      else false
    else false
  else false

private lemma isPrimeSound_sound (a : ℕ) (hlt : a < 1481 * 1481) (h : isPrimeSound a = true) :
    a.Prime := by
  unfold isPrimeSound at h
  split_ifs at h with hsmall hfilt hp41 hm1 hm2
  · exact (isPrime1681_iff a hsmall).mp h
  · have hg0 : Nat.gcd a P41 = 1 := gcdFast_eq 35 a P41 1 (beq_iff_eq.mp hp41)
    have hg1 : Nat.gcd a M1 = 1 := gcdFast_eq 35 a M1 1 (beq_iff_eq.mp hm1)
    have hg2 : Nat.gcd a M2 = 1 := gcdFast_eq 35 a M2 1 (beq_iff_eq.mp hm2)
    have hg3 : Nat.gcd a M3 = 1 := gcdFast_eq 35 a M3 1 (beq_iff_eq.mp h)
    by_contra ha
    have hne1 : a ≠ 1 := by omega
    have hq : a.minFac.Prime := Nat.minFac_prime hne1
    have hqsq : a.minFac ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) ha
    have hqlt : a.minFac < 1481 := by nlinarith
    have hqa : a.minFac ∣ a := Nat.minFac_dvd a
    rcases prime_lt_1481_dvd a.minFac hq hqlt with hd | hd | hd | hd
    · have h1 := Nat.dvd_gcd hqa hd; rw [hg0] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
    · have h1 := Nat.dvd_gcd hqa hd; rw [hg1] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
    · have h1 := Nat.dvd_gcd hqa hd; rw [hg2] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
    · have h1 := Nat.dvd_gcd hqa hd; rw [hg3] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)

private lemma primeCounting_zero_eq : Nat.primeCounting 0 = 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]

private lemma primeCounting_succ_eq (k : ℕ) :
    Nat.primeCounting (k + 1) = Nat.primeCounting k + if (k + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

private lemma primeCounting_le_self (k : ℕ) : Nat.primeCounting k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [primeCounting_succ_eq]
    split_ifs <;> omega

private def evenCands : List ℕ :=
  [3, 5, 7, 13, 17, 23, 29, 37, 47, 53, 67, 73, 79, 89, 103, 113, 127, 139, 151, 157,
   173, 181, 197, 227, 239, 251, 257, 269, 349, 449, 727]

private def oddCands : List ℕ :=
  [3, 5, 11, 13, 19, 23, 31, 43, 47, 61, 71, 73, 83, 101, 109, 113, 137, 149, 151, 167,
   179, 193, 223, 229, 241, 251, 307, 337, 379, 443, 503]

private def checkCands : ℕ → ℕ → ℕ → List ℕ → Bool → Bool
  | _, _, _, [], _ => true
  | 0, _, _, _ :: _, _ => false
  | fuel + 1, k, acc, p :: ps, isOdd =>
    let k' := k + 1
    let acc' := acc + if isPrime1681 k' then 1 else 0
    if k' == p then
      decide (p ≤ 727) && isPrime1681 p &&
        isPrime1681 (if isOdd then 2 * acc' + 1 else 2 * acc' - 1) &&
        checkCands fuel k' acc' ps isOdd
    else
      checkCands fuel k' acc' (p :: ps) isOdd

private lemma checkCands_spec :
    ∀ fuel k acc ps isOdd,
      k + fuel ≤ 728 →
      acc = Nat.primeCounting k →
      checkCands fuel k acc ps isOdd = true →
      ∀ p ∈ ps, p ≤ 727 ∧ p.Prime ∧
        (if isOdd then 2 * Nat.primeCounting p + 1 else 2 * Nat.primeCounting p - 1).Prime
  | _, _, _, [], _, _, _, _, _, hp => nomatch hp
  | 0, _, _, _ :: _, _, _, _, h, _, _ => by simp [checkCands] at h
  | fuel + 1, k, acc, q :: qs, isOdd, hbound, hacc, h, p, hp => by
    have hk'lt : k + 1 < 1681 := by omega
    have hacc' : acc + (if isPrime1681 (k + 1) then 1 else 0) = Nat.primeCounting (k + 1) := by
      rw [hacc, primeCounting_succ_eq]
      congr 1
      by_cases hpr : (k + 1).Prime
      · simp [(isPrime1681_iff (k + 1) hk'lt).mpr hpr, hpr]
      · have hbf : isPrime1681 (k + 1) = false := by
          cases hb : isPrime1681 (k + 1)
          · rfl
          · exact absurd ((isPrime1681_iff (k + 1) hk'lt).mp hb) hpr
        simp [hbf, hpr]
    unfold checkCands at h
    dsimp only at h
    by_cases heq : (k + 1 == q) = true
    · simp only [heq, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hkq : k + 1 = q := beq_iff_eq.mp heq
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨h.1.1.1, (isPrime1681_iff p (by omega)).mp h.1.1.2, ?_⟩
        have hpi_le : Nat.primeCounting p ≤ p := primeCounting_le_self p
        have harg_lt :
            (if isOdd then 2 * Nat.primeCounting p + 1 else 2 * Nat.primeCounting p - 1) < 1681 := by
          cases isOdd <;> dsimp <;> omega
        rw [hacc', hkq] at h
        exact (isPrime1681_iff _ harg_lt).mp h.1.2
      · exact checkCands_spec fuel (k + 1) _ qs isOdd (by omega) hacc' h.2 p hmem
    · simp only [heq] at h
      exact checkCands_spec fuel (k + 1) _ (q :: qs) isOdd (by omega) hacc' h p hp

private lemma checkCands_even_ok : checkCands 727 0 0 evenCands false = true := by
  decide +kernel

private lemma checkCands_odd_ok : checkCands 503 0 0 oddCands true = true := by
  decide +kernel

private lemma evenCands_spec (p : ℕ) (hp : p ∈ evenCands) :
    p ≤ 727 ∧ p.Prime ∧ (2 * Nat.primeCounting p - 1).Prime := by
  simpa using checkCands_spec 727 0 0 evenCands false (by omega) primeCounting_zero_eq.symm
    checkCands_even_ok p hp

private lemma oddCands_spec (p : ℕ) (hp : p ∈ oddCands) :
    p ≤ 727 ∧ p.Prime ∧ (2 * Nat.primeCounting p + 1).Prime := by
  simpa using checkCands_spec 503 0 0 oddCands true (by omega) primeCounting_zero_eq.symm
    checkCands_odd_ok p hp

private def checkOne (n : ℕ) : Bool :=
  if n % 2 == 0 then
    evenCands.any (fun p => decide (p ≤ n) && isPrimeSound (p * n - 1))
  else
    oddCands.any (fun p => decide (p ≤ n) && isPrimeSound (p * n - 2))

private lemma a_pos_of_witness {n p : ℕ}
    (hp : p.Prime) (hle : p ≤ n)
    (h1 : (2 * Nat.primeCounting p + 2 * (n % 2) - 1).Prime)
    (h2 : (p * n - (1 + n % 2)).Prime) :
    0 < a n := by
  unfold a
  rw [Set.ncard_pos ((Set.finite_Iic n).subset (fun _ hx => hx.2.1))]
  exact ⟨p, hp, hle, h1, h2⟩

private lemma checkOne_sound (n : ℕ) (hn : n ≤ 3000) (h : checkOne n = true) : 0 < a n := by
  unfold checkOne at h
  split_ifs at h with hmod
  · have hmod0 : n % 2 = 0 := beq_iff_eq.mp hmod
    rw [List.any_eq_true] at h
    obtain ⟨p, hp, hcond⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hp727, hprime, hpi⟩ := evenCands_spec p hp
    have hmul : p * n ≤ 727 * 3000 := Nat.mul_le_mul hp727 hn
    have hval_lt : p * n - 1 < 1481 * 1481 := by omega
    have hval := isPrimeSound_sound (p * n - 1) hval_lt hcond.2
    refine a_pos_of_witness hprime hcond.1 ?_ ?_
    · rwa [hmod0]
    · rwa [hmod0]
  · have hmod1 : n % 2 = 1 := by
      have : n % 2 ≠ 0 := fun hz => hmod (beq_iff_eq.mpr hz)
      omega
    rw [List.any_eq_true] at h
    obtain ⟨p, hp, hcond⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hp727, hprime, hpi⟩ := oddCands_spec p hp
    have hmul : p * n ≤ 727 * 3000 := Nat.mul_le_mul hp727 hn
    have hval_lt : p * n - 2 < 1481 * 1481 := by omega
    have hval := isPrimeSound_sound (p * n - 2) hval_lt hcond.2
    refine a_pos_of_witness hprime hcond.1 ?_ ?_
    · rw [hmod1]; exact hpi
    · rw [hmod1]; exact hval

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 => checkOne start && checkRange (start + 1) count

private lemma checkRange_spec : ∀ count start,
    checkRange start count = true →
    ∀ n, start ≤ n → n < start + count → checkOne n = true
  | 0, _, _, _, h1, h2 => by omega
  | count + 1, start, h, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq; exact h.1
    · exact checkRange_spec count (start + 1) h.2 n (by omega) (by omega)

private lemma chunk_01 : checkRange 3 200 = true := by decide +kernel
private lemma chunk_02 : checkRange 203 200 = true := by decide +kernel
private lemma chunk_03 : checkRange 403 200 = true := by decide +kernel
private lemma chunk_04 : checkRange 603 200 = true := by decide +kernel
private lemma chunk_05 : checkRange 803 200 = true := by decide +kernel
private lemma chunk_06 : checkRange 1003 200 = true := by decide +kernel
private lemma chunk_07 : checkRange 1203 200 = true := by decide +kernel
private lemma chunk_08 : checkRange 1403 200 = true := by decide +kernel
private lemma chunk_09 : checkRange 1603 200 = true := by decide +kernel
private lemma chunk_10 : checkRange 1803 200 = true := by decide +kernel
private lemma chunk_11 : checkRange 2003 200 = true := by decide +kernel
private lemma chunk_12 : checkRange 2203 200 = true := by decide +kernel
private lemma chunk_13 : checkRange 2403 200 = true := by decide +kernel
private lemma chunk_14 : checkRange 2603 200 = true := by decide +kernel
private lemma chunk_15 : checkRange 2803 198 = true := by decide +kernel

private lemma all_ok (n : ℕ) (h1 : 2 < n) (h2 : n ≤ 3000) : checkOne n = true := by
  by_cases c1 : n < 203
  · exact checkRange_spec 200 3 chunk_01 n (by omega) c1
  by_cases c2 : n < 403
  · exact checkRange_spec 200 203 chunk_02 n (by omega) c2
  by_cases c3 : n < 603
  · exact checkRange_spec 200 403 chunk_03 n (by omega) c3
  by_cases c4 : n < 803
  · exact checkRange_spec 200 603 chunk_04 n (by omega) c4
  by_cases c5 : n < 1003
  · exact checkRange_spec 200 803 chunk_05 n (by omega) c5
  by_cases c6 : n < 1203
  · exact checkRange_spec 200 1003 chunk_06 n (by omega) c6
  by_cases c7 : n < 1403
  · exact checkRange_spec 200 1203 chunk_07 n (by omega) c7
  by_cases c8 : n < 1603
  · exact checkRange_spec 200 1403 chunk_08 n (by omega) c8
  by_cases c9 : n < 1803
  · exact checkRange_spec 200 1603 chunk_09 n (by omega) c9
  by_cases c10 : n < 2003
  · exact checkRange_spec 200 1803 chunk_10 n (by omega) c10
  by_cases c11 : n < 2203
  · exact checkRange_spec 200 2003 chunk_11 n (by omega) c11
  by_cases c12 : n < 2403
  · exact checkRange_spec 200 2203 chunk_12 n (by omega) c12
  by_cases c13 : n < 2603
  · exact checkRange_spec 200 2403 chunk_13 n (by omega) c13
  by_cases c14 : n < 2803
  · exact checkRange_spec 200 2603 chunk_14 n (by omega) c14
  exact checkRange_spec 198 2803 chunk_15 n (by omega) (by omega)

end OMA_oeis_a238643_R1_H1

theorem OMA.solution : OMA.R_oeis_a238643_R1.H1 := by
  intro n h1 h2
  exact OMA_oeis_a238643_R1_H1.checkOne_sound n h2 (OMA_oeis_a238643_R1_H1.all_ok n h1 h2)
