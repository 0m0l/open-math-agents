import OMAStatements.S_oeis_a120292

/-!
# A120292 from bounds on primes in the progression −1 modulo q
Credit: @Ethant35

Write P for the last prime, N for the sum of the shifted primes minus
one, and D for their product. The determinant and parity arguments below
are from @masmt555. The least-prime approach was discussed by
@ckpxgfnksd-max on the statement PR (issue comment 7617510906).

Here is a nonasymptotic criterion. If the reduced numerator has at least
three prime factors, its least prime q satisfies q³ ≤ N/gcd(N,D). Writing
v for the exponent of q in D, evenness of N and full cancellation of q^v
give 2 q^(v+3) ≤ N. Packing the odd primes two units apart gives
4 N < (P+2)². Thus the first v+1 primes p in the progression would all
occur by P if (p+1)² ≤ 8 q^(v+3) for them. This contradicts the definition
of v. The two hypotheses concern primes alone and have no finite cutoff.
-/

namespace OMA.R_oeis_a120292_R2
open OMA.S_oeis_a120292 Matrix

/-- A least-prime bound at exponent 3/2, for the single class −1. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    ∃ p : ℕ, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ 3

/-- Later hits. The second prime has a quadratic allowance, and each
further prime increases the exponent by one half. -/
def H2 : Prop :=
  ∀ q k : ℕ, q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L19-L49 (via LTS Wiki)
theorem determinant_formula (n : ℕ) :
    (M n).det =
      (-1 : ℚ)^n * (1 - ∑ i : Fin n, ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ)) /
        ∏ i : Fin n, ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ) := by
  classical
  let d : Fin n → ℚ := fun i => ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ)
  have hd (i : Fin n) : d i ≠ 0 := by dsimp [d]; positivity
  let A : Matrix (Fin n) (Fin n) ℚ := diagonal (fun i => -(d i)⁻¹)
  let u : Fin n → ℚ := fun i => -d i
  let v : Fin n → ℚ := fun _ => 1
  have hm : M n = A * (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    rw [show A = diagonal (fun i => -(d i)⁻¹) by rfl, diagonal_mul]
    by_cases he : i=j
    · subst j
      simp [M, u, v, Matrix.mul_apply, d]
      field_simp
      ring
    · simp [M, u, v, Matrix.mul_apply, he, hd]
  rw [hm, det_mul, det_one_add_replicateCol_mul_replicateRow]
  change (diagonal (fun i : Fin n => -(d i)⁻¹)).det * (1 + v ⬝ᵥ u) = _
  rw [det_diagonal]
  have prod_d : (∏ i : Fin n, -(d i)⁻¹) = (-1 : ℚ)^n * (∏ i : Fin n, d i)⁻¹ := by
    calc
      _ = ∏ i : Fin n, (-1 : ℚ) * (d i)⁻¹ := by simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [prod_d]
  simp only [dotProduct, v, u, one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  change (-1 : ℚ)^n * (∏ i : Fin n, d i)⁻¹ * (1 - ∑ i : Fin n, d i) =
    (-1 : ℚ)^n * (1 - ∑ i : Fin n, d i) / ∏ i : Fin n, d i
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L55-L59 (via LTS Wiki)
theorem nat_num_div (A D : ℕ) (hd : D ≠ 0) :
    ((A : ℚ) / D).num.natAbs = A / A.gcd D := by
  change (((A : ℤ) : ℚ) / D).num.natAbs = _
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, if_neg hd]
  simp [Nat.gcd_comm, ← Int.natCast_ediv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L62-L86 (via LTS Wiki)
theorem reduced_numerator (n : ℕ) (hn : 0 < n) :
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    a n = N / N.gcd D := by
  classical
  let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
  let N := (∑ i, P i) - 1
  let D := ∏ i, P i
  change a n = N / N.gcd D
  have hp (i : Fin n) : 0 < P i := Nat.succ_pos _
  have hd : D ≠ 0 := (Finset.prod_pos (fun i _ => hp i)).ne'
  have hs : 1 ≤ ∑ i, P i :=
    (hp ⟨0, hn⟩).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (P j)) (Finset.mem_univ (⟨0,hn⟩ : Fin n)))
  have hnq : (1 : ℚ) - ∑ i, (P i : ℚ) = -(N : ℚ) := by
    dsimp only [N]
    rw [Nat.cast_sub hs, Nat.cast_sum, Nat.cast_one]
    ring
  have det_sign : (M n).det = (-1 : ℚ)^n * (-(N : ℚ) / D) := by
    rw [determinant_formula]
    change (-1 : ℚ)^n * (1 - ∑ i, (P i : ℚ)) / (∏ i, (P i : ℚ)) = _
    rw [hnq, ← Nat.cast_prod]
    ring
  rw [a, det_sign, neg_one_pow_eq_ite]
  split <;> simp [neg_div, nat_num_div N D hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L91-L95 (via LTS Wiki)
private theorem nth_prime_succ_le (i : ℕ) : Nat.nth Nat.Prime (i+1) ≤ 2*Nat.nth Nat.Prime i := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.bertrand _ (Nat.prime_nth_prime i).ne_zero
  by_contra! h
  have := Nat.le_nth_of_lt_nth_succ (hu.trans_lt h) hq
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L97-L100 (via LTS Wiki)
private theorem prime_term_le (i : ℕ) : Nat.nth Nat.Prime i + 1 ≤ 3*2^i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih => have := nth_prime_succ_le i; rw [pow_succ]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L102-L105 (via LTS Wiki)
private theorem prime_sum_lt (n : ℕ) : ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i+1) < 3*2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; have := prime_term_le n; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L107-L119 (via LTS Wiki)
private theorem denom_binary (k : ℕ) :
    2^(k+6) ∣ ∏ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1) := by
  induction k with
  | zero =>
    norm_num [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  | succ k ih =>
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < k+4)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    have hodd := (Nat.prime_nth_prime (k+4)).odd_of_ne_two hlt.ne'
    have hd : 2 ∣ Nat.nth Nat.Prime (k+4) + 1 := by obtain ⟨z,h⟩ := hodd; omega
    simpa only [show k+1+6=k+6+1 by omega, show k+1+4=k+4+1 by omega,
      Finset.prod_range_succ, pow_succ] using Nat.mul_dvd_mul ih hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L121-L125 (via LTS Wiki)
theorem reduced_valuation {A D p : ℕ} (ha : A ≠ 0) (hd : D ≠ 0) :
    (A / A.gcd D).factorization p = A.factorization p - D.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left A D), Nat.factorization_gcd ha hd]
  change A.factorization p - min (A.factorization p) (D.factorization p) = _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L129-L167 (via LTS Wiki)
theorem odd_after_first {n : ℕ} (hn : 2 ≤ n) : Odd (a n) := by
  rw [reduced_numerator n (by omega)]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i => Nat.nth Nat.Prime i + 1),
    Fin.prod_univ_eq_prod_range (fun i => Nat.nth Nat.Prime i + 1)]
  by_cases h4 : n < 4
  · interval_cases n <;> norm_num [Finset.sum_range_succ, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    let A := (∑ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1))-1
    let D := ∏ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1)
    change Odd (A / A.gcd D)
    have ha3 : 3 ≤ ∑ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1) := by
      simpa only [Nat.nth_prime_zero_eq_two] using Finset.single_le_sum
        (f:=fun i => Nat.nth Nat.Prime i+1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0<k+4))
    have ha : 0 < A := by dsimp [A]; omega
    have hd : 0 < D := Finset.prod_pos (fun i _ => Nat.succ_pos _)
    have hdvd := denom_binary k
    have hA : A < 2^(k+6) := by
      have := prime_sum_lt (k+4)
      dsimp [A]
      rw [show k+6=k+4+2 by omega, pow_add]
      omega
    have vA := Nat.le_of_dvd ha (Nat.ordProj_dvd A 2)
    have vLt : A.factorization 2 < k+6 := by
      by_contra! h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change 2^(A.factorization 2) ≤ A at vA
      omega
    have vD := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp hdvd
    have hv := reduced_valuation (p:=2) ha.ne' hd.ne'
    have hz : (A / A.gcd D).factorization 2 = 0 := by omega
    apply Nat.not_even_iff_odd.mp
    intro he
    have hquot : A / A.gcd D ≠ 0 := (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left D ha)).ne'
    have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hquot).mp
      (by simpa using even_iff_two_dvd.mp he)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

/-- After the first prime, both parity and the sharp packing estimate
propagate by adding the next odd prime plus one. -/
theorem packing (k : ℕ) :
    let N := (∑ i ∈ Finset.range (k + 2), (Nat.nth Nat.Prime i + 1)) - 1
    0 < N ∧ 2 ∣ N ∧ 4 * N < (Nat.nth Nat.Prime (k + 1) + 2) ^ 2 := by
  induction k with
  | zero =>
    norm_num [Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  | succ k ih =>
    let p := Nat.nth Nat.Prime (k + 1)
    let r := Nat.nth Nat.Prime (k + 2)
    have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hp : 2 < p := by
      simpa only [Nat.nth_prime_zero_eq_two] using mono (by omega : 0 < k + 1)
    have hr : p < r := mono (by omega : k + 1 < k + 2)
    have hop : Odd p := (Nat.prime_nth_prime _).odd_of_ne_two hp.ne'
    have hor : Odd r := (Nat.prime_nth_prime _).odd_of_ne_two (hp.trans hr).ne'
    obtain ⟨u, hu⟩ := hop
    obtain ⟨w, hw⟩ := hor
    have hgap : p + 2 ≤ r := by omega
    let S := ∑ i ∈ Finset.range (k + 2), (Nat.nth Nat.Prime i + 1)
    change 0 < S - 1 ∧ 2 ∣ S - 1 ∧ 4 * (S - 1) < (p + 2) ^ 2 at ih
    dsimp only
    rw [show k + 1 + 2 = k + 2 + 1 by omega, Finset.sum_range_succ]
    change 0 < S + (r + 1) - 1 ∧ 2 ∣ S + (r + 1) - 1 ∧
      4 * (S + (r + 1) - 1) < (r + 2) ^ 2
    have hs := Nat.pow_le_pow_left hgap 2
    have hid : (r + 2) ^ 2 = r ^ 2 + 4 * (r + 1) := by ring
    omega

/-- Convert a finite set of progression witnesses into divisibility of
the denominator. Nat.count gives distinct indices for the distinct primes. -/
theorem witnesses_dvd {n q : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p ∧ q ∣ p + 1 ∧ p ≤ Nat.nth Nat.Prime n) :
    q ^ s.card ∣ ∏ i ∈ Finset.range (n + 1), (Nat.nth Nat.Prime i + 1) := by
  let idx := Nat.count Nat.Prime
  have hidx (p : ℕ) (hp : p ∈ s) : Nat.nth Nat.Prime (idx p) = p :=
    Nat.nth_count (hs p hp).1
  have inj : Set.InjOn idx (s : Set ℕ) := by
    intro a ha b hb he
    exact (hidx a ha).symm.trans ((congrArg (Nat.nth Nat.Prime) he).trans (hidx b hb))
  have sub : s.image idx ⊆ Finset.range (n + 1) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have hle : idx p ≤ n := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      ((hidx p hp).trans_le (hs p hp).2.2)
    exact Finset.mem_range.mpr (by omega)
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun i => Nat.nth Nat.Prime i + 1) sub)
  rw [Finset.prod_image inj, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [hidx p hp]
  exact (hs p hp).2.1

/-- A local obstruction for any surviving odd prime and any power r.
It needs no global estimate for primes in progressions. -/
theorem obstruction {N D q r : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hN2 : 2 ∣ N) (hD2 : 2 ∣ D) (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ N / N.gcd D) (hr : q ^ r ≤ N / N.gcd D) :
    2 * q ^ (D.factorization q + r) ≤ N := by
  have hg := Nat.gcd_pos_of_pos_left D hN
  have hdiv : 0 < N / N.gcd D := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N D)) hg
  have hv := (hq.pow_dvd_iff_le_factorization (k := 1) hdiv.ne').mp (by simpa using hd)
  rw [reduced_valuation hN.ne' hD.ne'] at hv
  have hqg : q ^ D.factorization q ∣ N.gcd D :=
    Nat.dvd_gcd ((hq.pow_dvd_iff_le_factorization hN.ne').mpr (by omega)) (Nat.ordProj_dvd D q)
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_right
    (D.factorization q)
  have hlow := Nat.le_of_dvd hg (cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_gcd hN2 hD2) hqg)
  rw [pow_add, ← mul_assoc]
  exact (Nat.mul_le_mul hlow hr).trans_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left N D))

/-- The two estimates force every nontrivial reduced numerator after
the first to lie strictly below the cube of its least prime. -/
theorem rough (first : H1) (later : H2) (k : ℕ) (ha : 1 < a (k + 2)) :
    a (k + 2) < (a (k + 2)).minFac ^ 3 := by
  let N := (∑ i ∈ Finset.range (k + 2), (Nat.nth Nat.Prime i + 1)) - 1
  let D := ∏ i ∈ Finset.range (k + 2), (Nat.nth Nat.Prime i + 1)
  let P := Nat.nth Nat.Prime (k + 1)
  let q := (a (k + 2)).minFac
  have he : a (k + 2) = N / N.gcd D := by
    rw [reduced_numerator _ (by omega)]
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun i => Nat.nth Nat.Prime i + 1),
      Fin.prod_univ_eq_prod_range (fun i => Nat.nth Nat.Prime i + 1)]
  have hp : 0 < N ∧ 2 ∣ N ∧ 4 * N < (P + 2) ^ 2 := packing k
  have hD : 0 < D := Finset.prod_pos (fun i _ => Nat.succ_pos _)
  have hD2 : 2 ∣ D := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i + 1)
      (Finset.mem_range.mpr (by omega : 1 < k + 2)))
    norm_num [Nat.nth_prime_one_eq_three]
  have hq : q.Prime := Nat.minFac_prime (by omega : a (k + 2) ≠ 1)
  have hd : q ∣ a (k + 2) := Nat.minFac_dvd _
  have hodd : Odd q := hq.odd_of_ne_two (fun e =>
    (odd_after_first (by omega : 2 ≤ k + 2)).not_two_dvd_nat (e ▸ hd))
  by_contra! big
  let v := D.factorization q
  have low : 2 * q ^ (v + 3) ≤ N :=
    obstruction hp.1 hD hp.2.1 hD2 hq hodd (he ▸ hd) (by rw [← he]; exact big)
  have bound : 8 * q ^ (v + 3) < (P + 2) ^ 2 := by omega
  obtain ⟨s, hcard, hmem⟩ : ∃ s : Finset ℕ, s.card = v + 1 ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (v + 3) := by
    by_cases h : v = 0
    · obtain ⟨p, hpr, hdv, hsq⟩ := first q hq hodd
      refine ⟨{p}, by simp [h], ?_⟩
      intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨hpr, hdv, by simpa [h] using hsq⟩
    · exact later q (v + 1) hq hodd (by omega)
  have powD : q ^ s.card ∣ D := by
    apply witnesses_dvd (n := k + 1) (s := s)
    intro p hps
    obtain ⟨hpr, hdv, hsq⟩ := hmem p hps
    refine ⟨hpr, hdv, ?_⟩
    change p ≤ P
    by_contra! hlt
    exact (not_lt_of_ge (Nat.pow_le_pow_left (show P + 2 ≤ p + 1 by omega) 2))
      (hsq.trans_lt bound)
  have : s.card ≤ v := (hq.pow_dvd_iff_le_factorization hD.ne').mp powD
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120292.main := by
  intro first later n hn ha hcomp
  have hn2 : 2 ≤ n := by
    by_contra! h
    obtain rfl : n = 1 := by omega
    simp [reduced_numerator 1 (by decide), Nat.nth_prime_zero_eq_two] at hcomp
    exact hcomp Nat.prime_two
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hpos : 0 < (a (k + 2)).primeFactorsList.length :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr ha
  have hone : (a (k + 2)).primeFactorsList.length ≠ 1 :=
    fun h => hcomp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  by_contra! hne
  have lt := rough first later k ha
  have le := Nat.pow_le_pow_right (Nat.minFac_pos (a (k + 2)))
    (show 3 ≤ (a (k + 2)).primeFactorsList.length by omega)
  exact (not_lt_of_ge (le.trans (minFac_pow_length _ (by omega)))) lt

end OMA.R_oeis_a120292_R2
