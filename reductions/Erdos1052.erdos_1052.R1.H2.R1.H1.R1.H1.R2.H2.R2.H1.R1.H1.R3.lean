import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-
# A finite prefix test for the Mersenne head bound

Fix the exponent e of 3 and a cutoff C. The certificate only examines
subsets S of the primes between 3 and C. Write U/V for the unitary ratio
of the odd prefix. Every available valuation in V not already consumed by
U can pay for one leaf of the remaining forest. Leaves with no odd charge
are Mersenne primes and have a geometric product bound. This gives a
rational test with no unknown tail primes or unitary perfect number as input.

The two certificate problems concern the five small exponents and the
remaining parametric family. The cutoff and the binary threshold b may
depend on e. The test is sufficient, with no claim of necessity.

We use the path and geometric product bounds in the imported R1.H2.R1.H1.R1
reduction, along with the fixed-rank estimate in the first reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R3

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen tail_bound B_anti one_add_le_B prod_le_pow_of_card kernel_balance_one)

def H1 : Prop :=
  ∀ e : ℕ, (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19) →
  ∃ C b : ℕ, 4 ≤ C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p < C) →
    let U := (1 + 3 ^ e) * ∏ p ∈ S, (p + 1)
    let V := 3 ^ e * ∏ p ∈ S, p
    let r := ∑ q ∈ insert 3 S, (V.factorization q - U.factorization q)
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < C → U.factorization q ≤ V.factorization q) →
    U < 2 * V →
    (1 + 1 / (2 : ℚ) ^ b) * ((U : ℚ) / V) *
      ((((C : ℚ) + 1) / (C - 3)) * (((C : ℚ) + 1) / (C - 1)) ^ r) < 2

def H2 : Prop :=
  ∀ e : ℕ, 41 ≤ e →
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ), e % (2*d) ≠ d) →
  ∃ C b : ℕ, 4 ≤ C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p < C) →
    let U := (1 + 3 ^ e) * ∏ p ∈ S, (p + 1)
    let V := 3 ^ e * ∏ p ∈ S, p
    let r := ∑ q ∈ insert 3 S, (V.factorization q - U.factorization q)
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < C → U.factorization q ≤ V.factorization q) →
    U < 2 * V →
    (1 + 1 / (2 : ℚ) ^ b) * ((U : ℚ) / V) *
      ((((C : ℚ) + 1) / (C - 3)) * (((C : ℚ) + 1) / (C - 1)) ^ r) < 2

/-- The unused valuations at the cutoff pay for all shifted factors
in the tail, including repeated occurrences of a small prime. -/
theorem slots {C m U V : ℕ} {T : Finset ℕ} (hu : 0 < U) (hv : 0 < V)
    (ht : ∀ p ∈ T, p.Prime ∧ C ≤ p)
    (eq : (2 ^ m + 1) * U * ∏ p ∈ T, (p + 1) = 2 ^ (m + 1) * V * ∏ p ∈ T, p)
    {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hc : q < C) :
    U.factorization q + ∑ p ∈ T, (p + 1).factorization q ≤ V.factorization q := by
  have z : (∏ p ∈ T, p).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p, hp, hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    exact (ne_of_lt (lt_of_lt_of_le hc (ht p hp).2))
      ((Nat.prime_dvd_prime_iff_eq hq (ht p hp).1).mp hd)
  have t : (2 ^ (m + 1) : ℕ).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  have e := congrArg (fun x : ℕ => x.factorization q) eq
  have hp : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr fun p h => (ht p h).1.ne_zero
  have hs : (∏ p ∈ T, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  simp only [Nat.factorization_mul (by positivity : (2^m+1)*U ≠ 0) hs,
    Nat.factorization_mul (by positivity : 2^(m+1)*V ≠ 0) hp,
    Nat.factorization_mul (by positivity : (2:ℕ)^m+1 ≠ 0) hu.ne',
    Nat.factorization_mul (by positivity : (2:ℕ)^(m+1) ≠ 0) hv.ne',
    Finsupp.add_apply, z, t] at e
  rw [Nat.factorization_prod (fun p (_ : p ∈ T) => Nat.succ_ne_zero p),
    Finsupp.finsetSum_apply] at e
  simp only [Nat.succ_eq_add_one] at e
  omega

/-- A family of tail leaves with an odd charge uses at least one
available slot per member. This does not require distinct charges. -/
theorem countLeaves {T L D : Finset ℕ} {U V : ℕ}
    (sub : L ⊆ T)
    (use : ∀ p ∈ L, ∃ q ∈ D, Nat.Prime q ∧ q ∣ p + 1)
    (cap : ∀ q ∈ D, U.factorization q + ∑ p ∈ T, (p + 1).factorization q ≤ V.factorization q) :
    L.card ≤ ∑ q ∈ D, (V.factorization q - U.factorization q) := by
  calc
    L.card = ∑ _p ∈ L, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ L, ∑ q ∈ D, (p + 1).factorization q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨q, hq, prime, d⟩ := use p hp
      exact (prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) d).trans_le
        (single_le_sum (f := fun q => (p+1).factorization q) (fun _ _ => Nat.zero_le _) hq)
    _ = ∑ q ∈ D, ∑ p ∈ L, (p + 1).factorization q := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun q hq => ?_
      have := cap q hq
      exact (sum_le_sum_of_subset sub).trans (by omega)

/-- Rational upper envelope for a tail with a fixed prefix. -/
theorem envelope {C m U V : ℕ} {D T : Finset ℕ} (hc : 4 ≤ C) (hu : 0 < U) (hv : 0 < V)
    (hd : ∀ q ∈ D, q.Prime ∧ q ≠ 2 ∧ q < C)
    (hV : ∀ q : ℕ, q.Prime → q ∣ V → q ∈ D)
    (ht : ∀ p ∈ T, p.Prime ∧ C ≤ p)
    (eq : (2 ^ m + 1) * U * ∏ p ∈ T, (p + 1) = 2 ^ (m + 1) * V * ∏ p ∈ T, p) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ m) * ((U : ℚ) / V) *
      ((((C : ℚ) + 1) / (C - 3)) * (((C : ℚ) + 1) / (C - 1)) ^
        (∑ q ∈ D, (V.factorization q - U.factorization q))) := by
  let B (p : ℕ) := ((p : ℚ) + 1) / (p - 1)
  have hB (p : ℕ) (h : 2 ≤ p) : 1 ≤ B p :=
    (le_add_of_nonneg_right (by positivity)).trans (one_add_le_B h)
  obtain ⟨L, sub, leaf, bound⟩ := master_gen
    (fun p hp => ⟨(ht p hp).1, by have := (ht p hp).2; omega⟩)
    hV hv eq B (fun p hp => ⟨one_add_le_B (ht p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ ne => False.elim (ne rfl))
  let M (q : ℕ) := ∃ j : ℕ, q + 1 = 2 ^ j
  have pos (p : ℕ) (hp : p ∈ L) : 0 ≤ B p :=
    zero_le_one.trans (hB p (ht p (sub hp)).1.two_le)
  have sep : ∏ p ∈ L.filter M, B p ≤ ((C : ℚ) + 1) / (C - 3) := by
    refine tail_bound _ _ C rfl hc (fun p hp => (ht p (sub (mem_filter.mp hp).1)).2) ?_
    intro p hp q hq lt
    obtain ⟨i, hi⟩ := (mem_filter.mp hp).2
    obtain ⟨j, hj⟩ := (mem_filter.mp hq).2
    have ij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ij
    change 2 ^ (i + 1) ≤ 2 ^ j at h
    rw [pow_succ] at h
    omega
  have count : (L.filter fun p => ¬ M p).card ≤
      ∑ q ∈ D, (V.factorization q - U.factorization q) := by
    refine countLeaves ((filter_subset _ _).trans sub) ?_ ?_
    · intro p hp
      obtain ⟨h, nm⟩ := mem_filter.mp hp
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hm | ⟨q, hq, dv, odd⟩
      · exact (nm hm).elim
      · have ne : q ≠ 2 := by rintro rfl; exact absurd odd (by decide)
        exact ⟨q, leaf p h q hq ne dv, hq, dv⟩
    · exact fun q hq => slots hu hv ht eq (hd q hq).1 (hd q hq).2.1 (hd q hq).2.2
  apply bound.trans
  gcongr
  rw [← prod_filter_mul_prod_filter_not L M]
  exact mul_le_mul sep (prod_le_pow_of_card (hB C (by omega))
    (fun p hp => ⟨pos p (mem_filter.mp hp).1,
      B_anti (by omega) (ht p (sub (mem_filter.mp hp).1)).2⟩) count)
    (prod_nonneg fun p hp => pos p (mem_filter.mp hp).1)
    ((prod_nonneg fun p hp => pos p (mem_filter.mp hp).1).trans sep)


/-- Separate the prefix from the simple primes. A successful test
forces a strict upper bound on the binary exponent. -/
theorem truncateBalance {e m : ℕ} {P : Finset ℕ}
    (good : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {C b : ℕ} (hc : 4 ≤ C)
    (test : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p < C) →
    let U := (1 + 3 ^ e) * ∏ p ∈ S, (p + 1)
    let V := 3 ^ e * ∏ p ∈ S, p
    let r := ∑ q ∈ insert 3 S, (V.factorization q - U.factorization q)
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < C → U.factorization q ≤ V.factorization q) →
    U < 2 * V →
    (1 + 1 / (2 : ℚ) ^ b) * ((U : ℚ) / V) *
      ((((C : ℚ) + 1) / (C - 3)) * (((C : ℚ) + 1) / (C - 1)) ^ r) < 2) : m < b := by
  let S := P.filter (fun p => p < C)
  let T := P.filter (fun p => ¬ p < C)
  let U := (1 + 3 ^ e) * ∏ p ∈ S, (p + 1)
  let V := 3 ^ e * ∏ p ∈ S, p
  have hs (p) (hp : p ∈ S) : p.Prime ∧ 3 < p ∧ p < C := by
    obtain ⟨h, l⟩ := mem_filter.mp hp
    exact ⟨(good p h).1, (good p h).2, l⟩
  have ht (p) (hp : p ∈ T) : p.Prime ∧ C ≤ p := by
    obtain ⟨h, l⟩ := mem_filter.mp hp
    exact ⟨(good p h).1, le_of_not_gt l⟩
  have hu : 0 < U := Nat.mul_pos (by positivity) (prod_pos fun _ _ => Nat.succ_pos _)
  have hv : 0 < V := Nat.mul_pos (by positivity) (prod_pos fun p hp => (hs p hp).1.pos)
  have eq : (2 ^ m + 1) * U * ∏ p ∈ T, (p + 1) = 2 ^ (m + 1) * V * ∏ p ∈ T, p := by
    rw [← prod_filter_mul_prod_filter_not P (fun p => p < C) (fun p => p + 1),
      ← prod_filter_mul_prod_filter_not P (fun p => p < C) (fun p => p)] at bal
    simpa only [U, V, S, T, mul_assoc] using bal
  have lt : U < 2 * V := by
    let A := ∏ p ∈ T, p
    have ha : 0 < A := prod_pos fun p h => (ht p h).1.pos
    have hab : A ≤ ∏ p ∈ T, (p + 1) := prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p _ => Nat.le_succ p)
    by_contra! bad
    apply (ne_of_gt _ ) eq
    calc
      2 ^ (m + 1) * V * A = 2 ^ m * (2 * V) * A := by rw [pow_succ, mul_assoc (2^m)]
      _ < (2 ^ m + 1) * U * A := Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_le_mul_left _ bad).trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hu)) ha
      _ ≤ _ := Nat.mul_le_mul_left _ hab
  have hd : ∀ q ∈ insert 3 S, q.Prime ∧ q ≠ 2 ∧ q < C := by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact ⟨Nat.prime_three, by decide, hc⟩
    · obtain ⟨a, d, l⟩ := hs q h
      exact ⟨a, by omega, l⟩
  have hV : ∀ q : ℕ, q.Prime → q ∣ V → q ∈ insert 3 S := by
    intro q hq dv
    rcases hq.dvd_mul.mp dv with h | h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        (hq.dvd_of_dvd_pow h)))
    · obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      rw [(Nat.prime_dvd_prime_iff_eq hq (hs p hp).1).mp hqp]
      exact mem_insert_of_mem hp
  have lo := envelope hc hu hv hd hV ht eq
  have hi := test S hs (fun q hq h2 hlt => (Nat.le_add_right _ _).trans
    (slots hu hv ht eq hq h2 hlt)) lt
  by_contra! big
  apply (not_lt_of_ge lo)
  refine lt_of_le_of_lt ?_ hi
  have c : 4 ≤ (C : ℚ) := by exact_mod_cast hc
  have cp : (0 : ℚ) < C - 3 := by linarith
  have cq : (0 : ℚ) < C - 1 := by linarith
  dsimp only [U, V]
  gcongr
  all_goals first | positivity | exact big | norm_num

/-- A certificate for each allowed exponent gives a uniform bound for
all exponents up to any prescribed E. In fact we bound the entire rank. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro small large E
  have fixed (e : ℕ) : ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) →
      (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ), e % (2*d) ≠ d) →
      n.factorization 3 = e → n.primeFactors.card ≤ M := by
    by_cases allowed : (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) ∧
        (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ), e % (2*d) ≠ d)
    · have cert : ∃ C b : ℕ, 4 ≤ C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p < C) →
        let U := (1 + 3 ^ e) * ∏ p ∈ S, (p + 1)
        let V := 3 ^ e * ∏ p ∈ S, p
        let r := ∑ q ∈ insert 3 S, (V.factorization q - U.factorization q)
        (∀ q : ℕ, q.Prime → q ≠ 2 → q < C → U.factorization q ≤ V.factorization q) →
        U < 2 * V →
        (1 + 1 / (2 : ℚ) ^ b) * ((U : ℚ) / V) *
          ((((C : ℚ) + 1) / (C - 3)) * (((C : ℚ) + 1) / (C - 1)) ^ r) < 2 := by
        by_cases big : 41 ≤ e
        · exact large e big allowed.2
        · exact small e (by have := allowed.1; omega)
      obtain ⟨C, b, hc, test⟩ := cert
      refine ⟨b+2, ?_⟩
      intro n hn rep _ _ he
      have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
        dvd_trans (by decide : 3 ∣ 3^2) ((rep 3).mpr rfl).2.2, hn.2.ne'⟩
      have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
        intro p hp h2 hne
        have pr := Nat.prime_of_mem_primeFactors hp
        have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
        have low : ¬ 2 ≤ n.factorization p := fun h => hne ((rep p).mp ⟨pr, h2,
          (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
        omega
      obtain ⟨good, bal⟩ := kernel_balance_one hn h3 (by decide) simple
      rw [he] at bal
      have hm := truncateBalance (P := (n.primeFactors.erase 2).filter
        (fun r => ¬ r ∈ ({3} : Finset ℕ))) (fun p hp => by
          obtain ⟨pr, ne⟩ := good p hp
          have h3 : p ≠ 3 := by simpa using (mem_filter.mp hp).2
          have := pr.two_le
          exact ⟨pr, by omega⟩) bal hc test
      have rank := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
      rw [Nat.factorization_def _ Nat.prime_two] at hm
      omega
    · exact ⟨0, fun _ _ _ ha hd _ => (allowed ⟨ha, hd⟩).elim⟩
  choose M bound using fixed
  refine ⟨(range (E+1)).sup M, ?_⟩
  intro n hn rep ha hd he
  exact (card_filter_le _ _).trans ((bound _ n hn rep ha hd rfl).trans
    (le_sup (f := M) (mem_range.mpr (Nat.lt_succ_of_le he))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R3
