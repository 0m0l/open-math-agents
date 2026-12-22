import OMAReductions.R_oeis_a030173_R1

-- Reduction oeis-a030173.R1.H2.R1
-- Credit: @Falcury

/-!
For d > 10000 use a common sifted set of pairs (t,t+d) below k³ with
least prime factors at least k. Each entry is prime or semiprime, so
the product of the two prime indicators is exactly a sum of four terms
involving the Liouville function. Two one-sided estimates suffice.
The witnesses for smaller even shifts are checked separately below.
-/

namespace OMA.R_oeis_a030173_R1_H2_R1

open OMA.S_oeis_a030173 ArithmeticFunction Finset

/-- A bound for the sum of the two first moments. -/
def H1 : Prop := ∀ d : ℕ, 10000 < d → Even d →
  let k := Nat.sqrt d + 10
  let S := (range (k^3)).filter fun t =>
    k ≤ t ∧ t+d < k^3 ∧ k ≤ t.minFac ∧ k ≤ (t+d).minFac
  2 * (∑ t ∈ S, (liouville t + liouville (t+d))) ≤ (S.card : ℤ)

/-- A bound against strong negative correlation. -/
def H2 : Prop := ∀ d : ℕ, 10000 < d → Even d →
  let k := Nat.sqrt d + 10
  let S := (range (k^3)).filter fun t =>
    k ≤ t ∧ t+d < k^3 ∧ k ≤ t.minFac ∧ k ≤ (t+d).minFac
  0 < (S.card : ℤ) + 4 * (∑ t ∈ S, liouville t * liouville (t+d))

theorem prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

/-- A composite rough number below the cube is a product of two
primes, allowing a repeated factor. -/
theorem signed {k n : ℕ} (hk : 2 ≤ k) (lo : k ≤ n) (hi : n < k^3) (rough : k ≤ n.minFac) :
    1 - liouville n = if n.Prime then (2:ℤ) else 0 := by
  split_ifs with hp
  · rw [prime_sign hp]; norm_num
  let q := n / n.minFac
  have pm := Nat.minFac_prime (by omega : n ≠ 1)
  have pq : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have qk : k ≤ q := rough.trans (Nat.minFac_le_div (by omega) hp)
  have qr : k ≤ q.minFac := rough.trans (Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (dvd_of_mul_left_eq _ pq)))
  have qp : q.Prime := by
    by_contra hn
    have le : k^2 ≤ q := (Nat.pow_le_pow_left qr 2).trans (Nat.minFac_sq_le_self (by omega) hn)
    apply hi.not_ge
    rw [show k^3 = k*k^2 by ring, ← pq]
    exact Nat.mul_le_mul rough le
  have sign : liouville n = 1 := by
    calc
      _ = liouville (n.minFac*q) := congrArg liouville pq.symm
      _ = 1 := by rw [liouville_apply_mul, prime_sign pm, prime_sign qp]; norm_num
  rw [sign, sub_self]

theorem identity {k d : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (hs : ∀ t ∈ S, k ≤ t ∧ t+d < k^3 ∧ k ≤ t.minFac ∧ k ≤ (t+d).minFac) :
    4 * (↑(S.filter fun t => t.Prime ∧ (t+d).Prime).card : ℤ) =
      (S.card : ℤ) - (∑ t ∈ S, (liouville t + liouville (t+d))) +
      ∑ t ∈ S, liouville t * liouville (t+d) := by
  calc
    _ = ∑ t ∈ S, if t.Prime ∧ (t+d).Prime then (4:ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ t ∈ S, (1 - (liouville t + liouville (t+d)) + liouville t * liouville (t+d)) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨lo,hi,r,s⟩ := hs t ht
      have l := signed hk lo (by omega) r
      have u := signed hk (show k ≤ t+d by omega) hi s
      rw [show 1 - (liouville t + liouville (t+d)) + liouville t * liouville (t+d) =
        (1 - liouville t) * (1 - liouville (t+d)) by ring, l, u]
      split_ifs <;> first | norm_num; tauto | tauto
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib]; simp

/-- Below 10202, ruling out prime factors up to 101 suffices.
Using a truncated factorial lets the checker reuse the same integer. -/
theorem fast {n : ℕ} (h : 2 ≤ n ∧ n ≤ 10201 ∧
    Nat.gcd n (Nat.factorial (min 101 (n-1))) = 1) : n.Prime := by
  obtain ⟨lo,hi,hg⟩ := h
  by_contra bad
  have pm := Nat.minFac_prime (by omega : n ≠ 1)
  have ss := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  have bound : n.minFac ≤ 101 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 102 ≤ n.minFac from h) 2
    norm_num at this
    omega
  have lt : n.minFac < n := by
    refine lt_of_le_of_ne (Nat.minFac_le (by omega)) ?_
    intro e
    exact bad (Nat.prime_def_minFac.mpr ⟨lo,e⟩)
  exact pm.ne_one (Nat.eq_one_of_dvd_coprimes hg (Nat.minFac_dvd n)
    (Nat.dvd_factorial pm.pos (le_min bound (by omega))))

/-- Append a block of witnesses, in order, for shifts 2(a+1), ..., 2b. -/
theorem extend {a : ℕ} (prev : ∀ i : ℕ, 0 < i → i ≤ a → IsPrimeDifference (2*i))
    (b : ℕ) (L : List ℕ) (len : a + L.length = b)
    (cert : let test := fun n : ℕ => decide (2 ≤ n ∧ n ≤ 10201 ∧
      Nat.gcd n (Nat.factorial (min 101 (n-1))) = 1)
      (L.zipIdx (a+1)).all (fun z => test z.1 && test (z.1+2*z.2)) = true) :
    ∀ i : ℕ, 0 < i → i ≤ b → IsPrimeDifference (2*i) := by
  intro i hi le
  by_cases old : i ≤ a
  · exact prev i hi old
  have ix : i-(a+1) < L.length := by omega
  have mem : (L[i-(a+1)],i) ∈ L.zipIdx (a+1) :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨by omega,List.getElem?_eq_getElem ix⟩
  dsimp only at cert
  have h := List.all_eq_true.mp cert _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_,_,fast h.2,fast h.1,by omega⟩

theorem block0 : ∀ i : ℕ, 0 < i → i ≤ 0 → IsPrimeDifference (2*i) := by
  intros; omega

-- Checked blocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block200 : ∀ i : ℕ, 0 < i → i ≤ 200 → IsPrimeDifference (2*i) :=
  extend block0 200
    [3,3,5,3,3,5,3,3,5,3,7,5,3,3,7,5,3,5,3,3,5,3,7,5,3,
     7,5,3,3,7,5,3,5,3,3,7,5,3,5,3,7,5,3,13,7,5,3,5,3,3,
     5,3,3,5,3,19,13,11,13,7,5,3,5,3,7,5,3,3,11,11,7,5,3,3,7,
     5,3,7,5,3,5,3,7,5,3,7,5,3,3,11,11,7,5,3,3,5,3,3,13,11,
     31,7,5,3,13,11,13,7,5,3,5,3,3,5,3,7,5,3,3,11,29,7,5,3,7,
     5,3,7,5,3,7,5,3,3,7,5,3,5,3,3,11,23,7,5,3,19,13,11,13,7,
     5,3,5,3,3,5,3,31,13,11,31,7,5,3,7,5,3,11,11,7,5,3,3,5,3,
     7,5,3,31,7,5,3,7,5,3,7,5,3,5,3,7,5,3,13,7,5,3,5,3,19] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block400 : ∀ i : ℕ, 0 < i → i ≤ 400 → IsPrimeDifference (2*i) :=
  extend block200 400
    [7,5,3,11,11,7,5,3,3,11,11,7,5,3,3,7,5,3,5,3,7,5,3,13,7,
     5,3,5,3,3,5,3,13,11,17,7,5,3,13,7,5,3,5,3,13,7,5,3,5,3,
     7,5,3,13,11,11,7,5,3,3,19,17,31,13,11,31,7,5,3,7,5,3,11,23,7,
     5,3,7,5,3,7,5,3,3,7,5,3,11,23,7,5,3,7,5,3,7,5,3,3,7,
     5,3,7,5,3,5,3,3,13,11,19,7,5,3,11,11,7,5,3,3,5,3,7,5,3,
     7,5,3,3,13,11,13,7,5,3,5,3,7,5,3,19,7,5,3,11,17,7,5,3,19,
     7,5,3,11,17,7,5,3,43,7,5,3,7,5,3,7,5,3,5,3,19,7,5,3,7,
     5,3,5,3,13,7,5,3,5,3,37,13,11,19,7,5,3,11,23,7,5,3,13,11,11] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block600 : ∀ i : ℕ, 0 < i → i ≤ 600 → IsPrimeDifference (2*i) :=
  extend block400 600
    [7,5,3,3,11,11,7,5,3,3,5,3,3,11,23,7,5,3,19,13,11,13,7,5,3,
     5,3,3,5,3,19,13,11,13,7,5,3,5,3,3,5,3,43,19,17,19,13,11,13,7,
     5,3,5,3,19,7,5,3,11,17,7,5,3,13,7,5,3,5,3,7,5,3,7,5,3,
     19,13,11,13,7,5,3,5,3,7,5,3,7,5,3,31,7,5,3,7,5,3,13,11,13,
     7,5,3,5,3,7,5,3,3,11,11,7,5,3,3,7,5,3,11,11,7,5,3,3,11,
     11,7,5,3,3,7,5,3,19,17,19,13,11,13,7,5,3,5,3,3,5,3,7,5,3,
     7,5,3,43,7,5,3,7,5,3,7,5,3,23,23,19,17,17,13,11,11,7,5,3,3,
     11,17,7,5,3,19,7,5,3,11,29,7,5,3,7,5,3,7,5,3,31,7,5,3,13] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block800 : ∀ i : ℕ, 0 < i → i ≤ 800 → IsPrimeDifference (2*i) :=
  extend block600 800
    [11,13,7,5,3,5,3,7,5,3,7,5,3,3,7,5,3,13,11,19,7,5,3,11,29,
     7,5,3,19,17,17,13,11,11,7,5,3,3,5,3,7,5,3,3,7,5,3,5,3,3,
     5,3,13,11,11,7,5,3,3,7,5,3,41,53,31,29,47,31,23,41,19,17,53,13,11,
     29,7,5,3,7,5,3,7,5,3,37,7,5,3,19,17,43,13,11,19,7,5,3,11,23,
     7,5,3,19,13,11,13,7,5,3,5,3,3,5,3,7,5,3,13,7,5,3,5,3,3,
     7,5,3,13,11,19,7,5,3,11,11,7,5,3,3,5,3,3,5,3,7,5,3,13,11,
     29,7,5,3,13,11,17,7,5,3,31,7,5,3,13,11,19,7,5,3,7,5,3,5,3,
     7,5,3,13,7,5,3,5,3,13,7,5,3,5,3,19,13,11,13,7,5,3,5,3,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1000 : ∀ i : ℕ, 0 < i → i ≤ 1000 → IsPrimeDifference (2*i) :=
  extend block800 1000
    [5,3,3,5,3,7,5,3,3,7,5,3,11,29,7,5,3,31,19,17,67,13,11,19,7,
     5,3,7,5,3,5,3,3,29,23,37,19,17,19,13,11,13,7,5,3,5,3,3,11,23,
     7,5,3,13,11,11,7,5,3,3,11,17,7,5,3,79,7,5,3,7,5,3,7,5,3,
     7,5,3,19,17,61,13,11,19,7,5,3,7,5,3,5,3,3,13,11,19,7,5,3,11,
     29,7,5,3,13,11,17,7,5,3,67,7,5,3,17,29,13,11,23,7,5,3,31,13,11,
     19,7,5,3,7,5,3,5,3,3,5,3,3,11,53,7,5,3,13,11,41,7,5,3,7,
     5,3,7,5,3,19,17,17,13,11,11,7,5,3,3,17,17,13,11,11,7,5,3,3,23,
     41,19,17,29,13,11,23,7,5,3,7,5,3,19,7,5,3,7,5,3,5,3,3,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1200 : ∀ i : ℕ, 0 < i → i ≤ 1200 → IsPrimeDifference (2*i) :=
  extend block1000 1200
    [37,7,5,3,7,5,3,11,11,7,5,3,3,11,23,7,5,3,31,13,11,19,7,5,3,
     11,29,7,5,3,7,5,3,13,11,11,7,5,3,3,5,3,3,11,23,7,5,3,13,11,
     11,7,5,3,3,17,17,13,11,11,7,5,3,3,7,5,3,5,3,3,11,17,7,5,3,
     61,7,5,3,19,17,43,13,11,37,7,5,3,29,23,31,19,17,19,13,11,13,7,5,3,
     5,3,7,5,3,31,7,5,3,17,17,13,11,11,7,5,3,3,5,3,31,7,5,3,17,
     17,13,11,11,7,5,3,3,5,3,37,7,5,3,7,5,3,7,5,3,5,3,13,11,11,
     7,5,3,3,23,29,19,17,23,13,11,17,7,5,3,7,5,3,3,7,5,3,5,3,7,
     5,3,37,13,11,19,7,5,3,7,5,3,5,3,3,7,5,3,5,3,7,5,3,13,11] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1400 : ∀ i : ℕ, 0 < i → i ≤ 1400 → IsPrimeDifference (2*i) :=
  extend block1200 1400
    [71,7,5,3,7,5,3,7,5,3,19,13,11,13,7,5,3,5,3,7,5,3,13,11,17,
     7,5,3,19,7,5,3,7,5,3,5,3,67,43,23,61,19,17,43,13,11,37,7,5,3,
     19,17,37,13,11,19,7,5,3,11,17,7,5,3,13,7,5,3,5,3,7,5,3,3,7,
     5,3,23,59,19,17,29,13,11,23,7,5,3,13,11,11,7,5,3,3,17,23,13,11,17,
     7,5,3,13,7,5,3,5,3,13,11,23,7,5,3,31,13,11,19,7,5,3,11,11,7,
     5,3,3,5,3,31,7,5,3,7,5,3,7,5,3,5,3,3,5,3,7,5,3,13,7,
     5,3,5,3,3,7,5,3,11,11,7,5,3,3,11,17,7,5,3,13,7,5,3,5,3,
     37,13,11,19,7,5,3,11,23,7,5,3,13,11,11,7,5,3,3,7,5,3,5,3,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1600 : ∀ i : ℕ, 0 < i → i ≤ 1600 → IsPrimeDifference (2*i) :=
  extend block1400 1600
    [17,29,13,11,23,7,5,3,19,13,11,13,7,5,3,5,3,7,5,3,19,7,5,3,7,
     5,3,5,3,19,17,23,13,11,17,7,5,3,19,7,5,3,11,29,7,5,3,7,5,3,
     7,5,3,19,7,5,3,11,53,7,5,3,13,11,23,7,5,3,19,13,11,13,7,5,3,
     5,3,7,5,3,7,5,3,3,29,29,37,23,23,19,17,17,13,11,11,7,5,3,3,11,
     17,7,5,3,13,7,5,3,5,3,19,13,11,13,7,5,3,5,3,43,7,5,3,13,11,
     31,7,5,3,7,5,3,13,11,13,7,5,3,5,3,7,5,3,31,19,17,43,13,11,19,
     7,5,3,11,11,7,5,3,3,17,41,13,11,41,7,5,3,31,29,23,61,19,17,19,13,
     11,13,7,5,3,5,3,3,13,11,19,7,5,3,7,5,3,5,3,13,11,23,7,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1800 : ∀ i : ℕ, 0 < i → i ≤ 1800 → IsPrimeDifference (2*i) :=
  extend block1600 1800
    [7,5,3,13,7,5,3,5,3,31,7,5,3,23,23,19,17,17,13,11,11,7,5,3,3,
     5,3,3,13,11,37,7,5,3,29,29,73,23,23,19,17,17,13,11,11,7,5,3,3,7,
     5,3,7,5,3,7,5,3,5,3,7,5,3,3,13,11,13,7,5,3,5,3,13,11,11,
     7,5,3,3,11,11,7,5,3,3,17,17,13,11,11,7,5,3,3,17,41,13,11,59,7,
     5,3,7,5,3,37,19,17,31,13,11,37,7,5,3,17,23,13,11,17,7,5,3,13,7,
     5,3,5,3,3,5,3,3,23,29,19,17,23,13,11,17,7,5,3,37,7,5,3,13,11,
     31,7,5,3,7,5,3,11,11,7,5,3,3,5,3,7,5,3,3,7,5,3,11,11,7,
     5,3,3,13,11,19,7,5,3,11,11,7,5,3,3,11,23,7,5,3,31,13,11,19,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2000 : ∀ i : ℕ, 0 < i → i ≤ 2000 → IsPrimeDifference (2*i) :=
  extend block1800 2000
    [5,3,7,5,3,5,3,7,5,3,37,7,5,3,7,5,3,7,5,3,17,29,13,11,23,
     7,5,3,13,11,11,7,5,3,3,5,3,43,13,11,19,7,5,3,7,5,3,5,3,19,
     7,5,3,11,17,7,5,3,43,7,5,3,7,5,3,7,5,3,23,29,19,17,23,13,11,
     17,7,5,3,7,5,3,3,11,23,7,5,3,19,13,11,13,7,5,3,5,3,7,5,3,
     19,17,17,13,11,11,7,5,3,3,11,23,7,5,3,19,13,11,13,7,5,3,5,3,3,
     11,23,7,5,3,19,13,11,13,7,5,3,5,3,31,7,5,3,19,17,19,13,11,13,7,
     5,3,5,3,7,5,3,3,5,3,7,5,3,3,13,11,13,7,5,3,5,3,43,19,17,
     37,13,11,31,7,5,3,23,53,19,17,29,13,11,23,7,5,3,13,11,11,7,5,3,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2200 : ∀ i : ℕ, 0 < i → i ≤ 2200 → IsPrimeDifference (2*i) :=
  extend block2000 2200
    [5,3,7,5,3,7,5,3,3,7,5,3,23,23,19,17,17,13,11,11,7,5,3,3,7,
     5,3,17,41,13,11,29,7,5,3,7,5,3,13,11,11,7,5,3,3,7,5,3,13,11,
     31,7,5,3,17,17,13,11,11,7,5,3,3,5,3,7,5,3,19,13,11,13,7,5,3,
     5,3,3,19,17,67,13,11,43,7,5,3,41,23,31,19,17,31,13,11,19,7,5,3,11,
     17,7,5,3,7,5,3,3,11,11,7,5,3,3,11,11,7,5,3,3,11,17,7,5,3,
     7,5,3,3,11,11,7,5,3,3,11,23,7,5,3,7,5,3,61,7,5,3,31,29,37,
     37,23,31,19,17,37,13,11,19,7,5,3,11,11,7,5,3,3,11,17,7,5,3,43,7,
     5,3,7,5,3,11,59,7,5,3,19,17,47,13,11,41,7,5,3,7,5,3,13,11,23] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2400 : ∀ i : ℕ, 0 < i → i ≤ 2400 → IsPrimeDifference (2*i) :=
  extend block2200 2400
    [7,5,3,13,11,11,7,5,3,3,19,17,31,13,11,19,7,5,3,7,5,3,5,3,7,
     5,3,7,5,3,19,17,17,13,11,11,7,5,3,3,11,23,7,5,3,31,13,11,19,7,
     5,3,7,5,3,5,3,3,5,3,61,23,23,19,17,17,13,11,11,7,5,3,3,13,11,
     31,7,5,3,7,5,3,17,23,13,11,17,7,5,3,61,7,5,3,7,5,3,7,5,3,
     19,17,31,13,11,31,7,5,3,17,17,13,11,11,7,5,3,3,5,3,7,5,3,3,7,
     5,3,7,5,3,11,59,7,5,3,7,5,3,13,11,41,7,5,3,13,11,29,7,5,3,
     19,17,17,13,11,11,7,5,3,3,7,5,3,5,3,19,17,23,13,11,17,7,5,3,37,
     7,5,3,29,23,31,19,17,19,13,11,13,7,5,3,5,3,3,5,3,7,5,3,3,13] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2600 : ∀ i : ℕ, 0 < i → i ≤ 2600 → IsPrimeDifference (2*i) :=
  extend block2400 2600
    [11,13,7,5,3,5,3,61,13,11,67,7,5,3,31,29,37,41,23,31,19,17,31,13,11,
     19,7,5,3,11,41,7,5,3,7,5,3,13,11,23,7,5,3,31,13,11,37,7,5,3,
     7,5,3,11,23,7,5,3,13,11,11,7,5,3,3,5,3,7,5,3,31,7,5,3,7,
     5,3,11,11,7,5,3,3,5,3,31,13,11,31,7,5,3,7,5,3,7,5,3,5,3,
     7,5,3,3,11,11,7,5,3,3,17,53,13,11,29,7,5,3,13,11,17,7,5,3,31,
     7,5,3,19,17,19,13,11,13,7,5,3,5,3,7,5,3,13,11,11,7,5,3,3,7,
     5,3,7,5,3,7,5,3,29,47,31,23,41,19,17,47,13,11,29,7,5,3,7,5,3,
     19,13,11,13,7,5,3,5,3,19,7,5,3,11,17,7,5,3,43,7,5,3,13,11,31] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2800 : ∀ i : ℕ, 0 < i → i ≤ 2800 → IsPrimeDifference (2*i) :=
  extend block2600 2800
    [7,5,3,19,17,19,13,11,13,7,5,3,5,3,3,5,3,37,23,41,19,17,101,13,11,
     29,7,5,3,13,11,17,7,5,3,7,5,3,3,17,41,13,11,59,7,5,3,7,5,3,
     7,5,3,43,13,11,19,7,5,3,11,23,7,5,3,19,13,11,13,7,5,3,5,3,31,
     29,53,31,23,47,19,17,41,13,11,41,7,5,3,7,5,3,7,5,3,7,5,3,19,7,
     5,3,7,5,3,5,3,3,13,11,19,7,5,3,7,5,3,5,3,3,7,5,3,23,29,
     19,17,23,13,11,17,7,5,3,7,5,3,3,5,3,19,17,17,13,11,11,7,5,3,3,
     5,3,13,11,11,7,5,3,3,7,5,3,5,3,43,31,23,37,19,17,31,13,11,43,7,
     5,3,7,5,3,7,5,3,5,3,19,7,5,3,11,41,7,5,3,61,31,29,43,41,23] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3000 : ∀ i : ℕ, 0 < i → i ≤ 3000 → IsPrimeDifference (2*i) :=
  extend block2800 3000
    [37,19,17,31,13,11,37,7,5,3,17,17,13,11,11,7,5,3,3,7,5,3,5,3,3,
     5,3,3,11,23,7,5,3,43,13,11,19,7,5,3,7,5,3,5,3,19,7,5,3,11,
     41,7,5,3,7,5,3,67,19,17,19,13,11,13,7,5,3,5,3,3,7,5,3,31,29,
     31,29,23,43,19,17,19,13,11,13,7,5,3,5,3,19,7,5,3,11,29,7,5,3,7,
     5,3,7,5,3,31,7,5,3,7,5,3,13,11,13,7,5,3,5,3,7,5,3,3,7,
     5,3,5,3,7,5,3,3,11,11,7,5,3,3,17,41,13,11,149,7,5,3,7,5,3,
     37,19,17,19,13,11,13,7,5,3,5,3,13,11,23,7,5,3,43,13,11,37,7,5,3,
     29,53,31,23,47,19,17,41,13,11,71,7,5,3,7,5,3,43,19,17,19,13,11,13,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3200 : ∀ i : ℕ, 0 < i → i ≤ 3200 → IsPrimeDifference (2*i) :=
  extend block3000 3200
    [5,3,5,3,19,17,23,13,11,17,7,5,3,19,7,5,3,7,5,3,5,3,7,5,3,
     37,13,11,31,7,5,3,7,5,3,7,5,3,11,11,7,5,3,3,11,29,7,5,3,13,
     11,17,7,5,3,19,7,5,3,11,11,7,5,3,3,11,17,7,5,3,31,7,5,3,13,
     11,19,7,5,3,11,47,7,5,3,31,23,23,19,17,17,13,11,11,7,5,3,3,5,3,
     19,7,5,3,7,5,3,5,3,37,7,5,3,19,17,31,13,11,19,7,5,3,11,23,7,
     5,3,7,5,3,7,5,3,3,7,5,3,11,23,7,5,3,13,11,11,7,5,3,3,11,
     41,7,5,3,7,5,3,7,5,3,7,5,3,31,7,5,3,7,5,3,11,17,7,5,3,
     7,5,3,3,7,5,3,7,5,3,7,5,3,11,17,7,5,3,61,7,5,3,31,23,73] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3400 : ∀ i : ℕ, 0 < i → i ≤ 3400 → IsPrimeDifference (2*i) :=
  extend block3200 3400
    [19,17,43,13,11,37,7,5,3,7,5,3,23,23,19,17,17,13,11,11,7,5,3,3,19,
     17,19,13,11,13,7,5,3,5,3,19,7,5,3,11,47,7,5,3,31,29,53,67,23,29,
     19,17,23,13,11,17,7,5,3,31,7,5,3,19,17,19,13,11,13,7,5,3,5,3,3,
     11,17,7,5,3,7,5,3,3,7,5,3,5,3,19,17,23,13,11,17,7,5,3,61,7,
     5,3,13,11,43,7,5,3,19,17,31,13,11,31,7,5,3,17,23,13,11,17,7,5,3,
     7,5,3,3,13,11,37,7,5,3,7,5,3,11,11,7,5,3,3,11,11,7,5,3,3,
     7,5,3,11,23,7,5,3,19,13,11,13,7,5,3,5,3,43,23,23,19,17,17,13,11,
     11,7,5,3,3,17,17,13,11,11,7,5,3,3,11,11,7,5,3,3,11,29,7,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3600 : ∀ i : ℕ, 0 < i → i ≤ 3600 → IsPrimeDifference (2*i) :=
  extend block3400 3600
    [31,19,17,19,13,11,13,7,5,3,5,3,3,5,3,31,7,5,3,17,29,13,11,23,7,
     5,3,7,5,3,7,5,3,3,13,11,37,7,5,3,17,23,13,11,17,7,5,3,13,7,
     5,3,5,3,7,5,3,31,29,29,37,23,23,19,17,17,13,11,11,7,5,3,3,11,11,
     7,5,3,3,7,5,3,5,3,7,5,3,7,5,3,19,7,5,3,7,5,3,5,3,13,
     11,23,7,5,3,7,5,3,61,7,5,3,13,11,13,7,5,3,5,3,37,13,11,31,7,
     5,3,13,11,19,7,5,3,11,59,7,5,3,31,23,47,19,17,41,13,11,83,7,5,3,
     7,5,3,13,11,17,7,5,3,7,5,3,3,23,29,19,17,23,13,11,17,7,5,3,37,
     7,5,3,19,17,31,13,11,19,7,5,3,11,29,7,5,3,7,5,3,19,13,11,13,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3800 : ∀ i : ℕ, 0 < i → i ≤ 3800 → IsPrimeDifference (2*i) :=
  extend block3600 3800
    [5,3,5,3,3,7,5,3,11,17,7,5,3,19,7,5,3,7,5,3,5,3,7,5,3,
     31,29,41,73,23,47,19,17,29,13,11,23,7,5,3,67,13,11,19,7,5,3,11,11,7,
     5,3,3,13,11,19,7,5,3,11,11,7,5,3,3,17,17,13,11,11,7,5,3,3,19,
     17,79,13,11,73,7,5,3,43,23,61,19,17,73,13,11,67,7,5,3,19,17,37,13,11,
     31,7,5,3,7,5,3,17,41,13,11,53,7,5,3,19,17,23,13,11,17,7,5,3,7,
     5,3,3,19,17,19,13,11,13,7,5,3,5,3,7,5,3,3,11,17,7,5,3,19,7,
     5,3,11,29,7,5,3,7,5,3,7,5,3,13,7,5,3,5,3,7,5,3,3,11,11,
     7,5,3,3,13,11,13,7,5,3,5,3,7,5,3,7,5,3,3,13,11,13,7,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block4000 : ∀ i : ℕ, 0 < i → i ≤ 4000 → IsPrimeDifference (2*i) :=
  extend block3800 4000
    [5,3,37,13,11,31,7,5,3,19,17,19,13,11,13,7,5,3,5,3,7,5,3,43,19,
     17,19,13,11,13,7,5,3,5,3,19,7,5,3,7,5,3,5,3,13,7,5,3,5,3,
     127,13,11,19,7,5,3,7,5,3,5,3,31,13,11,61,7,5,3,13,11,13,7,5,3,
     5,3,3,31,29,31,29,23,61,19,17,19,13,11,13,7,5,3,5,3,31,23,71,19,17,
     71,13,11,59,7,5,3,7,5,3,7,5,3,13,11,41,7,5,3,13,11,23,7,5,3,
     31,13,11,19,7,5,3,7,5,3,5,3,3,5,3,19,17,41,13,11,41,7,5,3,7,
     5,3,13,11,17,7,5,3,19,7,5,3,7,5,3,5,3,13,11,11,7,5,3,3,13,
     11,127,7,5,3,31,29,43,41,23,37,19,17,31,13,11,97,7,5,3,17,17,13,11,11] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block4200 : ∀ i : ℕ, 0 < i → i ≤ 4200 → IsPrimeDifference (2*i) :=
  extend block4000 4200
    [7,5,3,3,7,5,3,23,41,19,17,29,13,11,23,7,5,3,31,13,11,37,7,5,3,
     7,5,3,11,29,7,5,3,13,11,17,7,5,3,7,5,3,3,5,3,19,7,5,3,11,
     59,7,5,3,7,5,3,7,5,3,97,23,41,19,17,29,13,11,23,7,5,3,73,13,11,
     19,7,5,3,7,5,3,5,3,61,7,5,3,13,11,37,7,5,3,19,17,37,13,11,19,
     7,5,3,11,11,7,5,3,3,11,11,7,5,3,3,5,3,7,5,3,31,19,17,43,13,
     11,19,7,5,3,7,5,3,5,3,19,13,11,13,7,5,3,5,3,3,5,3,67,13,11,
     61,7,5,3,7,5,3,13,11,43,7,5,3,41,23,31,19,17,31,13,11,19,7,5,3,
     11,23,7,5,3,7,5,3,19,7,5,3,11,11,7,5,3,3,31,29,31,29,23,31,19] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block4400 : ∀ i : ℕ, 0 < i → i ≤ 4400 → IsPrimeDifference (2*i) :=
  extend block4200 4400
    [17,19,13,11,13,7,5,3,5,3,7,5,3,3,13,11,13,7,5,3,5,3,67,13,11,
     61,7,5,3,7,5,3,47,53,31,29,47,37,23,41,19,17,41,13,11,29,7,5,3,13,
     11,17,7,5,3,31,7,5,3,7,5,3,11,11,7,5,3,3,5,3,31,19,17,61,13,
     11,19,7,5,3,11,17,7,5,3,37,7,5,3,17,17,13,11,11,7,5,3,3,11,23,
     7,5,3,19,13,11,13,7,5,3,5,3,3,13,11,31,7,5,3,7,5,3,17,29,13,
     11,23,7,5,3,7,5,3,13,7,5,3,5,3,13,7,5,3,5,3,7,5,3,43,7,
     5,3,7,5,3,7,5,3,13,11,19,7,5,3,7,5,3,5,3,7,5,3,7,5,3,
     31,7,5,3,19,17,19,13,11,13,7,5,3,5,3,37,19,17,19,13,11,13,7,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block4600 : ∀ i : ℕ, 0 < i → i ≤ 4600 → IsPrimeDifference (2*i) :=
  extend block4400 4600
    [5,3,13,11,11,7,5,3,3,11,17,7,5,3,7,5,3,3,11,23,7,5,3,13,11,
     11,7,5,3,3,5,3,67,19,17,61,13,11,73,7,5,3,7,5,3,31,29,37,31,23,
     31,19,17,43,13,11,19,7,5,3,7,5,3,5,3,19,7,5,3,11,29,7,5,3,13,
     11,17,7,5,3,7,5,3,3,29,29,37,23,23,19,17,17,13,11,11,7,5,3,3,7,
     5,3,5,3,3,17,29,13,11,23,7,5,3,13,11,11,7,5,3,3,7,5,3,11,17,
     7,5,3,79,7,5,3,37,23,67,19,17,61,13,11,79,7,5,3,13,11,43,7,5,3,
     7,5,3,19,17,61,13,11,19,7,5,3,7,5,3,5,3,37,13,11,19,7,5,3,7,
     5,3,5,3,13,11,17,7,5,3,31,7,5,3,7,5,3,13,11,13,7,5,3,5,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block4800 : ∀ i : ℕ, 0 < i → i ≤ 4800 → IsPrimeDifference (2*i) :=
  extend block4600 4800
    [7,5,3,13,11,29,7,5,3,7,5,3,13,11,11,7,5,3,3,17,41,13,11,29,7,
     5,3,37,19,17,19,13,11,13,7,5,3,5,3,3,11,53,7,5,3,19,17,23,13,11,
     17,7,5,3,13,7,5,3,5,3,19,13,11,13,7,5,3,5,3,3,7,5,3,23,41,
     19,17,41,13,11,29,7,5,3,7,5,3,37,13,11,31,7,5,3,7,5,3,7,5,3,
     11,17,7,5,3,7,5,3,3,11,11,7,5,3,3,5,3,3,23,23,19,17,17,13,11,
     11,7,5,3,3,5,3,7,5,3,7,5,3,13,11,29,7,5,3,7,5,3,37,13,11,
     19,7,5,3,11,89,7,5,3,13,11,23,7,5,3,7,5,3,13,7,5,3,5,3,37,
     61,47,31,29,41,61,23,47,19,17,29,13,11,23,7,5,3,37,13,11,31,7,5,3,13] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block5000 : ∀ i : ℕ, 0 < i → i ≤ 5000 → IsPrimeDifference (2*i) :=
  extend block4800 5000
    [11,19,7,5,3,7,5,3,5,3,7,5,3,3,13,11,43,7,5,3,7,5,3,13,11,
     37,7,5,3,17,17,13,11,11,7,5,3,3,11,17,7,5,3,31,7,5,3,23,23,19,
     17,17,13,11,11,7,5,3,3,13,11,19,7,5,3,7,5,3,5,3,7,5,3,19,17,
     17,13,11,11,7,5,3,3,13,11,19,7,5,3,7,5,3,5,3,13,11,17,7,5,3,
     31,7,5,3,7,5,3,13,11,13,7,5,3,5,3,7,5,3,13,11,17,7,5,3,7,
     5,3,3,13,11,61,7,5,3,13,11,13,7,5,3,5,3,37,13,11,31,7,5,3,7,
     5,3,17,23,13,11,17,7,5,3,7,5,3,3,11,17,7,5,3,67,7,5,3,19,17,
     109,13,11,79,7,5,3,7,5,3,37,137,31,29,29,79,23,23,19,17,17,13,11,11,7] (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a030173_R1.H2 := by
  intro first corr d hd
  refine ⟨hd.1,?_⟩
  rcases hd.2 with he | ⟨p,hp,_,eq⟩
  · by_cases small : d ≤ 10000
    · obtain ⟨i,hi⟩ := he
      rw [show d = 2*i by omega]
      exact block5000 i (by have := hd.1; omega) (by omega)
    let k := Nat.sqrt d + 10
    let S := (range (k^3)).filter fun t =>
      k ≤ t ∧ t+d < k^3 ∧ k ≤ t.minFac ∧ k ≤ (t+d).minFac
    have big : 10000 < d := by omega
    have mass := identity (d := d) (k := k) (by unfold k; omega) S
      (fun _ ht => (mem_filter.mp ht).2)
    have h1 := first d big he
    have h2 := corr d big he
    have strict : (S.card:ℤ) < 16 * (↑(S.filter fun t => t.Prime ∧ (t+d).Prime).card : ℤ) := by
      dsimp only [S,k] at *
      omega
    have pos : 0 < (S.filter fun t => t.Prime ∧ (t+d).Prime).card := by omega
    obtain ⟨t,ht⟩ := card_pos.mp pos
    exact ⟨t+d,t,(mem_filter.mp ht).2.2,(mem_filter.mp ht).2.1,by omega⟩
  · exact ⟨p,2,hp,Nat.prime_two,eq⟩

end OMA.R_oeis_a030173_R1_H2_R1
