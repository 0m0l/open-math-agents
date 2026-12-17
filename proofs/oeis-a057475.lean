import OMAStatements.S_oeis_a057475

/- Jon Perry's common-coprimes problem, OEIS A057475. The first disproof
(#16448) found the missing value 49, and #177372 shortened it. We use
their prime-counting argument with an arbitrary modulus and determine the entire image through 256. -/

namespace CommonCoprimes

open Nat Finset OMA.S_oeis_a057475

def unitsTo (x m : ℕ) := ((Icc 1 x).filter (m.Coprime ·)).card

lemma common (n : ℕ) : unitsTo n (n*(n+1)) = a n := by
  simp [unitsTo, a, Nat.coprime_mul_iff_left]

/-- For any positive modulus below 2^d, deleting the primes dividing it
costs strictly fewer than d entries of the list of primes up to x. -/
lemma prime_bound {x m d : ℕ} (hm : 0 < m) (hd : m < 2^d) :
    (primesLE x).card < unitsTo x m + d := by
  have small : 2 ^ m.primeFactors.card ≤ m :=
    (pow_card_le_prod _ _ _ (fun p (hp : p ∈ m.primeFactors) =>
      (prime_of_mem_primeFactors hp).two_le)).trans
      (le_of_dvd hm (prod_primeFactors_dvd m))
  have less := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (small.trans_lt hd)
  have incl : primesLE x ⊆ ((Icc 1 x).filter (m.Coprime ·)) ∪ m.primeFactors := by
    intro p h
    obtain ⟨hx,hp⟩ := mem_primesLE.mp h
    by_cases hpm : p ∣ m
    · exact mem_union_right _ (hp.mem_primeFactors hpm hm.ne')
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hp.one_le,hx⟩, (hp.coprime_iff_not_dvd.mpr hpm).symm⟩)
  have h := (card_le_card incl).trans (card_union_le _ _)
  unfold unitsTo
  omega

/-- A uniform lower estimate on the number of units in a short interval. -/
theorem estimate {x m k d : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hk : x < 2^k) (hd : m < 2^d) : x ≤ k * (unitsTo x m + d) := by
  have hb := prime_bound (x := x) hm hd
  have hc : lcmUpto x ≤ x ^ (primesLE x).card := by
    rw [lcmUpto_eq_prod_pow_log]
    exact prod_le_pow_card _ _ _ (fun p _ => pow_log_le_self p hx.ne')
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^x ≤ (x+1)*lcmUpto x := Chebyshev.two_pow_le_mul_lcmUpto x
    _ ≤ 2^k * (2^k)^(primesLE x).card :=
      Nat.mul_le_mul hk (hc.trans (Nat.pow_le_pow_left hk.le _))
    _ = 2^(k*((primesLE x).card+1)) := by rw [pow_mul, pow_succ]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k (by omega))

private lemma modulus_bound {n k : ℕ} (h : n < 2^k) :
    n*(n+1) < 2^(2*k) := by
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le h h (by positivity)

private lemma growth (t : ℕ) (ht : 12 ≤ t) :
    (t+1)*(244+t+2*(t+1)) < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; nlinarith

lemma tail {n : ℕ} (hn : 4096 ≤ n) : 256 + (log 2 n - 12) < a n := by
  have hn0 : 0 < n := by omega
  let t := log 2 n
  have low : 12 ≤ t := le_log_of_pow_le (by decide) hn
  have high := lt_pow_succ_log_self (by decide : 1 < 2) n
  have h := estimate hn0 (Nat.mul_pos hn0 n.succ_pos) high (modulus_bound high)
  rw [common] at h
  have p := (pow_log_le_self 2 (by omega : n ≠ 0)).trans h
  by_contra! bad
  exact (growth t low).not_ge (p.trans (Nat.mul_le_mul_left (t+1) (by omega)))

/-- Count multiples of d up to x that survive division by the primes in ps. -/
private def sift (x : ℕ) : List ℕ → ℕ → ℕ
  | [], d => x/d
  | p::ps, d => sift x ps d - sift x ps (d.lcm p)

private lemma sift_eq (x : ℕ) (ps : List ℕ) (d : ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    sift x ps d = ((range (x+1)).filter (fun k => k ≠ 0 ∧ d ∣ k ∧ ps.prod.Coprime k)).card := by
  induction ps generalizing d with
  | nil => simpa [sift] using (card_multiples' x d).symm
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [sift, ih d hp.2, ih _ hp.2]
    have split := card_filter_add_card_filter_not
      (s := (range (x+1)).filter (fun k => k ≠ 0 ∧ d ∣ k ∧ ps.prod.Coprime k)) (p := fun k => p ∣ k)
    simp only [filter_filter, List.prod_cons, coprime_mul_iff_left,
      hp.1.coprime_iff_not_dvd, Nat.lcm_dvd_iff] at *
    simp only [and_assoc, _root_.and_left_comm, _root_.and_comm] at *
    omega

private def count (n : ℕ) := sift n (n*(n+1)).primeFactorsList.dedup 1

private lemma fast (x : ℕ) :
    count x = a x := by
  unfold count
  rcases eq_or_ne x 0 with rfl | h
  · simp [sift, a]
  rw [sift_eq _ _ _ (fun _ hp => prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)), ← common]
  unfold unitsTo
  congr 1
  ext k
  have hprod := prod_primeFactorsList (n := x*(x+1)) (by positivity)
  simp only [mem_filter, mem_range, mem_Icc, Nat.coprime_list_prod_left_iff, List.mem_dedup,
    one_dvd, true_and]
  rw [← Nat.coprime_list_prod_left_iff, hprod]
  omega

def missing := [49,50,66,73,76,81,97,102,121,124,134,136,148,152,188,193,208,210,241,242,244,247]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem blocks (i : Fin 128) : ∀ n ∈ List.range' (32*i.val) 32, count n ∉ missing := by
  fin_cases i <;> decide +kernel

theorem omitted (n : ℕ) : a n ∉ missing := by
  by_cases hn : n < 4096
  · have h := blocks ⟨n/32, by omega⟩
    rw [← fast]
    apply h n
    rw [List.mem_range'_1]
    dsimp
    omega
  · have h := tail (by omega : 4096 ≤ n)
    intro e
    have bound : ∀ m ∈ missing, m ≤ 256 := by decide +kernel
    have := bound _ e
    omega

/-- Two bits per value select a search interval for a preimage. The finite
existence check verifies a witness inside the selected interval. -/
private abbrev bands : ℕ := 0x3bf8238c389f86b2b1596ad40897a30d084e59c8a888f651650146454561008006051524859540411154050410050114010000000000000000000000000000000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem represented (i : Fin 257) (hi : i.val ∉ missing) : ∃ n, a n = i.val := by
  suffices ∃ n ∈ List.range' (2*i.val-1+160*((bands >>> (2*i.val))%4)) 170, count n = i.val by
    obtain ⟨n,_,e⟩ := this
    exact ⟨n, (fast n).symm.trans e⟩
  fin_cases i <;> first | exact (hi (by decide)).elim | decide +kernel

end CommonCoprimes

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a057475.main) := by
  intro h
  obtain ⟨n,_,e⟩ := h 49 (by decide)
  exact CommonCoprimes.omitted n (by rw [e]; decide)
