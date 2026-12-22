import OMAReductions.R_Erdos699_erdos_699_R3

/-
# Erdős 699 for all lower indices at least 35

Credit: @sezryo

With the Chebyshev and factorial estimates and the prime window in R3
(@goldjoshua81-dev, building on @TheLittleOne1234, @witeg4 and others).
The three directions of the triangular array are as in the work of van Doorn
and Rocca. For comparison, the interval method and a cutoff of 35 are
discussed at https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic

We count Kummer carries in three products of binomial coefficients. At
each prime power q the three thresholds add up to at most q - 1 + i % q
when the smaller binomial has a carry. This retains contributions from
primes below the target, including incomplete periods, in the size bound.

For 35 ≤ i < 240 the kernel checks exact integer inequalities on intervals
delimited by prime powers, then a single bound for the infinite tail.
For 240 ≤ i < 16384 only the first digit is needed and we group the
indices into intervals. Large i use logarithmic estimates throughout.
The short prime gaps required below the analytic thresholds are certified
by gcds with factorials. No external prime table is assumed.
-/

namespace E699Whole

open Finset

/-- The number of residues strictly above a given threshold, including
the incomplete last period. -/
lemma hits (K q t : ℕ) (hq : 1 < q) :
    (∑ k ∈ range (K+1), if t < k % q then 1 else 0) =
      K/q * (q-1-t) + (K%q-t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.add_div (by omega : 0 < q), Nat.add_mod K 1 q,
      Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    have hk := Nat.mod_lt K (by omega : 0 < q)
    by_cases h : q ≤ K%q+1
    · rw [if_pos h, Nat.mod_eq_sub_mod h, show K%q+1-q = 0 by omega,
        Nat.zero_mod, Nat.add_zero, Nat.add_mul, Nat.one_mul, if_neg (Nat.not_lt_zero t)]
      omega
    · rw [if_neg h, Nat.mod_eq_of_lt (by omega : K%q+1 < q)]
      simp only [Nat.add_zero]
      split <;> omega

lemma threshold_block {n K p : ℕ} {x : ℕ → ℕ} (hp : p.Prime)
    (hx : ∀ k ≤ K, k ≤ x k ∧ x k ≤ n) (t : ℕ → ℕ)
    (ht : ∀ k ≤ K, ∀ q, 1 < q → t q < k%q → q ≤ k%q + (x k - k)%q) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-t (p^d)) + (K % p^d-t (p^d)))) ≤
      (∏ k ∈ range (K+1), (x k).choose k).factorization p := by
  rw [Nat.factorization_prod_apply (fun k hk =>
    (Nat.choose_pos (hx k (Nat.le_of_lt_succ (mem_range.mp hk))).1).ne')]
  calc
    _ = ∑ d ∈ Ico 1 (Nat.log p n+1),
        ∑ k ∈ range (K+1), if t (p^d) < k % p^d then 1 else 0 := by
      refine sum_congr rfl fun d hd => (hits K (p^d) (t (p^d)) ?_).symm
      exact one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      have hK : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [Nat.factorization_choose hp (hx k hK).1
        (Nat.lt_succ_of_le (Nat.log_mono_right (hx k hK).2)), card_filter]
      apply sum_le_sum
      intro d hd
      have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
      split
      · next h => rw [if_pos (ht k hK _ hq h)]
      · exact Nat.zero_le _

lemma fixed_block {n K p x : ℕ} (hp : p.Prime) (hK : K ≤ x) (hx : x ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-x%p^d) + (K % p^d-x%p^d))) ≤
      (∏ k ∈ range (K+1), x.choose k).factorization p := by
  apply threshold_block (x := fun _ => x) hp (fun k hk => ⟨hk.trans hK, hx⟩)
    (fun q => x%q)
  intro k hk q _ h
  by_contra! hlt
  have hh := Nat.add_mod k (x-k) q
  rw [Nat.add_sub_of_le (hk.trans hK), Nat.mod_eq_of_lt hlt] at hh
  omega

lemma rising_block {n K i p : ℕ} (hp : p.Prime) (hK : K ≤ i) (hi : i ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-(p^d-1-(n-i)%p^d)) + (K % p^d-(p^d-1-(n-i)%p^d)))) ≤
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p := by
  apply threshold_block (x := fun k => n-i+k) hp (by intro k hk; omega)
    (fun q => q-1-(n-i)%q)
  intro k hk q _ h
  rw [Nat.add_sub_cancel]
  omega

lemma carry_residue {n i q : ℕ} (hi : i ≤ n) (hq : 1 < q)
    (hc : q ≤ i%q + (n-i)%q) : n%q + q = i%q + (n-i)%q := by
  have h₁ := Nat.mod_lt i (by omega : 0 < q)
  have h₂ := Nat.mod_lt (n-i) (by omega : 0 < q)
  have hh := Nat.add_mod i (n-i) q
  rw [Nat.add_sub_of_le hi, Nat.mod_eq_sub_mod hc,
    Nat.mod_eq_of_lt (by omega : i%q + (n-i)%q - q < q)] at hh
  omega

/-- At large primes, badness rules out a simultaneous carry, so the
three thresholds add to i - 1. At smaller primes, the sum is at most
q - 1 + i % q for each prime power q. -/
lemma digit_sum {n i j p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hij : i ≤ j) (hj : j ≤ n) (hc : p^d ≤ i%p^d + (n-i)%p^d)
    (hbad : i ≤ p → ¬p ∣ n.choose j) :
    j%p^d + (n-j)%p^d + (p^d-1-(n-i)%p^d) ≤
      if p < i then p^d-1+i%p^d else i-1 := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hr := carry_residue (hij.trans hj) hq hc
  have ha := Nat.mod_lt j (show 0 < p^d by omega)
  have hb := Nat.mod_lt (n-j) (show 0 < p^d by omega)
  have hw := Nat.mod_lt (n-i) (show 0 < p^d by omega)
  have hh := Nat.add_mod j (n-j) (p^d)
  rw [Nat.add_sub_of_le hj] at hh
  by_cases lt : j % p^d + (n-j) % p^d < p^d
  · rw [Nat.mod_eq_of_lt lt] at hh
    have := Nat.mod_le i (p^d)
    split <;> omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt lt),
    Nat.mod_eq_of_lt (by omega : j%p^d + (n-j)%p^d - p^d < p^d)] at hh
  by_cases hpi : p < i
  · rw [if_pos hpi]; omega
  exact False.elim (hbad (by omega) (E699B3.dvd_choose_of_digit (e := d) hp hj hd (by omega)))

lemma sum_of_hits {K q a b c z : ℕ} (hq : 1 < q) (ha : a < q) (hb : b < q)
    (hc : c < q) (hs : a+b+c ≤ z) :
    K/q * (3*(q-1)-z) + (3*(K%q)-z) ≤
      K/q * (q-1-a) + (K%q-a) + (K/q * (q-1-b) + (K%q-b)) +
        (K/q * (q-1-c) + (K%q-c)) := by
  have h := Nat.mul_le_mul_left (K/q)
    (show 3*(q-1)-z ≤ q-1-a+(q-1-b)+(q-1-c) by omega)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

lemma digit_gain {n i j p d K m : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hij : i ≤ j) (hj : j ≤ n) (hK : K < i) (hm : m + i ≤ 3*K+1)
    (f : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hbad : i ≤ p → p ∣ n.choose i → ¬p ∣ n.choose j) :
    m * (if p^d ≤ i%p^d + (n-i)%p^d then 1 else 0) + (if p < i then f (p^d) else 0) ≤
      (K / p^d * (p^d-1-j%p^d) + (K % p^d-j%p^d)) +
      (K / p^d * (p^d-1-(n-j)%p^d) + (K % p^d-(n-j)%p^d)) +
      (K / p^d * (p^d-1-(p^d-1-(n-i)%p^d)) + (K % p^d-(p^d-1-(n-i)%p^d))) +
      (if p < i then m else 0) := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  by_cases hc : p^d ≤ i%p^d + (n-i)%p^d
  · have hr := carry_residue (hij.trans hj) hq hc
    have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
    have h := E699B3.dvd_choose_of_digit (e := d) hp (hij.trans hj) hd (by omega)
    have hs := digit_sum hp hd hij hj hc (fun hpi => hbad hpi h)
    have hh := sum_of_hits (K := K) hq (Nat.mod_lt j (by omega)) (Nat.mod_lt (n-j) (by omega))
      (lt_of_le_of_lt (Nat.sub_le (p^d-1) ((n-i)%p^d)) (by omega)) hs
    rw [if_pos hc, Nat.mul_one]
    by_cases hpi : p < i
    · rw [if_pos hpi] at hh
      rw [if_pos hpi, if_pos hpi, Nat.add_comm m]
      exact Nat.add_le_add_right ((hf' (p^d) hq (by omega)).trans hh) _
    · have ht : K < p^d := lt_of_lt_of_le (show K < p by omega) (Nat.le_self_pow (by omega) p)
      simp only [if_neg hpi, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_mul, Nat.zero_add] at hh ⊢
      exact Nat.add_le_add_right ((show m ≤ 3*K-(i-1) by omega).trans hh) _
  rw [if_neg hc, Nat.mul_zero, Nat.zero_add]
  split
  · exact (hf _).trans (Nat.le_add_left _ _)
  · exact Nat.zero_le _

lemma gain_count {n i j p K m : ℕ} (hp : p.Prime) (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1)
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hg : p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m * (n.choose i).factorization p + (if p < i then g p else 0) ≤
      (∏ k ∈ range (K+1), j.choose k).factorization p +
      (∏ k ∈ range (K+1), (n-j).choose k).factorization p +
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p +
      (if p < i then m * Nat.log p n else 0) := by
  have hin : i ≤ n := by omega
  have hn : j ≤ n := by omega
  have hbd : i ≤ p → p ∣ n.choose i → ¬p ∣ n.choose j :=
    fun hpi hi h => hbad ⟨p,hp,hpi,Nat.dvd_gcd hi h⟩
  have h := sum_le_sum (s := Ico 1 (Nat.log p n+1)) (fun d hd =>
    digit_gain hp (mem_Ico.mp hd).1 hij.le hn hK hm f hf hf' hbd)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← card_filter, ← Nat.factorization_choose hp hin (Nat.lt_succ_self (Nat.log p n)),
    sum_const, Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul] at h
  have ha := fixed_block (K := K) hp (by omega) hn
  have hb := fixed_block (K := K) hp (by omega) (Nat.sub_le n j)
  have hc := rising_block (K := K) hp (by omega) hin
  have hle := Nat.add_le_add (Nat.add_le_add ha hb) hc
  by_cases hpi : p < i
  · simp only [if_pos hpi] at h ⊢
    rw [Nat.mul_comm (Nat.log p n)] at h
    exact (Nat.add_le_add_left (hg hpi) _).trans (h.trans (Nat.add_le_add_right hle _))
  simp only [if_neg hpi, sum_const_zero, Nat.mul_zero, Nat.add_zero] at h ⊢
  exact h.trans hle

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_2566.lean#L826-L838 (via LTS Wiki)
lemma prime_product_factorization (P : Finset Nat)
    (primes : ∀ p ∈ P, p.Prime) (exponent : Nat → Nat) (q : Nat) :
    (∏ p ∈ P, p ^ exponent p).factorization q = if q ∈ P then exponent q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (primes p hp).ne_zero)]
  calc
    ∑ p ∈ P, (p ^ exponent p).factorization q =
        ∑ p ∈ P, if p=q then exponent p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(primes p hp).factorization_pow]
      simp [Finsupp.single_apply]
    _ = if q ∈ P then exponent q else 0 := by simp
lemma block_bound_k {K A N : ℕ} {x : ℕ → ℕ} (hA : 2*A = K*(K+1))
    (h : ∀ k ≤ K, x k ≤ N) :
    K.superFactorial * (∏ k ∈ range (K+1), (x k).choose k) ≤ N ^ A := by
  have hd : ∑ k ∈ range (K+1), k = A := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm A, hA, Nat.mul_comm K]
  rw [← Nat.prod_range_succ_factorial, ← prod_mul_distrib, ← hd, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk => by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left (h k (Nat.le_of_lt_succ (mem_range.mp hk))) _)

lemma block_pos_k {K : ℕ} {x : ℕ → ℕ} (h : ∀ k ≤ K, k ≤ x k) :
    0 < ∏ k ∈ range (K+1), (x k).choose k :=
  prod_pos fun k hk => Nat.choose_pos (h k (Nat.le_of_lt_succ (mem_range.mp hk)))

/-- Retaining the contributions of the small primes in the three directions.
The function g can count just the first period, or all prime-power levels. -/
lemma factorial_gain {n i j K m A : ℕ} (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hg : ∀ p : ℕ, p.Prime → p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) ≤
      (n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m := by
  let P := (range i).filter Nat.Prime
  let W := K.superFactorial
  let L := ∏ p ∈ P, p ^ Nat.log p n
  let B := ∏ p ∈ P, p ^ g p
  let X := ∏ k ∈ range (K+1), j.choose k
  let Y := ∏ k ∈ range (K+1), (n-j).choose k
  let Z := ∏ k ∈ range (K+1), (n-i+k).choose k
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hL : 0 < L := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hB : 0 < B := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hX : 0 < X := block_pos_k (x := fun _ => j) (by intro k hk; omega)
  have hY : 0 < Y := block_pos_k (x := fun _ => n-j) (by intro k hk; omega)
  have hZ : 0 < Z := block_pos_k (x := fun k => n-i+k) (by intro k hk; omega)
  have hC := Nat.choose_pos (by omega : i ≤ n)
  have hle : n.choose i ^ m * B ≤ X*Y*Z * L ^ m := by
    apply Nat.le_of_dvd (by positivity)
    apply (Nat.factorization_prime_le_iff_dvd (by positivity : n.choose i ^ m * B ≠ 0)
      (by positivity : X * Y * Z * L ^ m ≠ 0)).mp
    intro p hp
    rw [Nat.factorization_mul (by positivity : n.choose i ^ m ≠ 0) hB.ne',
      Nat.factorization_mul (by positivity : X*Y*Z ≠ 0) (by positivity : L ^ m ≠ 0),
      Nat.factorization_mul (by positivity : X*Y ≠ 0) hZ.ne',
      Nat.factorization_mul hX.ne' hY.ne', Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h := gain_count hp hij hj hK hm f g hf hf' (hg p hp) hbad
    unfold B L
    rw [prime_product_factorization _ hP, prime_product_factorization _ hP]
    simp only [P, mem_filter, mem_range, hp, and_true, mul_ite, Nat.mul_zero]
    exact h
  have ha : W*X ≤ j ^ A := block_bound_k (x := fun _ => j) hA (fun _ _ => le_rfl)
  have hb : W*Y ≤ (n-j) ^ A := block_bound_k (x := fun _ => n-j) hA (fun _ _ => le_rfl)
  have hc : W*Z ≤ n ^ A := block_bound_k (x := fun k => n-i+k) hA (by intro k hk; omega)
  have hquad : j * (n-j) * n * 4 ≤ n ^ 3 := by
    have hsq : j * (n-j) * 4 ≤ n^2 := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hj
      rw [show n-j = j+z by omega, hz]
      nlinarith [Nat.zero_le (z^2)]
    nlinarith only [Nat.mul_le_mul_right n hsq]
  have hv : X*Y*Z * (W^3 * 4^A) ≤ (n^3)^A := by
    calc
      _ = (W*X)*(W*Y)*(W*Z)*4^A := by ring
      _ ≤ j^A * (n-j)^A * n^A * 4^A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
      _ = (j * (n-j) * n * 4)^A := by rw [mul_pow, mul_pow, mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left hquad _
  apply (Nat.mul_le_mul_right _ hle).trans
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hv

lemma range_prime_list (i : ℕ) :
    ((List.range i).filter fun p => decide p.Prime).toFinset = (range i).filter Nat.Prime := by
  ext p
  simp

lemma range_prime_nodup (i : ℕ) :
    ((List.range i).filter fun p => decide p.Prime).Nodup := List.nodup_range.filter _

lemma power_check {P : List ℕ} (hp : ∀ p ∈ P, p.Prime)
    (m D U : ℕ) (hD : P.length*m ≤ D) (xs : List ℕ) (n : ℕ) (hn : 0 < n) :
    ∀ a : ℕ, a ≤ n →
      U < xs.getLastD a ^ (D-P.length*m) →
      ((a :: xs).zip xs).all (fun ab =>
        decide (U * (P.map (fun p => p ^ Nat.log p (ab.2-1))).prod^m < ab.1 ^ D)) = true →
      U * (P.map (fun p => p ^ Nat.log p n)).prod^m < n^D := by
  induction xs with
  | nil =>
    intro a ha hu hnil
    change U < a ^ (D-P.length*m) at hu
    have hL : (P.map (fun p => p ^ Nat.log p n)).prod ≤ n ^ P.length := by
      clear hp hD hu hnil
      induction P with
      | nil => simp
      | cons b P ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (Nat.pow_log_le_self _ hn.ne') ih
    calc
      _ ≤ U * (n ^ P.length)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ < n ^ (D-P.length*m) * (n ^ P.length)^m :=
        Nat.mul_lt_mul_of_pos_right (hu.trans_le (Nat.pow_le_pow_left ha _)) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hD]
  | cons b xs ih =>
    intro a ha hu hs
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases hb : b ≤ n
    · have hl : (b :: xs).getLastD a = xs.getLastD b := List.getLastD_cons
      rw [hl] at hu
      exact ih b hb hu hs.2
    have hL : (P.map (fun p => p ^ Nat.log p n)).prod ≤
        (P.map (fun p => p ^ Nat.log p (b-1))).prod := by
      clear hD ih hu hs
      induction P with
      | nil => simp
      | cons p P ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (hp p (by simp)).pos (Nat.log_mono_right (by omega)))
          (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hL m)).trans_lt
      (hs.1.trans_le (Nat.pow_le_pow_left ha _))

lemma small_size {n i m A U B W L : ℕ} (hn : 8192 ≤ n) (hi0 : 1 ≤ i) (hi : i ≤ 8192)
    (hD : 3*A ≤ i*m)
    (hU : (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * W)
    (hL : U * L^m < n ^ (i*m-3*A))
    (hbad : (n.choose i ^ m * B) * W ≤ (n^3)^A * L^m) : False := by
  have h₁ : (8193-i)*n ≤ 8192 * (n+1-i) := by
    have hmul := Nat.mul_le_mul_right (i-1) hn
    rw [Nat.mul_comm n] at hmul
    have he : (8193-i)+(i-1) = 8192 := by omega
    have he' := congrArg (· * n) he
    rw [Nat.add_mul] at he'
    omega
  have h₂ : (8193-i)^i * n^i ≤ (8192^i * i.factorial) * n.choose i := by
    rw [← mul_pow, Nat.mul_assoc]
    apply (Nat.pow_le_pow_left h₁ i).trans
    rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  have h₃ : n^(i*m) ≤ U * ((n.choose i ^ m * B) * W) := by
    have hpos : 0 < 8193-i := by omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < ((8193-i)^i)^m)
    calc
      _ = ((8193-i)^i * n^i)^m := by rw [mul_pow, ← pow_mul n]
      _ ≤ ((8192^i * i.factorial) * n.choose i)^m := Nat.pow_le_pow_left h₂ _
      _ = (8192^i * i.factorial)^m * n.choose i ^ m := mul_pow _ _ _
      _ ≤ _ := (Nat.mul_le_mul_right (n.choose i ^ m) hU).trans (by apply le_of_eq; ring)
  have h₄ : n^(i*m) < n^(i*m) := by
    calc
      _ ≤ U * ((n^3)^A * L^m) := h₃.trans (Nat.mul_le_mul_left U hbad)
      _ = (U * L^m) * n^(3*A) := by rw [pow_mul]; ring
      _ < n ^ (i*m-3*A) * n^(3*A) :=
        Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos (by omega))
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hD]
  exact lt_irrefl _ h₄

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma low_certificates (i : ℕ) (h1 : 35 ≤ i) (h2 : i ≤ 239) :
  let good (r : ℕ × ℕ × List ℕ) : Bool :=
    let i := r.1
    let U := 2 ^ r.2.1
    let xs := r.2.2
    let K := 2*i/3
    let m := 3*K+1-i
    let A := K*(K+1)/2
    let D := i*m-3*A
    let P := (List.range i).filter (fun p => decide p.Prime)
    let f (q : ℕ) := if i%q = 0 then m else
      min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
    let B := (P.map (fun p => p ^ g p)).prod
    let L (x : ℕ) := (P.map (fun p => p ^ Nat.log p x)).prod
    decide (3*A + P.length*m ≤ i*m) &&
    decide ((8192^i * i.factorial)^m ≤
      U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A)) &&
    decide (U < xs.getLastD 8192 ^ (D-P.length*m)) &&
    ((8192 :: xs).zip xs).all (fun ab => decide (U * L (ab.2-1)^m < ab.1 ^ D))

  ∃ (u : ℕ) (xs : List ℕ), good (i,u,xs) = true := by
  intro good
  let data : List (ℕ × ℕ × List ℕ) := [
    (35, 515, [15625, 24389, 29791, 32768, 59049, 117649, 262144, 531441, 923521, 1771561, 4194304, 8388608, 20511149, 40353607, 62748517, 148035889, 410338673, 887503681, 1977326743, 6103515625, 16983563041, 31381059609, 96889010407, 285311670611, 847288609443, 1801152661463, 4398046511104, 8796093022208]),
    (36, 554, [16807, 29791, 78125, 177147, 531441, 1419857, 4826809, 8388608]),
    (37, 732, [16807, 29791, 78125, 177147, 531441, 1594323, 2097152]),
    (38, 622, [15625, 28561, 50653, 83521, 130321, 279841, 707281, 1594323, 2476099, 4826809, 9765625, 24137569, 47045881, 69343957, 148035889, 410338673, 887503681, 2357947691, 6103515625, 16983563041, 31381059609, 94931877133, 285311670611, 847288609443, 2015993900449, 4398046511104, 14507145975869, 34271896307633, 95367431640625, 281474976710656]),
    (39, 742, [16807, 29791, 59049, 130321, 279841, 823543, 1874161, 4826809, 19487171, 48828125, 148035889, 268435456]),
    (40, 777, [19683, 50653, 130321, 390625, 1048576]),
    (41, 1006, [19683, 50653, 130321, 390625, 524288]),
    (42, 856, [16807, 29791, 68921, 130321, 279841, 823543, 1874161, 4782969, 19487171, 48828125, 134217728, 536870912, 1073741824]),
    (43, 1064, [16807, 29791, 65536, 130321, 279841, 823543, 1953125, 4826809, 19487171, 62748517, 67108864]),
    (44, 923, [15625, 28561, 59049, 79507, 117649, 161051, 279841, 707281, 1771561, 2825761, 4782969, 6436343, 16777216, 40353607, 69343957, 147008443, 282475249, 594823321, 1162261467, 2565726409, 6321363049, 16983563041, 30517578125, 94931877133, 194754273881, 322687697779, 678223072849, 1792160394037, 4398046511104, 8796093022208, 22876792454961, 35184372088832, 95367431640625, 302875106592253, 582622237229761, 1125899906842624, 3937376385699289, 12200509765705829, 25408476896404831, 51185893014090757, 168377826559400929, 505447028499293771, 929293739471222707, 3909821048582988049, 4611686018427387904]),
    (45, 1037, [16807, 29791, 68921, 117649, 262144, 707281, 1874161, 3418801, 6436343, 20511149, 62748517, 148035889, 410338673, 1162261467, 4294967296, 16983563041, 17179869184]),
    (46, 1085, [19683, 50653, 83521, 161051, 390625, 1419857, 3418801, 14348907, 33554432]),
    (47, 1384, [19683, 50653, 83521, 161051, 524288, 1874161, 4194304]),
    (48, 1222, [16807, 29791, 68921, 103823, 161051, 371293, 923521, 2097152, 4826809, 9765625, 28629151, 69343957, 214358881, 594823321, 2357947691, 6975757441, 17249876309, 78310985281, 274877906944]),
    (49, 1391, [16807, 29791, 68921, 117649, 177147, 390625, 1048576, 2825761, 5764801, 20511149, 67108864, 229345007, 536870912]),
    (50, 1356, [24389, 78125, 161051, 707281, 2097152]),
    (51, 1523, [28561, 79507, 262144]),
    (52, 1578, [28561, 65536]),
    (53, 1904, [28561, 65536]),
    (54, 1706, [24389, 79507, 177147, 524288]),
    (55, 1813, [28561, 83521, 131072]),
    (56, 1921, [29791, 32768]),
    (57, 2110, [16384]),
    (58, 2186, []),
    (59, 2584, [16384]),
    (60, 2352, [29791, 32768]),
    (61, 2671, [29791, 32768]),
    (62, 2484, [28561, 103823, 262144]),
    (63, 2706, [29791, 65536]),
    (64, 2805, [29791, 32768]),
    (65, 2969, [16384]),
    (66, 3136, []),
    (67, 3477, [16384]),
    (68, 3248, [29791, 32768]),
    (69, 3513, [16384]),
    (70, 3586, []),
    (71, 4057, [16384]),
    (72, 3783, [32768]),
    (73, 4165, [29791, 32768]),
    (74, 3929, [29791, 65536]),
    (75, 4205, [29791, 65536]),
    (76, 4292, [29791, 32768]),
    (77, 4592, [16384]),
    (78, 4798, [16384]),
    (79, 5210, [16384]),
    (80, 4913, [32768]),
    (81, 5251, [16384]),
    (82, 5217, []),
    (83, 5834, [16384]),
    (84, 5539, [16384]),
    (85, 5726, [16384]),
    (86, 5999, [16384]),
    (87, 6397, []),
    (88, 6520, []),
    (89, 7162, []),
    (90, 6819, [16384]),
    (91, 7004, []),
    (92, 7257, []),
    (93, 7646, []),
    (94, 7767, []),
    (95, 8153, []),
    (96, 8418, []),
    (97, 8951, []),
    (98, 8628, []),
    (99, 8999, []),
    (100, 9073, []),
    (101, 9809, []),
    (102, 9481, []),
    (103, 10071, []),
    (104, 9767, []),
    (105, 10141, []),
    (106, 10240, []),
    (107, 11079, []),
    (108, 10717, []),
    (109, 11352, [16384]),
    (110, 11020, [16384]),
    (111, 11550, [16384]),
    (112, 11685, [16384]),
    (113, 12553, [16384]),
    (114, 12198, [16384]),
    (115, 12477, [16384]),
    (116, 12851, [16384]),
    (117, 13339, [16384]),
    (118, 13466, []),
    (119, 13962, []),
    (120, 14222, []),
    (121, 14671, []),
    (122, 14692, []),
    (123, 15319, []),
    (124, 15460, []),
    (125, 16180, []),
    (126, 16300, []),
    (127, 17003, []),
    (128, 16647, []),
    (129, 17173, []),
    (130, 17341, []),
    (131, 18392, []),
    (132, 17912, []),
    (133, 18192, []),
    (134, 18620, []),
    (135, 19139, []),
    (136, 19326, []),
    (137, 20442, []),
    (138, 20017, []),
    (139, 20818, []),
    (140, 20308, []),
    (141, 20977, []),
    (142, 21195, []),
    (143, 21953, []),
    (144, 22433, []),
    (145, 22732, []),
    (146, 23238, []),
    (147, 23953, []),
    (148, 24122, []),
    (149, 25397, []),
    (150, 24900, []),
    (151, 25794, []),
    (152, 25361, []),
    (153, 26097, []),
    (154, 26290, []),
    (155, 26963, []),
    (156, 27458, []),
    (157, 28326, []),
    (158, 27799, []),
    (159, 28666, []),
    (160, 28860, []),
    (161, 29668, []),
    (162, 30272, []),
    (163, 31227, []),
    (164, 30686, []),
    (165, 31455, []),
    (166, 31660, []),
    (167, 33139, []),
    (168, 32505, []),
    (169, 33199, []),
    (170, 33263, []),
    (171, 34103, []),
    (172, 34276, []),
    (173, 35769, []),
    (174, 35239, []),
    (175, 35584, []),
    (176, 36248, []),
    (177, 37163, []),
    (178, 37383, []),
    (179, 38988, []),
    (180, 38291, []),
    (181, 39366, []),
    (182, 38843, []),
    (183, 39828, []),
    (184, 40118, []),
    (185, 41086, []),
    (186, 41892, []),
    (187, 42408, []),
    (188, 43120, []),
    (189, 43955, []),
    (190, 44086, []),
    (191, 45677, []),
    (192, 44981, []),
    (193, 46129, []),
    (194, 45487, []),
    (195, 46424, []),
    (196, 46605, []),
    (197, 48330, []),
    (198, 47653, []),
    (199, 48841, []),
    (200, 48183, []),
    (201, 49315, []),
    (202, 49635, []),
    (203, 50826, []),
    (204, 51712, []),
    (205, 52222, []),
    (206, 53135, []),
    (207, 54288, []),
    (208, 54550, []),
    (209, 55662, []),
    (210, 56340, []),
    (211, 57474, []),
    (212, 56672, []),
    (213, 57890, []),
    (214, 58182, []),
    (215, 59387, []),
    (216, 60292, []),
    (217, 60820, []),
    (218, 61764, []),
    (219, 63092, []),
    (220, 63393, []),
    (221, 64645, []),
    (222, 65652, []),
    (223, 66950, []),
    (224, 66180, []),
    (225, 67198, []),
    (226, 67414, []),
    (227, 69524, []),
    (228, 68762, []),
    (229, 70193, []),
    (230, 69478, []),
    (231, 70620, []),
    (232, 70926, []),
    (233, 73003, []),
    (234, 72133, []),
    (235, 72654, []),
    (236, 73653, []),
    (237, 75102, []),
    (238, 75488, []),
    (239, 77717, [])]
  have hall : data.all good = true := by
    unfold data good
    decide +kernel
  have hidx : data.map Prod.fst = List.range' 35 205 := by
    unfold data
    decide +kernel
  have hi : i ∈ data.map Prod.fst := by
    rw [hidx, List.mem_range'_1]
    omega
  obtain ⟨⟨j,u,xs⟩,hj,hji⟩ := List.mem_map.mp hi
  change j = i at hji
  subst j
  exact ⟨u,xs,List.all_eq_true.mp hall _ hj⟩

lemma low_conclusion (n i j : ℕ) (hi : 35 ≤ i) (hu : i ≤ 239) (hn : 8192 ≤ n)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨u,xs,hok⟩ := low_certificates i hi hu
  let U := 2 ^ u
  let K := 2*i/3
  let m := 3*K+1-i
  let A := K*(K+1)/2
  let D := i*m-3*A
  let P := (List.range i).filter (fun p => decide p.Prime)
  let f (q : ℕ) := if i%q = 0 then m else
    min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
  let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
  let B := (P.map (fun p => p ^ g p)).prod
  let L (x : ℕ) := (P.map (fun p => p ^ Nat.log p x)).prod
  change (decide (3*A + P.length*m ≤ i*m) &&
    decide ((8192^i * i.factorial)^m ≤
      U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A)) &&
    decide (U < xs.getLastD 8192 ^ (D-P.length*m)) &&
    ((8192 :: xs).zip xs).all (fun ab => decide (U * L (ab.2-1)^m < ab.1 ^ D))) = true at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hD,hU⟩,hfar⟩,hchecks⟩ := hok
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hL : U * L n^m < n^D :=
    power_check hP m D U (by unfold D; omega) xs n (by omega) 8192 hn hfar hchecks
  by_contra hbad
  have hf : ∀ q, f q ≤ m := by
    intro q
    unfold f
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hg (p : ℕ) (_ : p.Prime) (_ : p < i) :
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d) := by
    unfold g
    rw [← List.sum_toFinset (fun d => f (p^d)) (List.nodup_range' 1 (by decide)), List.toFinset_range'_1]
    have hl : Nat.log p (i-1) ≤ Nat.log p n := Nat.log_mono_right (by omega)
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have he : 2 ∣ K*(K+1) := by
    by_cases h : 2 ∣ K
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  have hA : 2*A = K*(K+1) := Nat.mul_div_cancel' he
  have hg' := factorial_gain hij (by omega : 2*j ≤ n) (by unfold K; omega : K < i)
    (by unfold m K; omega : m + i ≤ 3*K+1) hA f g hf
    (by intro q _ h; unfold f; rw [if_neg h]; exact min_le_right _ _) hg hbad
  rw [← range_prime_list i, List.prod_toFinset _ (range_prime_nodup i),
    List.prod_toFinset _ (range_prime_nodup i)] at hg'
  exact small_size hn (by omega : 1 ≤ i) (by omega) (by omega : 3*A ≤ i*m) hU hL hg'

lemma carry_block_floor {s p : ℕ} (hp : 2 ≤ p) (hps : p ≤ 2*s) :
    s ≤ 2*s / p * (p - 1) := by
  have hq : 1 ≤ 2*s / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrem := Nat.mod_lt (2*s) (show 0 < p by omega)
  have h := Nat.mod_add_div (2*s) p
  suffices hh : ∀ u : ℕ, 1 ≤ u → 2*s < p*u+p → s ≤ u*(p-1) from
    hh (2*s / p) hq (by omega)
  intro u hu hlt
  have h' : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have ht := Nat.mul_le_mul_right (p-2) hu
  have ha : u * (p-1) + u = u*p := by
    simpa [Nat.mul_add] using congrArg (u * ·) h'
  have h₂ : u * (p-2) + 2*u = u*p := by
    have hu' := congrArg (u * ·) (Nat.sub_add_cancel (show 2 ≤ p by omega))
    simpa [Nat.mul_add, Nat.mul_comm 2 u] using hu'
  rw [Nat.one_mul] at ht
  rw [Nat.mul_comm p u] at hlt
  omega

lemma first_digits {n i j s : ℕ} (hij : i < j) (hj : 2*j ≤ n)
    (hsi : 2*s < i) (his : i ≤ 3*s+1)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i ^ (3*s) *
      (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3))^s) *
      ((2*s).superFactorial ^ 3 * 4 ^ (s*(2*s+1))) ≤
      (n ^ 3) ^ (s*(2*s+1)) *
       (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ (3*s) := by
  let f (q : ℕ) := if q < i then (if q ≤ 2*s then 1 else 3) * s else 0
  have hf : ∀ q, f q ≤ 3*s := by
    intro q
    unfold f
    split_ifs <;> omega
  have hf' (q : ℕ) (hq : 1 < q) (_ : i%q ≠ 0) :
      f q ≤ 2*s/q * (3*(q-1)-(q-1+i%q)) + (3*(2*s%q)-(q-1+i%q)) := by
    unfold f
    by_cases hqi : q < i
    · rw [if_pos hqi]
      by_cases hqs : q ≤ 2*s
      · rw [if_pos hqs, Nat.one_mul]
        apply (carry_block_floor hq hqs).trans
        apply le_add_right
        apply Nat.mul_le_mul_left
        have := Nat.mod_lt i (by omega : 0 < q)
        omega
      · rw [if_neg hqs, Nat.mod_eq_of_lt (by omega : 2*s < q),
          Nat.mod_eq_sub_mod (by omega : q ≤ i)]
        have h := Nat.mod_le (i-q) q
        omega
    · rw [if_neg hqi]
      exact Nat.zero_le _
  have hg (p : ℕ) (hp : p.Prime) (hpi : p < i) :
      f p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d) := by
    have hlog := Nat.log_pos hp.one_lt (by omega : p ≤ n)
    have hm : 1 ∈ Ico 1 (Nat.log p n+1) := mem_Ico.mpr (by omega)
    simpa only [pow_one] using single_le_sum (f := fun d => f (p^d))
      (fun _ _ => Nat.zero_le _) hm
  have H := factorial_gain hij hj hsi (by omega : 3*s+i ≤ 3*(2*s)+1)
    (by ring : 2*(s*(2*s+1)) = (2*s)*(2*s+1)) f f hf hf' hg hbad
  have he : (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3))^s =
      ∏ p ∈ (range i).filter Nat.Prime, p ^ f p := by
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    have hip := mem_range.mp (mem_filter.mp hp).1
    unfold f
    rw [if_pos hip, pow_mul]
  rw [he]
  exact H

open Real

lemma sf_pos (k : ℕ) : 0 < k.superFactorial := by
  rw [← Nat.prod_range_succ_factorial]
  exact prod_pos fun k _ => Nat.factorial_pos k

/-- Summation by parts, keeping just the linear loss in the logarithm
of the factorial. -/
lemma log_sf_lower (k : ℕ) :
    (k : ℝ) * (k+1) / 2 * (log k - 3/2) ≤ log (k.superFactorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hfact : ((k+1 : ℕ) : ℝ) * log (k+1 : ℕ) - (k+1 : ℕ) ≤
        log ((k+1).factorial : ℝ) := E699N3.T_ge (k+1)
    have hadj : (k : ℝ) * (log (k+1) - log k) ≤ 1 := by
      by_cases hk : k = 0
      · simp [hk]
      have hk' : (0 : ℝ) < k := by positivity
      have h := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ)+1) / k by positivity)
      rw [Real.log_div (by positivity) hk'.ne'] at h
      rw [mul_comm, ← le_div_iff₀ hk']
      exact h.trans (by field_simp; linarith)
    rw [Nat.superFactorial_succ, Nat.cast_mul, Real.log_mul
      (by exact_mod_cast (Nat.factorial_pos (k+1)).ne') (by exact_mod_cast (sf_pos k).ne')]
    push_cast at hfact ⊢
    have h := mul_le_mul_of_nonneg_left hadj (by positivity : 0 ≤ (k : ℝ)+1)
    linarith only [h, ih, hfact]

lemma cap_at_i {n i : ℕ} (hn : 0 < n) :
    (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ≤ n ^ Nat.primeCounting' i := by
  change _ ≤ n ^ Nat.count Nat.Prime i
  rw [Nat.count_eq_card_filter_range, ← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.pow_log_le_self p hn.ne'

lemma cap_positive (n i : ℕ) :
    0 < ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

lemma weight_positive (s i : ℕ) :
    0 < ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

lemma weighted_log {n i j s : ℕ} (hs : 0 < s) (hsi : 2*s < i) (his : i ≤ 3*s+1)
    (hij : i < j) (hj : 2*j ≤ n)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    log (n.choose i : ℝ) ≤
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 +
      (2*(s:ℝ)+1) * (log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2) := by
  let L := ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)
  have hC : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hW : (0:ℝ) < (2*s).superFactorial := by exact_mod_cast sf_pos _
  have hL : 0 < L := cap_positive n i
  have hQ : 0 < Q := weight_positive s i
  have hn : 0 < n := by omega
  have hcast : ((n.choose i : ℝ) ^ (3*s) * (Q:ℝ)^s) *
      (((2*s).superFactorial : ℝ) ^ 3 * 4 ^ (s*(2*s+1))) ≤
      ((n : ℝ)^3) ^ (s*(2*s+1)) * (L:ℝ)^(3*s) :=
    by exact_mod_cast first_digits hij hj hsi his hbad
  have h := log_le_log (by positivity) hcast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow, show (4 : ℝ) = 2^2 by norm_num] at h
  have hl := log_sf_lower (2*s)
  push_cast at h hl
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3*s by positivity)
  linarith only [h, hl]

lemma medium_choose_lower {n i : ℕ} (hi : 240 ≤ i) (hn : 128*i ≤ n) :
    (i:ℝ) * (log n - log i + 0.976) ≤ log (n.choose i : ℝ) := by
  have hI : (240 : ℝ) ≤ i := by exact_mod_cast hi
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT : log (i.factorial : ℝ) ≤ (i : ℝ) * log i - i + log i / 2 + 1 :=
    E699N3.T_le i (by omega)
  have hlog : log i / 2 + 1 ≤ (0.016 : ℝ) * i := by
    have h := E699B3.log_le_lin i (2^8) (by linarith) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hI, E699N3.log2_hi']
  have h₁ : (127/128 : ℝ) * n ≤ (↑(n+1-i) : ℝ) := by
    have h₁' : 127*n ≤ 128*(n+1-i) := by omega
    have h₁'' : (127 : ℝ)*n ≤ 128*↑(n+1-i : ℕ) := by exact_mod_cast h₁'
    linarith only [h₁'']
  have h₂ : ((127/128 : ℝ) * n)^i ≤ (i.factorial : ℝ) * (n.choose i : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) h₁ i).trans
    have h := Nat.pow_sub_le_descFactorial n i
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  have h := log_le_log (by positivity) h₂
  have hc : 0 < n.choose i := Nat.choose_pos (by omega)
  have hf := Nat.factorial_pos i
  rw [log_pow, log_mul (by norm_num) hN.ne', log_mul (by positivity) (by positivity)] at h
  have h₃ : (-0.008 : ℝ) ≤ log (127/128) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (127/128)⁻¹)
    rw [log_inv] at h
    linarith
  linarith only [h, hT, hlog, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i)]

lemma log_choose_lower {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) :
    (i:ℝ) * (log n - log i + 0.893) ≤ log (n.choose i : ℝ) := by
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT : log (i.factorial : ℝ) ≤ (i : ℝ) * log i - i + log i / 2 + 1 :=
    E699N3.T_le i (by omega)
  have hlog : log i / 2 + 1 ≤ (0.001 : ℝ) * i := by
    have h := E699B3.log_le_lin i (2^14) (by linarith) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hI, E699N3.log2_hi']
  have h₁ : (0.9 : ℝ) * n ≤ (↑(n+1-i) : ℝ) := by
    have h₁' : 9*n ≤ 10*(n+1-i) := by omega
    have h₁'' : (9 : ℝ)*n ≤ 10*↑(n+1-i : ℕ) := by exact_mod_cast h₁'
    linarith only [h₁'']
  have h₂ : ((0.9 : ℝ) * n)^i ≤ (i.factorial : ℝ) * (n.choose i : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) h₁ i).trans
    have h := Nat.pow_sub_le_descFactorial n i
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  have h := log_le_log (by positivity) h₂
  have hc : 0 < n.choose i := Nat.choose_pos (by omega)
  have hf := Nat.factorial_pos i
  rw [log_pow, log_mul (by norm_num) hN.ne', log_mul (by positivity) (by positivity)] at h
  have h₃ : (-0.106 : ℝ) ≤ log 0.9 := by
    rw [show (0.9 : ℝ) = 3^2/(2*5) by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith only [E699N3.log3_lo, E699N3.log2_hi', E699N3.log5_hi]
  linarith only [h, hT, hlog, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i)]

lemma medium_comparison {n i j s : ℕ} (hi : 240 ≤ i) (hn : 128*i ≤ n)
    (his : i ≤ 3*s+1) (hsi : 3*s ≤ i+1) (hij : i < j) (hj : 2*j ≤ n)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (i:ℝ) * (0.3263 * (log n - log i) + 0.0004) <
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 := by
  have h₁ := weighted_log (by omega) (by omega) his hij hj hbad
  have h₂ := medium_choose_lower hi hn
  have hI : (240 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs' : (i:ℝ) ≤ 3*s+1 := by exact_mod_cast his
  have hs'' : 3*(s:ℝ) ≤ i+1 := by exact_mod_cast hsi
  have h₃ : log i - log (2*s : ℝ) ≤ 0.410 := by
    have h := E699B3.log_le_lin i (3*s) (by linarith) (by positivity)
    rw [log_mul (by norm_num) hs.ne'] at h
    have hq : (i:ℝ) / (3*s) ≤ 1.0042 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [log_mul (by norm_num) hs.ne']
    linarith only [hq, h, E699N3.log2_lo', E699N3.log3_hi]
  have h₄ : 2*(s:ℝ)+1 ≤ 0.6737 * i := by linarith
  have hlo : 0 ≤ log n - log i :=
    sub_nonneg.mpr (E699N3.log_nat_mono (by omega))
  have hu : log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2 ≤ log n - log i + 1.448 := by
    linarith only [h₃, E699N3.log2_lo']
  have h₅ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(s:ℝ)+1)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ log n - log i + 1.448)
  linarith only [h₁, h₂, h₅, h₆, hI, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hlo]

lemma grid_comparison {n i j s : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n)
    (his : i ≤ 3*s+1) (hsi : 3*s ≤ i+1) (hij : i < j) (hj : 2*j ≤ n)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (i:ℝ) * (0.333 * (log n - log i) - 0.075) <
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 := by
  have h₁ := weighted_log (by omega) (by omega) his hij hj hbad
  have h₂ := log_choose_lower hi hn
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs' : (i:ℝ) ≤ 3*s+1 := by exact_mod_cast his
  have hs'' : 3*(s:ℝ) ≤ i+1 := by exact_mod_cast hsi
  have h₃ : log i - log (2*s : ℝ) ≤ 0.406 := by
    have h := E699B3.log_le_lin i (3*s) (by linarith) (by positivity)
    rw [log_mul (by norm_num) hs.ne'] at h
    have hq : (i:ℝ) / (3*s) ≤ 1.0001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [log_mul (by norm_num) hs.ne']
    linarith only [hq, h, E699N3.log2_lo', E699N3.log3_hi]
  have h₄ : 2*(s:ℝ)+1 ≤ 0.6668 * i := by linarith
  have hlo : 0 ≤ log n - log i :=
    sub_nonneg.mpr (E699N3.log_nat_mono (by omega))
  have hu : log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2 ≤ log n - log i + 1.445 := by
    linarith only [h₃, E699N3.log2_lo']
  have h₅ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(s:ℝ)+1)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ log n - log i + 1.445)
  linarith only [h₁, h₂, h₅, h₆, hI, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hlo]

/-- Divide the full prime-power product by the weights already recovered
in the blocks. A prime above the square root has only its first level. -/
lemma cap_sqrt {n i s : ℕ} (hn : 0 < n) (hsi : 2*s < i) :
    (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n)^3 ≤
      (n ^ Nat.primeCounting' (Nat.sqrt n + 1))^3 *
      (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)) *
      primorial (2*s) ^ 2 := by
  let S := (range i).filter Nat.Prime
  let b := Nat.sqrt n + 1
  let a (p : ℕ) := if p < b then n else 1
  let d (p : ℕ) := if p ≤ 2*s then p else 1
  have ha : ∏ p ∈ S, a p ≤ n ^ Nat.primeCounting' b := by
    unfold a
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right hn
    change _ ≤ Nat.count Nat.Prime b
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2⟩
  have hd : ∏ p ∈ S, d p = primorial (2*s) := by
    unfold d
    rw [← prod_filter]
    change _ = ∏ p ∈ (range (2*s+1)).filter Nat.Prime, p
    apply prod_congr _ (by intros; rfl)
    ext p
    simp only [S, mem_filter, mem_range]
    grind
  rw [← hd]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3)))
  rw [← prod_pow, ← prod_pow, ← prod_pow]
  change (∏ p ∈ S, (p ^ Nat.log p n)^3) ≤
    (∏ p ∈ S, a p ^ 3) * (∏ p ∈ S, p ^ (if p ≤ 2*s then 1 else 3)) * ∏ p ∈ S, d p ^ 2
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have hp0 := hp'.pos
  by_cases hpb : p < b
  · have h : (p ^ Nat.log p n)^3 ≤ n^3 := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hn.ne') _
    unfold a d
    rw [if_pos hpb]
    exact h.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by split <;> positivity)))
  · have hs : n < p^2 := Nat.sqrt_lt'.mp (show Nat.sqrt n < p by unfold b at hpb; omega)
    have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hs
    have h : (p ^ Nat.log p n)^3 ≤ p^3 :=
      Nat.pow_le_pow_left ((Nat.pow_le_pow_right hp0 (by omega : Nat.log p n ≤ 1)).trans_eq
        (pow_one _)) _
    unfold a d
    rw [if_neg hpb, one_pow, one_mul]
    split <;> exact h.trans_eq (by ring)

lemma near_cost {n i s : ℕ} (hn : 0 < n) (hsi : 2*s < i) :
    log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 ≤
    (Nat.primeCounting' (Nat.sqrt n + 1) : ℝ) * log n + 2/3 * log (primorial (2*s) : ℝ) := by
  let L := ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)
  have hL : 0 < L := cap_positive n i
  have hQ : 0 < Q := weight_positive s i
  have hP := primorial_pos (2*s)
  have hc : (L : ℝ)^3 ≤ ((n:ℝ)^Nat.primeCounting' (Nat.sqrt n+1))^3 *
      (Q:ℝ) * (primorial (2*s) : ℝ)^2 := by exact_mod_cast cap_sqrt hn hsi
  have h := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith only [h]

open Real

lemma pi_trivial (x : ℕ) : Nat.primeCounting x ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h : Nat.primesLE x ⊆ Icc 1 x := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h₂.pos, h₁⟩
  simpa using card_le_card h

lemma pc_step (x : ℕ) :
    (Nat.primeCounting (x+1) : ℝ) * log (x+1) - log (primorial (x+1) : ℝ) =
    (Nat.primeCounting x : ℝ) * log (x+1) - log (primorial x : ℝ) := by
  have hprim : primorial (x+1) = primorial x * (if (x+1).Prime then x+1 else 1) := by
    simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have hpc : Nat.primeCounting (x+1) =
      Nat.primeCounting x + (if (x+1).Prime then 1 else 0) := by
    exact Nat.count_succ Nat.Prime (x+1)
  rw [hprim, hpc]
  split_ifs
  · push_cast
    rw [Real.log_mul (by exact_mod_cast primorial_ne_zero x) (by positivity)]
    ring
  · simp

/-- Elementary partial summation. Only the wheel bound from R3 is used. -/
lemma pc_log_primorial (x : ℕ) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤
    log (primorial x : ℝ) + 0.29 * x + 0.71 * (min x 216 : ℕ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    let N := x+1
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos x
    have hstep : (N : ℝ) * (log (N+1) - log N) ≤ 1 := by
      have h := log_le_sub_one_of_pos (show (0:ℝ) < (N+1 : ℝ) / N by positivity)
      rw [log_div (by positivity) hN.ne'] at h
      rw [mul_comm, ← le_div_iff₀ hN]
      exact h.trans (by field_simp; linarith)
    have hlog : 0 ≤ log (N+1) - log N := sub_nonneg.mpr
      (log_le_log hN (by linarith))
    have hpc : (Nat.primeCounting N : ℝ) * log N - log (primorial N : ℝ) =
        (Nat.primeCounting x : ℝ) * log (x+1) - log (primorial x : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using pc_step x
    change (Nat.primeCounting N : ℝ) * log (N+1) ≤
      log (primorial N : ℝ) + 0.29 * N + 0.71 * (min N 216 : ℕ)
    have hn : (N : ℝ) = x + 1 := by simp [N]
    by_cases hx : 216 ≤ x
    · have h := E699B3.prime_bound27' (x := N+1) (by unfold N; omega)
      have hpc' : (Nat.primeCounting N : ℝ) ≤ 0.29 * N := by
        have hN' : 217 ≤ N := by unfold N; omega
        have H : 100 * Nat.primeCounting N ≤ 29 * N := by
          rw [Nat.primeCounting_eq_primeCounting'_succ]
          omega
        have H' : (100 : ℝ) * Nat.primeCounting N ≤ 29 * N := by exact_mod_cast H
        linarith
      have hr := mul_le_mul_of_nonneg_right hpc' hlog
      rw [min_eq_right (by unfold N; omega : 216 ≤ N)]
      rw [min_eq_right hx] at ih
      linarith only [hn, ih, hpc, hr, hstep]
    · have hpc' : (Nat.primeCounting N : ℝ) ≤ N := by exact_mod_cast pi_trivial N
      have hr := mul_le_mul_of_nonneg_right hpc' hlog
      rw [min_eq_left (by unfold N; omega : N ≤ 216)]
      rw [min_eq_left (by omega : x ≤ 216)] at ih
      linarith only [hn, ih, hpc, hr, hstep]

lemma pc_linear (x : ℕ) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤ log (primorial x : ℝ) + 0.29 * x + 154 := by
  have h : ((min x 216 : ℕ) : ℝ) ≤ 216 := by exact_mod_cast min_le_right x 216
  linarith only [pc_log_primorial x, h]

lemma pc_small {x : ℕ} (hx : 400 ≤ x) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤ 2.08 * x := by
  have hprim : log (primorial x : ℝ) ≤ log ((4 : ℝ)^x) :=
    Real.log_le_log (by exact_mod_cast primorial_pos x) (by exact_mod_cast primorial_le_four_pow x)
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hprim
  push_cast at hprim
  have hx' : (400 : ℝ) ≤ x := by exact_mod_cast hx
  linarith only [pc_linear x, hprim, hx',
    mul_le_mul_of_nonneg_left E699N3.log2_hi' (Nat.cast_nonneg (α := ℝ) x)]

lemma base_log {I : ℝ} (hi : 16384 ≤ I) : 9.70 ≤ log I := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^14) (show (2:ℝ)^14 ≤ I by norm_num; linarith)
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h, E699N3.log2_lo']

lemma cheb_error {I : ℝ} (hi : 16384 ≤ I) : 5 * (log I + 1)^2 ≤ 0.036 * I := by
  let y := Real.sqrt I
  have hy : 128 ≤ y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hy2 : y^2 = I := Real.sq_sqrt (by linarith)
  have hy0 : 0 < y := by linarith
  have ht := E699B3.log_le_lin y (2^7) hy0 (by norm_num)
  rw [Real.log_pow] at ht
  push_cast at ht
  have hlog : log I = 2 * log y := by
    rw [← hy2, Real.log_pow]
    norm_num
  have h₁ : log I + 1 ≤ 0.084 * y := by linarith only [hlog, ht, E699N3.log2_hi', hy]
  have h₂ : 0 ≤ log I + 1 := by linarith [base_log hi]
  have h₃ := pow_le_pow_left₀ h₂ h₁ 2
  nlinarith only [hy2, h₃, sq_nonneg y]

lemma pc_large {i : ℕ} (hi : 16384 ≤ i) :
    (Nat.primeCounting' i : ℝ) * log i ≤ 1.444 * i ∧
    (Nat.primeCounting' i : ℝ) ≤ 0.15 * i := by
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hle : (Nat.primeCounting' i : ℝ) * log i ≤
      (Nat.primeCounting i : ℝ) * log (i+1) := by
    have hpc : Nat.primeCounting' i ≤ Nat.primeCounting i :=
      Nat.monotone_primeCounting' (Nat.le_succ _)
    apply mul_le_mul (by exact_mod_cast hpc) (log_le_log (by linarith) (by linarith))
      (log_nonneg (by linarith)) (by positivity)
  have h : (Nat.primeCounting' i : ℝ) * log i ≤ 1.444 * i := by
    linarith only [hle, E699N3.log_primorial_le i, pc_linear i, cheb_error hI, hI]
  exact ⟨h, by linarith only [h, hI,
    mul_le_mul_of_nonneg_left (base_log hI) (Nat.cast_nonneg (Nat.primeCounting' i))]⟩

/-- Chord bound for the logarithm on [1/40,1/2]. -/
lemma log_chord {x : ℝ} (hl : 1/40 ≤ x) (hu : x ≤ 1/2) :
    1.9 + 12.5*x ≤ 9.7 + 2*log x := by
  let a := (1/2 - x) * (40/19)
  let b := (x - 1/40) * (40/19)
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hab : a+b = 1 := by unfold a b; ring
  have hx : a * (1/40) + b * (1/2) = x := by unfold a b; ring
  have h₁ : (-3.69 : ℝ) ≤ log (1/40) := by
    rw [show (1/40 : ℝ) = (2^3*5)⁻¹ by norm_num, Real.log_inv,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast
    linarith only [E699N3.log2_hi', E699N3.log5_hi]
  have h₂ : (-0.694 : ℝ) ≤ log (1/2) := by
    rw [one_div, log_inv]
    linarith only [E699N3.log2_hi']
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1/40 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1/2 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hb hab
  simp only [smul_eq_mul, hx] at h
  linarith only [h, ha, hb, hab, hx, mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hb]

lemma root_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) (hlo : n ≤ 4096*i) :
    1.9 * (i:ℝ) + 12.5 * (Nat.sqrt n : ℝ) ≤ (i:ℝ) * (log n - log i) := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hN : (10:ℝ)*i ≤ n := by exact_mod_cast hn
  have hI0 : (0:ℝ) < i := by linarith
  have hN0 : (0:ℝ) < n := by linarith
  have hu : (2:ℝ) * Nat.sqrt n ≤ i := by
    have hsq : (2 * Nat.sqrt n)^2 ≤ i^2 := by
      nlinarith [Nat.sqrt_le' n, Nat.mul_le_mul_right i hi]
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
  by_cases hx : (Nat.sqrt n : ℝ) / i < 1/40
  · have h := log_le_log (by positivity) hN
    rw [log_mul (by norm_num) hI0.ne'] at h
    have hle : (2.3:ℝ) ≤ log n - log i := by linarith only [h, E699B3.log10_ge]
    rw [div_lt_iff₀ hI0] at hx
    linarith only [hx, hI, mul_le_mul_of_nonneg_left hle hI0.le]
  have h := log_chord (le_of_not_gt hx) ((div_le_iff₀ hI0).mpr (by linarith))
  have ht : (0:ℝ) < Nat.sqrt n := by
    have ht' : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
    exact_mod_cast ht'
  rw [log_div ht.ne' hI0.ne'] at h
  have hs := log_le_log (by positivity : 0 < (Nat.sqrt n : ℝ)^2)
    (show (Nat.sqrt n : ℝ)^2 ≤ n by exact_mod_cast Nat.sqrt_le' n)
  rw [log_pow] at hs
  push_cast at hs
  have hc : 1.9 + 12.5 * ((Nat.sqrt n : ℝ) / i) ≤ log n - log i := by
    linarith only [h, hs, base_log hI]
  have hf := mul_le_mul_of_nonneg_left hc hI0.le
  have hid : (i:ℝ) * (1.9 + 12.5 * ((Nat.sqrt n : ℝ) / i)) =
      1.9 * (i:ℝ) + 12.5 * (Nat.sqrt n : ℝ) := by field_simp
  rw [hid] at hf
  exact hf

lemma count_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) :
    (Nat.primeCounting' (Nat.sqrt n + 1) : ℝ) * log n ≤ 4.16 * (Nat.sqrt n : ℝ) := by
  have ht : 400 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hN : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : n < (Nat.sqrt n+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hle : (n:ℝ) ≤ ((Nat.sqrt n : ℝ)+1)^2 := by exact_mod_cast hs.le
  have h := log_le_log hN hle
  rw [log_pow] at h
  push_cast at h
  rw [← Nat.primeCounting_eq_primeCounting'_succ]
  linarith only [pc_small ht, mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (Nat.sqrt n)))]

lemma low_cost {s i : ℕ} (hi : 16384 ≤ i) (hsi : 3*s ≤ i+1) :
    2/3 * log (primorial (2*s) : ℝ) ≤ 0.52 * i := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hs : (3:ℝ)*s ≤ i+1 := by exact_mod_cast hsi
  have hc := E699N3.log_primorial_le (2*s)
  have hlog : (log (2*s : ℕ) + 1)^2 ≤ (log i + 1)^2 := by
    apply pow_le_pow_left₀
    · have hu := E699N3.log_nat_mono (show 0 ≤ 2*s by omega)
      rw [Nat.cast_zero, Real.log_zero] at hu
      linarith
    · exact add_le_add_left (E699N3.log_nat_mono (show 2*s ≤ i by omega)) _
  push_cast at hc hlog
  linarith only [hc, cheb_error hI, hlog, hI, hs]

lemma far_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 4096*i ≤ n) :
    (Nat.primeCounting' i : ℝ) * log n ≤ (i:ℝ) * (0.333 * (log n - log i) - 0.075) := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0:ℝ) < i := by linarith
  have hN : (2:ℝ)^12*i ≤ n := by norm_num; exact_mod_cast hn
  have h := log_le_log (by positivity) hN
  rw [log_mul (by norm_num) hI0.ne', Real.log_pow] at h
  push_cast at h
  have hl : 8.31 ≤ log n - log i := by linarith only [h, E699N3.log2_lo']
  obtain ⟨hpc,hpc'⟩ := pc_large hi
  linarith only [hpc, mul_le_mul_of_nonneg_left hl hI0.le,
    mul_le_mul_of_nonneg_right hpc' (show 0 ≤ log n - log i by linarith), hI]

/-- No restriction on the larger column is needed above index 16383. -/
theorem large_indices (n i j : ℕ) (hi : 16384 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hn : n ≤ 10*i
  · obtain ⟨p,hp,hlo,hhi⟩ := E699N3.nagura10
      (by simpa only [div_one] using E699N3.LB_L1)
      (by simpa only [div_one] using E699N3.UB_U1) (n-i) (by omega)
    exact E699B3.window (by omega) hij hjn hp (by omega) (by omega)
  by_contra hbad
  let s := (i+1)/3
  have hsi : 3*s ≤ i+1 := by unfold s; omega
  have his : i ≤ 3*s+1 := by unfold s; omega
  have h := grid_comparison hi (by omega) his hsi hij (by omega : 2*j ≤ n) hbad
  by_cases hn' : n ≤ 4096*i
  · have hu := near_cost (by omega : 0 < n) (by omega : 2*s < i)
    have h₁ := root_cost hi (by omega) hn'
    have h₂ := count_cost hi (by omega : 10*i ≤ n)
    have h₃ := low_cost hi hsi
    linarith only [h.trans_le hu, h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]
  · have hl := E699N3.log_nat_mono (cap_at_i (i := i) (by omega : 0 < n))
    rw [Nat.cast_pow, log_pow] at hl
    have hq := log_nonneg (Nat.one_le_cast.mpr (weight_positive s i) :
      (1:ℝ) ≤ ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ))
    linarith only [hl, hq, h, far_cost hi (by omega : 4096*i ≤ n)]

lemma medium_bound {i a b R C : ℕ} (hi : 0 < i) (hR : 0 < R)
    (ha : a ≤ i) (hb : i ≤ b)
    {P : List ℕ} (hnd : P.Nodup) (hp : ∀ p : ℕ, p.Prime → p < i → p ∈ P)
    (hpos : ∀ p ∈ P, 1 ≤ p ∧ p < b)
    (h : (R*b)^(3*P.length) ≤ 2^(C*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod) :
    (R*i)^(3*Nat.primeCounting' i) ≤ 2^(C*i/5) *
      ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3) := by
  let S := (range i).filter Nat.Prime
  let T := P.toFinset
  let w (k p : ℕ) := p ^ (if p ≤ 2*((k+1)/3) then 1 else 3)
  have hS : S ⊆ T := by
    intro p h
    exact List.mem_toFinset.mpr (hp p (mem_filter.mp h).2 (mem_range.mp (mem_filter.mp h).1))
  have hpc : Nat.primeCounting' i = S.card := Nat.count_eq_card_filter_range _ _
  have hT : P.length = T.card := (List.toFinset_card_of_nodup hnd).symm
  have hlen : P.length = S.card + (T \ S).card := by
    rw [hT, card_sdiff_of_subset hS, Nat.add_sub_of_le (card_le_card hS)]
  have hs : (∏ p ∈ S, w b p) ≤ ∏ p ∈ S, w i p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    apply Nat.pow_le_pow_right (mem_filter.mp h).2.pos
    split_ifs <;> omega
  have ht : (∏ p ∈ T \ S, w b p) ≤ (R*b)^(3*(T \ S).card) := by
    rw [pow_mul, ← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    have hp' := hpos p (List.mem_toFinset.mp (mem_sdiff.mp h).1)
    have hbr : b ≤ R*b := Nat.le_mul_of_pos_left _ hR
    exact (Nat.pow_le_pow_right hp'.1 (show (if p ≤ 2*((b+1)/3) then 1 else 3) ≤ 3 by
      split <;> decide)).trans (Nat.pow_le_pow_left (by omega) _)
  rw [hpc]
  have hbp : 0 < b := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (R*b)^(3*(T \ S).card))
  calc
    _ ≤ (R*b)^(3*S.card) * (R*b)^(3*(T \ S).card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R hb) _)
    _ = (R*b)^(3*P.length) := by rw [hlen, Nat.mul_add, pow_add]
    _ ≤ _ := h.trans (by
      rw [← List.prod_toFinset _ hnd, ← prod_sdiff hS, Nat.mul_comm (Finset.prod (T \ S) (w b)),
        Nat.mul_assoc (2 ^ (C*i/5))]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ ha))) (Nat.mul_le_mul hs ht))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
lemma medium_start (i : ℕ) (h1 : 240 ≤ i) (h2 : i ≤ 599) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ P : List ℕ, P.Nodup ∧
      (∀ p : ℕ, p.Prime → p < i → p ∈ P) ∧ (∀ p ∈ P, 1 ≤ p ∧ p < b) ∧
      (512*b)^(3*P.length) ≤ 2^(44*a/5) *
        (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod := by
  let data : List (ℕ × ℕ) := [(240, 241), (242, 244), (245, 250), (251, 257), (258, 268), (269, 277), (278, 283), (284, 293), (294, 311), (312, 334), (335, 359), (360, 389), (390, 424), (425, 467), (468, 523), (524, 599)]
  let sieve := (List.range 599).filter (fun p => decide (2 ≤ p ∧
    p.gcd (min 127 (p-1)).factorial = 1))
  let good (r : ℕ × ℕ) : Bool :=
    let a := r.1
    let b := r.2
    let P := sieve.filter (fun p => decide (p < b))
    decide ((512*b)^(3*P.length) ≤ 2^(44*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod)
  have h : data.all good = true := by
    unfold data good sieve
    decide +kernel
  have hu : ∃ r ∈ data, r.1 ≤ i ∧ i ≤ r.2 := by
    simp only [data, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    omega
  obtain ⟨⟨a,b⟩,hab,ha,hb⟩ := hu
  refine ⟨a,b,ha,hb,sieve.filter (fun p => decide (p < b)),
    (List.nodup_range.filter _).filter _, ?_, ?_, of_decide_eq_true (List.all_eq_true.mp h (a,b) hab)⟩
  · intro p hp hpi
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, decide_eq_true (by omega)⟩
    apply decide_eq_true
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_right _ _) (by have := hp.two_le; omega))⟩
  · intro p h
    simp only [sieve, List.mem_filter, decide_eq_true_eq] at h
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
lemma medium_end (i : ℕ) (h1 : 600 ≤ i) (h2 : i ≤ 16383) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ P : List ℕ, P.Nodup ∧
      (∀ p : ℕ, p.Prime → p < i → p ∈ P) ∧ (∀ p ∈ P, 1 ≤ p ∧ p < b) ∧
      (128*b)^(3*P.length) ≤ 2^(34*a/5) *
        (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod := by
  let data : List (ℕ × ℕ) := [(600, 619), (620, 646), (647, 673), (674, 700), (701, 736), (737, 781), (782, 839), (840, 907), (908, 988), (989, 1087), (1088, 1213), (1214, 1367), (1368, 1558), (1559, 1650), (1651, 1798), (1799, 2121), (2122, 2539), (2540, 3083), (3084, 3821), (3822, 4831), (4832, 6221), (6222, 8215), (8216, 11083), (11084, 15265), (15266, 16383)]
  let sieve := (List.range 16383).filter (fun p => decide (2 ≤ p ∧
    p.gcd (min 127 (p-1)).factorial = 1))
  let good (r : ℕ × ℕ) : Bool :=
    let a := r.1
    let b := r.2
    let P := sieve.filter (fun p => decide (p < b))
    decide ((128*b)^(3*P.length) ≤ 2^(34*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod)
  have h : data.all good = true := by
    unfold data good sieve
    decide +kernel
  have hu : ∃ r ∈ data, r.1 ≤ i ∧ i ≤ r.2 := by
    simp only [data, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    omega
  obtain ⟨⟨a,b⟩,hab,ha,hb⟩ := hu
  refine ⟨a,b,ha,hb,sieve.filter (fun p => decide (p < b)),
    (List.nodup_range.filter _).filter _, ?_, ?_, of_decide_eq_true (List.all_eq_true.mp h (a,b) hab)⟩
  · intro p hp hpi
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, decide_eq_true (by omega)⟩
    apply decide_eq_true
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_right _ _) (by have := hp.two_le; omega))⟩
  · intro p h
    simp only [sieve, List.mem_filter, decide_eq_true_eq] at h
    omega

lemma medium_cost {n i k : ℕ} (hi : 240 ≤ i) (hk : k = 7 ∨ k = 9) (hn : 2^k*i ≤ n)
    (hb : (2^k*i)^(3*Nat.primeCounting' i) ≤ 2^((5*k-1)*i/5) *
      ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3)) :
    log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3) : ℕ) : ℝ) / 3 ≤
    (i:ℝ) * (0.3263 * (log n - log i) + 0.0004) := by
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3)
  let c := Nat.primeCounting' i
  let T := (5*k-1)*i/5
  have hQ : 0 < Q := weight_positive _ _
  have hi0 : 0 < i := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hpc : (c:ℝ) ≤ 0.3263 * i := by
    have hpc : 7 * c ≤ 2 * i := E699B3.prime_bound27' (by omega)
    have hpc' : (7:ℝ) * c ≤ 2 * i := by exact_mod_cast hpc
    linarith only [hpc', Nat.cast_nonneg (α := ℝ) i]
  have hlog : (2:ℝ)^k * i ≤ n := by exact_mod_cast hn
  have h := log_le_log (by positivity) hlog
  rw [log_mul (by positivity) (by positivity), log_pow] at h
  have hcost : (0:ℝ) ≤ log n - (k * log 2 + log i) := sub_nonneg.mpr h
  have h₁ := mul_le_mul_of_nonneg_right hpc hcost
  have hb' : ((2:ℝ)^k*i)^(3*c) ≤ 2^T * (Q:ℝ) := by exact_mod_cast hb
  have h₂ := log_le_log (by positivity) hb'
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity), log_pow] at h₂
  push_cast at h₂
  have hT : 10000*T ≤ 9789*k*i := by
    unfold T
    rcases hk with rfl | rfl <;> omega
  have hT' : (10000:ℝ) * T ≤ 9789*k*i := by exact_mod_cast hT
  have h₃ := mul_le_mul_of_nonneg_right hT' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₄ := E699N3.log_nat_mono (cap_at_i (i := i) hn0)
  rw [Nat.cast_pow, log_pow] at h₄
  change _ ≤ (c:ℝ) * log n at h₄
  linarith only [h₁, h₂, h₃, h₄, Nat.cast_nonneg (α := ℝ) i]

lemma medium_indices (n i j : ℕ) (hi : 240 ≤ i) (hu : i ≤ 16383)
    (hij : i < j) (hj : j ≤ n / 2)
    (hrows : (i < 600 → 512*i ≤ n) ∧ (600 ≤ i → 128*i ≤ n)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  have h := medium_comparison (s := (i+1)/3) hi (by omega : 128*i ≤ n) (by omega) (by omega)
    hij (by omega : 2*j ≤ n) hbad
  by_cases h600 : i < 600
  · obtain ⟨a,b,ha,hb,P,hnd,hp,hpos,hB⟩ := medium_start i hi (by omega)
    have he := medium_bound (by omega : 0 < i) (by norm_num : 0 < 512) ha hb hnd hp hpos
      (C := 44) hB
    exact (not_lt_of_ge (medium_cost (k := 9) hi (by decide) (hrows.1 h600) he)) h
  · obtain ⟨a,b,ha,hb,P,hnd,hp,hpos,hB⟩ := medium_end i (by omega) hu
    have he := medium_bound (by omega : 0 < i) (by norm_num : 0 < 128) ha hb hnd hp hpos
      (C := 34) hB
    exact (not_lt_of_ge (medium_cost (k := 7) hi (by decide) (hrows.2 (by omega)) he)) h

/-- A finite chain of primes. Consecutive entries can be separated either
by a prescribed absolute bound, or by a relative bound. -/
lemma chain_window (d R T : ℕ) (n i : ℕ) (hi : d ≤ i) (hr : R = 0 ∨ n ≤ R*i)
    (xs : List ℕ) (a : ℕ) (ha : a ≤ n) (hn : n < xs.getLastD a)
    (hs : (a :: xs).all (fun p =>
      decide (2 ≤ p ∧ p < T^2 ∧ p.gcd (min (T-1) (p-1)).factorial = 1)) = true)
    (hg : ((a :: xs).zip xs).all (fun t => decide
      (t.2 ≤ t.1+d ∨ (R-1)*(t.2-1) < R*t.1)) = true) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  induction xs generalizing a with
  | nil =>
    change n < a at hn
    omega
  | cons b xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hs
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hg
    rw [List.getLastD_cons] at hn
    by_cases hb : b ≤ n
    · exact ih b hb hn hs.2 hg.2
    have hap : a.Prime := by
      have hh := of_decide_eq_true hs.1
      by_contra h
      let q := a.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq' : q < a := (Nat.not_prime_iff_minFac_lt hh.1).mp h
      have hqT : q < T :=
        lt_of_le_of_lt (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hq.pos).mp
          (Nat.minFac_le_div (by omega) h))) (Nat.sqrt_lt'.mpr hh.2.1)
      have hd : q ∣ a.gcd (min (T-1) (a-1)).factorial :=
        Nat.dvd_gcd (Nat.minFac_dvd a) (Nat.dvd_factorial hq.pos (by omega))
      rw [hh.2.2] at hd
      exact hq.ne_one (Nat.eq_one_of_dvd_one hd)
    refine ⟨a, hap, ha, ?_⟩
    have hgap : b ≤ a+d ∨ (R-1)*(b-1) < R*a := hg.1
    rcases hgap with hg | hg
    · omega
    by_contra! h
    rcases hr with rfl | hr
    · simp at hg
    have hl := Nat.mul_le_mul_left R h
    have hu := Nat.mul_le_mul_left (R-1) (show n ≤ b-1 by omega)
    rw [Nat.mul_add] at hl
    rw [Nat.sub_mul, Nat.one_mul] at hu
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_short (n i : ℕ) (hi : 35 ≤ i) (ha : 2 ≤ n) (hb : n < 8209) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    37, 71, 103, 137, 167, 199, 233, 263, 293, 317, 349, 383,
    409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743,
    773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103,
    1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439,
    1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789,
    1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131,
    2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371, 2399, 2423, 2447,
    2477, 2503, 2531, 2557, 2591, 2621, 2647, 2677, 2711, 2741, 2767, 2801,
    2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3083, 3109, 3137,
    3169, 3203, 3229, 3259, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3467,
    3499, 3533, 3559, 3593, 3623, 3643, 3677, 3709, 3739, 3769, 3803, 3833,
    3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091, 4111, 4139, 4159,
    4177, 4211, 4243, 4273, 4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517,
    4549, 4583, 4603, 4637, 4663, 4691, 4723, 4751, 4783, 4817, 4831, 4861,
    4889, 4919, 4951, 4973, 5003, 5023, 5051, 5081, 5113, 5147, 5179, 5209,
    5237, 5261, 5281, 5309, 5333, 5351, 5381, 5413, 5443, 5477, 5507, 5531,
    5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813, 5843, 5869, 5903,
    5927, 5953, 5987, 6011, 6043, 6073, 6101, 6133, 6163, 6197, 6229, 6263,
    6287, 6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521, 6553, 6581,
    6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6827, 6857, 6883, 6917,
    6949, 6983, 7013, 7043, 7069, 7103, 7129, 7159, 7193, 7219, 7253, 7283,
    7309, 7333, 7351, 7369, 7393, 7417, 7451, 7481, 7507, 7541, 7573, 7607,
    7639, 7673, 7703, 7727, 7759, 7793, 7823, 7853, 7883, 7907, 7937, 7963,
    7993, 8017, 8039, 8069, 8101, 8123, 8147, 8179, 8209]
  refine chain_window 35 0 91 n i hi (by omega) xs 2 ha ?_ ?_ ?_
  · have ht : xs.getLastD 2 = 8209 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_1 (n i : ℕ) (hi : 240 ≤ i) (ha : 8191 ≤ n) (hb : n < 81799)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    8431, 8669, 8893, 9133, 9371, 9601, 9839, 10079, 10313, 10531, 10771, 11003,
    11243, 11483, 11719, 11959, 12197, 12437, 12671, 12911, 13151, 13381, 13619, 13859,
    14087, 14327, 14563, 14797, 15031, 15271, 15511, 15749, 15973, 16193, 16433, 16673,
    16903, 17137, 17377, 17609, 17839, 18077, 18313, 18553, 18793, 19031, 19267, 19507,
    19739, 19979, 20219, 20443, 20681, 20921, 21157, 21397, 21617, 21851, 22091, 22307,
    22543, 22783, 23021, 23251, 23473, 23689, 23929, 24169, 24407, 24631, 24859, 25097,
    25321, 25561, 25801, 26041, 26267, 26501, 26737, 26959, 27197, 27437, 27673, 27901,
    28123, 28351, 28591, 28817, 29033, 29269, 29501, 29741, 29959, 30197, 30431, 30671,
    30911, 31151, 31391, 31627, 31859, 32099, 32327, 32563, 32803, 33037, 33247, 33487,
    33721, 33961, 34183, 34421, 34651, 34883, 35117, 35353, 35593, 35831, 36067, 36307,
    36541, 36781, 37021, 37253, 37493, 37717, 37957, 38197, 38431, 38671, 38903, 39139,
    39373, 39607, 39847, 40087, 40289, 40529, 40763, 40993, 41233, 41467, 41687, 41927,
    42157, 42397, 42611, 42841, 43067, 43291, 43517, 43753, 43991, 44221, 44453, 44687,
    44927, 45161, 45389, 45613, 45853, 46093, 46327, 46567, 46807, 47041, 47279, 47513,
    47743, 47981, 48221, 48449, 48679, 48907, 49139, 49369, 49603, 49843, 50077, 50311,
    50551, 50789, 51001, 51241, 51481, 51721, 51949, 52189, 52391, 52631, 52861, 53101,
    53327, 53551, 53791, 54013, 54251, 54469, 54709, 54949, 55171, 55411, 55639, 55871,
    56101, 56333, 56569, 56809, 57047, 57287, 57527, 57751, 57991, 58231, 58453, 58693,
    58921, 59159, 59399, 59629, 59863, 60103, 60343, 60539, 60779, 61007, 61231, 61471,
    61703, 61933, 62171, 62401, 62639, 62873, 63113, 63353, 63589, 63823, 64063, 64303,
    64513, 64747, 64969, 65203, 65437, 65677, 65899, 66137, 66377, 66617, 66853, 67079,
    67307, 67547, 67783, 68023, 68261, 68501, 68737, 68963, 69203, 69439, 69677, 69911,
    70141, 70381, 70621, 70853, 71089, 71329, 71569, 71809, 72047, 72287, 72503, 72739,
    72977, 73189, 73421, 73651, 73883, 74101, 74323, 74561, 74797, 75037, 75277, 75511,
    75743, 75983, 76213, 76441, 76679, 76919, 77153, 77383, 77621, 77849, 78079, 78317,
    78553, 78791, 79031, 79259, 79493, 79699, 79939, 80177, 80407, 80629, 80863, 81101,
    81331, 81569, 81799]
  refine chain_window 240 512 287 n i hi (by omega) xs 8191 ha ?_ ?_ ?_
  · have ht : xs.getLastD 8191 = 81799 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_2 (n i : ℕ) (hi : 240 ≤ i) (ha : 81799 ≤ n) (hb : n < 159541)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    82039, 82279, 82507, 82729, 82963, 83203, 83443, 83663, 83903, 84143, 84377, 84589,
    84827, 85061, 85297, 85531, 85751, 85991, 86209, 86441, 86677, 86869, 87107, 87337,
    87559, 87797, 88037, 88261, 88499, 88729, 88969, 89209, 89449, 89689, 89923, 90163,
    90403, 90641, 90863, 91099, 91331, 91571, 91811, 92051, 92269, 92507, 92737, 92959,
    93199, 93427, 93637, 93871, 94111, 94351, 94583, 94823, 95063, 95287, 95527, 95747,
    95987, 96223, 96461, 96697, 96931, 97171, 97397, 97613, 97849, 98081, 98321, 98561,
    98801, 99041, 99277, 99497, 99733, 99971, 100207, 100447, 100673, 100913, 101149, 101383,
    101611, 101839, 102079, 102317, 102551, 102769, 103007, 103237, 103471, 103703, 103919, 104149,
    104383, 104623, 104851, 105071, 105277, 105517, 105751, 105983, 106219, 106453, 106693, 106921,
    107137, 107377, 107609, 107843, 108079, 108301, 108541, 108769, 109001, 109229, 109469, 109673,
    109913, 110129, 110359, 110597, 110821, 111053, 111271, 111509, 111733, 111973, 112213, 112429,
    112663, 112901, 113131, 113371, 113591, 113819, 114043, 114281, 114493, 114713, 114941, 115163,
    115399, 115637, 115877, 116113, 116351, 116579, 116819, 117053, 117281, 117517, 117757, 117991,
    118219, 118457, 118691, 118931, 119159, 119389, 119627, 119851, 120091, 120331, 120569, 120779,
    121019, 121259, 121493, 121727, 121967, 122207, 122443, 122663, 122891, 123127, 123341, 123583,
    123821, 124021, 124249, 124493, 124721, 124951, 125183, 125423, 125669, 125899, 126143, 126359,
    126601, 126839, 127081, 127321, 127549, 127781, 128021, 128257, 128489, 128717, 128969, 129221,
    129469, 129719, 129971, 130223, 130477, 130729, 130981, 131231, 131479, 131731, 131969, 132199,
    132439, 132697, 132953, 133213, 133451, 133711, 133967, 134227, 134489, 134753, 135017, 135281,
    135533, 135799, 136057, 136319, 136573, 136841, 137089, 137353, 137597, 137867, 138113, 138373,
    138641, 138899, 139169, 139439, 139709, 139981, 140249, 140521, 140779, 141041, 141311, 141587,
    141863, 142123, 142391, 142657, 142907, 143177, 143443, 143719, 143999, 144271, 144541, 144817,
    145091, 145361, 145643, 145903, 146173, 146449, 146719, 146989, 147263, 147551, 147827, 148091,
    148381, 148669, 148957, 149249, 149533, 149803, 150097, 150383, 150659, 150929, 151213, 151507,
    151799, 152093, 152389, 152681, 152959, 153259, 153557, 153841, 154127, 154423, 154723, 155017,
    155317, 155621, 155921, 156227, 156521, 156823, 157127, 157433, 157739, 158047, 158357, 158663,
    158959, 159233, 159541]
  refine chain_window 240 512 400 n i hi (by omega) xs 81799 ha ?_ ?_ ?_
  · have ht : xs.getLastD 81799 = 159541 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_3 (n i : ℕ) (hi : 240 ≤ i) (ha : 159541 ≤ n) (hb : n < 291443)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    159853, 160163, 160453, 160757, 161071, 161387, 161683, 161999, 162293, 162611, 162917, 163223,
    163543, 163861, 164173, 164477, 164789, 165103, 165397, 165721, 166043, 166363, 166679, 166987,
    167311, 167633, 167953, 168281, 168601, 168913, 169243, 169567, 169891, 170213, 170539, 170873,
    171203, 171539, 171869, 172199, 172519, 172853, 173191, 173501, 173839, 174169, 174491, 174829,
    175141, 175481, 175811, 176153, 176497, 176819, 177131, 177473, 177811, 178151, 178489, 178831,
    179173, 179519, 179849, 180181, 180533, 180883, 181219, 181553, 181903, 182243, 182599, 182957,
    183307, 183661, 184013, 184369, 184727, 185089, 185441, 185797, 186161, 186481, 186841, 187193,
    187559, 187927, 188291, 188653, 189019, 189389, 189757, 190129, 190471, 190843, 191189, 191563,
    191929, 192271, 192637, 193013, 193387, 193763, 194141, 194521, 194899, 195281, 195659, 196039,
    196387, 196771, 197147, 197521, 197893, 198281, 198659, 199039, 199429, 199819, 200201, 200591,
    200983, 201359, 201743, 202129, 202519, 202907, 203293, 203669, 204067, 204461, 204859, 205253,
    205651, 206051, 206447, 206827, 207227, 207629, 208009, 208409, 208807, 209213, 209623, 210031,
    210437, 210839, 211247, 211661, 212057, 212467, 212881, 213289, 213659, 214069, 214483, 214891,
    215309, 215723, 216133, 216553, 216973, 217397, 217823, 218249, 218677, 219103, 219529, 219959,
    220373, 220793, 221219, 221623, 222043, 222461, 222883, 223319, 223757, 224177, 224611, 225037,
    225461, 225889, 226313, 226753, 227191, 227629, 228061, 228479, 228923, 229351, 229799, 230239,
    230683, 231131, 231571, 232013, 232459, 232907, 233357, 233777, 234217, 234673, 235117, 235577,
    236021, 236479, 236917, 237379, 237821, 238267, 238729, 239179, 239641, 240109, 240571, 241037,
    241489, 241951, 242419, 242887, 243343, 243809, 244261, 244733, 245209, 245683, 246151, 246613,
    247087, 247553, 248033, 248509, 248987, 249463, 249947, 250433, 250919, 251393, 251879, 252359,
    252829, 253321, 253811, 254299, 254791, 255259, 255757, 256219, 256721, 257221, 257717, 258211,
    258707, 259213, 259717, 260213, 260723, 261229, 261739, 262237, 262747, 263257, 263761, 264269,
    264787, 265277, 265787, 266297, 266801, 267317, 267833, 268343, 268861, 269387, 269897, 270421,
    270937, 271463, 271981, 272507, 273029, 273551, 274081, 274609, 275147, 275677, 276209, 276739,
    277279, 277813, 278353, 278891, 279431, 279977, 280513, 281053, 281581, 282127, 282679, 283211,
    283763, 284311, 284857, 285377, 285871, 286427, 286987, 287549, 288109, 288661, 289213, 289771,
    290327, 290879, 291443]
  refine chain_window 240 512 540 n i hi (by omega) xs 159541 ha ?_ ?_ ?_
  · have ht : xs.getLastD 159541 = 291443 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_4 (n i : ℕ) (hi : 240 ≤ i) (ha : 291443 ≤ n) (hb : n < 307033)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    291997, 292561, 293129, 293701, 294269, 294829, 295387, 295961, 296519, 297097, 297659, 298237,
    298819, 299401, 299983, 300569, 301153, 301711, 302299, 302891, 303473, 304067, 304663, 305243,
    305839, 306437, 307033]
  refine chain_window 240 512 555 n i hi (by omega) xs 291443 ha ?_ ?_ ?_
  · have ht : xs.getLastD 291443 = 307033 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_5 (n i : ℕ) (hi : 600 ≤ i) (ha : 306437 ≤ n) (hb : n < 952921)
    (hr : n ≤ 128*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    308849, 311279, 313727, 316193, 318683, 321193, 323717, 326257, 328813, 331399, 333997, 336613,
    339263, 341927, 344611, 347317, 350039, 352771, 355549, 358349, 361159, 363989, 366853, 369739,
    372637, 375569, 378523, 381487, 384487, 387509, 390553, 393629, 396719, 399793, 402923, 406093,
    409291, 412493, 415729, 418997, 422291, 425609, 428957, 432323, 435709, 439133, 442579, 446053,
    449563, 453073, 456641, 460231, 463849, 467497, 471179, 474857, 478589, 482351, 486139, 489961,
    493817, 497701, 501617, 505559, 509521, 513533, 517577, 521641, 525739, 529871, 534043, 538249,
    542483, 546739, 551039, 555361, 559709, 564103, 568541, 573007, 577517, 582037, 586609, 591193,
    595843, 600529, 605257, 609997, 614773, 619613, 624487, 629401, 634343, 639337, 644363, 649427,
    654541, 659693, 664879, 670099, 675347, 680657, 686011, 691409, 696853, 702341, 707869, 713417,
    719027, 724651, 730339, 736063, 741859, 747679, 753547, 759467, 765439, 771461, 777479, 783599,
    789749, 795947, 802189, 808481, 814841, 821209, 827639, 834151, 840713, 847321, 853981, 860701,
    867467, 874277, 881159, 888091, 895079, 902119, 909217, 916367, 923581, 930847, 938129, 945481,
    952921]
  refine chain_window 600 128 977 n i hi (by omega) xs 306437 ha ?_ ?_ ?_
  · have ht : xs.getLastD 306437 = 952921 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_6 (n i : ℕ) (hi : 600 ≤ i) (ha : 952921 ≤ n) (hb : n < 2102533)
    (hr : n ≤ 128*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    960419, 967979, 975599, 983267, 991009, 998813, 1006651, 1014571, 1022531, 1030583, 1038691, 1046867,
    1055083, 1063379, 1071743, 1080173, 1088671, 1097237, 1105873, 1114577, 1123351, 1132177, 1141087, 1150063,
    1159091, 1168187, 1177331, 1186597, 1195937, 1205339, 1214827, 1224389, 1234003, 1243717, 1253479, 1263347,
    1273291, 1283297, 1293401, 1303573, 1313827, 1324171, 1334569, 1345051, 1355623, 1366297, 1377043, 1387879,
    1398781, 1409791, 1420891, 1432073, 1443341, 1454701, 1466147, 1477661, 1489297, 1501021, 1512829, 1524707,
    1536683, 1548779, 1560973, 1573237, 1585603, 1598089, 1610659, 1623319, 1636091, 1648963, 1661939, 1675013,
    1688201, 1701493, 1714891, 1728361, 1741969, 1755653, 1769473, 1783391, 1797413, 1811561, 1825819, 1840183,
    1854673, 1869271, 1883989, 1898807, 1913749, 1928813, 1943993, 1959283, 1974701, 1990249, 2005919, 2021711,
    2037619, 2053661, 2069827, 2086111, 2102533]
  refine chain_window 600 128 1451 n i hi (by omega) xs 952921 ha ?_ ?_ ?_
  · have ht : xs.getLastD 952921 = 2102533 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

/-- For every index at least 35, all rows and all admissible larger columns. -/
theorem unbounded_columns (n i j : ℕ) (hi : 35 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have win : (∃ p, p.Prime ∧ p ≤ n ∧ n < p+i) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun ⟨_,hp,hn,hw⟩ => E699B3.window (by omega) hij hjn hp hn hw
  by_cases hbig : 16384 ≤ i
  · exact large_indices n i j hbig hij hjn
  by_cases hn : n < 8192
  · exact win (supply_short n i hi (by omega) (by omega))
  by_cases hs : i < 240
  · exact low_conclusion n i j hi (by omega) (by omega) hij hjn
  by_cases hfar : (i < 600 → 512*i ≤ n) ∧ (600 ≤ i → 128*i ≤ n)
  · exact medium_indices n i j (by omega) (by omega) hij hjn hfar
  apply win
  by_cases h1 : n < 81799
  · exact supply_1 n i (by omega) (by omega) h1 (by omega)
  by_cases h2 : n < 159541
  · exact supply_2 n i (by omega) (by omega) h2 (by omega)
  by_cases h3 : n < 291443
  · exact supply_3 n i (by omega) (by omega) h3 (by omega)
  by_cases h4 : n < 307033
  · exact supply_4 n i (by omega) (by omega) h4 (by omega)
  by_cases h5 : n < 952921
  · exact supply_5 n i (by omega) (by omega) h5 (by omega)
  exact supply_6 n i (by omega) (by omega) (by omega) (by omega)

end E699Whole
namespace OMA.R_Erdos699_erdos_699_R3_H2_R2

/-- The cubic index. -/
def H1 : Prop :=
  ∀ n j : ℕ, 12 < j → j ≤ n / 2 → n^2 ≤ j^3 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- The other indices up to eight. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i ≤ 8 → 4*i < j → j ≤ n / 2 →
    n^(i - Nat.primeCounting' i) ≤ j^i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- Indices from nine to thirty-four. -/
def H3 : Prop :=
  ∀ n i j : ℕ, 9 ≤ i → i ≤ 34 → 4*i < j → j ≤ n / 2 →
    n^(i - Nat.primeCounting' i) ≤ j^i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R3.H2 := by
  intro h3 h8 h34 n i j hi hij hjn
  have hij' : i < j := by omega
  by_cases h35 : 35 ≤ i
  · exact E699Whole.unbounded_columns n i j h35 hij' hjn
  by_contra hbad
  obtain ⟨c,hc,hpi,hpow⟩ := E699B3.counting hi hij' hjn
    (fun p hp hip h => hbad ⟨p,hp,hip,h⟩)
  have hn : 0 < n := by omega
  have hs : n^(i - Nat.primeCounting' i) ≤ j^i := by
    have h : n^c * n^(i-c) ≤ n^c * j^i := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : c ≤ i)]
      exact hpow
    exact (Nat.pow_le_pow_right hn (by omega : i - Nat.primeCounting' i ≤ i-c)).trans
      (Nat.le_of_mul_le_mul_left h (Nat.pow_pos hn))
  by_cases htwo : i ≤ 2
  · have hz : Nat.primeCounting' i = 0 := by
      have h := Nat.monotone_primeCounting' htwo
      exact Nat.eq_zero_of_le_zero (h.trans (by decide))
    rw [hz, Nat.sub_zero] at hs
    have := (Nat.pow_le_pow_iff_left (by omega : i ≠ 0)).mp hs
    omega
  by_cases hthree : i = 3
  · subst i
    have hpc : Nat.primeCounting' 3 = 1 := by decide
    rw [hpc] at hs
    exact hbad (h3 n j (by omega) hjn hs)
  by_cases hsmall : i ≤ 8
  · exact hbad (h8 n i j (by omega) hsmall hij hjn hs)
  exact hbad (h34 n i j (by omega) (by omega) hij hjn hs)

end OMA.R_Erdos699_erdos_699_R3_H2_R2
