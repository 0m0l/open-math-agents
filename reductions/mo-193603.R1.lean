import OMAStatements.S_mo_193603

/-!
For an increasing step from a composite integer, write its factorization as
`p * q * r`, where `p ≥ q` are the two largest prime factors with multiplicity.
If `r ≥ 3`, then `P(r) ≤ Ω(r) q² ≤ (r-2) q²`. Consequently
`P(pqr) ≤ p² + (r-1) q² ≤ pqr` whenever `q ≤ p ≤ (r-1)q`.

The remaining hypotheses ask for a fixed point or a return below the original
input, starting at an explicit composite nonsquare successor. The three cases
are a dominant prime, twice a product of two primes, and a prime just below its
cofactor. In the last case the number of prime factors of the remaining product
gives a further bound on the gap.
-/
namespace OMA.R_mo_193603_R1

private theorem prime_sum {p : ℕ} (hp : p.Prime) :
    p.factorization.sum (fun t e => e * t ^ 2) = p ^ 2 := by
  rw [hp.factorization, Finsupp.sum_single_index (by simp), one_mul]

private theorem product_sum {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization.sum (fun t e => e * t ^ 2) =
      a.factorization.sum (fun t e => e * t ^ 2) +
      b.factorization.sum (fun t e => e * t ^ 2) := by
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]

private theorem sum_le_square (n : ℕ) :
    n.factorization.sum (fun t e => e * t ^ 2) ≤ n ^ 2 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact (prime_sum hp).le
  | mul a b ia ib =>
    by_cases ha : a ≤ 1
    · interval_cases a <;> simp_all
    by_cases hb : b ≤ 1
    · interval_cases b <;> simp_all
    rw [product_sum (by omega) (by omega), mul_pow]
    exact (Nat.add_le_add ia ib).trans (Nat.add_le_mul (by nlinarith) (by nlinarith))

private theorem largest_prime_factor {n : ℕ} (hn : 1 < n) :
    ∃ p m : ℕ, p.Prime ∧ n = p*m ∧ (∀ s, s.Prime → s ∣ n → s ≤ p) := by
  have nonempty := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.max' nonempty
  have mem : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp, ⟨m, hm⟩, _⟩ := Nat.mem_primeFactors.mp mem
  exact ⟨p, m, hp, hm, fun s hs hd => Finset.le_max' _ _ (hs.mem_primeFactors hd (by omega))⟩

private theorem factor_count_bound (l : List ℕ) (hl : ∀ s ∈ l, 2 ≤ s) :
    l.length + 1 ≤ l.prod ∧ (3 ≤ l.prod → l.length + 2 ≤ l.prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail := (ih (fun s hs => hl s (by simp [hs]))).1
    have hmul := Nat.mul_le_mul_right l.prod ha
    simp only [List.prod_cons, List.length_cons]
    constructor
    · omega
    · intro h
      by_cases hsmall : l.prod ≤ 1 <;> omega

private theorem sum_bound_list (l : List ℕ) (q : ℕ)
    (hl : ∀ s ∈ l, s.Prime ∧ s ≤ q) :
    l.prod.factorization.sum (fun t e => e * t ^ 2) ≤ l.length * q ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, haq⟩ := hl a (by simp)
    have ht : ∀ s ∈ l, s.Prime ∧ s ≤ q := fun s hs => hl s (by simp [hs])
    have hpos := List.prod_pos (fun s hs => (ht s hs).1.pos)
    simpa only [List.prod_cons, List.length_cons, product_sum ha.ne_zero hpos.ne',
      prime_sum ha, Nat.succ_mul, Nat.add_comm (l.length * q^2)] using
      Nat.add_le_add (Nat.pow_le_pow_left haq 2) (ih ht)

private theorem cofactor_bounds {r q : ℕ} (hr : 3 ≤ r)
    (hmax : ∀ s : ℕ, s.Prime → s ∣ r → s ≤ q) :
    r.factorization.sum (fun t e => e * t ^ 2) ≤ r.primeFactorsList.length * q ^ 2 ∧
    r.primeFactorsList.length + 2 ≤ r := by
  have hp (s : ℕ) (hs : s ∈ r.primeFactorsList) := Nat.prime_of_mem_primeFactorsList hs
  have hprod := Nat.prod_primeFactorsList (by omega : r ≠ 0)
  constructor
  · simpa only [hprod] using sum_bound_list r.primeFactorsList q (fun s hs =>
      ⟨hp s hs, hmax s (hp s hs) (Nat.dvd_of_mem_primeFactorsList hs)⟩)
  · have h := (factor_count_bound r.primeFactorsList (fun s hs => (hp s hs).two_le)).2
    rw [hprod] at h
    exact h hr

/-- An increasing step at a prime below its cofactor forces a short gap. -/
theorem increasing_gap {p q r v : ℕ} (hpq : q ≤ p) (hr : 3 ≤ r)
    (hpr : p < q*r) (hcount : r.primeFactorsList.length + 2 ≤ r)
    (hv : v ≤ r.primeFactorsList.length * q^2) (hup : p*(q*r) < p^2 + q^2 + v) :
    (r-1)*q < p ∧ (r-1)*(q*r-p) < (r.primeFactorsList.length+1)*q := by
  have hr1 : r-1+1 = r := by omega
  have count : r.primeFactorsList.length + 1 ≤ r-1 := by omega
  have upper := Nat.mul_le_mul_right (q^2) count
  have hlarge : (r-1)*q < p := by
    by_contra! h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hpq
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    have hfactor : p*(q*r) = p^2 + (r-1)*q^2 + a*b := by
      calc
        p*(q*r) = p*(q+(r-1)*q) := by
          have he : q + (r-1)*q = (r-1+1)*q := by ring
          rw [he, hr1, Nat.mul_comm q r]
        _ = p^2 + (r-1)*q^2 + a*b := by
          rw [show (r-1)*q^2 = q*((r-1)*q) by ring, hb, ha]
          ring
    nlinarith only [hfactor, upper, hv, hup, Nat.zero_le (a*b)]
  have hd : p+(q*r-p) = q*r := Nat.add_sub_of_le hpr.le
  have hg : p*(q*r-p) < (r.primeFactorsList.length+1)*q^2 := by
    have h := congrArg (p * ·) hd
    nlinarith only [h, hup, hv]
  refine ⟨hlarge, Nat.lt_of_mul_lt_mul_right (a := q) ?_⟩
  calc
    (r-1)*(q*r-p)*q = ((r-1)*q)*(q*r-p) := by ring
    _ ≤ p*(q*r-p) := Nat.mul_le_mul_right _ hlarge.le
    _ < (r.primeFactorsList.length+1)*q^2 := hg
    _ = (r.primeFactorsList.length+1)*q*q := by ring

/-- A largest prime at least as large as its cofactor. -/
def H1 : Prop :=
  let P : ℕ → ℕ := fun n => n.factorization.sum (fun p e => e * p ^ 2)
  let A : ℕ → ℕ := fun n => if IsSquare (P n) then Nat.sqrt (P n) else P n
  ∀ p m : ℕ, p.Prime → 2 ≤ m → m ≤ p →
    let y := p ^ 2 + P m
    ¬ IsSquare y → ¬ y.Prime →
    ∃ j, A (A^[j] y) = A^[j] y ∨ A^[j] y < p * m

/-- The remaining case with cofactor `2q` has successor `p² + q² + 4`. -/
def H2 : Prop :=
  let P : ℕ → ℕ := fun n => n.factorization.sum (fun p e => e * p ^ 2)
  let A : ℕ → ℕ := fun n => if IsSquare (P n) then Nat.sqrt (P n) else P n
  ∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → p < q * 2 →
    let y := p ^ 2 + q ^ 2 + 4
    ¬ IsSquare y → ¬ y.Prime →
    ∃ j, A (A^[j] y) = A^[j] y ∨ A^[j] y < p * (q * 2)

/-- For larger remaining products the gap `qr-p` is controlled by `Ω(r)`. -/
def H3 : Prop :=
  let P : ℕ → ℕ := fun n => n.factorization.sum (fun p e => e * p ^ 2)
  let A : ℕ → ℕ := fun n => if IsSquare (P n) then Nat.sqrt (P n) else P n
  ∀ p q r : ℕ, p.Prime → q.Prime → q ≤ p → 3 ≤ r →
    (∀ s, s.Prime → s ∣ r → s ≤ q) → (r-1) * q < p → p < q * r →
    (r-1) * (q*r-p) < (r.primeFactorsList.length + 1) * q →
    let y := p ^ 2 + q ^ 2 + P r
    p * (q*r) < y → ¬ IsSquare y → ¬ y.Prime →
    ∃ j, A (A^[j] y) = A^[j] y ∨ A^[j] y < p * (q * r)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_193603.main := by
  intro dominant twice near k hk
  clear hk
  let P : ℕ → ℕ := fun n => n.factorization.sum (fun p e => e * p ^ 2)
  let A : ℕ → ℕ := fun n => if IsSquare (P n) then Nat.sqrt (P n) else P n
  have prime_fixed (p : ℕ) (hp : p.Prime) : A p = p := by
    have hs : IsSquare (p^2) := ⟨p, pow_two p⟩
    simp only [A, P, prime_sum hp, if_pos hs, Nat.sqrt_eq']
  change ∃ m, A (A^[m] k) = A^[m] k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    suffices visit : ∃ j, A (A^[j] (A n)) = A^[j] (A n) ∨ A^[j] (A n) < n by
      obtain ⟨j, hj⟩ := visit
      rw [← Function.iterate_succ_apply] at hj
      rcases hj with fix | lower
      · exact ⟨j+1, fix⟩
      · obtain ⟨i, hi⟩ := ih _ lower
        exact ⟨i+(j+1), by rw [Function.iterate_add_apply A i (j+1) n]; exact hi⟩
    by_cases rise : n < A n
    swap
    · rcases lt_or_eq_of_le (Nat.le_of_not_gt rise) with h | h
      · exact ⟨0, Or.inr h⟩
      · exact ⟨0, Or.inl (congrArg A h)⟩
    have hn : 1 < n := by
      by_contra! h
      interval_cases n <;> simp [A, P] at rise
    have composite : ¬ n.Prime := fun hp => rise.ne (prime_fixed n hp).symm
    have nonsq : ¬ IsSquare (P n) := by
      intro hs
      have hle : Nat.sqrt (P n) ≤ n := by
        simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt (sum_le_square n)
      exact (not_lt_of_ge hle) (by simpa only [A, if_pos hs] using rise)
    have step : A n = P n := if_neg nonsq
    rw [step] at rise ⊢
    by_cases hy : (P n).Prime
    · exact ⟨0, Or.inl (prime_fixed _ hy)⟩
    obtain ⟨p, m, hp, hnprod, hpmax⟩ := largest_prime_factor hn
    have hm : 1 < m := by
      by_contra! h
      interval_cases m <;> simp_all
    have hsum : P n = p^2 + P m := by
      rw [hnprod]
      exact (product_sum hp.ne_zero (by omega)).trans (congrArg (· + P m) (prime_sum hp))
    by_cases dom : m ≤ p
    · rw [hsum, hnprod]
      exact dominant p m hp hm dom (hsum ▸ nonsq) (hsum ▸ hy)
    obtain ⟨q, r, hq, hmprod, hqmax⟩ := largest_prime_factor hm
    have hpq : q ≤ p := hpmax q hq (by rw [hnprod, hmprod]; exact dvd_mul_of_dvd_right (dvd_mul_right q r) p)
    have hpr : p < q*r := hmprod ▸ Nat.lt_of_not_ge dom
    have hrtwo : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> simp_all
    have hcut : n = p*(q*r) := by rw [hnprod, hmprod]
    have hfull : P n = p^2 + q^2 + P r := by
      rw [hsum, hmprod, Nat.add_assoc]
      exact congrArg (p^2 + ·) ((product_sum hq.ne_zero (by omega)).trans
        (congrArg (· + P r) (prime_sum hq)))
    by_cases htwo : r = 2
    · subst r
      have hfour : P 2 = 4 := prime_sum Nat.prime_two
      rw [hfour] at hfull
      rw [hfull, hcut]
      exact twice p q hp hq hpq hpr (hfull ▸ nonsq) (hfull ▸ hy)
    have hr : 3 ≤ r := by omega
    have hmax (s : ℕ) (hs : s.Prime) (hd : s ∣ r) : s ≤ q :=
      hqmax s hs (by rw [hmprod]; exact dvd_mul_of_dvd_right hd q)
    obtain ⟨hbound, hcount⟩ := cofactor_bounds hr hmax
    rw [hfull, hcut] at rise ⊢
    obtain ⟨hedge, hgap⟩ := increasing_gap hpq hr hpr hcount hbound rise
    exact near p q r hp hq hpq hr hmax hedge hpr hgap rise (hfull ▸ nonsq) (hfull ▸ hy)

end OMA.R_mo_193603_R1
