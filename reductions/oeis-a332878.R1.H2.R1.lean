import OMAReductions.R_oeis_a332878_R1

-- Reduction oeis-a332878.R1.H2.R1 of step oeis-a332878.R1.H2
-- Credit: @rothsa

/-! The three claims about primes in A332878 are reduced to two "races" between specific terms.

An odd prime `p` can only be produced with driver `1 + Omega(previous) = p` (the driver `1` only
occurs at the start), and the first time this driver occurs the new term is `p` itself. So `p`
follows the first term with `Omega ≥ p - 1`. If that first term `x` comes after a term with driver
`d ≤ p - 1`, minimality forces `x = d * 2 ^ (p - 1 - Omega d) = o * 2 ^ (p - 1 - Omega o)`, with
`o` the odd part of `d`. So the first term with `Omega ≥ p - 1` is `2 ^ (p - 1)` exactly when, for
each odd `3 ≤ o ≤ p - 1`, the number `o * 2 ^ (p - 1 - Omega o)` comes after `2 ^ (p - 1)`:

* `H1`: the race for `o = 3`: `3 * 2 ^ (p - 2)` comes after `2 ^ (p - 1)`. This is the close one:
  numerically the position of `3 * 2 ^ (p - 2)` is about `1.5` times that of `2 ^ (p - 1)`.
* `H2`: the races for odd `o ≥ 5` (position ratios about `2.25` and more).
Both checked for all odd primes `p ≤ 19` on the first `6 * 10^5` terms.

From the first-record property, Bertrand's postulate gives that every `2 * m` (`m < p`, `m` not an
odd prime) comes no later than `2 ^ (p - 1)`: before `2 ^ (q - 1)` (`q` a prime in `(m, 2m]`) all
multiples of the driver `2 ^ i ≤ q - 1` below `2 ^ (q - 1)` are terms, so either `2 * m` itself or
both `2 ^ (m - 1)` and `3 * 2 ^ (m - 2)` are; each of the latter two is followed by the driver `m`.
Then the primes come in increasing order, `p` follows exactly `2 ^ (p - 1)`, and after `p` the
driver is `2` and the least unused even number is `2 * p` (each `2 * q` with `q < p` prime is used
right after `q`; `2 * p` can only be produced with a driver in `{2, p, 2p}`). The proof only uses
that the terms are distinct and minimal, which follows from the definition. -/

namespace OMA.R_oeis_a332878_R1_H2_R1
open OMA.S_oeis_a332878

/-- The close race: `3 * 2 ^ (p - 2)` (the least number with `p - 1` prime factors that is
divisible by `3`) comes after `2 ^ (p - 1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → a n = 3 * 2 ^ (p - 2) →
    ∃ i, 1 ≤ i ∧ i < n ∧ a i = 2 ^ (p - 1)

/-- The other races: for odd `o` with `5 ≤ o ≤ p - 1`, the least number with `p - 1` prime
factors that is divisible by `o`, namely `o * 2 ^ (p - 1 - Omega o)`, comes after `2 ^ (p - 1)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ o : ℕ, Odd o → 5 ≤ o → o ≤ p - 1 → ∀ n : ℕ, 1 ≤ n →
    a n = o * 2 ^ (p - 1 - Omega o) → ∃ i, 1 ≤ i ∧ i < n ∧ a i = 2 ^ (p - 1)

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_stable (i : ℕ) :
    ∀ k, i ≤ k → (terms k).reverse.getD i 0 = (terms i).reverse.getD i 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih]

lemma getD_terms (i k : ℕ) (h : i ≤ k) : (terms k).reverse.getD i 0 = a (i + 1) := by
  rw [terms_stable i k h, a, Nat.add_sub_cancel, terms_stable i (i + 1) (by omega)]

lemma a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [← getD_terms (k + 1) (k + 1) le_rfl, terms, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by simp [terms_length])]
  simp [terms_length]

lemma a_one : a 1 = 1 := by
  simp [a, terms]

lemma head_terms (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ k => simp [terms, a_succ_succ]

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = m := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ≤ k := by simp [terms_length] at hi; omega
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← getD_terms i k hi', List.getD_eq_getElem _ _ hi]
  · rintro ⟨i, h1, h2, rfl⟩
    have hi : i - 1 < (terms k).reverse.length := by simp [terms_length]; omega
    refine ⟨i - 1, hi, ?_⟩
    rw [← List.getD_eq_getElem _ 0 hi, getD_terms (i - 1) k (by omega)]
    congr 1; omega

lemma next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧ (1 + Omega (l.headD 0)) ∣ next l ∧
      ∀ m, 0 < m → m ∉ l → (1 + Omega (l.headD 0)) ∣ m → next l ≤ m := by
  set d := 1 + Omega (l.headD 0)
  have hne : ({m | 0 < m ∧ m ∉ l ∧ d ∣ m} : Set ℕ).Nonempty := by
    refine ⟨d * (l.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · positivity
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have h2 : l.sum + 1 ≤ d * (l.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m h1 h2 h3 => Nat.sInf_le ⟨h1, h2, h3⟩⟩

/-- The interface: positivity, freshness, divisibility and minimality, in terms of `a`. -/
lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero => simp [a_one]
  | succ k => rw [a_succ_succ]; exact (next_spec _).1

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : (1 + Omega (a n)) ∣ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ, ← head_terms]; exact (next_spec _).2.2.1

lemma a_fresh (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) : a i ≠ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h
  apply (next_spec (terms k)).2.1
  rw [← a_succ_succ, mem_terms]
  exact ⟨i, hi1, hi2, h⟩

lemma a_min (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (hd : (1 + Omega (a n)) ∣ m)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ m) : a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ]
  refine (next_spec (terms k)).2.2.2 m hm ?_ (by rw [head_terms]; exact hd)
  rw [mem_terms]
  rintro ⟨i, h1, h2, h3⟩
  exact hf i h1 h2 h3

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact a_fresh (j - 1) (by omega) i hi (by omega) (by rw [h]; congr 1; omega)
  · exact a_fresh (i - 1) (by omega) j hj (by omega) (by rw [← h]; congr 1; omega)

/-! Facts about `Omega`. -/

lemma Omega_eq_cardFactors (m : ℕ) : Omega m = ArithmeticFunction.cardFactors m := by
  rw [ArithmeticFunction.cardFactors_apply]; rfl

lemma Omega_eq_zero {m : ℕ} (hm : 0 < m) (h : Omega m = 0) : m = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hmem : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
  unfold Omega at h
  rw [List.length_eq_zero_iff.mp h] at hmem
  simp at hmem

lemma Omega_prime {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  simp [Omega, Nat.primeFactorsList_prime hp]

lemma prime_of_Omega_eq_one {m : ℕ} (h : Omega m = 1) : m.Prime := by
  rw [Omega_eq_cardFactors] at h
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h

lemma Omega_two_pow (j : ℕ) : Omega (2 ^ j) = j := by
  simp [Omega, Nat.prime_two.primeFactorsList_pow]

/-! Small terms. -/

lemma a_two : a 2 = 2 := by
  have h1 : a 2 ≤ 2 := a_min 1 le_rfl 2 (by norm_num) (by simp [a_one, Omega])
    (fun i hi1 hi2 => by obtain rfl : i = 1 := by omega
                         simp [a_one])
  have h2 : a 1 ≠ a 2 := a_fresh 1 le_rfl 1 le_rfl le_rfl
  have h3 := a_pos 2 (by norm_num)
  rw [a_one] at h2
  omega

lemma a_three : a 3 = 4 := by
  have hd : (1 + Omega (a 2)) = 2 := by rw [a_two, Omega_prime Nat.prime_two]
  have h1 : a 3 ≤ 4 := a_min 2 (by norm_num) 4 (by norm_num) (by rw [hd]; norm_num)
    (fun i hi1 hi2 => by
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · simp [a_one]
      · simp [a_two])
  have h2 : a 1 ≠ a 3 := a_fresh 2 (by norm_num) 1 le_rfl (by norm_num)
  have h2' : a 2 ≠ a 3 := a_fresh 2 (by norm_num) 2 (by norm_num) le_rfl
  have h3 : 1 + Omega (a 2) ∣ a 3 := a_dvd 2 (by norm_num)
  have h4 := a_pos 3 (by norm_num)
  rw [hd] at h3
  rw [a_one] at h2
  rw [a_two] at h2'
  obtain ⟨c, hc⟩ := h3
  omega

/-! The derivation. -/

/-- The term before an odd prime `p` has `p - 1` prime factors. -/
lemma Omega_before_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (h : a (n + 1) = p) : Omega (a n) = p - 1 := by
  have hd := a_dvd n hn
  rw [h] at hd
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · have h0 : Omega (a n) = 0 := by omega
    have := a_inj hn le_rfl (Omega_eq_zero (a_pos n hn) h0 |>.trans a_one.symm)
    subst this
    rw [a_two] at h; omega
  · omega

/-- After a term with `p - 1` prime factors, if `p` is still unused, comes `p`. -/
lemma prime_after {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hO : Omega (a n) = p - 1)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ p) : a (n + 1) = p := by
  have hd : 1 + Omega (a n) = p := by have := hp.two_le; omega
  have h1 := a_min n hn p hp.pos (by rw [hd]) hf
  have h2 := a_dvd n hn
  rw [hd] at h2
  have h3 := Nat.le_of_dvd (a_pos (n + 1) (by omega)) h2
  omega

/-- The three prime claims, from the first-record property `hF` and the even-number property `hE`. -/
lemma derive
    (hF : ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p - 1 ≤ Omega (a n) →
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = 2 ^ (p - 1))
    (hE : ∀ p : ℕ, p.Prime → 2 < p → ∀ k : ℕ, 1 ≤ k → a k = 2 ^ (p - 1) →
      ∀ m : ℕ, 1 ≤ m → m < p → ¬ (m.Prime ∧ m ≠ 2) → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = 2 * m) :
    OMA.R_oeis_a332878_R1.H2 := by
  -- claim (c), forward direction
  have cfwd : ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k - 1) = 2 ^ (p - 1) := by
    intro p k hp hp2 hk hak
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hO := Omega_before_prime (by omega) hp hp2 hak
    obtain ⟨i, hi1, hin, hai⟩ := hF p hp hp2 n (by omega) hO.ge
    simp only [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hin with rfl | hlt
    · exact hai
    · exfalso
      have hOi : Omega (a i) = p - 1 := by rw [hai, Omega_two_pow]
      have := prime_after hi1 hp hOi (fun j hj1 hj2 hj => by
        have := a_inj hj1 (by omega : 1 ≤ n + 1) (hj.trans hak.symm); omega)
      have := a_inj (by omega : 1 ≤ i + 1) (by omega : 1 ≤ n + 1) (this.trans hak.symm)
      omega
  -- claim (c), backward direction
  have cbwd : ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a (k - 1) = 2 ^ (p - 1) → a k = p := by
    intro p k hp hp2 hk hak
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hak
    refine prime_after (by omega) hp (by rw [hak, Omega_two_pow]) ?_
    intro j hj1 hjn hj
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      rw [a_one] at hj; omega
    have := cfwd p j hp hp2 hj2 hj
    have := a_inj (by omega) (by omega) (this.trans hak.symm)
    omega
  -- claim (b)
  have cord : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
    intro i j hi hj hpi hpj hlt
    by_contra hji
    push Not at hji
    rcases eq_or_lt_of_le hji with rfl | hji
    · omega
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      rw [a_one] at hpj; exact Nat.not_prime_one hpj
    rcases (show a i = 2 ∨ 2 < a i by have := hpi.two_le; omega) with h2 | h2
    · have := a_inj hi (by norm_num) (h2.trans a_two.symm)
      omega
    · have hqi := cfwd (a j) j hpj (by omega) hj2 rfl
      obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF (a i) hpi h2 (j - 1) (by omega)
        (by rw [hqi, Omega_two_pow]; omega)
      have hpi' := cfwd (a i) i hpi h2 (by omega) rfl
      have := a_inj hi'1 (by omega) (hi'3.trans hpi'.symm)
      omega
  -- claim (d), by strong induction on the position
  have csucc : ∀ k p : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k + 1) = 2 * p := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro p hp hp2 hk hak
    have hpred := cfwd p k hp hp2 hk hak
    have hd : 1 + Omega (a k) = 2 := by rw [hak, Omega_prime hp]
    -- every even number below `2 * p` is a term at a position `≤ k`
    have hbelow : ∀ m, 1 ≤ m → m < p → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = 2 * m := by
      intro m hm1 hmp
      by_cases hq : m.Prime ∧ m ≠ 2
      · obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF m hq.1 (by have := hq.1.two_le; omega) (k - 1)
          (by omega) (by rw [hpred, Omega_two_pow]; omega)
        have hqm := cbwd m (i' + 1) hq.1 (by have := hq.1.two_le; omega) (by omega)
          (by simpa using hi'3)
        have hne : i' + 1 ≠ k := by intro h; rw [h] at hqm; omega
        exact ⟨i' + 2, by omega, by omega,
          ih (i' + 1) (by omega) m hq.1 (by have := hq.1.two_le; omega) (by omega) hqm⟩
      · obtain ⟨i, hi1, hi2, hi3⟩ := hE p hp hp2 (k - 1) (by omega) hpred m hm1 hmp hq
        exact ⟨i, hi1, by omega, hi3⟩
    -- `2 * p` is not a term at a position `≤ k`
    have hfresh : ∀ i, 1 ≤ i → i ≤ k → a i ≠ 2 * p := by
      intro i hi1 hik hai
      have hi2 : 2 ≤ i := by
        by_contra h
        obtain rfl : i = 1 := by omega
        rw [a_one] at hai; omega
      have hik' : i ≠ k := by intro h; rw [h, hak] at hai; omega
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      have hdn := a_dvd n (by omega)
      rw [hai] at hdn
      -- the driver divides `2 * p`
      have hcases : 1 + Omega (a n) = 1 ∨ 1 + Omega (a n) = 2 ∨ p ∣ 1 + Omega (a n) := by
        by_cases hpd : p ∣ 1 + Omega (a n)
        · exact Or.inr (Or.inr hpd)
        · have hcop : Nat.Coprime (1 + Omega (a n)) p :=
            (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
          have h2 : 1 + Omega (a n) ∣ 2 := hcop.dvd_of_dvd_mul_right hdn
          rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rcases hcases with h1 | h2 | h3
      · have h0 : Omega (a n) = 0 := by omega
        have := a_inj (by omega) le_rfl (Omega_eq_zero (a_pos n (by omega)) h0 |>.trans a_one.symm)
        subst this
        rw [a_two] at hai; omega
      · have hO : Omega (a n) = 1 := by omega
        have hqn := prime_of_Omega_eq_one hO
        rcases (show a n = 2 ∨ 2 < a n by have := hqn.two_le; omega) with hq2 | hq2
        · have := a_inj (by omega) (by norm_num) (hq2.trans a_two.symm)
          subst this
          rw [a_three] at hai; omega
        · have := ih n (by omega) (a n) hqn hq2 (by
            by_contra h
            obtain rfl : n = 1 := by omega
            rw [a_one] at hq2; omega) rfl
          rw [hai] at this
          have := a_inj (by omega) (by omega) ((Nat.eq_of_mul_eq_mul_left (by norm_num) this).symm.trans
            hak.symm)
          omega
      · have hpos : 0 < 1 + Omega (a n) := by omega
        have := Nat.le_of_dvd hpos h3
        obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF p hp hp2 n (by omega) (by omega)
        have := a_inj hi'1 (by omega) (hi'3.trans hpred.symm)
        omega
    have hle := a_min k (by omega) (2 * p) (by omega) (by rw [hd]; exact dvd_mul_right _ _) hfresh
    have hev := a_dvd k (by omega)
    rw [hd] at hev
    obtain ⟨c, hc⟩ := hev
    by_contra hne
    have hlt : c < p := by omega
    have hc1 : 1 ≤ c := by have := a_pos (k + 1) (by omega); rw [hc] at this; omega
    obtain ⟨i, hi1, hi2, hi3⟩ := hbelow c hc1 hlt
    exact a_fresh k (by omega) i hi1 hi2 (hi3.trans hc.symm)
  exact ⟨cord, fun p k hp hp2 hk => ⟨cfwd p k hp hp2 hk, cbwd p k hp hp2 hk⟩, fun p k => csucc k p⟩

/-! More facts about `Omega`. -/

lemma Omega_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : Omega (x * y) = Omega x + Omega y := by
  simp only [Omega_eq_cardFactors, ArithmeticFunction.cardFactors_mul hx hy]

lemma two_pow_Omega_le (m : ℕ) (hm : 0 < m) : 2 ^ Omega m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · simp [Omega]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hmf := Nat.minFac_prime (show r + 2 ≠ 1 by omega)
    have hdvd := Nat.minFac_dvd (r + 2)
    have hq : 0 < (r + 2) / Nat.minFac (r + 2) := Nat.div_pos (Nat.minFac_le (by omega)) hmf.pos
    have hlt : (r + 2) / Nat.minFac (r + 2) < r + 2 := Nat.div_lt_self (by omega) hmf.one_lt
    have hO : Omega (r + 2) = Omega ((r + 2) / Nat.minFac (r + 2)) + 1 := by
      simp [Omega, Nat.primeFactorsList_add_two]
    have h1 := ih _ hlt hq
    have h2 := hmf.two_le
    have h3 : Nat.minFac (r + 2) * ((r + 2) / Nat.minFac (r + 2)) = r + 2 := Nat.mul_div_cancel' hdvd
    rw [hO, pow_succ]
    calc 2 ^ Omega ((r + 2) / Nat.minFac (r + 2)) * 2
        ≤ ((r + 2) / Nat.minFac (r + 2)) * Nat.minFac (r + 2) := Nat.mul_le_mul h1 h2
      _ = r + 2 := by rw [mul_comm]; exact h3

lemma Omega_lt (m : ℕ) (hm : 0 < m) : Omega m < m :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (two_pow_Omega_le m hm)

lemma Omega_three : Omega 3 = 1 := Omega_prime Nat.prime_three

lemma aux_pow1 (r : ℕ) : r + 5 < 2 ^ (r + 3) := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [pow_succ]; omega

/-- The first term with at least `p - 1` prime factors is `2 ^ (p - 1)`. -/
lemma first_record (h3 : H1) (h5 : H2) :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p - 1 ≤ Omega (a n) →
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = 2 ^ (p - 1) := by
  intro p hp hp2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hO
  by_cases hex : ∃ n', 1 ≤ n' ∧ n' < n ∧ p - 1 ≤ Omega (a n')
  · obtain ⟨n', h1, h2, h3'⟩ := hex
    obtain ⟨i, hi1, hi2, hi3⟩ := ih n' h2 h1 h3'
    exact ⟨i, hi1, by omega, hi3⟩
  push Not at hex
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    rw [a_one] at hO
    simp [Omega] at hO
    omega
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have hs : Omega (a s) < p - 1 := hex s (by omega) (by omega)
  set d := 1 + Omega (a s) with hd_def
  have hdj : d ≤ p - 1 := by omega
  have hdpos : 0 < d := by omega
  have hΩd : Omega d < d := Omega_lt d hdpos
  set y := d * 2 ^ (p - 1 - Omega d) with hy_def
  have hy0 : y ≠ 0 := by positivity
  have hΩy : Omega y = p - 1 := by
    rw [hy_def, Omega_mul (by omega) (by positivity), Omega_two_pow]; omega
  obtain ⟨z, hz⟩ := a_dvd s (by omega)
  have hz0 : z ≠ 0 := by
    rintro rfl; have := a_pos (s + 1) (by omega); rw [hz] at this; simp at this
  have hge : y ≤ a (s + 1) := by
    rw [hz, hy_def]
    apply Nat.mul_le_mul_left
    have h1 : p - 1 ≤ Omega d + Omega z := by
      rw [← Omega_mul (by omega) hz0, ← hz]; exact hO
    calc 2 ^ (p - 1 - Omega d) ≤ 2 ^ Omega z := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ z := two_pow_Omega_le z (Nat.pos_of_ne_zero hz0)
  have hle : a (s + 1) ≤ y := by
    refine a_min s (by omega) y (Nat.pos_of_ne_zero hy0) (dvd_mul_right _ _) ?_
    intro i hi1 hi2 hai
    have := hex i hi1 (by omega)
    rw [hai, hΩy] at this
    omega
  have hay : a (s + 1) = y := le_antisymm hle hge
  obtain ⟨e, o, ho, hdeo⟩ := Nat.exists_eq_two_pow_mul_odd (show d ≠ 0 by omega)
  have ho0 : o ≠ 0 := by rintro rfl; simp at ho
  have hΩd' : Omega d = e + Omega o := by
    rw [hdeo, Omega_mul (by positivity) ho0, Omega_two_pow]
  have hy' : y = o * 2 ^ (p - 1 - Omega o) := by
    rw [hy_def, hΩd', hdeo, mul_comm (2 ^ e) o, mul_assoc, ← pow_add]
    congr 2; omega
  have hod : o ≤ d := by
    rw [hdeo]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hcase : o = 1 ∨ o = 3 ∨ 5 ≤ o := by
    obtain ⟨t, ht⟩ := ho
    omega
  rcases hcase with rfl | rfl | h5o
  · refine ⟨s + 1, by omega, le_rfl, ?_⟩
    rw [hay, hy']; simp [Omega]
  · obtain ⟨i, hi1, hi2, hi3⟩ := h3 p hp hp2 (s + 1) (by omega) (by
      rw [hay, hy', Omega_three, show p - 1 - 1 = p - 2 by omega])
    exact ⟨i, hi1, by omega, hi3⟩
  · obtain ⟨i, hi1, hi2, hi3⟩ := h5 p hp hp2 o ho h5o (by omega) (s + 1) (by omega) (by
      rw [hay, hy'])
    exact ⟨i, hi1, by omega, hi3⟩

/-- The even numbers below `2 * p`, other than the `2 * q` for odd primes `q`, come no later than
`2 ^ (p - 1)`. Uses the first-record property and Bertrand's postulate. -/
lemma even_below
    (hF : ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p - 1 ≤ Omega (a n) →
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = 2 ^ (p - 1)) :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ k : ℕ, 1 ≤ k → a k = 2 ^ (p - 1) →
      ∀ m : ℕ, 1 ≤ m → m < p → ¬ (m.Prime ∧ m ≠ 2) → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = 2 * m := by
  intro p hp hp2 k hk hak m hm1 hmp hmq
  have h4 : 4 ≤ 2 ^ (p - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk3 : 3 ≤ k := by
    by_contra h
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [a_one] at hak; omega
    · rw [a_two] at hak; omega
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
  · exact ⟨2, by norm_num, by omega, a_two⟩
  · exact ⟨3, by norm_num, hk3, a_three⟩
  have hmnp : ¬ m.Prime := fun h => hmq ⟨h, by omega⟩
  have hm4 : 4 ≤ m := by
    by_contra h
    obtain rfl : m = 3 := by omega
    exact hmnp Nat.prime_three
  -- a prime `q` with `m < q ≤ min p (2 m)`
  obtain ⟨q, hq, hmq', hq2m, hqp⟩ : ∃ q, q.Prime ∧ m < q ∧ q ≤ 2 * m ∧ q ≤ p := by
    by_cases hp2m : p ≤ 2 * m
    · exact ⟨p, hp, hmp, hp2m, le_rfl⟩
    · obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      exact ⟨q, hq, h1, h2, by omega⟩
  have hq5 : 5 ≤ q := by omega
  -- the position `s + 1` of `2 ^ (q - 1)`
  obtain ⟨t, ht1, htk, hat⟩ := hF q hq (by omega) k hk (by rw [hak, Omega_two_pow]; omega)
  have h4q : 4 ≤ 2 ^ (q - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht2 : 2 ≤ t := by
    by_contra h
    obtain rfl : t = 1 := by omega
    rw [a_one] at hat; omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : Omega (a s) < q - 1 := by
    by_contra h
    obtain ⟨i, hi1, hi2, hi3⟩ := hF q hq (by omega) s (by omega) (by omega)
    have := a_inj hi1 (by omega) (hi3.trans hat.symm)
    omega
  have hD := a_dvd s (by omega)
  rw [hat] at hD
  obtain ⟨i, hiq, hDi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hD
  have hDle : 2 ^ i ≤ 2 * m - 1 := by omega
  -- every multiple of `2 ^ i` below `2 ^ (q - 1)` is a term at a position `≤ s`
  have hcover : ∀ y, 0 < y → 2 ^ i ∣ y → y < 2 ^ (q - 1) → ∃ j, 1 ≤ j ∧ j ≤ s ∧ a j = y := by
    intro y hy0 hyd hylt
    by_contra hne
    push Not at hne
    have := a_min s (by omega) y hy0 (by rw [hDi]; exact hyd) hne
    rw [hat] at this
    omega
  have h2m : 2 * m < 2 ^ (q - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 5 := ⟨q - 5, by omega⟩
    have := aux_pow1 r
    rw [show r + 5 - 1 = (r + 3) + 1 by omega, pow_succ]
    omega
  by_cases hdiv : 2 ^ i ∣ 2 * m
  · obtain ⟨j, hj1, hj2, hj3⟩ := hcover (2 * m) (by omega) hdiv h2m
    exact ⟨j, hj1, by omega, hj3⟩
  -- otherwise `m` is reached twice as a driver, from `2 ^ (m - 1)` and `3 * 2 ^ (m - 2)`
  have him : i ≤ m - 2 := by
    have h1 : 2 ^ i < 2 ^ (m - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
      have h' : r + 4 ≤ 2 ^ (r + 2) := by
        rcases r with _ | r
        · norm_num
        · have := aux_pow1 r
          rw [show r + 1 + 2 = r + 3 by omega]; omega
      calc 2 ^ i ≤ 2 * (r + 4) - 1 := hDle
        _ < 2 ^ (r + 4 - 1) := by
          rw [show r + 4 - 1 = (r + 2) + 1 by omega, pow_succ]
          omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  set u := 2 ^ (m - 2) with hu
  have hu0 : 0 < u := by positivity
  have hm1' : 2 ^ (m - 1) = 2 * u := by
    rw [hu, ← pow_succ']; congr 1; omega
  have hdvd1 : 2 ^ i ∣ 2 * u := by
    rw [← hm1']; exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd2 : 2 ^ i ∣ 3 * u := Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 him) 3
  have hlt2 : 4 * u ≤ 2 ^ (q - 1) := by
    rw [hu, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨j1, hj11, hj12, hj13⟩ := hcover (2 * u) (by omega) hdvd1 (by omega)
  obtain ⟨j2, hj21, hj22, hj23⟩ := hcover (3 * u) (by omega) hdvd2 (by omega)
  have hΩ1 : Omega (a j1) = m - 1 := by
    rw [hj13, ← hm1', Omega_two_pow]
  have hΩ2 : Omega (a j2) = m - 1 := by
    rw [hj23, hu, Omega_mul (by norm_num) (by positivity), Omega_three, Omega_two_pow]; omega
  have hjj : j1 ≠ j2 := by
    rintro rfl; rw [hj13] at hj23; omega
  by_contra hno
  push Not at hno
  -- after a term with `m - 1` prime factors (at a position `≤ s`), the next term is `m`
  have hnext : ∀ j, 1 ≤ j → j ≤ s → Omega (a j) = m - 1 → a (j + 1) = m := by
    intro j hj1 hjs hjO
    have hdj : 1 + Omega (a j) = m := by omega
    have hjs' : j < s := by
      rcases eq_or_lt_of_le hjs with rfl | h
      · exfalso; apply hdiv; rw [← hDi, ← hdj]; exact dvd_mul_left _ _
      · exact h
    have hle := a_min j hj1 (2 * m) (by omega) (by rw [hdj]; exact dvd_mul_left _ _)
      (fun i' hi'1 hi'2 => hno i' hi'1 (by omega))
    obtain ⟨c, hc⟩ := a_dvd j hj1
    rw [hdj] at hc
    have hpos := a_pos (j + 1) (by omega)
    have hne2 := hno (j + 1) (by omega) (by omega)
    rw [hc] at hle hpos hne2 ⊢
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · simp at hpos
      · omega
    have hc2 : c ≤ 2 := by
      by_contra h
      have : m * 3 ≤ m * c := Nat.mul_le_mul_left m (by omega)
      omega
    rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
    · simp
    · exfalso; apply hne2; ring
  have e1 := hnext j1 hj11 hj12 hΩ1
  have e2 := hnext j2 hj21 hj22 hΩ2
  have := a_inj (by omega) (by omega) (e1.trans e2.symm)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a332878_R1.H2 := fun h3 h5 =>
  derive (first_record h3 h5) (even_below (first_record h3 h5))

end OMA.R_oeis_a332878_R1_H2_R1
