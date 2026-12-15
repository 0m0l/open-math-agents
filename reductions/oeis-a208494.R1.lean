import OMAStatements.S_oeis_a208494

/-!
For n at least thirteen, the two remaining questions concern products of
consecutive integers. A prime works exactly when no such block is one modulo
that prime. A smaller composite competitor has to be a large prime times a
small cofactor: primes whose powers already occur in the penultimate factorial
cannot account for a missing divisor, and a square has an adjacent collision.
-/

namespace OMA.R_oeis_a208494_R1

open OMA.S_oeis_a208494

/-- Find a bounded prime avoiding every nonempty block in the interval from
2 through n. The lower endpoint for the prime comes from Wilson's theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, p.Prime ∧ n + 3 ≤ p ∧ 2 * p ≤ n ^ 2 ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD p])

/-- For the only remaining composite shape, exhibit a colliding block or
a smaller separating prime. Thus a collision is required only before the
first separating prime, not for composites after it. -/
def H2 : Prop :=
  ∀ n p r : ℕ, 13 ≤ n → p.Prime → n ≤ p → 2 ≤ r → 2 * r < n →
    2 * (p * r) < n ^ 2 →
    (∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      (i + 1).ascFactorial (j - i) ≡ 1 [MOD p * (r / r.gcd i.factorial)]) ∨
    ∃ q : ℕ, q.Prime ∧ n + 3 ≤ q ∧ q < p * r ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
        ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD q])

theorem injOn_of_factorial_lt {n m : ℕ} (hm : n.factorial < m) :
    Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) := by
  intro x hx y hy h
  change x.factorial % m = y.factorial % m at h
  rw [Nat.mod_eq_of_lt ((Nat.factorial_le hx.2).trans_lt hm),
    Nat.mod_eq_of_lt ((Nat.factorial_le hy.2).trans_lt hm)] at h
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact ((Nat.factorial_lt_of_lt hx.1 hxy).ne h).elim
  · exact hxy
  · exact ((Nat.factorial_lt_of_lt hy.1 hyx).ne h.symm).elim

theorem a_isLeast (n : ℕ) : IsLeast
    {m : ℕ | 1 < m ∧ Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n)} (a n) := by
  refine ⟨Nat.sInf_mem ?_, fun _ hm => Nat.sInf_le hm⟩
  exact ⟨n.factorial + 2, by omega, injOn_of_factorial_lt (by omega)⟩

theorem a_monotone : Monotone a := by
  intro s t hst
  obtain ⟨ht, hs⟩ := (a_isLeast t).1
  exact (a_isLeast s).2 ⟨ht, Set.InjOn.mono (Set.Icc_subset_Icc_right hst) hs⟩

/-- Qualitative existence in the prime question is unconditional. -/
theorem separating_prime_exists (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Icc 1 n) := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (n.factorial + 1)
  exact ⟨p, hp, injOn_of_factorial_lt hlarge⟩

private theorem finite_inj_iff (n m : ℕ) :
    (∀ i j : Fin n, (i.val + 1).factorial % m = (j.val + 1).factorial % m → i = j) ↔
      Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) := by
  constructor
  · intro h x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨hy₁, hy₂⟩ := hy
    let i : Fin n := ⟨x - 1, by omega⟩
    let j : Fin n := ⟨y - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    have hj : j.val + 1 = y := by dsimp [j]; omega
    have hh := h i j (by simpa only [hi, hj] using he)
    simpa only [hi, hj] using congrArg (fun t : Fin n => t.val + 1) hh
  · intro h i j he
    have hh := h (x₁ := i.val + 1) (x₂ := j.val + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he
    apply Fin.ext
    omega

/-- Check the proposed modulus and rule out each smaller eligible modulus. -/
private theorem finite_min (n m : ℕ) (hm : 1 < m)
    (ht : ∀ i j : Fin n, (i.val + 1).factorial % m = (j.val + 1).factorial % m → i = j)
    (hl : ∀ t : Fin m, 1 < t.val → ¬ (∀ i j : Fin n,
      (i.val + 1).factorial % t.val = (j.val + 1).factorial % t.val → i = j)) : a n = m := by
  have h := a_isLeast n
  apply Nat.le_antisymm (h.2 ⟨hm, (finite_inj_iff ..).mp ht⟩)
  by_contra! hf
  exact hl ⟨a n, hf⟩ h.1.1 ((finite_inj_iff ..).mpr h.1.2)

theorem a_one : a 1 = 2 := by apply finite_min <;> decide

theorem a_two : a 2 = 2 := by apply finite_min <;> decide

theorem a_three : a 3 = 3 := by apply finite_min <;> decide

theorem a_four : a 4 = 7 := by apply finite_min <;> decide

theorem a_five : a 5 = 10 := by apply finite_min <;> decide

theorem a_six : a 6 = 13 := by apply finite_min <;> decide

theorem a_seven : a 7 = 13 := by apply finite_min <;> decide

theorem a_eight : a 8 = 13 := by apply finite_min <;> decide

theorem a_nine : a 9 = 31 := by apply finite_min <;> decide

theorem a_ten : a 10 = 37 := by apply finite_min <;> decide

theorem a_eleven : a 11 = 37 := by apply finite_min <;> decide

theorem a_twelve : a 12 = 37 := by apply finite_min <;> decide

theorem small_prime {n : ℕ} (hn : 1 ≤ n) (hu : n < 13) (h₅ : n ≠ 5) : (a n).Prime := by
  interval_cases n <;> simp_all [a_one, a_two, a_three, a_four, a_six, a_seven,
    a_eight, a_nine, a_ten, a_eleven, a_twelve] <;> decide

theorem small_bound {n : ℕ} (hn : 2 ≤ n) (hu : n < 13) : 2 * a n ≤ n ^ 2 := by
  interval_cases n <;> simp_all [a_two, a_three, a_four, a_five, a_six, a_seven,
    a_eight, a_nine, a_ten, a_eleven, a_twelve]

/-- A divisor of the penultimate factorial has two explicit zero residues. -/
theorem last_two_zero {n m : ℕ} (hd : m ∣ (n - 1).factorial) :
    (n - 1).factorial % m = 0 ∧ n.factorial % m = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd hd,
    Nat.mod_eq_zero_of_dvd (hd.trans (Nat.factorial_dvd_factorial (Nat.sub_le n 1)))⟩

theorem not_separates_of_dvd_factorial {n m : ℕ} (hn : 2 ≤ n)
    (hd : m ∣ (n - 1).factorial) : ¬ Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) := by
  intro h
  obtain ⟨h₁, h₂⟩ := last_two_zero hd
  have he := h (x₁ := n - 1) (x₂ := n) ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩
    (h₁.trans h₂.symm)
  omega

theorem index_le_modulus {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (hs : Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n)) : n ≤ m := by
  by_contra! h
  exact not_separates_of_dvd_factorial hn (Nat.dvd_factorial hm (by omega)) hs

/-- The two factors occupy different positions in the factorial; no
coprimality of the two factors is required. -/
theorem not_separates_of_two_factors {n r s : ℕ}
    (hr : 2 ≤ r) (hrs : r < s) (hs : s ≤ n - 1) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % (r * s)) (Set.Icc 1 n) := by
  apply not_separates_of_dvd_factorial (by omega)
  apply dvd_trans _ (Nat.factorial_dvd_factorial hs)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.factorial_succ, Nat.mul_comm r]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))

/-- The multiples of a prime up to p * e already supply e copies of p. -/
theorem power_dvd_factorial_of_mul_le {p e k : ℕ} (hp : p.Prime) (h : p * e ≤ k) :
    p ^ e ∣ k.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial_mul hp]
  omega

theorem not_separates_prime_square {n p : ℕ} (hp : p.Prime) (h : 2 * p ≤ n - 1) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % (p ^ 2)) (Set.Icc 1 n) := by
  have ht := hp.two_le
  exact not_separates_of_dvd_factorial (by omega)
    (power_dvd_factorial_of_mul_le hp (by simpa only [mul_comm p 2] using h))

theorem dvd_factorial_iff_valuations {k m : ℕ} (hm : m ≠ 0) :
    m ∣ k.factorial ↔
      ∀ p : ℕ, p.Prime → p ∣ m → m.factorization p ≤ k.factorial.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hm (Nat.factorial_ne_zero _)]
  constructor
  · exact fun h p _ _ => h p
  · intro h p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ m
      · exact h p hp hd
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem not_separates_of_valuations {n m : ℕ} (hn : 2 ≤ n) (hm : 1 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m →
      m.factorization p ≤ (n - 1).factorial.factorization p) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) :=
  not_separates_of_dvd_factorial hn ((dvd_factorial_iff_valuations (by omega)).2 h)

/-- The difference between neighboring factorials is k times k factorial. -/
theorem not_separates_of_adjacent {n m k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hd : m ∣ k * k.factorial) :
    ¬ Set.InjOn (fun t : ℕ => t.factorial % m) (Set.Icc 1 n) := by
  intro hs
  have hc : (k + 1).factorial ≡ k.factorial [MOD m] := by
    rw [Nat.factorial_succ, Nat.succ_mul, Nat.add_modEq_right_iff]
    exact hd
  have he := hs (x₁ := k + 1) (x₂ := k) ⟨by omega, by omega⟩ ⟨hk, hkn.le⟩ hc
  omega

/-- A stronger square obstruction: k factorial and its successor already
collide modulo k squared, even before both residues are zero. -/
theorem not_separates_square {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ¬ Set.InjOn (fun t : ℕ => t.factorial % (k ^ 2)) (Set.Icc 1 n) := by
  apply not_separates_of_adjacent hk hkn
  simpa only [pow_two] using Nat.mul_dvd_mul_left k (Nat.dvd_factorial hk (le_refl k))

private theorem propagate_power_bound {p b : ℕ} (hp : 2 ≤ p) (hb : 3 ≤ b)
    (h₀ : (p * b) ^ 2 ≤ 2 * p ^ b) {e : ℕ} (h : b ≤ e) :
    (p * e) ^ 2 ≤ 2 * p ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact h₀
  | succ k hk ih =>
    have hk₃ := hb.trans hk
    have hs : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
      nlinarith [Nat.mul_le_mul_left k hk₃]
    calc
      (p * (k + 1)) ^ 2 = p ^ 2 * (k + 1) ^ 2 := mul_pow ..
      _ ≤ p ^ 2 * (p * k ^ 2) :=
        Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_right _ hp))
      _ = p * (p * k) ^ 2 := by ring
      _ ≤ p * (2 * p ^ k) := Nat.mul_le_mul_left _ ih
      _ = 2 * p ^ (k + 1) := by rw [pow_succ]; ring

/-- Once p * e reaches 13, a missing cube or higher power cannot fit
strictly below the quadratic cutoff. -/
theorem square_le_twice_power {p e : ℕ} (hp : 2 ≤ p) (he : 3 ≤ e) (hpe : 13 ≤ p * e) :
    (p * e) ^ 2 ≤ 2 * p ^ e := by
  by_cases h₂ : p = 2
  · subst p
    exact propagate_power_bound (by decide) (by decide : 3 ≤ 7) (by decide) (by omega)
  have h₃ : 3 ≤ p := by omega
  by_cases h₄ : 4 ≤ e
  · apply propagate_power_bound hp (by decide : 3 ≤ 4) _ h₄
    have hs : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h₃ 2
    calc
      (p * 4) ^ 2 = p ^ 2 * 16 := by ring
      _ ≤ p ^ 2 * (2 * p ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * p ^ 4 := by ring
  · have he₃ : e = 3 := by omega
    subst e
    calc
      (p * 3) ^ 2 = p ^ 2 * 9 := by ring
      _ ≤ p ^ 2 * (2 * p) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * p ^ 3 := by ring

/-- A composite contender below the strict quadratic cutoff has a unique
prime factor at least n. All of its other factors are in a cofactor below n/2. -/
theorem large_prime_factor_of_separates {n m : ℕ} (hn : 13 ≤ n) (hm : 1 < m)
    (hc : ¬ m.Prime) (hsize : 2 * m < n ^ 2)
    (hs : Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n)) :
    ∃ p r : ℕ, p.Prime ∧ n ≤ p ∧ 2 ≤ r ∧ 2 * r < n ∧ m = p * r := by
  have hd : ¬ m ∣ (n - 1).factorial :=
    fun hdvd => not_separates_of_dvd_factorial (by omega) hdvd hs
  rw [dvd_factorial_iff_valuations (by omega)] at hd
  push Not at hd
  obtain ⟨p, hp, hpm, hdef⟩ := hd
  let e := m.factorization p
  have hpow : p ^ e ∣ m := (hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
  have hle : p ^ e ≤ m := Nat.le_of_dvd (by omega) hpow
  have hpe : n ≤ p * e := by
    by_contra! h
    exact hdef.not_ge ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).1
      (power_dvd_factorial_of_mul_le hp (by omega : p * e ≤ n - 1)))
  have hepos : 0 < e := Nat.zero_lt_of_lt hdef
  -- An exponent of three or more on the deficient prime would exceed the cutoff.
  have het : e < 3 := by
    by_contra! he
    have hh := (Nat.pow_le_pow_left hpe 2).trans (square_le_twice_power hp.two_le he (hn.trans hpe))
    omega
  rcases (by omega : e = 1 ∨ e = 2) with he | he
  · rw [he, mul_one] at hpe
    obtain ⟨r, hr⟩ := hpm
    have hr₂ : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> simp_all
    refine ⟨p, r, hp, hpe, hr₂, ?_, hr⟩
    by_contra! h
    have hh := Nat.mul_le_mul hpe h
    rw [hr] at hsize
    nlinarith only [hh, hsize]
  · -- With exponent two the only possible multiple in range is the square itself.
    rw [he] at hpow hle hpe
    have hh := Nat.pow_le_pow_left hpe 2
    have heq : m = p ^ 2 :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) hpow (by nlinarith only [hh, hsize])
    have hpn : p < n := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left h 2
      omega
    rw [heq] at hs
    exact (not_separates_square hp.one_le hpn hs).elim

theorem not_separates_of_small_prime_factors {n m : ℕ} (hn : 13 ≤ n) (hm : 1 < m)
    (hc : ¬ m.Prime) (hsize : 2 * m < n ^ 2) (hf : ∀ p : ℕ, p.Prime → p ∣ m → p < n) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) := by
  intro hs
  obtain ⟨p, r, hp, hnp, _, _, hr⟩ := large_prime_factor_of_separates hn hm hc hsize hs
  exact (hf p hp ⟨r, hr⟩).not_ge hnp

/-- Cancelling the initial factorial removes exactly its gcd with the modulus.
The remaining factor on the left is the product of i+1 through j. -/
theorem factorial_collision_iff {m i j : ℕ} (hm : 0 < m) (hij : i ≤ j) :
    j.factorial ≡ i.factorial [MOD m] ↔
      (i + 1).ascFactorial (j - i) ≡ 1 [MOD m / m.gcd i.factorial] := by
  have hj : i.factorial * (i + 1).ascFactorial (j - i) = j.factorial := by
    simpa only [show i + (j - i) = j by omega] using Nat.factorial_mul_ascFactorial i (j - i)
  constructor
  · intro h
    have h' : i.factorial * (i + 1).ascFactorial (j - i) ≡ i.factorial * 1 [MOD m] := by
      simpa only [hj, mul_one] using h
    exact h'.cancel_left_div_gcd hm
  · intro h
    have h' := h.mul_left' (m.gcd i.factorial)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), mul_one] at h'
    have hh := h'.mul_left (i.factorial / m.gcd i.factorial)
    simpa only [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right ..), hj] using hh

theorem prime_block_iff {p i j : ℕ} (hp : p.Prime) (hi : i < p) (hij : i ≤ j) :
    j.factorial ≡ i.factorial [MOD p] ↔ (i + 1).ascFactorial (j - i) ≡ 1 [MOD p] := by
  simpa only [(hp.coprime_factorial_of_lt hi).gcd_eq_one, Nat.div_one] using
    (factorial_collision_iff hp.pos hij)

/-- The large prime is untouched by cancellation; only the cofactor shrinks. -/
theorem prime_mul_block_iff {p r i j : ℕ} (hp : p.Prime) (hr : 0 < r) (hi : i < p) (hij : i ≤ j) :
    j.factorial ≡ i.factorial [MOD p * r] ↔
      (i + 1).ascFactorial (j - i) ≡ 1 [MOD p * (r / r.gcd i.factorial)] := by
  rw [factorial_collision_iff (Nat.mul_pos hp.pos hr) hij,
    (hp.coprime_factorial_of_lt hi).gcd_mul_left_cancel r,
    Nat.mul_div_assoc p (Nat.gcd_dvd_left r i.factorial)]

theorem tail_block_iff {p r i j : ℕ} (hp : p.Prime) (hr : 0 < r) (hri : r ≤ i)
    (hi : i < p) (hij : i ≤ j) :
    j.factorial ≡ i.factorial [MOD p * r] ↔ (i + 1).ascFactorial (j - i) ≡ 1 [MOD p] := by
  rw [prime_mul_block_iff hp hr hi hij, Nat.gcd_eq_left (Nat.dvd_factorial hr hri),
    Nat.div_self hr, mul_one]

private theorem injOn_iff_no_pair (n m : ℕ) :
    Set.InjOn (fun k : ℕ => k.factorial % m) (Set.Icc 1 n) ↔
      ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ j.factorial ≡ i.factorial [MOD m] := by
  constructor
  · rintro h ⟨i, j, hi, hij, hj, hc⟩
    exact hij.ne (h ⟨hi, hij.le.trans hj⟩ ⟨hi.trans hij.le, hj⟩ hc.symm)
  · intro h i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h ⟨i, j, hi.1, hij, hj.2, he.symm⟩).elim
    · exact hij
    · exact (h ⟨j, i, hj.1, hji, hi.2, he⟩).elim

theorem prime_separates_iff {n p : ℕ} (hp : p.Prime) (hnp : n ≤ p) :
    Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Icc 1 n) ↔
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD p]) := by
  rw [injOn_iff_no_pair]
  constructor
  · intro h i j hi hij hj hc
    exact h ⟨i, j, hi, hij, hj, (prime_block_iff hp (by omega) hij.le).2 hc⟩
  · rintro h ⟨i, j, hi, hij, hj, hc⟩
    exact h i j hi hij hj ((prime_block_iff hp (by omega) hij.le).1 hc)

theorem prime_mul_separates_iff {n p r : ℕ} (hp : p.Prime) (hnp : n ≤ p) (hr : 0 < r) :
    Set.InjOn (fun k : ℕ => k.factorial % (p * r)) (Set.Icc 1 n) ↔
      ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
        (i + 1).ascFactorial (j - i) ≡ 1 [MOD p * (r / r.gcd i.factorial)] := by
  rw [injOn_iff_no_pair]
  apply not_congr
  constructor <;> rintro ⟨i, j, hi, hij, hj, hc⟩
  · exact ⟨i, j, hi, hij, hj, (prime_mul_block_iff hp hr (by omega) hij.le).1 hc⟩
  · exact ⟨i, j, hi, hij, hj, (prime_mul_block_iff hp hr (by omega) hij.le).2 hc⟩

/-- Wilson's theorem gives a collision with the first factorial at p-2
when this is a different index. -/
theorem wilson_collision {p : ℕ} (hp : p.Prime) : (p - 2).factorial ≡ 1 [MOD p] := by
  have hp₂ := hp.two_le
  have hw := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).1 hp
  have hf := Nat.factorial_succ (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega] at hf
  rw [hf, Nat.cast_mul, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one,
    zero_sub, neg_one_mul] at hw
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa only [Nat.cast_one, neg_inj] using hw

theorem wilson_lower_bound {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hs : Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Icc 1 n)) : n + 3 ≤ p := by
  have hnp := index_le_modulus (by omega : 2 ≤ n) hp.pos hs
  by_contra! h
  have hc : (p - 2).factorial ≡ (1 : ℕ).factorial [MOD p] := by
    simpa only [Nat.factorial_one] using wilson_collision hp
  have he := hs (x₁ := p - 2) (x₂ := 1) ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ hc
  omega

theorem large_case (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 13 ≤ n) :
    (a n).Prime ∧ 2 * a n ≤ n ^ 2 := by
  obtain ⟨p, hp, hnp, hb, hgood⟩ := h₁ n hn
  have hleast := a_isLeast n
  have hap : a n ≤ p :=
    hleast.2 ⟨hp.one_lt, (prime_separates_iff (n := n) hp (by omega)).2 hgood⟩
  refine ⟨?_, by omega⟩
  by_contra hc
  have hlt : a n < p := lt_of_le_of_ne hap (fun he => hc (he ▸ hp))
  have hcut : 2 * a n < n ^ 2 := by omega
  obtain ⟨q, r, hq, hnq, hr, hrn, hqr⟩ :=
    large_prime_factor_of_separates hn hleast.1.1 hc hcut hleast.1.2
  rcases h₂ n q r hn hq hnq hr hrn (hqr ▸ hcut) with hcol | ⟨t, ht, hnt, hsmall, hav⟩
  · exact (prime_mul_separates_iff hq hnq (by omega)).1 (hqr ▸ hleast.1.2) hcol
  · have hat : a n ≤ t :=
      hleast.2 ⟨ht.one_lt, (prime_separates_iff (n := n) ht (by omega)).2 hav⟩
    omega

/-- The converse ensures that neither new problem asks for a stronger conjecture. -/
theorem hypotheses_iff : (H1 ∧ H2) ↔ (type_of% @OMA.S_oeis_a208494.main) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, a_five, ?_⟩
    · intro n hn h₅
      by_cases h : n < 13
      · exact small_prime hn h h₅
      · exact (large_case h₁ h₂ (by omega : 13 ≤ n)).1
    · intro n hn
      by_cases h : n < 13
      · exact small_bound hn h
      · exact (large_case h₁ h₂ (by omega : 13 ≤ n)).2
  · intro h
    have hw (n : ℕ) (hn : 13 ≤ n) :
        (a n).Prime ∧ n + 3 ≤ a n ∧
          ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
            ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD a n]) := by
      have hp := h.1 n (by omega) (by omega)
      have hs := (a_isLeast n).1.2
      have hl := wilson_lower_bound (by omega : 4 ≤ n) hp hs
      exact ⟨hp, hl, (prime_separates_iff hp (by omega : n ≤ a n)).1 hs⟩
    constructor
    · intro n hn
      obtain ⟨hp, hl, hav⟩ := hw n hn
      exact ⟨a n, hp, hl, h.2.2 n (by omega), hav⟩
    · intro n p r hn hp hnp hr _ _
      by_cases hs : Set.InjOn (fun k : ℕ => k.factorial % (p * r)) (Set.Icc 1 n)
      · right
        obtain ⟨hq, hlow, hgood⟩ := hw n hn
        have hpos : 1 < p * r := lt_of_lt_of_le (by decide : 1 < 2 * 2)
          (Nat.mul_le_mul hp.two_le hr)
        have ham : a n ≤ p * r := (a_isLeast n).2 ⟨hpos, hs⟩
        have hc := Nat.not_prime_mul hp.ne_one (by omega : r ≠ 1)
        exact ⟨a n, hq, hlow, lt_of_le_of_ne ham (fun he => hc (he ▸ hq)), hgood⟩
      · left
        exact Classical.not_not.mp (fun hnc => hs ((prime_mul_separates_iff hp hnp (by omega)).2 hnc))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208494.main :=
  fun h₁ h₂ => hypotheses_iff.mp ⟨h₁, h₂⟩

end OMA.R_oeis_a208494_R1
