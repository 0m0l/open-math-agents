import OMAStatements.S_oeis_a110464

-- Reduction oeis-a110464.R1 of A110464: Oddly colossally abundant numbers.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write `T q a = σ(q^(a+1)) / σ(q^a)` (a real number).  The step from exponent `a` to `a+1` of an
-- odd prime `q` is profitable for the weight `σ(k)/k^(1+ε)` exactly when `T q a ≥ q^(1+ε)`.
-- H2/H3 are the classical local characterisation of maximisers (neighbour conditions), H4 the
-- monotonicity of `T`, and H1 says that two distinct odd primes never become critical at the same
-- exponent `t = 1+ε` (a four-exponentials type statement; this is the open part).  Given these,
-- consecutive oddly colossally abundant numbers are comparable under divisibility (H1), and for
-- the prime `p` of `m'/m` whose critical exponent is largest, `m*p` is oddly colossally abundant at
-- that critical exponent, so `m' = p*m`.

namespace OMA.R_oeis_a110464_R1

/-- Open part: no two distinct odd primes share a critical exponent. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q → ∀ a b : ℕ, ∀ t : ℝ, 0 < t →
    (p : ℝ) ^ t = (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) →
    (q : ℝ) ^ t ≠ (ArithmeticFunction.sigma 1 (q ^ (b + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (q ^ b) : ℝ)

/-- Sufficiency of the neighbour conditions (local-to-global). -/
def H2 : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → Odd n → 1 < n →
    (∀ q : ℕ, q.Prime → Odd q →
      (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ)) →
    ∀ k : ℕ, Odd k → 1 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- Necessity of the neighbour conditions, and divisibility by `3`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → Odd n → 1 < n →
    (∀ k : ℕ, Odd k → 1 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) →
    3 ∣ n ∧
    (∀ q : ℕ, q.Prime → Odd q →
      (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < n →
      (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ))

/-- The ratios `T q a` start at `q+1`, stay above `q` and strictly decrease. -/
def H4 : Prop :=
  ∀ q : ℕ, q.Prime → ∀ a : ℕ,
    (ArithmeticFunction.sigma 1 (q ^ (0 + 1)) : ℝ) / (ArithmeticFunction.sigma 1 (q ^ 0) : ℝ) =
      (q : ℝ) + 1 ∧
    (q : ℝ) < (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (q ^ a) : ℝ) ∧
    (ArithmeticFunction.sigma 1 (q ^ (a + 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) <
      (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) / (ArithmeticFunction.sigma 1 (q ^ a) : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a110464.main := by
  intro h1 h2 h3 h4 m m' hm hm' hlt hcons
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.S_oeis_a110464.OddlyCA at hm hm' hcons
  obtain ⟨hmo, hm1, ε, hε, hmax⟩ := hm
  obtain ⟨hmo', hm1', ε', hε', hmax'⟩ := hm'
  obtain ⟨h3m, Um, Dm⟩ := h3 m ε hε hmo hm1 hmax
  obtain ⟨h3m', Um', Dm'⟩ := h3 m' ε' hε' hmo' hm1' hmax'
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ q a, (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (q ^ a) : ℝ) = T q a := ⟨_, fun _ _ => rfl⟩
  simp only [hT] at Um Dm Um' Dm' h1 h2 h4
  have T0 : ∀ q : ℕ, q.Prime → T q 0 = q + 1 := fun q hq => (h4 q hq 0).1
  have Tgt : ∀ q : ℕ, q.Prime → ∀ a, (q : ℝ) < T q a := fun q hq a => (h4 q hq a).2.1
  have Tanti : ∀ q : ℕ, q.Prime → ∀ a b, a ≤ b → T q b ≤ T q a := by
    intro q hq a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_refl _
    | succ b _ ih => exact ((h4 q hq b).2.2).le.trans ih
  have rmono : ∀ q : ℕ, q.Prime → ∀ s t : ℝ, (q : ℝ) ^ s ≤ (q : ℝ) ^ t → s ≤ t := by
    intro q hq s t h
    exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast hq.one_lt)).1 h
  have rmono' : ∀ q : ℕ, q.Prime → ∀ s t : ℝ, s ≤ t → (q : ℝ) ^ s ≤ (q : ℝ) ^ t := by
    intro q hq s t h
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_lt.le) h
  have hm0 : m ≠ 0 := by omega
  have hm0' : m' ≠ 0 := by omega
  have pf : ∀ (n q : ℕ), 0 < n.factorization q → q.Prime := by
    intro n q h
    by_contra hnp
    simp [Nat.factorization_eq_zero_of_not_prime n hnp] at h
  have m'np : ∀ q, q.Prime → q ∣ m' → q < m' := by
    intro q hq hqd
    rcases (Nat.le_of_dvd (by omega) hqd).lt_or_eq with h | h
    · exact h
    · exfalso
      have h3q : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (h ▸ h3m')
      obtain ⟨j, hj⟩ := hmo
      omega
  -- Step A: `m ∣ m'` (this is where H1 is used)
  have hdiv : m ∣ m' := by
    rw [← Nat.factorization_le_iff_dvd hm0 hm0']
    by_contra hne
    rw [Finsupp.le_def] at hne
    push_neg at hne
    obtain ⟨q, hq⟩ := hne
    have hqp : q.Prime := pf m q (by omega)
    have hqm : q ∣ m := (hqp.dvd_iff_one_le_factorization hm0).2 (by omega)
    have hex : ∃ p, m.factorization p < m'.factorization p := by
      by_contra hno
      push_neg at hno
      have hd : m' ∣ m := (Nat.factorization_le_iff_dvd hm0' hm0).1 (Finsupp.le_def.2 hno)
      have := Nat.le_of_dvd (by omega) hd
      omega
    obtain ⟨p, hp⟩ := hex
    have hpp : p.Prime := pf m' p (by omega)
    have hpm' : p ∣ m' := (hpp.dvd_iff_one_le_factorization hm0').2 (by omega)
    have hpo : Odd p := Odd.of_dvd_nat hmo' hpm'
    have hqo : Odd q := Odd.of_dvd_nat hmo hqm
    have hqlt : q < m := by
      rcases (Nat.le_of_dvd (by omega) hqm).lt_or_eq with h | h
      · exact h
      · exfalso
        have h3q : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 (h ▸ h3m)
        have e1 : 1 ≤ m'.factorization q :=
          (hqp.dvd_iff_one_le_factorization hm0').1 (h3q ▸ h3m')
        have e2 : m.factorization q = 1 := by rw [← h]; exact hqp.factorization_self
        omega
    have e1 := Dm q hqp hqm hqlt
    have e2 := Um' q hqp hqo
    have e3 := Tanti q hqp (m'.factorization q) (m.factorization q - 1) (by omega)
    have hεε : ε ≤ ε' := by
      have := rmono q hqp (1 + ε) (1 + ε') (e1.trans (e3.trans e2))
      linarith
    have f1 := Dm' p hpp hpm' (m'np p hpp hpm')
    have f2 := Um p hpp hpo
    have f3 := Tanti p hpp (m.factorization p) (m'.factorization p - 1) (by omega)
    have hεε' : ε' ≤ ε := by
      have := rmono p hpp (1 + ε') (1 + ε) (f1.trans (f3.trans f2))
      linarith
    have heq : ε = ε' := le_antisymm hεε hεε'
    subst heq
    have hpq : p ≠ q := by rintro rfl; omega
    exact h1 p q hpp hqp hpo hqo hpq (m.factorization p) (m'.factorization q) (1 + ε)
      (by linarith) (le_antisymm (f1.trans f3) f2) (le_antisymm (e1.trans e3) e2)
  have hle : ∀ q, m.factorization q ≤ m'.factorization q := by
    have := (Nat.factorization_le_iff_dvd hm0 hm0').2 hdiv
    exact fun q => this q
  -- Step B: the prime of `m'/m` with the largest critical exponent
  classical
  have hPne : (m'.primeFactors.filter
      (fun p => m.factorization p < m'.factorization p)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hle' : m'.factorization ≤ m.factorization := by
      rw [Finsupp.le_def]
      intro p
      by_contra hlt'
      push_neg at hlt'
      have hpp : p.Prime := pf m' p (by omega)
      have hp : p ∈ m'.primeFactors.filter (fun p => m.factorization p < m'.factorization p) := by
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hpp, (hpp.dvd_iff_one_le_factorization hm0').2 (by omega), hm0'⟩, hlt'⟩
      rw [h] at hp
      simp at hp
    have := Nat.le_of_dvd (by omega) ((Nat.factorization_le_iff_dvd hm0' hm0).1 hle')
    omega
  obtain ⟨p, hpP, hpmax⟩ := Finset.exists_max_image _
    (fun p : ℕ => Real.logb (p : ℝ) (T p (m.factorization p)) - 1) hPne
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hpP
  obtain ⟨⟨hpp, hpm', -⟩, hpv⟩ := hpP
  have hpo : Odd p := Odd.of_dvd_nat hmo' hpm'
  have crit : ∀ q : ℕ, q.Prime → (q : ℝ) ^ (1 + (Real.logb q (T q (m.factorization q)) - 1)) =
      T q (m.factorization q) := by
    intro q hq
    rw [show 1 + (Real.logb q (T q (m.factorization q)) - 1) =
      Real.logb q (T q (m.factorization q)) by ring]
    exact Real.rpow_logb (by exact_mod_cast hq.pos) (by exact_mod_cast hq.one_lt.ne')
      (lt_trans (by exact_mod_cast hq.pos) (Tgt q hq _))
  obtain ⟨e, he⟩ : ∃ e : ℝ, Real.logb p (T p (m.factorization p)) - 1 = e := ⟨_, rfl⟩
  have hpe : (p : ℝ) ^ (1 + e) = T p (m.factorization p) := by rw [← he]; exact crit p hpp
  have he_le : e ≤ ε := by
    have := rmono p hpp (1 + e) (1 + ε) (hpe.le.trans (Um p hpp hpo))
    linarith
  have he_ge : ε' ≤ e := by
    have f1 := Dm' p hpp hpm' (m'np p hpp hpm')
    have f3 := Tanti p hpp (m.factorization p) (m'.factorization p - 1) (by omega)
    have := rmono p hpp (1 + ε') (1 + e) (f1.trans (f3.trans hpe.ge))
    linarith
  have he_pos : 0 < e := lt_of_lt_of_le hε' he_ge
  -- Step C: `m * p` is oddly colossally abundant at the exponent `e`
  have hfac : ∀ q, (m * p).factorization q = m.factorization q + if q = p then 1 else 0 := by
    intro q
    rw [Nat.factorization_mul hm0 hpp.ne_zero, hpp.factorization, Finsupp.add_apply,
      Finsupp.single_apply]
    by_cases h : q = p
    · subst h; simp
    · simp [h, Ne.symm h]
  have hmpo : Odd (m * p) := hmo.mul hpo
  have hmp1 : 1 < m * p := by
    have := hpp.two_le
    nlinarith
  have U : ∀ q : ℕ, q.Prime → Odd q → T q ((m * p).factorization q) ≤ (q : ℝ) ^ (1 + e) := by
    intro q hq hqo
    rw [hfac q]
    by_cases hqp : q = p
    · subst hqp
      simp only [if_true]
      exact ((h4 q hq _).2.2).le.trans hpe.ge
    · simp only [hqp, if_false, add_zero]
      by_cases hqP : m.factorization q < m'.factorization q
      · have hqm' : q ∣ m' := (hq.dvd_iff_one_le_factorization hm0').2 (by omega)
        have hmem : q ∈ m'.primeFactors.filter
            (fun p => m.factorization p < m'.factorization p) := by
          simp only [Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hq, hqm', hm0'⟩, hqP⟩
        have := hpmax q hmem
        rw [he] at this
        rw [← crit q hq]
        exact rmono' q hq _ _ (by linarith)
      · have heq : m.factorization q = m'.factorization q := le_antisymm (hle q) (by omega)
        rw [heq]
        exact (Um' q hq hqo).trans (rmono' q hq _ _ (by linarith))
  have D : ∀ q : ℕ, q.Prime → q ∣ m * p →
      (q : ℝ) ^ (1 + e) ≤ T q ((m * p).factorization q - 1) := by
    intro q hq hqd
    rw [hfac q]
    by_cases hqp : q = p
    · subst hqp
      simp only [if_true, Nat.add_sub_cancel]
      exact hpe.le
    · simp only [hqp, if_false, add_zero]
      have hqm : q ∣ m := by
        rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hpp).1 h) hqp
      rcases (Nat.le_of_dvd (by omega) hqm).lt_or_eq with hqlt | hqeq
      · exact (rmono' q hq _ _ (by linarith)).trans (Dm q hq hqm hqlt)
      · -- `m = q` is prime, hence `m = 3`
        have h3q : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (hqeq ▸ h3m)
        have hv : m.factorization q = 1 := by rw [← hqeq]; exact hq.factorization_self
        rw [hv, show 1 - 1 = 0 from rfl, T0 q hq, ← h3q]
        have hpv0 : m.factorization p = 0 := by
          rw [← hqeq]
          exact Nat.factorization_eq_zero_of_not_dvd
            (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hpp hq).1 h).symm)
        rw [hpv0, T0 p hpp] at hpe
        have hp5 : (5 : ℝ) ≤ p := by
          have h2 := hpp.two_le
          have hp3 : p ≠ 3 := fun h => hqp (h.trans h3q).symm
          obtain ⟨j, hj⟩ := hpo
          have : 5 ≤ p := by omega
          exact_mod_cast this
        have hp0 : (0 : ℝ) < p := by linarith
        rw [Real.rpow_add hp0, Real.rpow_one] at hpe
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        have h3e : (3 : ℝ) ^ e ≤ (p : ℝ) ^ e :=
          Real.rpow_le_rpow (by norm_num) (by linarith) he_pos.le
        have hpe' : (p : ℝ) ^ e * 5 ≤ 6 := by
          have : (p : ℝ) * (p : ℝ) ^ e * 5 ≤ (p : ℝ) * 6 := by nlinarith
          nlinarith
        push_cast
        nlinarith
  have hmpCA := h2 (m * p) e he_pos hmpo hmp1 U D
  have hdvd : m * p ∣ m' := by
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hm0 hpp.ne_zero) hm0', Finsupp.le_def]
    intro q
    rw [hfac q]
    by_cases hqp : q = p
    · subst hqp; simp only [if_true]; omega
    · simp only [hqp, if_false, add_zero]; exact hle q
  have hlt1 : m < m * p := by
    have := hpp.two_le
    nlinarith
  have hmp_le := Nat.le_of_dvd (by omega) hdvd
  rcases hmp_le.lt_or_eq with h | h
  · exact absurd ⟨hmpo, hmp1, e, he_pos, hmpCA⟩ (hcons (m * p) hlt1 h)
  · exact ⟨p, hpp, by rw [← h]; ring⟩

end OMA.R_oeis_a110464_R1
