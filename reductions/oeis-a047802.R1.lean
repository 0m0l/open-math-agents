import OMAStatements.S_oeis_a047802

-- Reduction oeis-a047802.R1 of OEIS A047802.
-- Credit: @marbin2050

/-!
Erdős, On abundant-like numbers (1974), Theorem 1 proves eventual
cubefreeness for the non-strict convention and equation (4) gives the ordered
prime-exponent form: https://users.renyi.hu/~p_erdos/1974-12.pdf.
The ordering is also recorded by Jianing Song in OEIS A047802 (2021).

This reduction separates the finitely many eligible starts below 29 from a
minimizer-independent assertion about finite prime products and four explicit
exchange inequalities. The latter is a sufficient certificate condition.
The complete analytic prime estimates and finite certificates are not proved here.
-/

namespace OMA.R_oeis_a047802_R1

open OMA.S_oeis_a047802

lemma exists_prime_reciprocal_sum_avoiding (B : Finset ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∉ B) ∧ C < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      C + B.card < ∑ p ∈ T, Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le
      (fun p => Set.indicator_nonneg (fun p _ => by positivity) p) h)
  let U : Finset ℕ := T.filter Nat.Prime
  have hUprime : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hUsum : C + B.card < ∑ p ∈ U, (1 : ℝ) / p := by
    simpa [U, Finset.sum_filter, Set.indicator_apply] using hT
  let S := U.filter (fun p => p ∉ B)
  let D := U.filter (fun p => p ∈ B)
  have hDsub : D ⊆ B := fun p hp => (Finset.mem_filter.mp hp).2
  have hDle : (∑ p ∈ D, (1 : ℝ) / p) ≤ B.card := by
    calc
      _ ≤ ∑ p ∈ D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := hUprime p (Finset.mem_filter.mp hp).1
        have hpge : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpge
      _ = D.card := by simp
      _ ≤ B.card := by exact_mod_cast Finset.card_le_card hDsub
  have hsplit : (∑ p ∈ D, (1 : ℝ) / p) + (∑ p ∈ S, (1 : ℝ) / p) =
      ∑ p ∈ U, (1 : ℝ) / p :=
    Finset.sum_filter_add_sum_filter_not U (fun p => p ∈ B) (fun p => (1 : ℝ) / p)
  refine ⟨S, ?_, by linarith⟩
  intro p hp
  exact ⟨hUprime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

lemma abundant_prod_of_large_reciprocal_sum (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hsum : 2 < ∑ p ∈ S, (1 : ℝ) / p) :
    0 < ∏ p ∈ S, p ∧ 2 * (∏ p ∈ S, p) < ArithmeticFunction.sigma 1 (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have hNpos : 0 < N := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hdiv : ∀ p ∈ S, p ∣ N := fun p hp => Finset.dvd_prod_of_mem id hp
  have hsub : S ⊆ N.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨hdiv p hp, ne_of_gt hNpos⟩
  have hbound : (∑ p ∈ S, N / p) ≤ ArithmeticFunction.sigma 1 N := by
    rw [ArithmeticFunction.sigma_eq_sum_div 1 N]
    simp only [pow_one]
    exact Finset.sum_le_sum_of_subset hsub
  have hcastsum : ((∑ p ∈ S, N / p : ℕ) : ℝ) =
      (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div_charZero (hdiv p hp)]
    ring
  have hboundReal : (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) ≤ ArithmeticFunction.sigma 1 N := by
    rw [← hcastsum]
    exact_mod_cast hbound
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlarge : (2 : ℝ) * N < (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) := by
    simpa only [mul_comm (N : ℝ) 2] using mul_lt_mul_of_pos_left hsum hNreal
  have habundant : 2 * N < ArithmeticFunction.sigma 1 N := by
    exact_mod_cast lt_of_lt_of_le hlarge hboundReal
  exact ⟨hNpos, habundant⟩

theorem exists_abundant_avoiding (n : ℕ) :
    ∃ x : ℕ, 0 < x ∧ 2 * x < ArithmeticFunction.sigma 1 x ∧
      ∀ k < n, ¬Nat.nth Nat.Prime k ∣ x := by
  classical
  let B := (Finset.range n).image (Nat.nth Nat.Prime)
  obtain ⟨S, hS, hsum⟩ := exists_prime_reciprocal_sum_avoiding B 2
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  obtain ⟨hpos, habundant⟩ := abundant_prod_of_large_reciprocal_sum S hprime hsum
  refine ⟨∏ p ∈ S, p, hpos, habundant, ?_⟩
  intro k hk hdiv
  have hkprime : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  obtain ⟨p, hp, hkp⟩ := (hkprime.prime.dvd_finsetProd_iff id).mp hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hkprime (hprime p hp)).mp hkp
  apply (hS p hp).2
  rw [← heq]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

theorem a_spec (n : ℕ) :
    0 < OMA.S_oeis_a047802.a n ∧
      2 * OMA.S_oeis_a047802.a n < ArithmeticFunction.sigma 1 (OMA.S_oeis_a047802.a n) ∧
      ∀ k < n, ¬Nat.nth Nat.Prime k ∣ OMA.S_oeis_a047802.a n := by
  exact Nat.sInf_mem (exists_abundant_avoiding n)

theorem a_minimal (n x : ℕ) (hx : 0 < x) (ha : 2 * x < ArithmeticFunction.sigma 1 x)
    (havoid : ∀ k < n, ¬Nat.nth Nat.Prime k ∣ x) : OMA.S_oeis_a047802.a n ≤ x := by
  exact Nat.sInf_le ⟨hx, ha, havoid⟩

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

lemma sigma_prime_pow_mono {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hab : a ≤ b) :
    p * ArithmeticFunction.sigma 1 (p ^ a) ≤
      q * ArithmeticFunction.sigma 1 (q ^ b) := by
  apply Nat.mul_le_mul hpq
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hq]
  calc
    (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ ∑ i ∈ Finset.range (a + 1), q ^ i := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_left hpq i
    _ ≤ ∑ i ∈ Finset.range (b + 1), q ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma sigma_transfer {p q c a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a ≤ b) (hcp : c.Coprime p) (hcq : c.Coprime q) :
    p * ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1)) ≤
      q * ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b) := by
  have hpqc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    omega)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcq.mul_left (hpqc.pow_left a)).pow_right (b + 1)),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right a),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcq.mul_left (hpqc.pow_left (a + 1))).pow_right b),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right (a + 1)),
    sigma_prime_pow_succ hp, sigma_prime_pow_succ hq]
  have h := sigma_prime_pow_mono hp hq hpq.le hab
  nlinarith [Nat.mul_le_mul_left (ArithmeticFunction.sigma 1 c) h]

lemma transfer_abundant {p q c a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a ≤ b) (hcp : c.Coprime p) (hcq : c.Coprime q)
    (hσ : 2 * (c * p ^ a * q ^ (b + 1)) <
      ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1))) :
    2 * (c * p ^ (a + 1) * q ^ b) <
      ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b) := by
  have hscale : (c * p ^ (a + 1) * q ^ b) * q = (c * p ^ a * q ^ (b + 1)) * p := by
    simp only [pow_succ]
    ring
  have h := sigma_transfer hp hq hpq hab hcp hcq
  have hstrict := Nat.mul_lt_mul_of_pos_left hσ hp.pos
  by_contra hc
  have hc' := Nat.mul_le_mul_left q (show ArithmeticFunction.sigma 1
    (c * p ^ (a + 1) * q ^ b) ≤ 2 * (c * p ^ (a + 1) * q ^ b) by omega)
  nlinarith

theorem exponents_ordered (S : Set ℕ) (m : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (hS : ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → m ≤ u)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpS : p ∈ S) :
    m.factorization q ≤ m.factorization p := by
  by_contra horder
  let a := m.factorization p
  let b := m.factorization q - 1
  let u := ordCompl[p] m
  let c := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p hm.ne'
  have hc : 0 < c := Nat.ordCompl_pos q hu.ne'
  have hb : m.factorization q = b + 1 := by dsimp [b]; omega
  have huq : u.factorization q = m.factorization q := by
    dsimp [u]
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne (by omega)
  have hmu : p ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have huc : q ^ (b + 1) * c = u := by
    simpa only [c, huq, hb] using Nat.ordProj_mul_ordCompl_eq_self u q
  have hmprod : c * p ^ a * q ^ (b + 1) = m := by
    rw [← hmu, ← huc]
    ring
  have hcp : c.Coprime p :=
    (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd u q) (Nat.coprime_ordCompl hp hm.ne')).symm
  have hcq : c.Coprime q := (Nat.coprime_ordCompl hq hu.ne').symm
  let v := c * p ^ (a + 1) * q ^ b
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos hc (pow_pos hp.pos _)) (pow_pos hq.pos _)
  have hscale : v * q = m * p := by
    rw [← hmprod]
    dsimp [v]
    simp only [pow_succ]
    ring
  have hvσ : 2 * v < ArithmeticFunction.sigma 1 v := by
    apply transfer_abundant hp hq hpq (by dsimp [a, b]; omega) hcp hcq
    rwa [hmprod]
  have hvS : ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S := by
    intro r hr hrv
    have hrd : r ∣ m * p := by rw [← hscale]; exact dvd_mul_of_dvd_left hrv q
    rcases hr.dvd_mul.mp hrd with hrm | hrp
    · exact hS r hr hrm
    · have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      simpa only [heq] using hpS
  have hle := hmin v hv hvσ hvS
  nlinarith [Nat.mul_le_mul_right q hle]

theorem smallest_prime_cube (S : Set ℕ) (m r : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (hS : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) → m ≤ u)
    (hr : r.Prime) (hrS : r ∈ S) (hsmall : ∀ p : ℕ, p.Prime → p ∈ S → r ≤ p)
    {p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ m) : r ^ 3 ∣ m := by
  have hpdiv : p ∣ m := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hp3
  have hrp := hsmall p hp (hS p hp hpdiv)
  rcases hrp.eq_or_lt with heq | hlt
  · simpa only [heq] using hp3
  · apply (hr.pow_dvd_iff_le_factorization hm.ne').mpr
    exact ((hp.pow_dvd_iff_le_factorization hm.ne').mp hp3).trans
      (exponents_ordered S m hm hσ hS hmin hr hp hlt hrS)

lemma avoids_iff_prime_divisors_ge (n m : ℕ) :
    (∀ k < n, ¬ Nat.nth Nat.Prime k ∣ m) ↔
      ∀ r : ℕ, r.Prime → r ∣ m → Nat.nth Nat.Prime n ≤ r := by
  constructor
  · intro h r hr hrd
    by_contra hlt
    have hindex : Nat.count Nat.Prime r < n := by
      apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      simpa only [Nat.nth_count hr] using (show r < Nat.nth Nat.Prime n by omega)
    apply h _ hindex
    simpa only [Nat.nth_count hr] using hrd
  · intro h k hk hkd
    have hge := h _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k) hkd
    change Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime k at hge
    have hlt := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hk
    change Nat.nth Nat.Prime k < Nat.nth Nat.Prime n at hlt
    omega

theorem first_allowed_prime_cube (n m : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (havoid : ∀ k < n, ¬ Nat.nth Nat.Prime k ∣ m)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ k < n, ¬ Nat.nth Nat.Prime k ∣ u) → m ≤ u)
    {p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ m) : (Nat.nth Nat.Prime n) ^ 3 ∣ m := by
  apply smallest_prime_cube {r | Nat.nth Nat.Prime n ≤ r} m (Nat.nth Nat.Prime n) hm hσ
    ((avoids_iff_prime_divisors_ge n m).mp havoid)
    (fun u hu huσ huS => hmin u hu huσ ((avoids_iff_prime_divisors_ge n u).mpr huS))
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n)
    (by change Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime n; exact le_rfl)
    (fun _ _ hr => hr) hp hp3

lemma I_pos {n : ℕ} (hn : 0 < n) : 0 < ((ArithmeticFunction.sigma 1 n : ℚ) / ((n : ℕ) : ℚ)) := by
  exact div_pos (by exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne') (by exact_mod_cast hn)

lemma abundant_iff {n : ℕ} (hn : 0 < n) :
    2 * n < ArithmeticFunction.sigma 1 n ↔ (2 : ℚ) < ((ArithmeticFunction.sigma 1 n : ℚ) / ((n : ℕ) : ℚ)) := by
  rw [lt_div_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)]
  norm_cast

lemma A_pos (p e : ℕ) : 0 < (1 + 1 / ∑ i ∈ Finset.range e, (p : ℚ) ^ (i + 1)) := by
  have : (0 : ℚ) ≤ 1 / ∑ i ∈ Finset.range e, (p : ℚ) ^ (i + 1) := by positivity

  linarith

lemma A_antitone {p e f : ℕ} (hp : 0 < p) (he : 0 < e) (hef : e ≤ f) : (1 + 1 / ∑ i ∈ Finset.range f, (p : ℚ) ^ (i + 1)) ≤ (1 + 1 / ∑ i ∈ Finset.range e, (p : ℚ) ^ (i + 1)) := by
  have hpos : (0 : ℚ) < ∑ i ∈ Finset.range e, (p : ℚ) ^ (i + 1) := by
    have h := Finset.single_le_sum (f := fun i : ℕ => (p : ℚ) ^ (i + 1))
      (fun i _ => by positivity) (Finset.mem_range.mpr he : 0 ∈ Finset.range e)
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    simp only [zero_add, pow_one] at h
    exact hp'.trans_le h
  have hsum : (∑ i ∈ Finset.range e, (p : ℚ) ^ (i + 1)) ≤
      ∑ i ∈ Finset.range f, (p : ℚ) ^ (i + 1) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hef) (fun _ _ _ => by positivity)

  linarith [one_div_le_one_div_of_le hpos hsum]

lemma I_mul {m n : ℕ} (h : m.Coprime n) : ((ArithmeticFunction.sigma 1 (m * n) : ℚ) / (((m * n) : ℕ) : ℚ)) = ((ArithmeticFunction.sigma 1 m : ℚ) / ((m : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 n : ℚ) / ((n : ℕ) : ℚ)) := by
  simp only [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
  ring

lemma A_denominator {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ (i + 1)) =
      (p : ℚ) * ArithmeticFunction.sigma 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  simp only [pow_succ', Finset.mul_sum]

lemma I_prime_pow_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((ArithmeticFunction.sigma 1 (p ^ (e + 1)) : ℚ) / (((p ^ (e + 1)) : ℕ) : ℚ)) = ((ArithmeticFunction.sigma 1 (p ^ e) : ℚ) / (((p ^ e) : ℕ) : ℚ)) * (1 + 1 / ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ (i + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs0 : (ArithmeticFunction.sigma 1 (p ^ e) : ℚ) ≠ 0 := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero _ hp.ne_zero)).ne'
  rw [A_denominator hp, sigma_prime_pow_succ hp]
  push_cast
  simp only [pow_succ]
  field_simp

lemma I_prime {p : ℕ} (hp : p.Prime) : ((ArithmeticFunction.sigma 1 p : ℚ) / ((p : ℕ) : ℚ)) = 1 + 1 / (p : ℚ) := by
  simpa [] using I_prime_pow_step hp 0

lemma prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

lemma isMinimal_of_nat {y N : ℕ} (hN : 0 < N)
    (hab : 2 * N < ArithmeticFunction.sigma 1 N)
    (ha : ∀ p : ℕ, p.Prime → p ∣ N → y ≤ p)
    (hmin : ∀ M : ℕ, 0 < M → 2 * M < ArithmeticFunction.sigma 1 M →
      (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M) : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M) :=
  ⟨hN, (abundant_iff hN).mp hab, ha, fun M hM hI hMa => hmin M hM ((abundant_iff hM).mpr hI) hMa⟩

lemma no_exchange {y N M t f : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M)) (hM : 0 < M)
    (hscale : M * t = N * f) (hsize : f < t) (hI : ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)))
    (hf : ∀ p : ℕ, p.Prime → p ∣ f → y ≤ p) : False := by
  have hallowed : ∀ p : ℕ, p.Prime → p ∣ M → y ≤ p := by
    intro p hp hpd
    have hprod : p ∣ N * f := by rw [← hscale]; exact dvd_mul_of_dvd_left hpd t
    exact (hp.dvd_mul.mp hprod).elim (hN.2.2.1 p hp) (hf p hp)
  have hle := hN.2.2.2 M hM (hN.2.1.trans hI) hallowed
  nlinarith [Nat.mul_le_mul_right t hle, hN.1]

lemma first_exchange_ratio {y Q r c : ℕ} (hy : y.Prime) (hQ : Q.Prime) (hr : r.Prime)
    (hyQ : y < Q) (hQr : Q < r) (hc : 0 < c)
    (hcy : c.Coprime y) (hcQ : c.Coprime Q) (hcr : c.Coprime r) (a b : ℕ) :
    ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℚ) / (((c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℕ) : ℚ)) /
        ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q ^ (b + 2)) : ℚ) / (((c * y ^ (a + 3) * Q ^ (b + 2)) : ℕ) : ℚ)) =
      (1 + 1 / (r : ℚ)) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2), (Q : ℚ) ^ (i + 1))) := by
  have hyQc := prime_coprime hy hQ (by omega)
  have hyrc := prime_coprime hy hr (by omega)
  have hQrc := prime_coprime hQ hr (by omega)
  let K := ((ArithmeticFunction.sigma 1 c : ℚ) / ((c : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (y ^ (a + 2)) : ℚ) / (((y ^ (a + 2)) : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (Q ^ (b + 1)) : ℚ) / (((Q ^ (b + 1)) : ℕ) : ℚ))
  have hK : 0 < K := mul_pos (mul_pos (I_pos hc) (I_pos (pow_pos hy.pos _)))
    (I_pos (pow_pos hQ.pos _))
  have hN : ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q ^ (b + 2)) : ℚ) / (((c * y ^ (a + 3) * Q ^ (b + 2)) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2), (Q : ℚ) ^ (i + 1)) := by
    rw [I_mul ((hcQ.mul_left (hyQc.pow_left (a + 3))).pow_right (b + 2)),
      I_mul (hcy.pow_right (a + 3)), I_prime_pow_step hy (a + 2), I_prime_pow_step hQ (b + 1)]
    dsimp [K]
    ring
  have hM : ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℚ) / (((c * y ^ (a + 2) * Q ^ (b + 1) * r) : ℕ) : ℚ)) = K * (1 + 1 / (r : ℚ)) := by
    rw [I_mul ((hcr.mul_left (hyrc.pow_left (a + 2))).mul_left (hQrc.pow_left (b + 1))),
      I_mul ((hcQ.mul_left (hyQc.pow_left (a + 2))).pow_right (b + 1)),
      I_mul (hcy.pow_right (a + 2)), I_prime hr]
  rw [hN, hM]
  field_simp [hK.ne', (A_pos y (a + 3)).ne', (A_pos Q (b + 2)).ne']

theorem first_exchange_contradiction {y Q r c N : ℕ} (hy : y.Prime) (hQ : Q.Prime)
    (hr : r.Prime) (hyQ : y < Q) (hQr : Q < r) (hc : 0 < c)
    (hcy : c.Coprime y) (hcQ : c.Coprime Q) (hcr : c.Coprime r) (a b : ℕ)
    (hdecomp : N = c * y ^ (a + 3) * Q ^ (b + 2)) (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hgain : (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) < 1 + 1 / (r : ℚ)) (hsize : r < y * Q) : False := by
  let M := c * y ^ (a + 2) * Q ^ (b + 1) * r
  have hM : 0 < M := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hc (pow_pos hy.pos _)) (pow_pos hQ.pos _)) hr.pos
  have hscale : M * (y * Q) = N * r := by
    rw [hdecomp]
    dsimp [M]
    simp only [pow_succ]
    ring
  have hbound : (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2), (Q : ℚ) ^ (i + 1)) ≤ (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) :=
    mul_le_mul (A_antitone hy.pos (by decide) (by omega))
      (A_antitone hQ.pos (by decide) (by omega)) (A_pos Q (b + 2)).le (A_pos y 3).le
  have hratio : ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) =
      (1 + 1 / (r : ℚ)) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2), (Q : ℚ) ^ (i + 1))) := by
    rw [hdecomp]
    exact first_exchange_ratio hy hQ hr hyQ hQr hc hcy hcQ hcr a b
  have hden : 0 < (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range (b + 2), (Q : ℚ) ^ (i + 1)) := mul_pos (A_pos _ _) (A_pos _ _)
  have hquot : 1 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) := by
    rw [hratio, lt_div_iff₀ hden]
    simpa only [one_mul] using hbound.trans_lt hgain
  have hI : ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) := by simpa only [one_mul] using (lt_div_iff₀ (I_pos hN.1)).mp hquot
  apply no_exchange hN hM hscale hsize hI
  intro p hp hpd
  have heq := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpd
  omega

lemma second_exchange_ratio {y Q Q1 Z c : ℕ} (hy : y.Prime) (hQ : Q.Prime)
    (hQ1 : Q1.Prime) (hZ : Z.Prime) (hyQ : y < Q) (hQQ1 : Q < Q1) (hQ1Z : Q1 < Z)
    (hc : 0 < c) (hcy : c.Coprime y) (hcQ : c.Coprime Q)
    (hcQ1 : c.Coprime Q1) (hcZ : c.Coprime Z) (a : ℕ) :
    ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℚ) / (((c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q * Q1 * Z) : ℚ) / (((c * y ^ (a + 3) * Q * Q1 * Z) : ℕ) : ℚ)) =
      ((1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1))) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ))) := by
  have hyQc := prime_coprime hy hQ (by omega)
  have hyQ1c := prime_coprime hy hQ1 (by omega)
  have hyZc := prime_coprime hy hZ (by omega)
  have hQQ1c := prime_coprime hQ hQ1 (by omega)
  have hQZc := prime_coprime hQ hZ (by omega)
  have hQ1Zc := prime_coprime hQ1 hZ (by omega)
  let K := ((ArithmeticFunction.sigma 1 c : ℚ) / ((c : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 (y ^ (a + 2)) : ℚ) / (((y ^ (a + 2)) : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 Q : ℚ) / ((Q : ℕ) : ℚ)) * ((ArithmeticFunction.sigma 1 Q1 : ℚ) / ((Q1 : ℕ) : ℚ))
  have hK : 0 < K := mul_pos (mul_pos (mul_pos (I_pos hc)
    (I_pos (pow_pos hy.pos _))) (I_pos hQ.pos)) (I_pos hQ1.pos)
  have hN : ((ArithmeticFunction.sigma 1 (c * y ^ (a + 3) * Q * Q1 * Z) : ℚ) / (((c * y ^ (a + 3) * Q * Q1 * Z) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) := by
    rw [I_mul (((hcZ.mul_left (hyZc.pow_left (a + 3))).mul_left hQZc).mul_left hQ1Zc),
      I_mul ((hcQ1.mul_left (hyQ1c.pow_left (a + 3))).mul_left hQQ1c),
      I_mul (hcQ.mul_left (hyQc.pow_left (a + 3))), I_mul (hcy.pow_right (a + 3)),
      I_prime_pow_step hy (a + 2), I_prime hZ]
    dsimp [K]
    ring
  have hM : ((ArithmeticFunction.sigma 1 (c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℚ) / (((c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2) : ℕ) : ℚ)) = K * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)) := by
    rw [I_mul (((hcQ1.mul_left (hyQ1c.pow_left (a + 2))).mul_left (hQQ1c.pow_left 2)).pow_right 2),
      I_mul ((hcQ.mul_left (hyQc.pow_left (a + 2))).pow_right 2),
      I_mul (hcy.pow_right (a + 2)), I_prime_pow_step hQ 1, I_prime_pow_step hQ1 1]
    simp only [pow_one]
    dsimp [K]
    ring
  have hZpos : (0 : ℚ) < 1 + 1 / (Z : ℚ) := by positivity
  rw [hN, hM]
  field_simp [hK.ne', (A_pos y (a + 3)).ne', hZpos.ne']

theorem second_exchange_contradiction {y Q Q1 Z c N : ℕ} (hy : y.Prime) (hQ : Q.Prime)
    (hQ1 : Q1.Prime) (hZ : Z.Prime) (hyQ : y < Q) (hQQ1 : Q < Q1) (hQ1Z : Q1 < Z)
    (hc : 0 < c) (hcy : c.Coprime y) (hcQ : c.Coprime Q)
    (hcQ1 : c.Coprime Q1) (hcZ : c.Coprime Z) (a : ℕ)
    (hdecomp : N = c * y ^ (a + 3) * Q * Q1 * Z) (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hgain : (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)))
    (hsize : Q * Q1 < y * Z) : False := by
  let M := c * y ^ (a + 2) * Q ^ 2 * Q1 ^ 2
  have hM : 0 < M := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hc (pow_pos hy.pos _)) (pow_pos hQ.pos _)) (pow_pos hQ1.pos _)
  have hscale : M * (y * Z) = N * (Q * Q1) := by
    rw [hdecomp]
    dsimp [M]
    simp only [pow_succ]
    ring
  have hZpos : (0 : ℚ) < 1 + 1 / (Z : ℚ) := by positivity
  have hbound : (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) ≤ (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) :=
    mul_le_mul_of_nonneg_right (A_antitone hy.pos (by decide) (by omega)) hZpos.le
  have hratio : ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) =
      ((1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1))) / ((1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ))) := by
    rw [hdecomp]
    exact second_exchange_ratio hy hQ hQ1 hZ hyQ hQQ1 hQ1Z hc hcy hcQ hcQ1 hcZ a
  have hden : 0 < (1 + 1 / ∑ i ∈ Finset.range (a + 3), (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) := mul_pos (A_pos _ _) hZpos
  have hquot : 1 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) / ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) := by
    rw [hratio, lt_div_iff₀ hden]
    simpa only [one_mul] using hbound.trans_lt hgain
  have hI : ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) := by simpa only [one_mul] using (lt_div_iff₀ (I_pos hN.1)).mp hquot
  apply no_exchange hN hM hscale hsize hI
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with hpQ | hpQ1
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hQ).mp hpQ
    omega
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hQ1).mp hpQ1
    omega

lemma a_isMinimal (n : ℕ) : (0 < (a n) ∧ 2 < ((ArithmeticFunction.sigma 1 (a n) : ℚ) / (((a n) : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ (a n) → (Nat.nth Nat.Prime n) ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → (Nat.nth Nat.Prime n) ≤ p) → (a n) ≤ M) := by
  obtain ⟨hpos, hab, havoid⟩ := a_spec n
  apply isMinimal_of_nat hpos hab ((avoids_iff_prime_divisors_ge n _).mp havoid)
  intro M hM hMa hallowed
  exact a_minimal n M hM hMa
    ((avoids_iff_prime_divisors_ge n M).mpr hallowed)

lemma ordered {y N p q : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M)) (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (hyp : y ≤ p) :
    N.factorization q ≤ N.factorization p := by
  apply exponents_ordered {r | y ≤ r} N hN.1
    ((abundant_iff hN.1).mpr hN.2.1) hN.2.2.1 _ hp hq hpq hyp
  intro M hM hab hallowed
  exact hN.2.2.2 M hM ((abundant_iff hM).mp hab) hallowed

lemma support_segment {y N p Z : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hp : p.Prime) (hZ : Z.Prime) (hZd : Z ∣ N) (hyp : y ≤ p) (hpZ : p ≤ Z) :
    p ∣ N := by
  rcases hpZ.eq_or_lt with heq | hlt
  · simpa only [heq] using hZd
  · apply (hp.dvd_iff_one_le_factorization hN.1.ne').mpr
    exact ((hZ.dvd_iff_one_le_factorization hN.1.ne').mp hZd).trans
      (ordered hN hp hZ hlt hyp)

lemma exists_largest_prime {y N : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M)) :
    ∃ Z : ℕ, Z.Prime ∧ Z ∣ N ∧ ∀ p, p.Prime → p ∣ N → p ≤ Z := by
  have hNne : N ≠ 1 := by
    intro heq
    have hab := (abundant_iff hN.1).mpr hN.2.1
    simp [heq] at hab
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hNne
  have hne : N.primeFactors.Nonempty := ⟨p, hp.mem_primeFactors hpd hN.1.ne'⟩
  have hmem := N.primeFactors.max'_mem hne
  refine ⟨N.primeFactors.max' hne, Nat.prime_of_mem_primeFactors hmem,
    Nat.dvd_of_mem_primeFactors hmem, ?_⟩
  intro q hq hqd
  exact N.primeFactors.le_max' q (hq.mem_primeFactors hqd hN.1.ne')

lemma split_two_primes {N p q : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ∃ c : ℕ, 0 < c ∧ N = c * p ^ N.factorization p * q ^ N.factorization q ∧
      c.Coprime p ∧ c.Coprime q ∧ c ∣ N ∧
      ∀ r, r ≠ p → r ≠ q → c.factorization r = N.factorization r := by
  let u := ordCompl[p] N
  let c := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p hN.ne'
  have hc : 0 < c := Nat.ordCompl_pos q hu.ne'
  have huq : u.factorization q = N.factorization q := by
    dsimp [u]
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne hpq.symm
  have hNu : p ^ N.factorization p * u = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have huc : q ^ N.factorization q * c = u := by
    simpa only [c, huq] using Nat.ordProj_mul_ordCompl_eq_self u q
  refine ⟨c, hc, ?_, ?_, (Nat.coprime_ordCompl hq hu.ne').symm,
    dvd_trans (Nat.ordCompl_dvd u q) (Nat.ordCompl_dvd N p), ?_⟩
  · calc
      N = p ^ N.factorization p * u := hNu.symm
      _ = c * p ^ N.factorization p * q ^ N.factorization q := by rw [← huc]; ring
  · exact (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd u q)
      (Nat.coprime_ordCompl hp hN.ne')).symm
  · intro r hrp hrq
    dsimp [c, u]
    rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl,
      Finsupp.erase_ne hrq, Finsupp.erase_ne hrp]

theorem no_smallest_cube_of_exchanges {y Q Q1 Z r N : ℕ}
    (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M)) (hy : y.Prime) (hQ : Q.Prime)
    (hQ1 : Q1.Prime) (hZ : Z.Prime) (hr : r.Prime)
    (hyQ : y < Q) (hQQ1 : Q < Q1) (hQ1Z : Q1 < Z) (hZr : Z < r)
    (hZd : Z ∣ N) (hmax : ∀ p, p.Prime → p ∣ N → p ≤ Z)
    (hgain1 : (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) < 1 + 1 / (r : ℚ)) (hsize1 : r < y * Q)
    (hgain2 : (1 + 1 / ∑ i ∈ Finset.range 3, (y : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)))
    (hsize2 : Q * Q1 < y * Z) : ¬ y ^ 3 ∣ N := by
  intro hy3
  have hey : 3 ≤ N.factorization y := (hy.pow_dvd_iff_le_factorization hN.1.ne').mp hy3
  have hQd : Q ∣ N := support_segment hN hQ hZ hZd (by omega) (by omega)
  have heQ : 1 ≤ N.factorization Q := (hQ.dvd_iff_one_le_factorization hN.1.ne').mp hQd
  have hrnd : ¬r ∣ N := by intro hd; have := hmax r hr hd; omega
  obtain ⟨u, hu, hNu, huy, huQ, huN, hval⟩ := split_two_primes hN.1 hy hQ (by omega)
  by_cases heQ2 : 2 ≤ N.factorization Q
  · have hur : u.Coprime r := (hr.coprime_iff_not_dvd.mpr
      (fun hd => hrnd (dvd_trans hd huN))).symm
    have hdecomp : N = u * y ^ ((N.factorization y - 3) + 3) *
        Q ^ ((N.factorization Q - 2) + 2) := by
      simpa only [Nat.sub_add_cancel hey, Nat.sub_add_cancel heQ2] using hNu
    exact first_exchange_contradiction hy hQ hr hyQ (by omega) hu huy huQ hur
      (N.factorization y - 3) (N.factorization Q - 2) hdecomp hN hgain1 hsize1
  · have heQeq : N.factorization Q = 1 := by omega
    have heQ1 : N.factorization Q1 = 1 := by
      have hlow := (hQ1.dvd_iff_one_le_factorization hN.1.ne').mp
        (support_segment hN hQ1 hZ hZd (by omega) (by omega))
      have hhigh := ordered hN hQ hQ1 hQQ1 (by omega)
      omega
    have heZ : N.factorization Z = 1 := by
      have hlow := (hZ.dvd_iff_one_le_factorization hN.1.ne').mp hZd
      have hhigh := ordered hN hQ hZ (by omega) (by omega)
      omega
    have huQ1 : u.factorization Q1 = 1 := (hval Q1 (by omega) (by omega)).trans heQ1
    have huZ : u.factorization Z = 1 := (hval Z (by omega) (by omega)).trans heZ
    obtain ⟨c, hc, huc, hcQ1, hcZ, hcu, _⟩ := split_two_primes hu hQ1 hZ (by omega)
    have hcy : c.Coprime y := huy.of_dvd_left hcu
    have hcQ : c.Coprime Q := huQ.of_dvd_left hcu
    have hdecomp : N = c * y ^ ((N.factorization y - 3) + 3) * Q * Q1 * Z := by
      rw [Nat.sub_add_cancel hey]
      calc
        N = u * y ^ N.factorization y * Q ^ N.factorization Q := hNu
        _ = c * y ^ N.factorization y * Q * Q1 * Z := by
          rw [huc, huQ1, huZ, heQeq]
          simp only [pow_one]
          ring
    exact second_exchange_contradiction hy hQ hQ1 hZ hyQ hQQ1 hQ1Z hc hcy hcQ hcQ1 hcZ
      (N.factorization y - 3) hdecomp hN hgain2 hsize2

theorem a_cubefree_of_exchanges (n Q Q1 Z r : ℕ)
    (hQ : Q.Prime) (hQ1 : Q1.Prime) (hZ : Z.Prime) (hr : r.Prime)
    (hyQ : Nat.nth Nat.Prime n < Q) (hQQ1 : Q < Q1) (hQ1Z : Q1 < Z) (hZr : Z < r)
    (hZd : Z ∣ a n) (hmax : ∀ p, p.Prime → p ∣ a n → p ≤ Z)
    (hgain1 : (1 + 1 / ∑ i ∈ Finset.range 3, ((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) < 1 + 1 / (r : ℚ))
    (hsize1 : r < Nat.nth Nat.Prime n * Q)
    (hgain2 : (1 + 1 / ∑ i ∈ Finset.range 3, ((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) < (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)))
    (hsize2 : Q * Q1 < Nat.nth Nat.Prime n * Z) :
    ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ a n := by
  have hnocube := no_smallest_cube_of_exchanges (a_isMinimal n)
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n) hQ hQ1 hZ hr
    hyQ hQQ1 hQ1Z hZr hZd hmax hgain1 hsize1 hgain2 hsize2
  obtain ⟨hpos, hab, havoid⟩ := a_spec n
  intro p hp hp3
  apply hnocube
  exact first_allowed_prime_cube n (a n) hpos hab havoid
    (a_minimal n) hp hp3

lemma mem_primesBetween {y x p : ℕ} : p ∈ ((Finset.Icc y x).filter Nat.Prime) ↔ y ≤ p ∧ p ≤ x ∧ p.Prime := by
  simp [and_assoc]

lemma prime_euler_factor_ge_one {p : ℕ} (hp : p.Prime) :
    (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

lemma I_prime_pow_lt_euler {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((ArithmeticFunction.sigma 1 (p ^ e) : ℚ) / (((p ^ e) : ℕ) : ℚ)) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := by linarith
  have hs : (ArithmeticFunction.sigma 1 (p ^ e) : ℚ) =
      ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    norm_cast
  rw [Nat.cast_pow, div_lt_div_iff₀ (pow_pos hp0 _) (by linarith), hs]
  have hgeom := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at hgeom
  linarith

lemma I_factorization {N : ℕ} (hN : 0 < N) :
    ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) = ∏ p ∈ N.primeFactors, ((ArithmeticFunction.sigma 1 (p ^ N.factorization p) : ℚ) / (((p ^ N.factorization p) : ℕ) : ℚ)) := by
  have hs : ArithmeticFunction.sigma 1 N =
      ∏ p ∈ N.primeFactors, ArithmeticFunction.sigma 1 (p ^ N.factorization p) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hN.ne']
    rfl
  have hn : (N : ℚ) = ∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN.ne'
  simp only [hs, Nat.cast_prod, Nat.cast_pow]
  rw [hn, Finset.prod_div_distrib]

lemma I_le_euler_primeFactors {N : ℕ} (hN : 0 < N) :
    ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ≤ ∏ p ∈ N.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  rw [I_factorization hN]
  apply Finset.prod_le_prod
  · intro p hp
    exact (I_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).le
  · intro p hp
    exact (I_prime_pow_lt_euler (Nat.prime_of_mem_primeFactors hp) _).le

lemma euler_subset {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ T, (p : ℚ) / ((p : ℚ) - 1) := by
  apply Finset.prod_le_prod_of_subset_of_one_le hST
  · intro p hp
    exact zero_le_one.trans (prime_euler_factor_ge_one (hT p (hST hp)))
  · intro p hp _
    exact prime_euler_factor_ge_one (hT p hp)

lemma I_squarefree_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((ArithmeticFunction.sigma 1 (∏ p ∈ S, p) : ℚ) / (((∏ p ∈ S, p) : ℕ) : ℚ)) = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
  have hs := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod_of_prime S hS
  calc
    ((ArithmeticFunction.sigma 1 (∏ p ∈ S, p) : ℚ) / (((∏ p ∈ S, p) : ℕ) : ℚ)) = (∏ p ∈ S, (ArithmeticFunction.sigma 1 p : ℚ)) /
        (∏ p ∈ S, (p : ℚ)) := by simp only [hs, Nat.cast_prod]
    _ = ∏ p ∈ S, ((ArithmeticFunction.sigma 1 p : ℚ) / ((p : ℕ) : ℚ)) := by simp only [Finset.prod_div_distrib]
    _ = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact I_prime (hS p hp)

theorem exists_prime_divisor_gt_of_F_le_two {y N x : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hF : (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) ≤ 2) : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ x < p := by
  by_contra hnone
  have hsub : N.primeFactors ⊆ ((Finset.Icc y x).filter Nat.Prime) := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_primesBetween.mpr ⟨hN.2.2.1 p hpprime hpd,
      by by_contra h; exact hnone ⟨p, hpprime, hpd, by omega⟩, hpprime⟩
  have hbound : ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ≤ (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) := (I_le_euler_primeFactors hN.1).trans
    (euler_subset hsub (fun p hp => (mem_primesBetween.mp hp).2.2))
  exact (not_lt_of_ge (hbound.trans hF)) hN.2.1

theorem lower_support_of_F_le_two {y N x Z : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hmax : ∀ p, p.Prime → p ∣ N → p ≤ Z) (hF : (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) ≤ 2) : x < Z := by
  obtain ⟨p, hp, hpd, hxp⟩ := exists_prime_divisor_gt_of_F_le_two hN hF
  exact hxp.trans_le (hmax p hp hpd)

theorem upper_support_of_H_gt_two {y N x : ℕ} (hN : (0 < N ∧ 2 < ((ArithmeticFunction.sigma 1 N : ℚ) / ((N : ℕ) : ℚ)) ∧ (∀ p : ℕ, p.Prime → p ∣ N → y ≤ p) ∧ ∀ M : ℕ, 0 < M → 2 < ((ArithmeticFunction.sigma 1 M : ℚ) / ((M : ℕ) : ℚ)) → (∀ p : ℕ, p.Prime → p ∣ M → y ≤ p) → N ≤ M))
    (hH : 2 < (∏ p ∈ ((Finset.Icc y x).filter Nat.Prime), (1 + 1 / (p : ℚ)))) : ∀ Z, Z.Prime → Z ∣ N → Z ≤ x := by
  intro Z hZ hZd
  by_contra hnot
  have hxZ : x < Z := by omega
  let S := ((Finset.Icc y x).filter Nat.Prime)
  let D := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_primesBetween.mp hp).2.2
  have hDpos : 0 < D := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hsub : S ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hyp, hpx, hpprime⟩ := mem_primesBetween.mp hp
    exact hpprime.mem_primeFactors (support_segment hN hpprime hZ hZd
      hyp (hpx.trans hxZ.le)) hN.1.ne'
  have hDd : D ∣ N := dvd_trans (Finset.prod_dvd_prod_of_subset S N.primeFactors id hsub)
    (Nat.prod_primeFactors_dvd N)
  have hDI : 2 < ((ArithmeticFunction.sigma 1 D : ℚ) / ((D : ℕ) : ℚ)) := by
    rw [I_squarefree_product S hS]
    exact hH
  have hND : N ≤ D := hN.2.2.2 D hDpos hDI
    (fun p hp hpd => hN.2.2.1 p hp (dvd_trans hpd hDd))
  have hNeq : N = D := le_antisymm hND (Nat.le_of_dvd hN.1 hDd)
  have hZD : Z ∣ ∏ p ∈ S, p := by simpa only [hNeq] using hZd
  obtain ⟨p, hp, hZp⟩ := (hZ.prime.dvd_finsetProd_iff id).mp hZD
  have heq := (Nat.prime_dvd_prime_iff_eq hZ (hS p hp)).mp hZp
  have hpx := (mem_primesBetween.mp hp).2.1
  omega

theorem a_support_interval (n Z x0 x1 : ℕ)
    (hZ : Z.Prime) (hZd : Z ∣ a n)
    (hmax : ∀ p, p.Prime → p ∣ a n → p ≤ Z)
    (hF : (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x0).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) ≤ 2)
    (hH : 2 < (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x1).filter Nat.Prime), (1 + 1 / (p : ℚ)))) : x0 < Z ∧ Z ≤ x1 := by
  exact ⟨lower_support_of_F_le_two (a_isMinimal n) hmax hF,
    upper_support_of_H_gt_two (a_isMinimal n) hH Z hZ hZd⟩

theorem a_cubefree_of_exchange_endpoints (n x0 x1 Q Q1 R : ℕ)
    (hQ : Q.Prime) (hQ1 : Q1.Prime) (hR : R.Prime)
    (hyQ : Nat.nth Nat.Prime n < Q) (hQQ1 : Q < Q1) (hQ1lower : Q1 < x0 + 1)
    (hF : (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x0).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) ≤ 2)
    (hH : 2 < (∏ p ∈ ((Finset.Icc (Nat.nth Nat.Prime n) x1).filter Nat.Prime), (1 + 1 / (p : ℚ)))) (hx1R : x1 < R)
    (hgain1 : (1 + 1 / ∑ i ∈ Finset.range 3, ((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) <
      1 + 1 / (R : ℚ))
    (hsize1 : R < Nat.nth Nat.Prime n * Q)
    (hgain2 : (1 + 1 / ∑ i ∈ Finset.range 3, ((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / ((x0 + 1 : ℕ) : ℚ)) <
      (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)))
    (hsize2 : Q * Q1 < Nat.nth Nat.Prime n * (x0 + 1)) :
    ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ a n := by
  obtain ⟨Z, hZ, hZd, hmax⟩ := exists_largest_prime (a_isMinimal n)
  obtain ⟨hZlower, hZupper⟩ := a_support_interval n Z x0 x1 hZ hZd hmax hF hH
  have hlower : x0 + 1 ≤ Z := by omega
  have hinv : 1 / (Z : ℚ) ≤ 1 / ((x0 + 1 : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos x0) (by exact_mod_cast hlower)
  have hsum : 1 + 1 / (Z : ℚ) ≤ 1 + 1 / ((x0 + 1 : ℕ) : ℚ) := by linarith
  have hgain2Z : (1 + 1 / ∑ i ∈ Finset.range 3, ((Nat.nth Nat.Prime n) : ℚ) ^ (i + 1)) * (1 + 1 / (Z : ℚ)) <
      (1 + 1 / ∑ i ∈ Finset.range 2, (Q : ℚ) ^ (i + 1)) * (1 + 1 / ∑ i ∈ Finset.range 2, (Q1 : ℚ) ^ (i + 1)) := by
    exact (mul_le_mul_of_nonneg_left hsum
      (A_pos (Nat.nth Nat.Prime n) 3).le).trans_lt hgain2
  exact a_cubefree_of_exchanges n Q Q1 Z R hQ hQ1 hZ hR hyQ hQQ1
    (hQ1lower.trans_le hlower) (hZupper.trans_lt hx1R) hZd hmax hgain1 hsize1 hgain2Z
    (hsize2.trans_le (Nat.mul_le_mul_left _ hlower))

/-- The finitely many eligible starts with smallest allowed prime below 29. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 1 → Nat.nth Nat.Prime n < 29 →
  ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ a n

/-- Pure prime-product certificates, with no minimizer or index in the assertion. -/
def H2 : Prop := ∀ y : ℕ, y.Prime → 29 ≤ y →
  let T : ℚ := 1 + 1 / ((y : ℚ) + (y : ℚ) ^ 2 + (y : ℚ) ^ 3)
  let U : ℕ → ℚ := fun q => 1 + 1 / ((q : ℚ) + (q : ℚ) ^ 2)
  ∃ x0 x1 Q Q1 R : ℕ, Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ))) ∧
    x1 < R ∧ T * U Q < 1 + 1 / (R : ℚ) ∧ R < y * Q ∧
    T * (1 + 1 / ((x0 + 1 : ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047802.main := by
  intro hsmall hlarge n hn
  by_cases hy : Nat.nth Nat.Prime n < 29
  · exact hsmall n hn hy
  · have hge : 29 ≤ Nat.nth Nat.Prime n := by omega
    obtain ⟨x0, x1, Q, Q1, R, hQ, hQ1, hR, hyQ, hQQ1, hQ1lower,
      hF, hH, hx1R, hgain1, hsize1, hgain2, hsize2⟩ :=
      hlarge _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n) hge
    apply a_cubefree_of_exchange_endpoints n x0 x1 Q Q1 R hQ hQ1 hR
      hyQ hQQ1 hQ1lower hF hH hx1R _ hsize1 _ hsize2
    · simpa [Finset.sum_range_succ] using hgain1
    · simpa [Finset.sum_range_succ] using hgain2

end OMA.R_oeis_a047802_R1
