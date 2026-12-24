import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2

/-!
For odd u, the valuation of its weighted divisor moment plus the number
of its distinct primes is the valuation of the divisor count plus the sum
of the valuations of the prime exponents shifted by two. Applying this
identity to the prefix equality forces at least one exponent to be 2
modulo 4. With exactly one such exponent, the number of primes in the
resonant set bounds its divisibility by a power of two. With multiple
such exponents, the exact sum of valuations is retained.

Arithmetic function identities are adapted from @avatarneil's merged
R1 reduction of this same step.
-/


namespace OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

open scoped ArithmeticFunction.zeta

/-- `M` as the multiplicative arithmetic function `(id · τ) * ζ`. -/
private lemma moment_apply (n : ℕ) :
    (ArithmeticFunction.id.pmul (σ 0) * ζ) n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

private lemma moment_mult : (ArithmeticFunction.id.pmul (σ 0) * ζ).IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

/-- `M(p^k) = ∑_{i≤k} p^i (i+1)`. -/
private lemma moment_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    ∑ d ∈ (q ^ c).divisors, d * d.divisors.card = ∑ j ∈ range (c + 1), q ^ j * (j + 1) := by
  rw [Nat.sum_divisors_prime_pow hq]
  refine sum_congr rfl fun j _ => ?_
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

private theorem a_eq (n : ℕ) : OeisA245212.a n = 2 * ((n * n.divisors.card : ℕ) : ℤ)
    - ((∑ d ∈ n.divisors, d * d.divisors.card : ℕ) : ℤ) := by
  unfold OeisA245212.a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : ∑ d ∈ n.divisors, ((d * d.divisors.card : ℕ) : ℤ)
      = ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)
        + (n : ℤ) * (n.divisors.card : ℤ) := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
    rw [sum_insert Nat.self_notMem_properDivisors, add_comm]
    push_cast; rfl
  rw [Nat.cast_sum, hs]
  push_cast
  ring

private lemma M_mul {m k : ℕ} (h : m.Coprime k) :
    ∑ d ∈ (m * k).divisors, d * d.divisors.card
      = (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ k.divisors, d * d.divisors.card := by
  simp only [← moment_apply]
  exact moment_mult.map_mul_of_coprime h

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem series_pos (p : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < (∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) := by
  have h := single_le_sum (f := fun i : ℕ => (i + 1) * p ^ i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hn)
  have hl : 1 ≤ (∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) := by simpa using h
  omega

private theorem stable_under_add {a b k : ℕ} (ha : a ≠ 0) (hb : 2 ^ (k + 1) ∣ b) :
    padicValNat 2 (a + b) = k ↔ padicValNat 2 a = k := by
  have hab : a + b ≠ 0 := by omega
  have congr (j : ℕ) (hj : j ≤ k + 1) : 2 ^ j ∣ a + b ↔ 2 ^ j ∣ a := by
    have hbj : 2 ^ j ∣ b := (pow_dvd_pow 2 hj).trans hb
    exact ⟨fun h => by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h hbj,
      fun h => dvd_add h hbj⟩
  have low := (padicValNat_dvd_iff_le hab (n := k)).symm.trans
    ((congr k (by omega)).trans (padicValNat_dvd_iff_le ha))
  have high := (padicValNat_dvd_iff_le hab (n := k + 1)).symm.trans
    ((congr (k + 1) le_rfl).trans (padicValNat_dvd_iff_le ha))
  omega

private theorem series_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) ≡ (∑ i ∈ range n, (i + 1) * (1 : ℕ) ^ i) [MOD 2] := by
  have hp' : p ≡ 1 [MOD 2] := Nat.odd_iff.mp hp
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum_range_succ] at *
    exact ih.add ((Nat.ModEq.refl (n + 1)).mul (hp'.pow n))

private theorem geometric_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) ≡ n [MOD 2] := by
  have hp' : p ≡ 1 [MOD 2] := Nat.odd_iff.mp hp
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [sum_range_succ, one_pow, Nat.succ_eq_add_one] using ih.add (hp'.pow n)

private theorem series_one_twice (n : ℕ) : 2 * (∑ i ∈ range n, (i + 1) * (1 : ℕ) ^ i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∑ i ∈ range (n + 1), (i + 1) * (1 : ℕ) ^ i) = (∑ i ∈ range n, (i + 1) * (1 : ℕ) ^ i) + (n + 1) := by simp [sum_range_succ]
    rw [h]
    nlinarith only [ih]

private theorem series_double (p n : ℕ) :
    (∑ i ∈ range (2 * n), (i + 1) * (p : ℕ) ^ i) = (1 + p ^ n) * (∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) + n * p ^ n * ∑ i ∈ range n, p ^ i := by
  rw [two_mul, sum_range_add]
  have h : ∑ i ∈ range n, (n + i + 1) * p ^ (n + i) =
      p ^ n * (∑ i ∈ range n, (i + 1) * p ^ i) + n * p ^ n * ∑ i ∈ range n, p ^ i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [h]
  ring

private theorem factor_plus_one_valuation {p n : ℕ} (hp : Odd p) (hn : Even n) :
    padicValNat 2 (1 + p ^ n) = 1 := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hn
  have hx : p ^ 2 ≡ 1 [MOD 4] := by
    have h : p ^ 2 = 4 * (a ^ 2 + a) + 1 := by rw [ha]; ring
    change p ^ 2 % 4 = 1 % 4
    rw [h, Nat.mul_add_mod]
  have h2 : p ^ n ≡ 1 [MOD 4] := by
    rw [show n = 2 * b by omega, pow_mul]
    simpa only [one_pow] using hx.pow b
  have he : (1 + p ^ n) % 4 = 2 := (Nat.ModEq.refl 1).add h2
  have hpos : 1 + p ^ n ≠ 0 := by omega
  have hl : 1 ≤ padicValNat 2 (1 + p ^ n) :=
    (padicValNat_dvd_iff_le hpos).mp (by norm_num; omega)
  have hu : ¬2 ≤ padicValNat 2 (1 + p ^ n) := by
    intro h
    have hd := (padicValNat_dvd_iff_le hpos).mpr h
    norm_num at hd
    omega
  omega

private theorem valuation_series_even {p n : ℕ} (hp : Odd p)
    (hn : 0 < n) (he : Even n) :
    padicValNat 2 ((∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i)) + 1 = padicValNat 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm⟩ := he
    have hn' : n = 2 * m := by omega
    have hmpos : 0 < m := by omega
    by_cases hem : Even m
    · have hsmall : m < n := by omega
      have hv := ih m hsmall hmpos hem
      have hpval := factor_plus_one_valuation hp hem
      have hva : padicValNat 2 ((1 + p ^ m) * (∑ i ∈ range m, (i + 1) * (p : ℕ) ^ i)) = padicValNat 2 m := by
        rw [padicValNat.mul (by omega) (series_pos p hmpos).ne', hpval]
        omega
      have hgm : 2 ∣ ∑ i ∈ range m, p ^ i := by
        apply Nat.modEq_zero_iff_dvd.mp
        exact (geometric_mod_two p hp m).trans (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hem))
      have hmd : 2 ^ padicValNat 2 m ∣ m :=
        (padicValNat_dvd_iff_le hmpos.ne').mpr le_rfl
      have hh : 2 ^ (padicValNat 2 m + 1) ∣ m * p ^ m * ∑ i ∈ range m, p ^ i := by
        rw [pow_succ]
        exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hmd _) hgm
      have hne : (1 + p ^ m) * (∑ i ∈ range m, (i + 1) * (p : ℕ) ^ i) ≠ 0 :=
        Nat.mul_ne_zero (by omega) (series_pos p hmpos).ne'
      rw [hn', series_double, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hmpos.ne',
        padicValNat_self, (stable_under_add hne hh).mpr hva]
      omega
    · have hmd : ¬ 2 ∣ m := fun h => hem (even_iff_two_dvd.mpr h)
      have hmod : m % 2 = 1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hmd
        omega
      have hM : (∑ i ∈ range (2 * m), (i + 1) * (1 : ℕ) ^ i) = m * (2 * m + 1) := by
        have h := series_one_twice (2 * m)
        nlinarith only [h]
      have hM' : (∑ i ∈ range (2 * m), (i + 1) * (p : ℕ) ^ i) % 2 = 1 := by
        have hv : Odd (m * (2 * m + 1)) := (Nat.odd_iff.mpr hmod).mul ⟨m, rfl⟩
        have h := series_mod_two p hp (2 * m)
        change (∑ i ∈ range (2 * m), (i + 1) * (p : ℕ) ^ i) % 2 = (∑ i ∈ range (2 * m), (i + 1) * (1 : ℕ) ^ i) % 2 at h
        rwa [hM, Nat.odd_iff.mp hv] at h
      have hm0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd hmd
      have hM0 : padicValNat 2 ((∑ i ∈ range (2 * m), (i + 1) * (p : ℕ) ^ i)) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero, hM']; decide)
      rw [hn', padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hmpos.ne', padicValNat_self,
        hm0, hM0, add_zero, zero_add]

theorem valuation_series {p n : ℕ} (hp : Odd p) (hn : 0 < n) :
    padicValNat 2 ((∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i)) + 1 = padicValNat 2 n + padicValNat 2 (n + 1) := by
  by_cases he : Even n
  · have hnEven := even_iff_two_dvd.mp he
    have hodd : ¬2 ∣ n + 1 := by omega
    rw [padicValNat.eq_zero_of_not_dvd hodd, add_zero]
    exact valuation_series_even hp hn he
  · have hnOdd : ¬ 2 ∣ n := fun h => he (even_iff_two_dvd.mpr h)
    have hn0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnOdd
    have hv := valuation_series_even hp (n := n + 1) (by omega)
      (even_iff_two_dvd.mpr (by omega))
    have hs : (∑ i ∈ range (n + 1), (i + 1) * (p : ℕ) ^ i) = (∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) + (n + 1) * p ^ n := by simp [sum_range_succ]
    have hdiv : 2 ^ (padicValNat 2 ((∑ i ∈ range (n + 1), (i + 1) * (p : ℕ) ^ i)) + 1) ∣ (n + 1) * p ^ n :=
      dvd_mul_of_dvd_left ((padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mpr hv.le) _
    have hsum : padicValNat 2 ((∑ i ∈ range n, (i + 1) * (p : ℕ) ^ i) + (n + 1) * p ^ n) =
        padicValNat 2 ((∑ i ∈ range (n + 1), (i + 1) * (p : ℕ) ^ i)) := by rw [← hs]
    have hh := (stable_under_add (series_pos p hn).ne' hdiv).mp hsum
    rw [hn0, zero_add, ← hv, hh]

private theorem moment_ne_zero {u : ℕ} (hu : u ≠ 0) : (∑ d ∈ u.divisors, d * d.divisors.card) ≠ 0 := by
  have h := single_le_sum (f := fun d : ℕ => d * d.divisors.card)
    (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu)
  have h' : 1 ≤ (∑ d ∈ u.divisors, d * d.divisors.card) := by simpa using h
  omega

private theorem divisor_count_ne_zero {u : ℕ} (hu : u ≠ 0) : σ 0 u ≠ 0 := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact ((Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu⟩)).ne'

private theorem odd_not_two_dvd {n : ℕ} (hn : Odd n) : ¬2 ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hn]
  decide

private theorem prime_odd_of_dvd_odd {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : Odd n) :
    Odd p := by
  exact hp.eq_two_or_odd'.resolve_left fun he => odd_not_two_dvd hn (he ▸ hd)

theorem moment_valuation (n : ℕ) (hn : Odd n) :
    padicValNat 2 ((∑ d ∈ n.divisors, d * d.divisors.card)) + n.primeFactors.card =
      padicValNat 2 (σ 0 n) + ∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p + 2) := by
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    exact (by decide : ¬ Odd (0 : ℕ)) h |>.elim
  | one => simp [Nat.divisors_one]
  | prime_pow p e hp he =>
    intro ho
    have hpo := (Nat.odd_pow_iff he.ne').mp ho
    rw [Nat.primeFactors_prime_pow he.ne' hp, card_singleton, sum_singleton,
        Nat.factorization_pow_self hp, ArithmeticFunction.sigma_zero_apply_prime_pow hp,
        moment_prime_pow hp]
    simpa [mul_comm, Nat.add_assoc] using
      (valuation_series hpo (n := e + 1) (by omega))
  | coprime a b ha hb hco ia ib =>
    intro hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have ha' := ia (Nat.Odd.of_mul_left hab)
    have hb' := ib (Nat.Odd.of_mul_right hab)
    have hd := hco.disjoint_primeFactors
    have hfa (p : ℕ) (hp : p ∈ a.primeFactors) : (a * b).factorization p = a.factorization p := by
      have hnp : p ∉ b.primeFactors := fun h => Finset.disjoint_left.mp hd hp h
      have hz : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnp)
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hz, add_zero]
    have hfb (p : ℕ) (hp : p ∈ b.primeFactors) : (a * b).factorization p = b.factorization p := by
      have hnp : p ∉ a.primeFactors := fun h => Finset.disjoint_left.mp hd h hp
      have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnp)
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hz, zero_add]
    rw [M_mul hco, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hco,
        padicValNat.mul (moment_ne_zero ha0) (moment_ne_zero hb0),
        padicValNat.mul (divisor_count_ne_zero ha0) (divisor_count_ne_zero hb0),
        Nat.primeFactors_mul ha0 hb0, card_union_of_disjoint hd, sum_union hd]
    have hsa : (∑ p ∈ a.primeFactors, padicValNat 2 ((a * b).factorization p + 2)) =
        ∑ p ∈ a.primeFactors, padicValNat 2 (a.factorization p + 2) :=
      sum_congr rfl fun p hp => by rw [hfa p hp]
    have hsb : (∑ p ∈ b.primeFactors, padicValNat 2 ((a * b).factorization p + 2)) =
        ∑ p ∈ b.primeFactors, padicValNat 2 (b.factorization p + 2) :=
      sum_congr rfl fun p hp => by rw [hfb p hp]
    rw [hsa, hsb]
    omega

private theorem prod_valuation {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hsub : ∀ q ∈ s, f q ≠ 0 := fun q hq => hf q (mem_insert_of_mem hq)
    rw [prod_insert hp, sum_insert hp, padicValNat.mul (hf p (mem_insert_self p s))
      (prod_ne_zero_iff.mpr hsub), ih hsub]

theorem resonance_budget {u v : ℕ} (hodd : Odd (u * v))
    {T : Finset ℕ} (hT : T ⊆ v.primeFactors)
    (hres : (∑ d ∈ u.divisors, d * d.divisors.card) * (∏ p ∈ T, p) = 2 * (u * σ 0 u) * (∏ p ∈ T, (p - 1))) :
    (∑ p ∈ u.primeFactors, padicValNat 2 (u.factorization p + 2)) =
      u.primeFactors.card + 1 + ∑ p ∈ T, padicValNat 2 (p - 1) := by
  have hu := Nat.Odd.of_mul_left hodd
  have hv := Nat.Odd.of_mul_right hodd
  have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  have hp (p : ℕ) (h : p ∈ T) := (Nat.mem_primeFactors.mp (hT h)).1
  have hpo p (h : p ∈ T) := prime_odd_of_dvd_odd (hp p h) (Nat.dvd_of_mem_primeFactors (hT h)) hv
  have hP : padicValNat 2 (∏ p ∈ T, p) = 0 := by
    rw [prod_valuation (fun p h => (hp p h).ne_zero)]
    exact sum_eq_zero fun p h => padicValNat.eq_zero_of_not_dvd (odd_not_two_dvd (hpo p h))
  have hpnz : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hdnz (p : ℕ) (h : p ∈ T) : p - 1 ≠ 0 := by have := (hp p h).two_le; omega
  have hDnz : (∏ p ∈ T, (p - 1)) ≠ 0 := prod_ne_zero_iff.mpr hdnz
  have hσ := divisor_count_ne_zero hu0
  have he := congrArg (padicValNat 2) hres
  rw [padicValNat.mul (moment_ne_zero hu0) hpnz, hP, add_zero,
      padicValNat.mul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero hu0 hσ)) hDnz,
      padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (Nat.mul_ne_zero hu0 hσ),
      padicValNat_self, padicValNat.mul hu0 hσ,
      padicValNat.eq_zero_of_not_dvd (odd_not_two_dvd hu), zero_add, prod_valuation hdnz] at he
  have hm := moment_valuation u hu
  omega

theorem resonance_requires_exponent_two_mod_four {u v : ℕ} (hodd : Odd (u * v))
    {T : Finset ℕ} (hT : T ⊆ v.primeFactors)
    (hres : (∑ d ∈ u.divisors, d * d.divisors.card) * (∏ p ∈ T, p) = 2 * (u * σ 0 u) * (∏ p ∈ T, (p - 1))) :
    ∃ p ∈ u.primeFactors, u.factorization p % 4 = 2 := by
  have hb := resonance_budget hodd hT hres
  by_contra! h
  have hval (p : ℕ) (hp : p ∈ u.primeFactors) :
      padicValNat 2 (u.factorization p + 2) ≤ 1 := by
    by_contra! hn
    have hd := (padicValNat_dvd_iff_le (by omega : u.factorization p + 2 ≠ 0)).mpr hn
    have hm := h p hp
    norm_num at hd
    omega
  have hs : (∑ p ∈ u.primeFactors, padicValNat 2 (u.factorization p + 2)) ≤
      u.primeFactors.card := by
    simpa using sum_le_sum hval
  omega

private theorem factor_budget_le_one {e : ℕ} (h : e % 4 ≠ 2) :
    padicValNat 2 (e + 2) ≤ 1 := by
  by_contra! hbig
  have hd := (padicValNat_dvd_iff_le (by omega : e + 2 ≠ 0)).mpr hbig
  norm_num at hd
  omega

theorem single_exception_divisibility {u v : ℕ} (huv : Odd (u * v))
    {T : Finset ℕ} (hT : T ⊆ v.primeFactors)
    (hres : (∑ d ∈ u.divisors, d * d.divisors.card) * (∏ p ∈ T, p) =
      2 * (u * σ 0 u) * (∏ p ∈ T, (p - 1)))
    {p : ℕ} (hfilter : u.primeFactors.filter (fun q => u.factorization q % 4 = 2) = {p}) :
    2 ^ (T.card + 2) ∣ u.factorization p + 2 := by
  have hpu : p ∈ u.primeFactors := by
    have hmem : p ∈ u.primeFactors.filter (fun q => u.factorization q % 4 = 2) := by
      rw [hfilter]
      exact mem_singleton_self p
    exact (mem_filter.mp hmem).1
  have hsplit : (∑ q ∈ u.primeFactors, padicValNat 2 (u.factorization q + 2)) =
      padicValNat 2 (u.factorization p + 2) +
      ∑ q ∈ u.primeFactors.erase p, padicValNat 2 (u.factorization q + 2) := by
    nth_rw 1 [← insert_erase hpu]
    rw [sum_insert (notMem_erase p u.primeFactors)]
  have hsmall : (∑ q ∈ u.primeFactors.erase p, padicValNat 2 (u.factorization q + 2)) ≤
      (u.primeFactors.erase p).card := by
    have hq (q) (hq : q ∈ u.primeFactors.erase p) :
        padicValNat 2 (u.factorization q + 2) ≤ 1 := by
      obtain ⟨hne, hqu⟩ := mem_erase.mp hq
      apply factor_budget_le_one
      intro he
      have hh : q ∈ u.primeFactors.filter (fun r => u.factorization r % 4 = 2) :=
        mem_filter.mpr ⟨hqu, he⟩
      rw [hfilter] at hh
      exact hne (mem_singleton.mp hh)
    simpa using sum_le_sum hq
  have hcard : (u.primeFactors.erase p).card + 1 = u.primeFactors.card := by
    rw [card_erase_of_mem hpu]
    have := card_pos.mpr ⟨p, hpu⟩
    omega
  have hlarge : T.card ≤ ∑ q ∈ T, padicValNat 2 (q - 1) := by
    have hq (q) (hq : q ∈ T) : 1 ≤ padicValNat 2 (q - 1) := by
      have hqu := hT hq
      have hqp := (Nat.mem_primeFactors.mp hqu).1
      have hqOdd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (by
        intro he
        have hqd := Nat.dvd_of_mem_primeFactors hqu
        rw [he] at hqd
        have hvo := Nat.odd_iff.mp (Nat.Odd.of_mul_right huv)
        omega)
      have hqne : q - 1 ≠ 0 := by have := hqp.two_le; omega
      exact (padicValNat_dvd_iff_le hqne).mp (by norm_num; omega)
    simpa using sum_le_sum hq
  have hb := resonance_budget huv hT hres
  rw [hsplit] at hb
  exact (padicValNat_dvd_iff_le (by omega)).mpr (by omega)

/-- Exactly one exceptional exponent, with a forced power-of-two divisor. -/
def H1 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ u v : ℕ, 1 < u → 1 < v → Odd (u*v) → u.Coprime v →
    let B := ceiling (u*v).primeFactors.card 1
    u ≤ B → B < u*v → u ∣ moment u → moment u < 2*(u*σ 0 u) →
    ∀ T ⊆ v.primeFactors, ∀ non : T.Nonempty,
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) →
      T.max' non ∣ σ 0 u →
      ∀ p : ℕ, u.primeFactors.filter (fun q => u.factorization q % 4 = 2) = {p} →
        2 ^ (T.card + 2) ∣ u.factorization p + 2 →
        moment u * moment v + (σ 1 u) * (σ 1 v) ≠ 2 * (u * v) * (σ 0 u) * (σ 0 v)

/-- At least two exceptional exponents, with the exact total valuation. -/
def H2 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ u v : ℕ, 1 < u → 1 < v → Odd (u*v) → u.Coprime v →
    let B := ceiling (u*v).primeFactors.card 1
    u ≤ B → B < u*v → u ∣ moment u → moment u < 2*(u*σ 0 u) →
    ∀ T ⊆ v.primeFactors, ∀ non : T.Nonempty,
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) →
      T.max' non ∣ σ 0 u →
      2 ≤ (u.primeFactors.filter (fun q => u.factorization q % 4 = 2)).card →
      (∑ p ∈ u.primeFactors, padicValNat 2 (u.factorization p + 2)) =
        u.primeFactors.card + 1 + ∑ p ∈ T, padicValNat 2 (p - 1) →
      moment u * moment v + (σ 1 u) * (σ 1 v) ≠ 2 * (u * v) * (σ 0 u) * (σ 0 v)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R2.H3 := by
  intro hone hmultiple u v hu hv hOdd hcop B hbound hlarge hdiv hless T hT hnon hres hmax ha
  have he := a_eq (u * v)
  rw [ha, ← ArithmeticFunction.sigma_zero_apply, M_mul hcop,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at he
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at he
  push_cast at he
  have eqprod :
      (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) +
        (σ 1 u) * (σ 1 v) = 2 * (u * v) * (σ 0 u) * (σ 0 v) := by
    have hcast :
        (((∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) +
          (σ 1 u) * (σ 1 v) : ℕ) : ℤ) = ((2 * (u * v) * (σ 0 u) * (σ 0 v) : ℕ) : ℤ) := by
      push_cast
      linear_combination he
    exact_mod_cast hcast
  let F := u.primeFactors.filter (fun q => u.factorization q % 4 = 2)
  obtain ⟨p, hp, hpmod⟩ := resonance_requires_exponent_two_mod_four hOdd hT hres
  have hF : 0 < F.card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpmod⟩⟩
  by_cases hcard : F.card = 1
  · obtain ⟨q, hq⟩ := card_eq_one.mp hcard
    exact hone u v hu hv hOdd hcop hbound hlarge hdiv hless T hT hnon hres hmax q hq
      (single_exception_divisibility hOdd hT hres hq) eqprod
  · exact hmultiple u v hu hv hOdd hcop hbound hlarge hdiv hless T hT hnon hres hmax
      (by change 2 ≤ F.card; omega) (resonance_budget hOdd hT hres) eqprod


end OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R2
