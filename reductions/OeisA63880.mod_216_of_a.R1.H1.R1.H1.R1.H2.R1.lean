import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2
-- Credit: @galkatz373. Uses unitary divisor decomposition from desenyon (reduction 1353) / PanPapag.

/-!
# Exact ratio elimination of `|S| ≤ 3` and forcing `3` for `|S| ∈ {4, 5}` in the pure-odd `q^3` case

For odd `m` with `A m` (`σ 1 m = 2 * usigma m`), `m.factorization q = 3`, and every other prime
divisor `p` of `m` having `m.factorization p % 4 = 1`:
1. Every prime `p ≠ q` with `m.factorization p = 1` has `σ 1 p = p + 1 = usigma p`, so it cancels
   from `σ 1 m = 2 * usigma m`, leaving the exact rational product identity
   `f3 q * ∏ p ∈ S, fe p (m.factorization p) = 2` over `S = (m.primeFactors.erase q).filter (5 ≤ m.factorization ·)`.
2. Since `fe p e` is increasing in `e` with `fe p 5 ≤ fe p e < p / (p - 1)` and `f3 q < q / (q - 1)`,
   we eliminate `S.card = 0, 1, 2, 3` completely (for `S.card = 3`, analytic cuts force all primes into
   four finite families of 2,373 quadruples, every one eliminated by certified exact-integer exponent
   splitting up to `e = 13`).
3. For `S.card = 4` and `S.card = 5`, omitting `3` from `insert q S` bounds the product strictly
   below `(5/4)(7/6)(11/10)(13/12)(17/16)(19/18) < 2`, forcing `q = 3 ∨ 5 ≤ m.factorization 3`.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

private def f3q (q : ℕ) : ℚ := ((q ^ 2 + 1 : ℕ) : ℚ) / ((q ^ 2 - q + 1 : ℕ) : ℚ)

private def feq (p e : ℕ) : ℚ := ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e + 1 : ℕ) : ℚ)

private def finfq (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)

private theorem sigma_prime_pow_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p - 1 : ℕ) : ℚ) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast [Nat.cast_sub hp1]
  have h := geom_sum_mul (p : ℚ) (e + 1)
  linarith

private theorem feq_eq_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    feq p e = ((p : ℚ) ^ (e + 1) - 1) / (((p - 1 : ℕ) : ℚ) * ((p ^ e + 1 : ℕ) : ℚ)) := by
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [feq, div_eq_div_iff hden.ne' (mul_pos hp1 hden).ne']
  have hf := sigma_prime_pow_formula hp e
  linear_combination ((p ^ e + 1 : ℕ) : ℚ) * hf

private theorem feq_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < feq p e := by
  rw [feq]
  apply div_pos
  · exact_mod_cast ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero e hp.ne_zero)
  · positivity

private theorem f3q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < f3q q := by
  rw [f3q]
  apply div_pos
  · positivity
  · exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)

private theorem finfq_pos {p : ℕ} (hp : 2 ≤ p) : 0 < finfq p := by
  rw [finfq]
  apply div_pos
  · positivity
  · exact_mod_cast (by omega : 0 < p - 1)

private theorem feq_ge_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) : 1 ≤ feq p e := by
  rw [feq_eq_formula hp e]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ (mul_pos hp1 hden)]
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast, hcast2, pow_succ]
  have hpe : (p : ℚ) ≤ (p : ℚ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) p
  nlinarith

private theorem f3q_gt_one {q : ℕ} (hq : 2 ≤ q) : 1 < f3q q := by
  rw [f3q]
  have hden : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
  rw [lt_div_iff₀ hden, one_mul]
  have hsub : q ≤ q ^ 2 := by nlinarith
  have hc1 : ((q ^ 2 - q + 1 : ℕ) : ℚ) = (q : ℚ) ^ 2 - q + 1 := by
    push_cast [Nat.cast_sub hsub]; ring
  rw [hc1]
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  push_cast; linarith

private theorem feq_lt_finfq {p : ℕ} (hp : p.Prime) (e : ℕ) : feq p e < finfq p := by
  rw [feq_eq_formula hp e, finfq]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ (mul_pos hp1 hden) hp1]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast2]
  have hlt : (p : ℚ) ^ (e + 1) - 1 < (p : ℚ) * ((p : ℚ) ^ e + 1) := by
    rw [pow_succ]; nlinarith
  nlinarith

private theorem f3q_lt_finfq {q : ℕ} (hq : 2 ≤ q) : f3q q < finfq q := by
  rw [f3q, finfq]
  have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hden : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
  rw [div_lt_div_iff₀ hden hq1]
  have hsub : q ≤ q ^ 2 := by nlinarith
  have hc1 : ((q ^ 2 - q + 1 : ℕ) : ℚ) = (q : ℚ) ^ 2 - q + 1 := by
    push_cast [Nat.cast_sub hsub]; ring
  have hc2 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc1, hc2]; push_cast; linarith

private theorem feq_mono {p : ℕ} (hp : p.Prime) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    feq p e₁ ≤ feq p e₂ := by
  rw [feq_eq_formula hp e₁, feq_eq_formula hp e₂]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hd1 : (0 : ℚ) < ((p ^ e₁ + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((p ^ e₂ + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp1 hd1) (mul_pos hp1 hd2)]
  have hpow : (p : ℚ) ^ e₁ ≤ (p : ℚ) ^ e₂ := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos h
  have hc1 : ((p ^ e₁ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₁ + 1 := by push_cast; rfl
  have hc2 : ((p ^ e₂ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₂ + 1 := by push_cast; rfl
  rw [hc1, hc2]
  have hdiff : ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) =
      ((p : ℚ) + 1) * ((p : ℚ) ^ e₂ - (p : ℚ) ^ e₁) := by
    rw [pow_succ, pow_succ]; ring
  have hnn : 0 ≤ ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) := by
    rw [hdiff]; positivity
  nlinarith

private theorem finfq_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : finfq b ≤ finfq a := by
  rw [finfq, finfq]
  have ha1 : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hb1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  rw [div_le_div_iff₀ hb1 ha1]
  have hca : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcb : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hca, hcb]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith

private theorem f3q_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : f3q b ≤ f3q a := by
  rw [f3q, f3q]
  have hda : (0 : ℚ) < ((a ^ 2 - a + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < a ^ 2 - a + 1 by nlinarith)
  have hdb : (0 : ℚ) < ((b ^ 2 - b + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < b ^ 2 - b + 1 by nlinarith)
  rw [div_le_div_iff₀ hdb hda]
  have hca : ((a ^ 2 - a + 1 : ℕ) : ℚ) = (a : ℚ) ^ 2 - a + 1 := by
    push_cast [Nat.cast_sub (show a ≤ a ^ 2 by nlinarith)]; ring
  have hcb : ((b ^ 2 - b + 1 : ℕ) : ℚ) = (b : ℚ) ^ 2 - b + 1 := by
    push_cast [Nat.cast_sub (show b ≤ b ^ 2 by nlinarith)]; ring
  rw [hca, hcb]; push_cast
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hfact : ((a : ℚ) ^ 2 + 1) * ((b : ℚ) ^ 2 - b + 1) -
      ((b : ℚ) ^ 2 + 1) * ((a : ℚ) ^ 2 - a + 1) =
      ((b : ℚ) - a) * ((a : ℚ) * b - 1) := by ring
  have hnn : 0 ≤ ((b : ℚ) - a) * ((a : ℚ) * b - 1) := by
    have h1 : 0 ≤ (b : ℚ) - a := by linarith
    have h2 : 0 ≤ (a : ℚ) * b - 1 := by nlinarith
    exact mul_nonneg h1 h2
  linarith

private theorem feq_q3_eq {q : ℕ} (hq : q.Prime) : feq q 3 = f3q q := by
  rw [feq_eq_formula hq 3, f3q]
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hd1 : (0 : ℚ) < ((q ^ 3 + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
  rw [div_eq_div_iff (mul_pos hq1 hd1).ne' hd2.ne']
  have hsub : q ≤ q ^ 2 := by nlinarith
  have hc1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((q ^ 3 + 1 : ℕ) : ℚ) = (q : ℚ) ^ 3 + 1 := by push_cast; rfl
  have hc3 : ((q ^ 2 - q + 1 : ℕ) : ℚ) = (q : ℚ) ^ 2 - q + 1 := by
    push_cast [Nat.cast_sub hsub]; ring
  rw [hc1, hc2, hc3]; push_cast; ring

private theorem ratio_identity {m q : ℕ} (hq3 : m.factorization q = 3)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) (hA : A m) :
    f3q q * ∏ p ∈ (m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p),
      feq p (m.factorization p) = 2 := by
  have hm0 : 0 < m := hA.1
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  obtain ⟨hσ, hu⟩ := sigma_usigma_prod m hm0
  have hprod_eq : (∏ p ∈ m.primeFactors, feq p (m.factorization p)) = 2 := by
    simp only [feq, Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun p _ => by positivity
    rw [div_eq_iff hden_pos.ne']
    have hσq : (∏ p ∈ m.primeFactors, ((σ 1 (p ^ m.factorization p) : ℕ) : ℚ)) = (σ 1 m : ℚ) := by
      exact_mod_cast hσ.symm
    have huq : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ)) = (usigma m : ℚ) := by
      exact_mod_cast hu.symm
    rw [hσq, huq]
    exact_mod_cast hA.2
  rw [← Finset.mul_prod_erase m.primeFactors _ hqm, hq3, feq_q3_eq hqp] at hprod_eq
  have hsplit := Finset.prod_filter_mul_prod_filter_not (m.primeFactors.erase q)
    (fun p => 5 ≤ m.factorization p) (fun p => feq p (m.factorization p))
  have hone : ∏ p ∈ (m.primeFactors.erase q).filter (fun p => ¬ 5 ≤ m.factorization p),
      feq p (m.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_erase] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1.2
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp.1.2
    have hpos : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm0.ne' hpd
    have hmod : m.factorization p % 4 = 1 := h1 p hpp hpd hp.1.1
    have he1 : m.factorization p = 1 := by omega
    rw [he1, feq, ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, add_comm 1 p]
    have hd : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact div_self hd
  rw [hone, mul_one] at hsplit
  rw [← hsplit] at hprod_eq
  exact hprod_eq

-- Computable exact-integer box eliminator for S.card = 3.

private def f3Num (q : ℕ) : ℕ := q ^ 2 + 1
private def f3Den (q : ℕ) : ℕ := q ^ 2 - q + 1
private def loNum (p e : ℕ) : ℕ := p ^ (e + 1) - 1
private def loDen (p e : ℕ) : ℕ := (p - 1) * (p ^ e + 1)
private def hiNum (p e : ℕ) (exact : Bool) : ℕ := if exact then loNum p e else p
private def hiDen (p e : ℕ) (exact : Bool) : ℕ := if exact then loDen p e else p - 1

private def boxOk (q p1 e1 : ℕ) (x1 : Bool) (p2 e2 : ℕ) (x2 : Bool) (p3 e3 : ℕ) (x3 : Bool) : Bool :=
  decide (2 * (f3Den q * loDen p1 e1 * loDen p2 e2 * loDen p3 e3) <
    f3Num q * loNum p1 e1 * loNum p2 e2 * loNum p3 e3) ||
  decide (f3Num q * hiNum p1 e1 x1 * hiNum p2 e2 x2 * hiNum p3 e3 x3 <
    2 * (f3Den q * hiDen p1 e1 x1 * hiDen p2 e2 x2 * hiDen p3 e3 x3))

private def elimQuad (q p1 p2 p3 : ℕ) : Bool :=
  boxOk q p1 5 false p2 5 false p3 5 false ||
  ((boxOk q p1 5 true p2 5 false p3 5 false ||
    (boxOk q p1 5 true p2 5 true p3 5 false && boxOk q p1 5 true p2 9 false p3 5 false)) &&
   (boxOk q p1 9 false p2 5 false p3 5 false ||
    ((boxOk q p1 9 false p2 5 true p3 5 false ||
      (boxOk q p1 9 true p2 5 true p3 5 false && boxOk q p1 13 false p2 5 true p3 5 false)) &&
     (boxOk q p1 9 false p2 9 false p3 5 false ||
      (boxOk q p1 9 true p2 9 false p3 5 false && boxOk q p1 13 false p2 9 false p3 5 false)))))

private theorem lo_cast {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((loNum p e : ℕ) : ℚ) / ((loDen p e : ℕ) : ℚ) = feq p e := by
  rw [feq_eq_formula hp e, loNum, loDen]
  have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  push_cast [Nat.cast_sub h1]; rfl

private theorem hi_ge_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} {x : Bool}
    (h : if x then e = e0 else e0 ≤ e) :
    feq p e ≤ ((hiNum p e0 x : ℕ) : ℚ) / ((hiDen p e0 x : ℕ) : ℚ) := by
  cases x with
  | true =>
    simp only [ite_true] at h
    subst h
    simp only [hiNum, hiDen, ite_true, lo_cast hp]
    exact le_rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, hiNum, hiDen]
    exact le_of_lt (feq_lt_finfq hp e)

private theorem lo_le_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} (h : e0 ≤ e) :
    ((loNum p e0 : ℕ) : ℚ) / ((loDen p e0 : ℕ) : ℚ) ≤ feq p e := by
  rw [lo_cast hp]
  exact feq_mono hp h

private theorem boxOk_sound {q p1 p2 p3 e1 e2 e3 b1 b2 b3 : ℕ} {x1 x2 x3 : Bool}
    (hq : q.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hok : boxOk q p1 b1 x1 p2 b2 x2 p3 b3 x3 = true)
    (h1 : if x1 then e1 = b1 else b1 ≤ e1)
    (h2 : if x2 then e2 = b2 else b2 ≤ e2)
    (h3 : if x3 then e3 = b3 else b3 ≤ e3) :
    f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 ≠ 2 := by
  have hb1 : b1 ≤ e1 := by cases x1 <;> simp_all
  have hb2 : b2 ≤ e2 := by cases x2 <;> simp_all
  have hb3 : b3 ≤ e3 := by cases x3 <;> simp_all
  have hdq : (0 : ℚ) < ((f3Den q : ℕ) : ℚ) := by
    have := hq.two_le; exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
  have hdl1 : (0 : ℚ) < ((loDen p1 b1 : ℕ) : ℚ) := by
    have := hp1.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p1 - 1) (Nat.succ_pos _)
  have hdl2 : (0 : ℚ) < ((loDen p2 b2 : ℕ) : ℚ) := by
    have := hp2.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p2 - 1) (Nat.succ_pos _)
  have hdl3 : (0 : ℚ) < ((loDen p3 b3 : ℕ) : ℚ) := by
    have := hp3.two_le; exact_mod_cast Nat.mul_pos (by omega : 0 < p3 - 1) (Nat.succ_pos _)
  have hdh1 : (0 : ℚ) < ((hiDen p1 b1 x1 : ℕ) : ℚ) := by
    cases x1 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp1.two_le; exact_mod_cast (by omega : 0 < p1 - 1)
    · exact hdl1
  have hdh2 : (0 : ℚ) < ((hiDen p2 b2 x2 : ℕ) : ℚ) := by
    cases x2 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp2.two_le; exact_mod_cast (by omega : 0 < p2 - 1)
    · exact hdl2
  have hdh3 : (0 : ℚ) < ((hiDen p3 b3 x3 : ℕ) : ℚ) := by
    cases x3 <;> simp only [hiDen, ite_true, Bool.false_eq_true, ite_false]
    · have := hp3.two_le; exact_mod_cast (by omega : 0 < p3 - 1)
    · exact hdl3
  simp only [boxOk, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with hlo | hhi
  · have hq_lo : (2 : ℚ) < f3q q * (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
        (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
        (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) := by
      have hcast : (2 : ℚ) * (((f3Den q : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
          ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ)) <
          ((f3Num q : ℕ) : ℚ) * ((loNum p1 b1 : ℕ) : ℚ) *
          ((loNum p2 b2 : ℕ) : ℚ) * ((loNum p3 b3 : ℕ) : ℚ) := by exact_mod_cast hlo
      rw [f3q]
      have hden_pos : (0 : ℚ) < ((f3Den q : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
          ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ) := by positivity
      have hprod : ((f3Num q : ℕ) : ℚ) / ((f3Den q : ℕ) : ℚ) *
          (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
          (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
          (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) =
          (((f3Num q : ℕ) : ℚ) * ((loNum p1 b1 : ℕ) : ℚ) *
           ((loNum p2 b2 : ℕ) : ℚ) * ((loNum p3 b3 : ℕ) : ℚ)) /
          (((f3Den q : ℕ) : ℚ) * ((loDen p1 b1 : ℕ) : ℚ) *
           ((loDen p2 b2 : ℕ) : ℚ) * ((loDen p3 b3 : ℕ) : ℚ)) := by ring
      change (2 : ℚ) < ((f3Num q : ℕ) : ℚ) / ((f3Den q : ℕ) : ℚ) * _ * _ * _
      rw [hprod, lt_div_iff₀ hden_pos]
      linarith
    have hle : f3q q * (((loNum p1 b1 : ℕ) : ℚ) / ((loDen p1 b1 : ℕ) : ℚ)) *
        (((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ)) *
        (((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ)) ≤
        f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 := by
      have hf3 := (f3q_pos hq.two_le).le
      have hl1 := lo_le_feq hp1 hb1
      have hl2 := lo_le_feq hp2 hb2
      have hl3 := lo_le_feq hp3 hb3
      have h2p : 0 ≤ ((loNum p2 b2 : ℕ) : ℚ) / ((loDen p2 b2 : ℕ) : ℚ) := by positivity
      have h3p : 0 ≤ ((loNum p3 b3 : ℕ) : ℚ) / ((loDen p3 b3 : ℕ) : ℚ) := by positivity
      have h1e := (feq_pos hp1 e1).le
      have h2e := (feq_pos hp2 e2).le
      have s1 := mul_le_mul_of_nonneg_left hl1 hf3
      have s2 := mul_le_mul s1 hl2 h2p (mul_nonneg hf3 h1e)
      exact mul_le_mul s2 hl3 h3p (mul_nonneg (mul_nonneg hf3 h1e) h2e)
    linarith
  · have hq_hi : f3q q * (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
        (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
        (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) < 2 := by
      have hcast : ((f3Num q : ℕ) : ℚ) * ((hiNum p1 b1 x1 : ℕ) : ℚ) *
          ((hiNum p2 b2 x2 : ℕ) : ℚ) * ((hiNum p3 b3 x3 : ℕ) : ℚ) <
          (2 : ℚ) * (((f3Den q : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
          ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by exact_mod_cast hhi
      have hden_pos : (0 : ℚ) < ((f3Den q : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
          ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ) := by positivity
      have hprod : ((f3Num q : ℕ) : ℚ) / ((f3Den q : ℕ) : ℚ) *
          (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
          (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
          (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) =
          (((f3Num q : ℕ) : ℚ) * ((hiNum p1 b1 x1 : ℕ) : ℚ) *
           ((hiNum p2 b2 x2 : ℕ) : ℚ) * ((hiNum p3 b3 x3 : ℕ) : ℚ)) /
          (((f3Den q : ℕ) : ℚ) * ((hiDen p1 b1 x1 : ℕ) : ℚ) *
           ((hiDen p2 b2 x2 : ℕ) : ℚ) * ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by ring
      change ((f3Num q : ℕ) : ℚ) / ((f3Den q : ℕ) : ℚ) * _ * _ * _ < 2
      rw [hprod, div_lt_iff₀ hden_pos]
      linarith
    have hle : f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 ≤
        f3q q * (((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ)) *
        (((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ)) *
        (((hiNum p3 b3 x3 : ℕ) : ℚ) / ((hiDen p3 b3 x3 : ℕ) : ℚ)) := by
      have hf3 := (f3q_pos hq.two_le).le
      have hf2 := (feq_pos hp2 e2).le
      have hf3' := (feq_pos hp3 e3).le
      have hh1 := hi_ge_feq hp1 h1
      have hh2 := hi_ge_feq hp2 h2
      have hh3 := hi_ge_feq hp3 h3
      have h1h : 0 ≤ ((hiNum p1 b1 x1 : ℕ) : ℚ) / ((hiDen p1 b1 x1 : ℕ) : ℚ) := by positivity
      have h2h : 0 ≤ ((hiNum p2 b2 x2 : ℕ) : ℚ) / ((hiDen p2 b2 x2 : ℕ) : ℚ) := by positivity
      have s1 := mul_le_mul_of_nonneg_left hh1 hf3
      have s2 := mul_le_mul s1 hh2 hf2 (mul_nonneg hf3 h1h)
      exact mul_le_mul s2 hh3 hf3' (mul_nonneg (mul_nonneg hf3 h1h) h2h)
    linarith

private theorem elimQuad_sound {q p1 p2 p3 e1 e2 e3 : ℕ}
    (hq : q.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (he1 : 5 ≤ e1) (hm1 : e1 % 4 = 1)
    (he2 : 5 ≤ e2) (hm2 : e2 % 4 = 1)
    (he3 : 5 ≤ e3) (hok : elimQuad q p1 p2 p3 = true) :
    f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 ≠ 2 := by
  simp only [elimQuad, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with h0 | ⟨h_e1_5, h_e1_9⟩
  · exact boxOk_sound hq hp1 hp2 hp3 h0 he1 he2 he3
  · by_cases he15 : e1 = 5
    · rcases h_e1_5 with ha | ⟨hb, hc⟩
      · exact boxOk_sound hq hp1 hp2 hp3 ha he15 he2 he3
      · by_cases he25 : e2 = 5
        · exact boxOk_sound hq hp1 hp2 hp3 hb he15 he25 he3
        · exact boxOk_sound hq hp1 hp2 hp3 hc he15 (by omega : 9 ≤ e2) he3
    · have he19 : 9 ≤ e1 := by omega
      rcases h_e1_9 with ha | ⟨h2a, h2b⟩
      · exact boxOk_sound hq hp1 hp2 hp3 ha he19 he2 he3
      · by_cases he25 : e2 = 5
        · rcases h2a with h2a0 | ⟨h2a1, h2a2⟩
          · exact boxOk_sound hq hp1 hp2 hp3 h2a0 he19 he25 he3
          · by_cases he19eq : e1 = 9
            · exact boxOk_sound hq hp1 hp2 hp3 h2a1 he19eq he25 he3
            · exact boxOk_sound hq hp1 hp2 hp3 h2a2 (by omega : 13 ≤ e1) he25 he3
        · have he29 : 9 ≤ e2 := by omega
          rcases h2b with h2b0 | ⟨h2b1, h2b2⟩
          · exact boxOk_sound hq hp1 hp2 hp3 h2b0 he19 he29 he3
          · by_cases he19eq : e1 = 9
            · exact boxOk_sound hq hp1 hp2 hp3 h2b1 he19eq he29 he3
            · exact boxOk_sound hq hp1 hp2 hp3 h2b2 (by omega : 13 ≤ e1) he29 he3

private def primes255 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private theorem mem_primes255 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 255) :
    p ∈ primes255 := by
  have htab : ∀ i : Fin 256, i.val.Prime → i.val % 2 = 1 → i.val ∈ primes255 := by decide +kernel
  exact htab ⟨p, by omega⟩ hp (Nat.odd_iff.mp hodd)

private theorem fam1_ok :
    ([11, 13, 17] : List ℕ).all (fun p2 =>
      (primes255.filter (fun p3 => p2 < p3 && p3 ≤ 58)).all (fun p3 => elimQuad 3 5 p2 p3)) = true := by
  decide +kernel

private theorem fam2_ok :
    ([17, 19, 23] : List ℕ).all (fun p2 =>
      (primes255.filter (fun p3 => p2 < p3 && p3 ≤ 78)).all (fun p3 => elimQuad 5 3 p2 p3)) = true := by
  decide +kernel

private theorem fam3_ok :
    ([7, 11, 13, 17, 19, 23] : List ℕ).all (fun q =>
      ([7, 11, 13] : List ℕ).all (fun p2 =>
        (primes255.filter (fun p3 => p2 < p3 && p3 ≤ 28)).all (fun p3 =>
          q == p2 || q == p3 || elimQuad q 3 p2 p3))) = true := by
  decide +kernel

private theorem fam4_ok :
    (primes255.filter (fun q => 17 ≤ q)).all (fun q =>
      (primes255.filter (fun p3 => 17 ≤ p3)).all (fun p3 =>
        q == p3 || elimQuad q 3 5 p3)) = true := by
  decide +kernel

private theorem prime_odd_ge_next {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (3 ≤ p) ∧ (p ≠ 3 → 5 ≤ p) ∧ (5 < p → 7 ≤ p) ∧ (7 < p → 11 ≤ p) ∧
    (11 < p → 13 ≤ p) ∧ (13 < p → 17 ≤ p) ∧ (17 < p → 19 ≤ p) ∧
    (19 < p → 23 ≤ p) ∧ (23 < p → 29 ≤ p) ∧ (29 < p → 31 ≤ p) ∧
    (58 < p → 59 ≤ p) ∧ (78 < p → 79 ≤ p) ∧ (255 < p → 257 ≤ p) := by
  have h2 := hp.two_le
  have hmod := Nat.odd_iff.mp ho
  refine ⟨by omega, fun h => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => by omega, fun h => by omega, ?_⟩
  · intro h; by_contra hc
    have : p = 9 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; omega
  · intro h; by_contra hc
    have : p = 15 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; omega
  · intro h; by_contra hc
    have : p = 21 := by omega
    subst this; exact absurd hp (by decide)
  · intro h; by_contra hc
    have : p = 25 ∨ p = 27 := by omega
    rcases this with rfl | rfl <;> exact absurd hp (by decide)
  · intro h; omega
  · intro h; omega

private theorem no_card_0 {q : ℕ} (hq : q.Prime) (hoq : Odd q) (heq : f3q q = 2) : False := by
  have hq3 : 3 ≤ q := (prime_odd_ge_next hq hoq).1
  have hle : f3q q ≤ f3q 3 := f3q_anti (by omega) hq3
  have hval : f3q 3 < 2 := by norm_num [f3q]
  linarith

private theorem no_card_1 {q p1 e1 : ℕ} (hq : q.Prime) (hoq : Odd q)
    (hp1 : p1.Prime) (hop1 : Odd p1) (hne : p1 ≠ q)
    (heq : f3q q * feq p1 e1 = 2) : False := by
  have hq3 : 3 ≤ q := (prime_odd_ge_next hq hoq).1
  have hp13 : 3 ≤ p1 := (prime_odd_ge_next hp1 hop1).1
  have hlt : f3q q * feq p1 e1 < f3q q * finfq p1 :=
    mul_lt_mul_of_pos_left (feq_lt_finfq hp1 e1) (f3q_pos hq.two_le)
  by_cases hqeq : q = 3
  · subst hqeq
    have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.1 hne
    have h1 : finfq p1 ≤ finfq 5 := finfq_anti (by omega) hp15
    have h2 : f3q 3 * finfq 5 < 2 := by norm_num [f3q, finfq]
    have h3 : f3q 3 * finfq p1 ≤ f3q 3 * finfq 5 :=
      mul_le_mul_of_nonneg_left h1 (f3q_pos (by omega)).le
    linarith
  · have hq5 : 5 ≤ q := (prime_odd_ge_next hq hoq).2.1 hqeq
    have h1 : f3q q ≤ f3q 5 := f3q_anti (by omega) hq5
    have h2 : finfq p1 ≤ finfq 3 := finfq_anti (by omega) hp13
    have h3 : f3q 5 * finfq 3 < 2 := by norm_num [f3q, finfq]
    have h4 : f3q q * finfq p1 ≤ f3q 5 * finfq 3 :=
      mul_le_mul h1 h2 (finfq_pos hp1.two_le).le (f3q_pos (by omega)).le
    linarith

private theorem no_card_2 {q p1 p2 e1 e2 : ℕ}
    (hq : q.Prime) (hoq : Odd q)
    (hp1 : p1.Prime) (hop1 : Odd p1) (hp2 : p2.Prime) (hop2 : Odd p2)
    (hq1 : p1 ≠ q) (hq2 : p2 ≠ q) (h12 : p1 < p2)
    (he1 : 5 ≤ e1) (he2 : 5 ≤ e2)
    (heq : f3q q * feq p1 e1 * feq p2 e2 = 2) : False := by
  have hq3 := (prime_odd_ge_next hq hoq).1
  have hp13 := (prime_odd_ge_next hp1 hop1).1
  have hlt : f3q q * feq p1 e1 * feq p2 e2 < f3q q * finfq p1 * finfq p2 := by
    have a := feq_lt_finfq hp1 e1
    have b := feq_lt_finfq hp2 e2
    have hfp2 := feq_pos hp2 e2
    have hf3 := f3q_pos hq.two_le
    have hi1 := finfq_pos hp1.two_le
    calc f3q q * feq p1 e1 * feq p2 e2
        < f3q q * finfq p1 * feq p2 e2 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left a hf3) hfp2
      _ < f3q q * finfq p1 * finfq p2 :=
          mul_lt_mul_of_pos_left b (mul_pos hf3 hi1)
  have hlo_ge : f3q q * feq p1 5 * feq p2 5 ≤ f3q q * feq p1 e1 * feq p2 e2 := by
    have hf3 := (f3q_pos hq.two_le).le
    have a := feq_mono hp1 he1
    have b := feq_mono hp2 he2
    have h1p := (feq_pos hp1 5).le
    have h2p := (feq_pos hp2 5).le
    have h1e := (feq_pos hp1 e1).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left a hf3) b h2p (mul_nonneg hf3 h1e)
  by_cases hqeq : q = 3
  · subst hqeq
    have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.1 hq1
    by_cases hp1eq : p1 = 5
    · subst hp1eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 h12
      by_cases hp2eq : p2 = 7
      · subst hp2eq
        have hval : (2 : ℚ) < f3q 3 * feq 5 5 * feq 7 5 := by
          rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
        linarith
      · have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
        have hb : f3q 3 * finfq 5 * finfq p2 ≤ f3q 3 * finfq 5 * finfq 11 := by
          have := finfq_anti (by omega) hp211
          have := (f3q_pos (by omega : 2 ≤ 3)).le
          have := (finfq_pos (by omega : 2 ≤ 5)).le
          gcongr
        have hval : f3q 3 * finfq 5 * finfq 11 < 2 := by norm_num [f3q, finfq]
        linarith
    · have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.2.1 (by omega)
      have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
      have hb : f3q 3 * finfq p1 * finfq p2 ≤ f3q 3 * finfq 7 * finfq 11 := by
        have := finfq_anti (by omega) hp17
        have := finfq_anti (by omega) hp211
        have := (f3q_pos (by omega : 2 ≤ 3)).le
        have := (finfq_pos hp2.two_le).le
        have := (finfq_pos (by omega : 2 ≤ 7)).le
        gcongr
      have hval : f3q 3 * finfq 7 * finfq 11 < 2 := by norm_num [f3q, finfq]
      linarith
  · have hq5 : 5 ≤ q := (prime_odd_ge_next hq hoq).2.1 hqeq
    by_cases hp1eq : p1 = 3
    · subst hp1eq
      by_cases hq5eq : q = 5
      · subst hq5eq
        have hp2odd := Nat.odd_iff.mp hop2
        have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
        by_cases hp2lt : p2 ≤ 13
        · have hmem : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
            have := Nat.odd_iff.mp hop2
            by_contra hc
            have : p2 = 9 := by omega
            subst this; exact absurd hp2 (by decide)
          rcases hmem with rfl | rfl | rfl
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 7 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 11 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 13 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
        · have hp217 : 17 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.2.2.1 (by omega)
          have hb : f3q 5 * finfq 3 * finfq p2 ≤ f3q 5 * finfq 3 * finfq 17 := by
            have := finfq_anti (by omega) hp217
            have := (f3q_pos (by omega : 2 ≤ 5)).le
            have := (finfq_pos (by omega : 2 ≤ 3)).le
            gcongr
          have hval : f3q 5 * finfq 3 * finfq 17 < 2 := by norm_num [f3q, finfq]
          linarith
      · have hq7 : 7 ≤ q := (prime_odd_ge_next hq hoq).2.2.1 (by omega)
        have hp25 : 5 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.1 (by omega)
        by_cases hp2eq : p2 = 5
        · subst hp2eq
          by_cases hqlt : q ≤ 13
          · have hmem : q = 7 ∨ q = 11 ∨ q = 13 := by
              have := Nat.odd_iff.mp hoq
              by_contra hc
              have : q = 9 := by omega
              subst this; exact absurd hq (by decide)
            rcases hmem with rfl | rfl | rfl
            · have : (2 : ℚ) < f3q 7 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
            · have : (2 : ℚ) < f3q 11 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
            · have : (2 : ℚ) < f3q 13 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
          · have hq17 : 17 ≤ q := (prime_odd_ge_next hq hoq).2.2.2.2.2.1 (by omega)
            have hb : f3q q * finfq 3 * finfq 5 ≤ f3q 17 * finfq 3 * finfq 5 := by
              have := f3q_anti (by omega) hq17
              have := (finfq_pos (by omega : 2 ≤ 3)).le
              have := (finfq_pos (by omega : 2 ≤ 5)).le
              gcongr
            have hval : f3q 17 * finfq 3 * finfq 5 < 2 := by norm_num [f3q, finfq]
            linarith
        · have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
          by_cases hq7eq : q = 7
          · subst hq7eq
            have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
            have hb : f3q 7 * finfq 3 * finfq p2 ≤ f3q 7 * finfq 3 * finfq 11 := by
              have := finfq_anti (by omega) hp211
              have := (f3q_pos (by omega : 2 ≤ 7)).le
              have := (finfq_pos (by omega : 2 ≤ 3)).le
              gcongr
            have hval : f3q 7 * finfq 3 * finfq 11 < 2 := by norm_num [f3q, finfq]
            linarith
          · have hq11 : 11 ≤ q := (prime_odd_ge_next hq hoq).2.2.2.1 (by omega)
            have hb : f3q q * finfq 3 * finfq p2 ≤ f3q 11 * finfq 3 * finfq 7 := by
              have := f3q_anti (by omega) hq11
              have := finfq_anti (by omega) hp27
              have := (f3q_pos (by omega : 2 ≤ 11)).le
              have := (finfq_pos (by omega : 2 ≤ 3)).le
              have := (finfq_pos hp2.two_le).le
              gcongr
            have hval : f3q 11 * finfq 3 * finfq 7 < 2 := by norm_num [f3q, finfq]
            linarith
    · have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.1 hp1eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
      have hb : f3q q * finfq p1 * finfq p2 ≤ f3q 5 * finfq 5 * finfq 7 := by
        have := f3q_anti (by omega) hq5
        have := finfq_anti (by omega) hp15
        have := finfq_anti (by omega) hp27
        have := (f3q_pos hq.two_le).le
        have := (f3q_pos (by omega : 2 ≤ 5)).le
        have := (finfq_pos hp1.two_le).le
        have := (finfq_pos hp2.two_le).le
        have := (finfq_pos (by omega : 2 ≤ 5)).le
        gcongr
      have hval : f3q 5 * finfq 5 * finfq 7 < 2 := by norm_num [f3q, finfq]
      linarith

private theorem no_card_3 {q p1 p2 p3 e1 e2 e3 : ℕ}
    (hq : q.Prime) (hoq : Odd q)
    (hp1 : p1.Prime) (hop1 : Odd p1)
    (hp2 : p2.Prime) (hop2 : Odd p2)
    (hp3 : p3.Prime) (hop3 : Odd p3)
    (hq1 : p1 ≠ q) (hq2 : p2 ≠ q) (hq3 : p3 ≠ q)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (he1 : 5 ≤ e1) (hm1 : e1 % 4 = 1)
    (he2 : 5 ≤ e2) (hm2 : e2 % 4 = 1)
    (he3 : 5 ≤ e3)
    (heq : f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 = 2) : False := by
  have hlt : f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 <
      f3q q * finfq p1 * finfq p2 * finfq p3 := by
    have a := feq_lt_finfq hp1 e1
    have b := feq_lt_finfq hp2 e2
    have c := feq_lt_finfq hp3 e3
    have hf3 := f3q_pos hq.two_le
    have h2p := feq_pos hp2 e2
    have h3p := feq_pos hp3 e3
    have hi1 := finfq_pos hp1.two_le
    have hi2 := finfq_pos hp2.two_le
    calc f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3
        < f3q q * finfq p1 * feq p2 e2 * feq p3 e3 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left a hf3) h2p) h3p
      _ < f3q q * finfq p1 * finfq p2 * feq p3 e3 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left b (mul_pos hf3 hi1)) h3p
      _ < f3q q * finfq p1 * finfq p2 * finfq p3 :=
          mul_lt_mul_of_pos_left c (mul_pos (mul_pos hf3 hi1) hi2)
  have hlo3 : f3q q * feq p1 5 * feq p2 5 ≤ f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 := by
    have hge1 : 1 ≤ feq p3 e3 := feq_ge_one hp3 (by omega)
    have hf3 := (f3q_pos hq.two_le).le
    have a := feq_mono hp1 he1
    have b := feq_mono hp2 he2
    have h2p := (feq_pos hp2 5).le
    have h1e := (feq_pos hp1 e1).le
    have h12p : 0 ≤ f3q q * feq p1 e1 * feq p2 e2 := by
      have := (feq_pos hp2 e2).le; positivity
    calc f3q q * feq p1 5 * feq p2 5
        ≤ f3q q * feq p1 e1 * feq p2 e2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left a hf3) b h2p (mul_nonneg hf3 h1e)
      _ = f3q q * feq p1 e1 * feq p2 e2 * 1 := (mul_one _).symm
      _ ≤ f3q q * feq p1 e1 * feq p2 e2 * feq p3 e3 := mul_le_mul_of_nonneg_left hge1 h12p
  by_cases hqeq : q = 3
  · subst hqeq
    have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.1 hq1
    by_cases hp1eq : p1 = 5
    · subst hp1eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 h12
      by_cases hp2eq : p2 = 7
      · subst hp2eq
        have hval : (2 : ℚ) < f3q 3 * feq 5 5 * feq 7 5 := by
          rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
        linarith
      · have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
        by_cases hp2hi : 19 ≤ p2
        · have hp323 : 23 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.2.1 (by omega)
          have hb : f3q 3 * finfq 5 * finfq p2 * finfq p3 ≤ f3q 3 * finfq 5 * finfq 19 * finfq 23 := by
            have := finfq_anti (by omega) hp2hi
            have := finfq_anti (by omega) hp323
            have := (f3q_pos (by omega : 2 ≤ 3)).le
            have := (finfq_pos (by omega : 2 ≤ 5)).le
            have := (finfq_pos hp3.two_le).le
            have := (finfq_pos (by omega : 2 ≤ 19)).le
            gcongr
          have hval : f3q 3 * finfq 5 * finfq 19 * finfq 23 < 2 := by norm_num [f3q, finfq]
          linarith
        · by_cases hp3hi : 58 < p3
          · have hp359 : 59 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.2.2.2.2.1 hp3hi
            have hb : f3q 3 * finfq 5 * finfq p2 * finfq p3 ≤ f3q 3 * finfq 5 * finfq 11 * finfq 59 := by
              have := finfq_anti (by omega) hp211
              have := finfq_anti (by omega) hp359
              have := (f3q_pos (by omega : 2 ≤ 3)).le
              have := (finfq_pos (by omega : 2 ≤ 5)).le
              have := (finfq_pos hp3.two_le).le
              have := (finfq_pos (by omega : 2 ≤ 11)).le
              gcongr
            have hval : f3q 3 * finfq 5 * finfq 11 * finfq 59 < 2 := by norm_num [f3q, finfq]
            linarith
          · have hp2m : p2 ∈ ([11, 13, 17] : List ℕ) := by
              have := Nat.odd_iff.mp hop2
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              by_contra hc
              have : p2 = 15 := by omega
              subst this; exact absurd hp2 (by decide)
            have hp3m : p3 ∈ primes255.filter (fun p3 => p2 < p3 && p3 ≤ 58) := by
              rw [List.mem_filter]
              exact ⟨mem_primes255 hp3 hop3 (by omega), by simp [h23, show p3 ≤ 58 by omega]⟩
            have hok : elimQuad 3 5 p2 p3 = true := by
              have h1 := List.all_eq_true.mp fam1_ok p2 hp2m
              exact List.all_eq_true.mp h1 p3 hp3m
            exact elimQuad_sound hq hp1 hp2 hp3 he1 hm1 he2 hm2 he3 hok heq
    · have hp17 : 7 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.2.1 (by omega)
      have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
      have hp313 : 13 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.1 (by omega)
      have hb : f3q 3 * finfq p1 * finfq p2 * finfq p3 ≤ f3q 3 * finfq 7 * finfq 11 * finfq 13 := by
        have := finfq_anti (by omega) hp17
        have := finfq_anti (by omega) hp211
        have := finfq_anti (by omega) hp313
        have := (f3q_pos (by omega : 2 ≤ 3)).le
        have := (finfq_pos hp2.two_le).le
        have := (finfq_pos hp3.two_le).le
        have := (finfq_pos (by omega : 2 ≤ 7)).le
        have := (finfq_pos (by omega : 2 ≤ 11)).le
        gcongr
      have hval : f3q 3 * finfq 7 * finfq 11 * finfq 13 < 2 := by norm_num [f3q, finfq]
      linarith
  · have hq5 : 5 ≤ q := (prime_odd_ge_next hq hoq).2.1 hqeq
    by_cases hp1eq : p1 = 3
    · subst hp1eq
      by_cases hq5eq : q = 5
      · subst hq5eq
        have hp2odd := Nat.odd_iff.mp hop2
        have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
        by_cases hp2lt : p2 ≤ 13
        · have hmem : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
            have := Nat.odd_iff.mp hop2
            by_contra hc
            have : p2 = 9 := by omega
            subst this; exact absurd hp2 (by decide)
          rcases hmem with rfl | rfl | rfl
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 7 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 11 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
          · have : (2 : ℚ) < f3q 5 * feq 3 5 * feq 13 5 := by
              rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
            linarith
        · have hp217 : 17 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.2.2.1 (by omega)
          by_cases hp2hi : 29 ≤ p2
          · have hp331 : 31 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.2.2.2.1 (by omega)
            have hb : f3q 5 * finfq 3 * finfq p2 * finfq p3 ≤ f3q 5 * finfq 3 * finfq 29 * finfq 31 := by
              have := finfq_anti (by omega) hp2hi
              have := finfq_anti (by omega) hp331
              have := (f3q_pos (by omega : 2 ≤ 5)).le
              have := (finfq_pos (by omega : 2 ≤ 3)).le
              have := (finfq_pos hp3.two_le).le
              have := (finfq_pos (by omega : 2 ≤ 29)).le
              gcongr
            have hval : f3q 5 * finfq 3 * finfq 29 * finfq 31 < 2 := by norm_num [f3q, finfq]
            linarith
          · by_cases hp3hi : 78 < p3
            · have hp379 : 79 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.2.2.2.2.2.1 hp3hi
              have hb : f3q 5 * finfq 3 * finfq p2 * finfq p3 ≤ f3q 5 * finfq 3 * finfq 17 * finfq 79 := by
                have := finfq_anti (by omega) hp217
                have := finfq_anti (by omega) hp379
                have := (f3q_pos (by omega : 2 ≤ 5)).le
                have := (finfq_pos (by omega : 2 ≤ 3)).le
                have := (finfq_pos hp3.two_le).le
                have := (finfq_pos (by omega : 2 ≤ 17)).le
                gcongr
              have hval : f3q 5 * finfq 3 * finfq 17 * finfq 79 < 2 := by norm_num [f3q, finfq]
              linarith
            · have hp2m : p2 ∈ ([17, 19, 23] : List ℕ) := by
                have := Nat.odd_iff.mp hop2
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                by_contra hc
                have : p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
                rcases this with rfl | rfl | rfl <;> exact absurd hp2 (by decide)
              have hp3m : p3 ∈ primes255.filter (fun p3 => p2 < p3 && p3 ≤ 78) := by
                rw [List.mem_filter]
                exact ⟨mem_primes255 hp3 hop3 (by omega), by simp [h23, show p3 ≤ 78 by omega]⟩
              have hok : elimQuad 5 3 p2 p3 = true := by
                have h1 := List.all_eq_true.mp fam2_ok p2 hp2m
                exact List.all_eq_true.mp h1 p3 hp3m
              exact elimQuad_sound hq hp1 hp2 hp3 he1 hm1 he2 hm2 he3 hok heq
      · have hq7 : 7 ≤ q := (prime_odd_ge_next hq hoq).2.2.1 (by omega)
        have hp25 : 5 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.1 (by omega)
        by_cases hp2eq : p2 = 5
        · subst hp2eq
          by_cases hqlt : q ≤ 13
          · have hmem : q = 7 ∨ q = 11 ∨ q = 13 := by
              have := Nat.odd_iff.mp hoq
              by_contra hc
              have : q = 9 := by omega
              subst this; exact absurd hq (by decide)
            rcases hmem with rfl | rfl | rfl
            · have : (2 : ℚ) < f3q 7 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
            · have : (2 : ℚ) < f3q 11 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
            · have : (2 : ℚ) < f3q 13 * feq 3 5 * feq 5 5 := by
                rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5]; norm_num [f3q]
              linarith
          · have hq17 : 17 ≤ q := (prime_odd_ge_next hq hoq).2.2.2.2.2.1 (by omega)
            by_cases hp3lt : p3 ≤ 13
            · have hp37 : 7 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.1 h23
              have hmem : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 := by
                have := Nat.odd_iff.mp hop3
                by_contra hc
                have : p3 = 9 := by omega
                subst this; exact absurd hp3 (by decide)
              have hge_noq : feq 3 5 * feq 5 5 * feq p3 5 ≤
                  f3q q * feq 3 e1 * feq 5 e2 * feq p3 e3 := by
                have hf3g := (f3q_gt_one hq.two_le).le
                have hf3p := (f3q_pos hq.two_le).le
                have a := feq_mono hp1 he1
                have b := feq_mono hp2 he2
                have c := feq_mono hp3 he3
                have h1p := (feq_pos hp1 5).le
                have h2p := (feq_pos hp2 5).le
                have h3p := (feq_pos hp3 5).le
                have h1e := (feq_pos hp1 e1).le
                have h2e := (feq_pos hp2 e2).le
                have s1 : 1 * feq 3 5 ≤ f3q q * feq 3 e1 := mul_le_mul hf3g a h1p hf3p
                have s2 : 1 * feq 3 5 * feq 5 5 ≤ f3q q * feq 3 e1 * feq 5 e2 :=
                  mul_le_mul s1 b h2p (mul_nonneg hf3p h1e)
                have s3 : 1 * feq 3 5 * feq 5 5 * feq p3 5 ≤
                    f3q q * feq 3 e1 * feq 5 e2 * feq p3 e3 :=
                  mul_le_mul s2 c h3p (mul_nonneg (mul_nonneg hf3p h1e) h2e)
                linarith
              rcases hmem with rfl | rfl | rfl
              · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 7 5 := by
                  rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5,
                    feq_eq_formula (by decide) 5]; norm_num
                linarith
              · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 11 5 := by
                  rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5,
                    feq_eq_formula (by decide) 5]; norm_num
                linarith
              · have : (2 : ℚ) < feq 3 5 * feq 5 5 * feq 13 5 := by
                  rw [feq_eq_formula (by decide) 5, feq_eq_formula (by decide) 5,
                    feq_eq_formula (by decide) 5]; norm_num
                linarith
            · have hp317 : 17 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.1 (by omega)
              by_cases hqhi : 255 < q
              · have hq257 : 257 ≤ q := (prime_odd_ge_next hq hoq).2.2.2.2.2.2.2.2.2.2.2.2 hqhi
                have hb : f3q q * finfq 3 * finfq 5 * finfq p3 ≤ f3q 257 * finfq 3 * finfq 5 * finfq 17 := by
                  have := f3q_anti (by omega) hq257
                  have := finfq_anti (by omega) hp317
                  have := (f3q_pos (by omega : 2 ≤ 257)).le
                  have := (finfq_pos (by omega : 2 ≤ 3)).le
                  have := (finfq_pos (by omega : 2 ≤ 5)).le
                  have := (finfq_pos hp3.two_le).le
                  gcongr
                have hval : f3q 257 * finfq 3 * finfq 5 * finfq 17 < 2 := by norm_num [f3q, finfq]
                linarith
              · by_cases hp3hi : 255 < p3
                · have hp3257 : 257 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.2.2.2.2.2.2 hp3hi
                  have hb : f3q q * finfq 3 * finfq 5 * finfq p3 ≤ f3q 17 * finfq 3 * finfq 5 * finfq 257 := by
                    have := f3q_anti (by omega) hq17
                    have := finfq_anti (by omega) hp3257
                    have := (f3q_pos (by omega : 2 ≤ 17)).le
                    have := (finfq_pos (by omega : 2 ≤ 3)).le
                    have := (finfq_pos (by omega : 2 ≤ 5)).le
                    have := (finfq_pos hp3.two_le).le
                    gcongr
                  have hval : f3q 17 * finfq 3 * finfq 5 * finfq 257 < 2 := by norm_num [f3q, finfq]
                  linarith
                · have hqm : q ∈ primes255.filter (fun q => 17 ≤ q) := by
                    rw [List.mem_filter]
                    exact ⟨mem_primes255 hq hoq (by omega), by simp [hq17]⟩
                  have hp3m : p3 ∈ primes255.filter (fun p3 => 17 ≤ p3) := by
                    rw [List.mem_filter]
                    exact ⟨mem_primes255 hp3 hop3 (by omega), by simp [hp317]⟩
                  have hok : elimQuad q 3 5 p3 = true := by
                    have h1 := List.all_eq_true.mp fam4_ok q hqm
                    have h2 := List.all_eq_true.mp h1 p3 hp3m
                    simp only [Bool.or_eq_true, beq_iff_eq] at h2
                    exact h2.resolve_left (Ne.symm hq3)
                  exact elimQuad_sound hq hp1 hp2 hp3 he1 hm1 he2 hm2 he3 hok heq
        · have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
          have hp311 : 11 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.1 (by omega)
          by_cases hqhi : 29 ≤ q
          · have hb : f3q q * finfq 3 * finfq p2 * finfq p3 ≤ f3q 29 * finfq 3 * finfq 7 * finfq 11 := by
              have := f3q_anti (by omega) hqhi
              have := finfq_anti (by omega) hp27
              have := finfq_anti (by omega) hp311
              have := (f3q_pos (by omega : 2 ≤ 29)).le
              have := (finfq_pos (by omega : 2 ≤ 3)).le
              have := (finfq_pos hp2.two_le).le
              have := (finfq_pos hp3.two_le).le
              have := (finfq_pos (by omega : 2 ≤ 7)).le
              gcongr
            have hval : f3q 29 * finfq 3 * finfq 7 * finfq 11 < 2 := by norm_num [f3q, finfq]
            linarith
          · by_cases hp2hi : 17 ≤ p2
            · have hp319 : 19 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.2.2.2.1 (by omega)
              have hb : f3q q * finfq 3 * finfq p2 * finfq p3 ≤ f3q 7 * finfq 3 * finfq 17 * finfq 19 := by
                have := f3q_anti (by omega) hq7
                have := finfq_anti (by omega) hp2hi
                have := finfq_anti (by omega) hp319
                have := (f3q_pos (by omega : 2 ≤ 7)).le
                have := (finfq_pos (by omega : 2 ≤ 3)).le
                have := (finfq_pos hp2.two_le).le
                have := (finfq_pos hp3.two_le).le
                have := (finfq_pos (by omega : 2 ≤ 17)).le
                gcongr
              have hval : f3q 7 * finfq 3 * finfq 17 * finfq 19 < 2 := by norm_num [f3q, finfq]
              linarith
            · by_cases hp3hi : 29 ≤ p3
              · by_cases hq7eq : q = 7
                · subst hq7eq
                  have hp211 : 11 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.2.1 (by omega)
                  have hb : f3q 7 * finfq 3 * finfq p2 * finfq p3 ≤ f3q 7 * finfq 3 * finfq 11 * finfq 29 := by
                    have := finfq_anti (by omega) hp211
                    have := finfq_anti (by omega) hp3hi
                    have := (f3q_pos (by omega : 2 ≤ 7)).le
                    have := (finfq_pos (by omega : 2 ≤ 3)).le
                    have := (finfq_pos hp3.two_le).le
                    have := (finfq_pos (by omega : 2 ≤ 11)).le
                    gcongr
                  have hval : f3q 7 * finfq 3 * finfq 11 * finfq 29 < 2 := by norm_num [f3q, finfq]
                  linarith
                · have hq11 : 11 ≤ q := (prime_odd_ge_next hq hoq).2.2.2.1 (by omega)
                  have hb : f3q q * finfq 3 * finfq p2 * finfq p3 ≤ f3q 11 * finfq 3 * finfq 7 * finfq 29 := by
                    have := f3q_anti (by omega) hq11
                    have := finfq_anti (by omega) hp27
                    have := finfq_anti (by omega) hp3hi
                    have := (f3q_pos (by omega : 2 ≤ 11)).le
                    have := (finfq_pos (by omega : 2 ≤ 3)).le
                    have := (finfq_pos hp2.two_le).le
                    have := (finfq_pos hp3.two_le).le
                    have := (finfq_pos (by omega : 2 ≤ 7)).le
                    gcongr
                  have hval : f3q 11 * finfq 3 * finfq 7 * finfq 29 < 2 := by norm_num [f3q, finfq]
                  linarith
              · have hqm : q ∈ ([7, 11, 13, 17, 19, 23] : List ℕ) := by
                  have := Nat.odd_iff.mp hoq
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  by_contra hc
                  have : q = 9 ∨ q = 15 ∨ q = 21 ∨ q = 25 ∨ q = 27 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd hq (by decide)
                have hp2m : p2 ∈ ([7, 11, 13] : List ℕ) := by
                  have := Nat.odd_iff.mp hop2
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  by_contra hc
                  have : p2 = 9 ∨ p2 = 15 := by omega
                  rcases this with rfl | rfl <;> exact absurd hp2 (by decide)
                have hp3m : p3 ∈ primes255.filter (fun p3 => p2 < p3 && p3 ≤ 28) := by
                  rw [List.mem_filter]
                  exact ⟨mem_primes255 hp3 hop3 (by omega), by simp [h23, show p3 ≤ 28 by omega]⟩
                have hok : elimQuad q 3 p2 p3 = true := by
                  have h1 := List.all_eq_true.mp fam3_ok q hqm
                  have h2 := List.all_eq_true.mp h1 p2 hp2m
                  have h3 := List.all_eq_true.mp h2 p3 hp3m
                  simp only [Bool.or_eq_true, beq_iff_eq] at h3
                  rcases h3 with (h | h) | h
                  · exact absurd h.symm hq2
                  · exact absurd h.symm hq3
                  · exact h
                exact elimQuad_sound hq hp1 hp2 hp3 he1 hm1 he2 hm2 he3 hok heq
    · have hp15 : 5 ≤ p1 := (prime_odd_ge_next hp1 hop1).2.1 hp1eq
      have hp27 : 7 ≤ p2 := (prime_odd_ge_next hp2 hop2).2.2.1 (by omega)
      have hp311 : 11 ≤ p3 := (prime_odd_ge_next hp3 hop3).2.2.2.1 (by omega)
      have hb : f3q q * finfq p1 * finfq p2 * finfq p3 ≤ f3q 5 * finfq 5 * finfq 7 * finfq 11 := by
        have := f3q_anti (by omega) hq5
        have := finfq_anti (by omega) hp15
        have := finfq_anti (by omega) hp27
        have := finfq_anti (by omega) hp311
        have := (f3q_pos (by omega : 2 ≤ 5)).le
        have := (finfq_pos hp1.two_le).le
        have := (finfq_pos hp2.two_le).le
        have := (finfq_pos hp3.two_le).le
        have := (finfq_pos (by omega : 2 ≤ 5)).le
        have := (finfq_pos (by omega : 2 ≤ 7)).le
        gcongr
      have hval : f3q 5 * finfq 5 * finfq 7 * finfq 11 < 2 := by norm_num [f3q, finfq]
      linarith

private theorem sort_pairwise_lt (T : Finset ℕ) : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
    (fun h => lt_of_le_of_ne h.1 h.2)

private theorem finset_prod_sort {α : Type*} [CommMonoid α] (T : Finset ℕ) (f : ℕ → α) :
    ∏ p ∈ T, f p = ((T.sort (· ≤ ·)).map f).prod := by
  have hperm := (Finset.sort_perm_toList T (· ≤ ·)).map f
  rw [hperm.prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem prod_finfq_le_six_primes {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hcard : T.card ≤ 6) :
    ∏ p ∈ T, finfq p < 2 := by
  let L := T.sort (· ≤ ·)
  have hLlen : L.length = T.card := Finset.length_sort _
  have hLnodup : L.Pairwise (· < ·) := sort_pairwise_lt T
  have hLmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x := fun x hx => hT x ((Finset.mem_sort _).mp hx)
  have hLprod : ∏ p ∈ T, finfq p = (L.map finfq).prod := finset_prod_sort T finfq
  rw [hLprod]
  have step5 : ∀ {x y : ℕ}, x.Prime → 5 ≤ x → y.Prime → x < y → 7 ≤ y := fun _ hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.1 (by omega)
  have step7 : ∀ {x y : ℕ}, 7 ≤ x → y.Prime → x < y → 11 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.1 (by omega)
  have step11 : ∀ {x y : ℕ}, 11 ≤ x → y.Prime → x < y → 13 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.1 (by omega)
  have step13 : ∀ {x y : ℕ}, 13 ≤ x → y.Prime → x < y → 17 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.2.1 (by omega)
  have step17 : ∀ {x y : ℕ}, 17 ≤ x → y.Prime → x < y → 19 ≤ y := fun hx hy hxy =>
    (prime_odd_ge_next hy (hy.odd_of_ne_two (by omega))).2.2.2.2.2.2.1 (by omega)
  match hL : L with
  | [] => norm_num
  | [a] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have hval : finfq 5 < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    have hab : a < b := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h2p := (finfq_pos hb.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le
    have hle : finfq a * finfq b ≤ finfq 5 * finfq 7 := by gcongr
    have hval : finfq 5 * finfq 7 < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have hle : finfq a * (finfq b * finfq c) ≤ finfq 5 * (finfq 7 * finfq 11) := by gcongr
    have hval : finfq 5 * (finfq 7 * finfq 11) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le
    have hle : finfq a * (finfq b * (finfq c * finfq d)) ≤
        finfq 5 * (finfq 7 * (finfq 11 * finfq 13)) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * finfq 13)) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d, e] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    obtain ⟨he, _⟩ := hLmem e (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hde : d < e := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have he17 := step13 hd13 he hde
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have h5 := finfq_anti (by omega : 2 ≤ 17) he17
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le; have hp5 := (finfq_pos he.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le; have h13p := (finfq_pos (by omega : 2 ≤ 13)).le
    have hle : finfq a * (finfq b * (finfq c * (finfq d * finfq e))) ≤
        finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * finfq 17))) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * finfq 17))) < 2 := by norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | [a, b, c, d, e, f] =>
    obtain ⟨ha, ha5⟩ := hLmem a (by simp)
    obtain ⟨hb, _⟩ := hLmem b (by simp)
    obtain ⟨hc, _⟩ := hLmem c (by simp)
    obtain ⟨hd, _⟩ := hLmem d (by simp)
    obtain ⟨he, _⟩ := hLmem e (by simp)
    obtain ⟨hf, _⟩ := hLmem f (by simp)
    have hab : a < b := by simp_all
    have hbc : b < c := by simp_all
    have hcd : c < d := by simp_all
    have hde : d < e := by simp_all
    have hef : e < f := by simp_all
    have hb7 := step5 ha ha5 hb hab
    have hc11 := step7 hb7 hc hbc
    have hd13 := step11 hc11 hd hcd
    have he17 := step13 hd13 he hde
    have hf19 := step17 he17 hf hef
    have h1 := finfq_anti (by omega : 2 ≤ 5) ha5
    have h2 := finfq_anti (by omega : 2 ≤ 7) hb7
    have h3 := finfq_anti (by omega : 2 ≤ 11) hc11
    have h4 := finfq_anti (by omega : 2 ≤ 13) hd13
    have h5 := finfq_anti (by omega : 2 ≤ 17) he17
    have h6 := finfq_anti (by omega : 2 ≤ 19) hf19
    have hp2 := (finfq_pos hb.two_le).le; have hp3 := (finfq_pos hc.two_le).le
    have hp4 := (finfq_pos hd.two_le).le; have hp5 := (finfq_pos he.two_le).le
    have hp6 := (finfq_pos hf.two_le).le
    have h5p := (finfq_pos (by omega : 2 ≤ 5)).le; have h7p := (finfq_pos (by omega : 2 ≤ 7)).le
    have h11p := (finfq_pos (by omega : 2 ≤ 11)).le; have h13p := (finfq_pos (by omega : 2 ≤ 13)).le
    have h17p := (finfq_pos (by omega : 2 ≤ 17)).le
    have hle : finfq a * (finfq b * (finfq c * (finfq d * (finfq e * finfq f)))) ≤
        finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * (finfq 17 * finfq 19)))) := by gcongr
    have hval : finfq 5 * (finfq 7 * (finfq 11 * (finfq 13 * (finfq 17 * finfq 19)))) < 2 := by
      norm_num [finfq]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen; omega

private theorem force_three_of_card_le_five {m q : ℕ} (ho : Odd m) (hq3 : m.factorization q = 3)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) (hA : A m)
    (hcard : ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card ≤ 5) :
    q = 3 ∨ 5 ≤ m.factorization 3 := by
  by_contra hno
  push Not at hno
  obtain ⟨hqne3, h3lt5⟩ := hno
  let S := (m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)
  have hrid := ratio_identity hq3 h1 hA
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hoq : Odd q := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
  have hq5 : 5 ≤ q := (prime_odd_ge_next hqp hoq).2.1 hqne3
  have hq_not_S : q ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hlt : f3q q * ∏ p ∈ S, feq p (m.factorization p) < ∏ p ∈ insert q S, finfq p := by
    rw [Finset.prod_insert hq_not_S]
    have hprod_le : ∏ p ∈ S, feq p (m.factorization p) ≤ ∏ p ∈ S, finfq p := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (feq_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2) _).le
      · intro p hp
        exact (feq_lt_finfq (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2) _).le
    have hf3lt : f3q q < finfq q := f3q_lt_finfq hqp.two_le
    have hSpos : 0 < ∏ p ∈ S, feq p (m.factorization p) :=
      Finset.prod_pos fun p hp =>
        feq_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2) _
    have hfqpos : 0 < finfq q := finfq_pos hqp.two_le
    calc f3q q * ∏ p ∈ S, feq p (m.factorization p)
        < finfq q * ∏ p ∈ S, feq p (m.factorization p) := mul_lt_mul_of_pos_right hf3lt hSpos
      _ ≤ finfq q * ∏ p ∈ S, finfq p := mul_le_mul_of_nonneg_left hprod_le hfqpos.le
  have hT : ∀ p ∈ insert q S, p.Prime ∧ 5 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact ⟨hqp, hq5⟩
    · have hp_mem := (Finset.mem_erase.mp (Finset.mem_filter.mp hpS).1).2
      have hpp := Nat.prime_of_mem_primeFactors hp_mem
      have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
      have hpne3 : p ≠ 3 := by
        intro h3; subst h3
        have := (Finset.mem_filter.mp hpS).2
        omega
      exact ⟨hpp, (prime_odd_ge_next hpp hop).2.1 hpne3⟩
  have hTcard : (insert q S).card ≤ 6 := by
    rw [Finset.card_insert_of_notMem hq_not_S]; dsimp [S]; omega
  have hlt2 := prod_finfq_le_six_primes hT hTcard
  linarith

/-- Exactly four primes other than `q` have exponent `≥ 5` (`≡ 1 mod 4`), and `3` has exponent `3` or `≥ 5`. -/
def H1 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 4 →
  (q = 3 ∨ 5 ≤ m.factorization 3) → ¬ A m

/-- Exactly five primes other than `q` have exponent `≥ 5` (`≡ 1 mod 4`), and `3` has exponent `3` or `≥ 5`. -/
def H2 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 5 →
  (q = 3 ∨ 5 ≤ m.factorization 3) → ¬ A m

/-- At least six primes other than `q` have exponent `≥ 5` (`≡ 1 mod 4`). -/
def H3 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  6 ≤ ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card → ¬ A m

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 m q ho hq3 h1 hA
  let S := (m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)
  have hrid : f3q q * ∏ p ∈ S, feq p (m.factorization p) = 2 := ratio_identity hq3 h1 hA
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hoq : Odd q := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
  have hSprop : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≠ q ∧ 5 ≤ m.factorization p ∧ m.factorization p % 4 = 1 := by
    intro p hp
    have hmem := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1)
    have hpp := Nat.prime_of_mem_primeFactors hmem.2
    have hpd := Nat.dvd_of_mem_primeFactors hmem.2
    exact ⟨hpp, ho.of_dvd_nat hpd, hmem.1, (Finset.mem_filter.mp hp).2, h1 p hpp hpd hmem.1⟩
  by_cases hc6 : 6 ≤ S.card
  · exact hH3 m q ho hq3 h1 hc6 hA
  by_cases hc5 : S.card = 5
  · exact hH2 m q ho hq3 h1 hc5 (force_three_of_card_le_five ho hq3 h1 hA hc5.le) hA
  by_cases hc4 : S.card = 4
  · exact hH1 m q ho hq3 h1 hc4 (force_three_of_card_le_five ho hq3 h1 hA (by dsimp [S] at hc4; omega)) hA
  have hle3 : S.card ≤ 3 := by omega
  interval_cases hc : S.card
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hc
    rw [hSe, Finset.prod_empty, mul_one] at hrid
    exact no_card_0 hqp hoq hrid
  · obtain ⟨p1, hS1⟩ := Finset.card_eq_one.mp hc
    obtain ⟨hp1, hop1, hq1, _, _⟩ := hSprop p1 (hS1 ▸ Finset.mem_singleton_self p1)
    rw [hS1, Finset.prod_singleton] at hrid
    exact no_card_1 hqp hoq hp1 hop1 hq1 hrid
  · obtain ⟨a, b, hab, hS2⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨hp1, hop1, hq1, he1, _⟩ := hSprop a (hS2 ▸ Finset.mem_insert_self a {b})
      obtain ⟨hp2, hop2, hq2, he2, _⟩ := hSprop b (hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [hS2, Finset.prod_pair hab, ← mul_assoc] at hrid
      exact no_card_2 hqp hoq hp1 hop1 hp2 hop2 hq1 hq2 hlt he1 he2 hrid
    · obtain ⟨hp1, hop1, hq1, he1, _⟩ := hSprop b (hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨hp2, hop2, hq2, he2, _⟩ := hSprop a (hS2 ▸ Finset.mem_insert_self a {b})
      rw [hS2, Finset.prod_pair hab, mul_comm (feq a _), ← mul_assoc] at hrid
      exact no_card_2 hqp hoq hp1 hop1 hp2 hop2 hq1 hq2 hgt he1 he2 hrid
  · let L := S.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hc]
    have hLnd : L.Pairwise (· < ·) := sort_pairwise_lt S
    obtain ⟨p1, p2, p3, hLeq⟩ : ∃ p1 p2 p3, L = [p1, p2, p3] := by
      rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · simp [hL] at hLlen
      · exact ⟨p1, p2, p3, rfl⟩
      · simp [hL] at hLlen
    rw [hLeq] at hLnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hLnd
    obtain ⟨⟨h12, _⟩, h23, _⟩ := hLnd
    have hm1 : p1 ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by change p1 ∈ L; rw [hLeq]; simp)
    have hm2 : p2 ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by change p2 ∈ L; rw [hLeq]; simp)
    have hm3 : p3 ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by change p3 ∈ L; rw [hLeq]; simp)
    obtain ⟨hp1, hop1, hq1, he1, hmod1⟩ := hSprop p1 hm1
    obtain ⟨hp2, hop2, hq2, he2, hmod2⟩ := hSprop p2 hm2
    obtain ⟨hp3, hop3, hq3', he3, _⟩ := hSprop p3 hm3
    have hprod3 : ∏ p ∈ S, feq p (m.factorization p) =
        feq p1 (m.factorization p1) * feq p2 (m.factorization p2) * feq p3 (m.factorization p3) := by
      rw [finset_prod_sort S (fun p => feq p (m.factorization p))]
      change (L.map (fun p => feq p (m.factorization p))).prod = _
      rw [hLeq]
      simp [mul_assoc]
    rw [hprod3] at hrid
    have hrid' : f3q q * feq p1 (m.factorization p1) * feq p2 (m.factorization p2) *
        feq p3 (m.factorization p3) = 2 := by linarith
    exact no_card_3 hqp hoq hp1 hop1 hp2 hop2 hp3 hop3 hq1 hq2 hq3' h12 h23
      he1 hmod1 he2 hmod2 he3 hrid'

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1
