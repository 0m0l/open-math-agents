import OMAStatements.S_oeis_a323250

-- Reduction oeis-a323250.R3 of Jinyuan Wang's conjecture on OEIS A323250.
-- Credit: @i-qedaudit

/-!
Every odd solution is a square. We prove that the number of possible odd
solutions up to X is little-o of sqrt X, and give an explicit zero-density
sieve on their roots. A simultaneous valuation estimate applies at every
prime. The two remaining cases distinguish roots coprime to 3 and roots with
positive 3-adic valuation. The density and valuation theorems are unconditional.

Source: https://oeis.org/A323250. The parity reduction is from the merged
R1 by kaleidoKurt. The earlier R2 in PR 183771 divides odd squares from
odd nonsquares. This reduction separates the surviving square roots by their
3-adic valuation and proves their density zero. The analytic input is Mathlib's lower bound for the
von Mangoldt L-series in an invertible arithmetic progression.
-/

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace WangSieve

/-- A set of distinct local factors carrying the same divisor contributes one
copy per member to their product. -/
private theorem pow_card_dvd {P T : Finset ℕ} {f : ℕ → ℕ} {l : ℕ}
    (hPT : P ⊆ T) (hd : ∀ p ∈ P, l ∣ f p) :
    l ^ P.card ∣ ∏ p ∈ T, f p := by
  have one := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => l) f hd
  exact dvd_trans (by simpa using one) (Finset.prod_dvd_prod_of_subset P T f hPT)

/-- For any modulus l, every prime p ≡ 1 (mod l) with l | v_p(k)+1
contributes one copy of l both to tau(k) and to sigma(k). -/
theorem simultaneous {k l : ℕ} (hk : k ≠ 0) (P : Finset ℕ)
    (hs : P ⊆ k.primeFactors)
    (hP : ∀ p ∈ P, p ≡ 1 [MOD l] ∧ l ∣ k.factorization p + 1) :
    l ^ P.card ∣ k.divisors.card ∧ l ^ P.card ∣ ∑ d ∈ k.divisors, d := by
  rw [Nat.card_divisors hk, Nat.sum_divisors hk]
  constructor
  · exact pow_card_dvd hs fun p hp => (hP p hp).2
  · apply pow_card_dvd hs
    intro p hp
    obtain ⟨hone, hlen⟩ := hP p hp
    have hsum : (∑ i ∈ Finset.range (k.factorization p + 1), p ^ i) ≡
        k.factorization p + 1 [MOD l] := by
      simpa using (Nat.ModEq.sum (s := Finset.range (k.factorization p + 1))
        (fun i _ => hone.pow i))
    exact (hsum.dvd_iff (dvd_refl l)).mpr hlen

theorem valuation_bound {k l : ℕ} (hk : k ≠ 0) (hl : l.Prime) (P : Finset ℕ)
    (hs : P ⊆ k.primeFactors)
    (hP : ∀ p ∈ P, p ≡ 1 [MOD l] ∧ l ∣ k.factorization p + 1)
    (cong : k ^ 3 ≡ k.divisors.card [MOD ∑ d ∈ k.divisors, d]) :
    P.card ≤ 3 * k.factorization l := by
  obtain ⟨ht, hσ⟩ := simultaneous hk P hs hP
  have hpow := (cong.dvd_iff hσ).mpr ht
  have hle := (hl.pow_dvd_iff_le_factorization (pow_ne_zero 3 hk)).mp hpow
  simpa [Nat.factorization_pow] using hle

theorem square_root_bound {n : ℕ} (hn : n ≠ 0)
    (cong : (n ^ 2) ^ 3 ≡ (n ^ 2).divisors.card [MOD ∑ d ∈ (n ^ 2).divisors, d]) :
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ 6 * n.factorization 3 := by
  let hits (n : ℕ) : Finset ℕ :=
    n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p = 1
  have hs : hits n ⊆ (n ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
    exact Finset.filter_subset _ _
  have local_cond (p : ℕ) (hp : p ∈ hits n) :
      p ≡ 1 [MOD 3] ∧ 3 ∣ (n ^ 2).factorization p + 1 := by
    obtain ⟨_, hmod, he⟩ := Finset.mem_filter.mp hp
    exact ⟨hmod, by simp [Nat.factorization_pow, he]⟩
  have bb := valuation_bound (pow_ne_zero 2 hn) Nat.prime_three (hits n) hs local_cond cong
  simp [Nat.factorization_pow] at bb
  change (hits n).card ≤ 6 * n.factorization 3
  omega

/-- The prime power dividing the length of a geometric sum also divides
the sum when the base is 1 modulo that prime. The elementary proof works
for a composite modulus too. -/
theorem pow_dvd_geometric {l p : ℕ} (hp : p ≡ 1 [MOD l]) (a m : ℕ)
    (hm : l^a ∣ m) : l^a ∣ ∑ i ∈ Finset.range m, p^i := by
  let geometric (p m : ℕ) := ∑ i ∈ Finset.range m, p^i

  have geometric_mul (p a b : ℕ) :
      geometric p (a*b) = geometric p a * geometric (p^a) b := by
    induction b with
    | zero => simp [geometric]
    | succ b ih =>
      rw [Nat.mul_succ]
      have addc (u v : ℕ) : geometric p (u+v) = geometric p u + p^u * geometric p v := by
        simp [geometric, Finset.sum_range_add, pow_add, Finset.mul_sum]
      rw [addc, ih]
      simp [geometric, Finset.sum_range_succ, pow_mul]
      ring
  have self (j : ℕ) : l^j ∣ geometric p (l^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, geometric_mul]
      apply Nat.mul_dvd_mul ih
      have hbase : p^(l^j) ≡ 1 [MOD l] := by simpa using hp.pow (l^j)
      have hc : geometric (p^(l^j)) l ≡ l [MOD l] := by
        simpa [geometric] using (Nat.ModEq.sum (s := Finset.range l) (fun i _ => hbase.pow i))
      exact (hc.dvd_iff (dvd_refl l)).mpr (dvd_refl l)
  obtain ⟨b,rfl⟩ := hm
  change l^a ∣ geometric p (l^a*b)
  rw [geometric_mul]
  exact dvd_mul_of_dvd_left (self a) _

/-- Each prime p ≡ 1 (mod l) contributes the full l-adic valuation of
its divisor-count factor to both global divisor functions. -/
theorem weighted_valuation {k l : ℕ} (hk : k ≠ 0) (hl : l.Prime) (P : Finset ℕ)
    (hs : P ⊆ k.primeFactors) (hP : ∀ p ∈ P, p ≡ 1 [MOD l])
    (cong : k^3 ≡ k.divisors.card [MOD ∑ d ∈ k.divisors, d]) :
    (∑ p ∈ P, (k.factorization p+1).factorization l) ≤ 3*k.factorization l := by
  let a (p : ℕ) := (k.factorization p+1).factorization l
  have hτ (p : ℕ) : l^(a p) ∣ k.factorization p+1 :=
    (hl.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr le_rfl
  have one (f : ℕ → ℕ) (h : ∀ p ∈ P, l^(a p) ∣ f p) :
      l^(∑ p ∈ P, a p) ∣ ∏ p ∈ k.primeFactors, f p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ h)
      (Finset.prod_dvd_prod_of_subset _ _ _ hs)
  have hσ : l^(∑ p ∈ P, a p) ∣ ∑ d ∈ k.divisors, d := by
    rw [Nat.sum_divisors hk]
    exact one _ fun p hp => pow_dvd_geometric (hP p hp) _ _ (hτ p)
  have ht : l^(∑ p ∈ P, a p) ∣ k.divisors.card := by
    rw [Nat.card_divisors hk]
    exact one _ fun p _ => hτ p
  have v := (hl.pow_dvd_iff_le_factorization (pow_ne_zero 3 hk)).mp ((cong.dvd_iff hσ).mpr ht)
  simpa [Nat.factorization_pow] using v

theorem root_budget {n l : ℕ} (hn : n ≠ 0) (hl : l.Prime)
    (hc : (n^2)^3 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d]) :
    (∑ p ∈ (n).primeFactors.filter (fun p => p%l=1%l), (2*(n).factorization p+1).factorization l) ≤ 6*n.factorization l := by
  let P := n.primeFactors.filter (fun p => p%l=1%l)
  have hs : P ⊆ (n^2).primeFactors := by
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    exact Finset.filter_subset _ _
  have v := weighted_valuation (pow_ne_zero 2 hn) hl P hs (fun p hp => (Finset.mem_filter.mp hp).2) hc
  simp [Nat.factorization_pow] at v
  change (∑ p ∈ P, (2*n.factorization p+1).factorization l) ≤ 6*n.factorization l
  omega

end WangSieve

namespace WangDensity

/-- The reciprocal primes in every invertible residue class have divergent sum.
The positive residue of the logarithmic derivative is incompatible with a
summable dominating sequence for its product with s-1. -/
theorem reciprocal_primes_in_class {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => (if n.Prime ∧ (n : ZMod q) = a then 1 else 0 : ℝ) / n) := by
  classical
  intro h
  let R := residueClass a
  let f (t : ℝ) (n : ℕ) := t * (R n / (n : ℝ) ^ (1 + t))
  let bound (n : ℕ) := (if n.Prime ∧ (n : ZMod q) = a then 1 else 0 : ℝ) / n +
    (if n.Prime then 0 else R n) / n
  have hbound : Summable bound := h.add (summable_residueClass_non_primes_div a)
  have hpt (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] 0) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [f,R]
    have npos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have ct : ContinuousAt (fun t : ℝ => f t n) 0 := by
      dsimp only [f]
      fun_prop (disch := positivity)
    simpa [f] using ct.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have hdom : ∀ᶠ t in 𝓝[>] 0, ∀ n, ‖f t n‖ ≤ bound n := by
    filter_upwards [small] with t ht n
    obtain ⟨ht0, ht1⟩ := ht
    by_cases hn : n = 0
    · subst n
      simp [f, bound, R]
    have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hone : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hR := residueClass_nonneg a n
    change 0 ≤ R n at hR
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t n by dsimp [f]; positivity)]
    by_cases hp : n.Prime
    · by_cases hr : (n : ZMod q) = a
      · have hres : R n = Real.log n := by
          simp [R, residueClass, hr, vonMangoldt_apply_prime hp]
        simp only [bound, hp, hr, and_self, if_true, zero_div, add_zero, f, hres]
        rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos]
        have hx := Real.add_one_le_exp (t * Real.log n)
        apply (le_div_iff₀ hpos).mpr
        field_simp [hpos.ne', (Real.exp_pos (Real.log n * t)).ne']
        nlinarith
      · simp [bound, hp, f, R, residueClass, Set.indicator, hr]
    · simp only [bound, hp, false_and, if_false, zero_div, zero_add, f]
      calc
        t * (R n / (n : ℝ) ^ (1 + t)) ≤ 1 * (R n / (n : ℝ) ^ (1 + t)) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
        _ ≤ R n / n := by
          rw [one_mul]
          apply div_le_div_of_nonneg_left hR hpos
          simpa using Real.rpow_le_rpow_of_exponent_le hone (show (1 : ℝ) ≤ 1 + t by linarith)
  have hlim : Tendsto (fun t => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) hbound hpt hdom)
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hC0 : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have low : ∀ᶠ t in 𝓝[>] 0, (q.totient : ℝ)⁻¹ ≤ (∑' n, f t n) + C * t := by
    filter_upwards [small] with t ht
    have ht' : 1 + t ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have H := hC ht'
    rw [show 1 + t - 1 = t by ring] at H
    have H' := (div_le_iff₀ ht.1).mp (sub_le_iff_le_add.mp H)
    change _ ≤ (∑' n, t * (R n / (n : ℝ) ^ (1 + t))) + C*t
    rw [tsum_mul_left]
    dsimp [R]
    linarith [H']
  have bad := le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.add hC0) low
  have pos : (0 : ℝ) < (q.totient : ℝ)⁻¹ := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  linarith

/- The following parity and square arguments are due to kaleidoKurt in the
merged reduction oeis-a323250.R1, commit 5b7c819c1ea. -/
theorem odd_tau {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)])) : Odd ((k.divisors.card)) := by
  have parity : (∑ d ∈ k.divisors, d) ≡ (k.divisors.card) [MOD 2] := by
    have hh : ∀ d ∈ k.divisors, d ≡ 1 [MOD 2] := by
      intro d hd
      have od := Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors hd)
      change d % 2 = 1
      exact Nat.odd_iff.mp od
    simpa using Nat.ModEq.sum hh
  by_contra! hnot
  have ev := Nat.not_odd_iff_even.mp hnot
  have td : 2 ∣ (k.divisors.card) := even_iff_two_dvd.mp ev
  have sd : 2 ∣ (∑ d ∈ k.divisors, d) := (parity.dvd_iff (dvd_refl 2)).mpr td
  have kd : 2 ∣ k ^ 3 := (h.dvd_iff sd).mpr td
  exact (Nat.not_even_iff_odd.mpr (ho.pow (n := 3))) (even_iff_two_dvd.mpr kd)

theorem even_exponents {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)]))
    {p : ℕ} (hp : p ∈ k.primeFactors) : Even (k.factorization p) := by
  have kne : k ≠ 0 := by obtain ⟨u, hu⟩ := ho; omega
  have div : k.factorization p + 1 ∣ (k.divisors.card) := by
    rw [Nat.card_divisors kne]
    exact Finset.dvd_prod_of_mem _ hp
  obtain ⟨t, ht⟩ := Odd.of_dvd_nat (odd_tau ho h) div
  exact ⟨t, by omega⟩

theorem odd_square {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)])) : IsSquare k := by
  have kne : k ≠ 0 := by obtain ⟨u, hu⟩ := ho; omega
  refine (isSquare_iff_exists_sq _).mpr ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self kne).symm
    _ = _ := Finset.prod_congr rfl (by
      intro p hp
      obtain ⟨u, hu⟩ := even_exponents ho h hp
      rw [← pow_mul, show k.factorization p / 2 * 2 = k.factorization p by omega])

/-- Candidates away from 3 cannot have a 1 mod 3 prime whose divisor-count
factor is also divisible by 3. -/
theorem free_three {n p : ℕ} (hn : n ≠ 0) (h3 : ¬ 3 ∣ n) (hc : (((n)^2)^3 ≡ ((n)^2).divisors.card [MOD ∑ d ∈ ((n)^2).divisors, d]))
    (hp : p ∈ n.primeFactors) (hr : p % 3 = 1) : ¬ 3 ∣ 2*n.factorization p + 1 := by
  intro hd
  have hs : ({p} : Finset ℕ) ⊆ (n^2).primeFactors := by
    simpa [Nat.primeFactors_pow] using hp
  have loc (q : ℕ) (hq : q ∈ ({p} : Finset ℕ)) :
      q ≡ 1 [MOD 3] ∧ 3 ∣ (n^2).factorization q+1 := by
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    exact ⟨hr, by simpa [Nat.factorization_pow] using hd⟩
  have v := WangSieve.valuation_bound (pow_ne_zero 2 hn) Nat.prime_three {p} hs loc hc
  simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd h3] at v

/-- The congruence at the full 3-primary factor can be expressed in terms
of the 3-free cofactor alone. -/
theorem ternary_test {a m : ℕ} (h3 : ¬ 3 ∣ m) (h : (((3^a*m)^2)^3 ≡ ((3^a*m)^2).divisors.card [MOD ∑ d ∈ ((3^a*m)^2).divisors, d])) :
    (m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j]) := by
  let e := 2*a
  let D := ∑ j ∈ Finset.range (e+1), 3^j
  have cp : Nat.Coprime (3^e) (m^2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left e).pow_right 2
  have eqk : (3^a*m)^2 = 3^e * m^2 := by rw [mul_pow,←pow_mul]; simp [e,Nat.mul_comm]
  change ((3^a*m)^2)^3 ≡ ((3^a*m)^2).divisors.card [MOD ∑ d ∈ ((3^a*m)^2).divisors, d] at h
  rw [eqk,cp.sum_divisors_mul,cp.card_divisors_mul] at h
  have s : (∑ d ∈ (3^e).divisors, d) = D := by
    rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have t : (3^e).divisors.card = e+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_three]
  rw [s,t] at h
  have loc := h.of_dvd (dvd_mul_right D _)
  have hh := geom_sum_mul_of_one_le (show (1:ℕ) ≤ 3 by decide) (e+1)
  have ep : 3^(e+1) = D*2+1 := by
    change D*(3-1) = 3^(e+1)-1 at hh
    have pos : 0 < (3:ℕ)^(e+1) := by positivity
    omega
  have he : 3^(e+1) ≡ 1 [MOD D] := by rw [ep]; simp
  change m^6 ≡ 27*(e+1)*(m^2).divisors.card [MOD D]
  calc
    m^6 ≡ (3^(e+1))^3*m^6 [MOD D] := by simpa using (he.pow 3).symm.mul_right (m^6)
    _ = (3^e*m^2)^3*27 := by rw [pow_succ]; ring
    _ ≡ _ [MOD D] := by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using loc.mul_right 27

/- Three zero-density results: the explicit sieve and the square solutions
have zero density on the root scale, and the odd-counterexample count up to X
divided by the integer square root of X tends to zero. -/
open scoped Classical in
set_option maxHeartbeats 5000000 in
theorem density_theorems :
    Tendsto (fun N : ℕ => ((((Finset.Ioc 0 N).filter fun n =>
      (n.primeFactors.filter (fun p => p%3=1 ∧ n.factorization p=1)).card ≤
        6*n.factorization 3).card : ℝ)/N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ((((Finset.Ioc 0 N).filter fun n =>
      (n^2)^3 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d]).card : ℝ) / N))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => ((((Finset.Ioc 1 X).filter fun k =>
      Odd k ∧ k^3 ≡ k.divisors.card [MOD ∑ d ∈ k.divisors, d]).card : ℝ) / X.sqrt))
      atTop (𝓝 0) := by
  classical

  let hits (n : ℕ) : Finset ℕ :=
    n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p = 1

  let weight (P : Finset ℕ) (n : ℕ) : ℝ :=
    ∏ p ∈ P, if p ∣ n ∧ ¬ p ^ 2 ∣ n then (1 / 2 : ℝ) else 1

  let mass (P : Finset ℕ) (N : ℕ) : ℝ :=
    ∑ n ∈ Finset.Ioc 0 N, weight P n

  let period (P : Finset ℕ) : ℕ := ∏ p ∈ P, p ^ 2

  let meanWeight (P : Finset ℕ) : ℝ :=
    ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)^2))

  have weight_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ weight P n := by
    unfold weight
    apply Finset.prod_nonneg
    intro p _
    split <;> norm_num

  have weight_coprime (P : Finset ℕ) (d n : ℕ) (h : ∀ q ∈ P, q.Coprime d) :
      weight P (d*n) = weight P n := by
    apply Finset.prod_congr rfl
    intro q hq
    simp only [(h q hq).dvd_mul_left, ((h q hq).pow_left 2).dvd_mul_left]

  /- Sum over positive multiples, with the index rescaled by d. -/
  have sum_dilate (f : ℕ → ℝ) (d M : ℕ) (hd : 0 < d) :
      (∑ n ∈ Finset.Ioc 0 (d*M), if d ∣ n then f n else 0) =
        ∑ j ∈ Finset.Ioc 0 M, f (d*j) := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun j _ => d*j)
    · intro j hj
      obtain ⟨hj0,hjM⟩ := Finset.mem_Ioc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hd hj0,
        Nat.mul_le_mul_left d hjM⟩, dvd_mul_right _ _⟩
    · intro j _ k _ he
      exact Nat.eq_of_mul_eq_mul_left hd he
    · intro n hn
      obtain ⟨hr,j,rfl⟩ := Finset.mem_filter.mp hn
      obtain ⟨hj0,hjM⟩ := Finset.mem_Ioc.mp hr
      exact ⟨j, Finset.mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hj0,
        Nat.le_of_mul_le_mul_left hjM hd⟩, rfl⟩
    · simp

  have mass_step {P : Finset ℕ} {p : ℕ} (hf : p ∉ P) (hp : p.Prime)
      (hP : ∀ q ∈ P, q.Prime) (M : ℕ) :
      mass (insert p P) (p^2*M) = mass P (p^2*M) -
        (1/2) * mass P (p*M) + (1/2) * mass P M := by
    have cop (q : ℕ) (h : q ∈ P) : q.Coprime p :=
      (Nat.coprime_primes (hP q h) hp).mpr fun eq => hf (eq ▸ h)
    have point (n : ℕ) : weight (insert p P) n = weight P n -
         (1/2)*(if p ∣ n then weight P n else 0) +
         (1/2)*(if p^2 ∣ n then weight P n else 0) := by
      change (∏ q ∈ insert p P, if q ∣ n ∧ ¬ q^2 ∣ n then (1/2:ℝ) else 1) = _
      rw [Finset.prod_insert hf]
      change (if p ∣ n ∧ ¬ p^2 ∣ n then (1/2:ℝ) else 1) * weight P n = _
      by_cases h2 : p^2 ∣ n
      · have h1 : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2
        simp [h1,h2]
      · by_cases h1 : p ∣ n
        · simp [h1,h2]
          ring
        · simp [h1,h2]
    have sum1 : (∑ n ∈ Finset.Ioc 0 (p^2*M), if p ∣ n then weight P n else 0) =
        mass P (p*M) := by
      rw [show p^2*M = p*(p*M) by ring, sum_dilate _ _ _ hp.pos]
      exact Finset.sum_congr rfl fun n _ => weight_coprime _ _ _ cop
    have sum2 : (∑ n ∈ Finset.Ioc 0 (p^2*M), if p^2 ∣ n then weight P n else 0) =
        mass P M := by
      rw [sum_dilate _ _ _ (pow_pos hp.pos 2)]
      exact Finset.sum_congr rfl fun n _ => weight_coprime _ _ _ (fun q h => (cop q h).pow_right 2)
    unfold mass at *
    simp_rw [point]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum1, sum2]

  /- On any complete period, the mean of the weights factors exactly. -/
  have mass_period (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (m : ℕ) :
      mass P (period P*m) = (period P*m : ℕ) * meanWeight P := by
    induction P using Finset.induction_on generalizing m with
    | empty => simp [period, mass, weight, meanWeight]
    | @insert p P hf ih =>
      have hp := hP p (Finset.mem_insert_self ..)
      have hh (q : ℕ) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
      rw [show period (insert p P) = p^2 * period P from Finset.prod_insert hf]
      have hm := mass_step hf hp hh (period P*m)
      rw [show (p^2*period P)*m = p^2*(period P*m) by ring, hm,
        show p^2*(period P*m) = period P*(p^2*m) by ring,
        show p*(period P*m) = period P*(p*m) by ring, ih hh, ih hh, ih hh,
        show meanWeight (insert p P) = _ * meanWeight P from Finset.prod_insert hf]
      push_cast
      have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      field_simp



  let goodPrime (p : ℕ) : Prop := p.Prime ∧ p % 3 = 1

  have large_sum (B : ℝ) :
      ∃ P : Finset ℕ, (∀ p ∈ P, goodPrime p) ∧ B < ∑ p ∈ P, 1/(p : ℝ) := by
    classical
    by_contra h
    apply reciprocal_primes_in_class (a := (1 : ZMod 3)) isUnit_one
    apply summable_of_sum_le (c := B)
    · intro n
      change 0 ≤ (if n.Prime ∧ (n : ZMod 3) = 1 then 1 else 0 : ℝ) / n
      split <;> positivity
    · intro S
      let P : Finset ℕ := S.filter (fun n : ℕ => n.Prime ∧ (n : ZMod 3) = 1)
      have hgood (p : ℕ) (hp : p ∈ P) : goodPrime p := by
        obtain ⟨_, hprime, hmod⟩ := Finset.mem_filter.mp hp
        exact ⟨hprime, by exact (ZMod.natCast_eq_natCast_iff' p 1 3).mp (by simpa using hmod)⟩
      have upper : (∑ p ∈ P, 1/(p : ℝ)) ≤ B := le_of_not_gt fun z => h ⟨P,hgood,z⟩
      convert upper using 1
      simp only [P, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split <;> simp_all

  have mean_upper (P : Finset ℕ) (hP : ∀ p ∈ P, goodPrime p) :
      meanWeight P ≤ Real.exp (-(∑ p ∈ P, 1/(p : ℝ))/4) := by
    let F (p : ℕ) := 1 - 1/(2*(p : ℝ)) + 1/(2*(p : ℝ)^2)
    have hp2 (p : ℕ) (h : p ∈ P) : (2 : ℝ) ≤ p := by exact_mod_cast (hP p h).1.two_le
    have nonneg (p : ℕ) (h : p ∈ P) : 0 ≤ F p := by
      have hp := hp2 p h
      have ht : 0 < (p : ℝ) := by linarith
      dsimp [F]
      field_simp
      nlinarith
    have one (p : ℕ) (h : p ∈ P) : F p ≤ Real.exp (-(1/(p : ℝ))/4) := by
      have hp := hp2 p h
      have ht : 0 < (p : ℝ) := by linarith
      have fine : F p ≤ 1 - (1/(p : ℝ))/4 := by
        dsimp [F]
        field_simp
        nlinarith
      linarith [Real.add_one_le_exp (-(1/(p : ℝ))/4)]
    calc
      meanWeight P ≤ ∏ p ∈ P, Real.exp (-(1/(p : ℝ))/4) := Finset.prod_le_prod nonneg one
      _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

  /- Finite sets of eligible primes give arbitrarily small mean weights. -/
  have small_mean (ε : ℝ) (he : 0 < ε) :
      ∃ P : Finset ℕ, (∀ p ∈ P, goodPrime p) ∧ meanWeight P < ε := by
    obtain ⟨P,hP,hB⟩ := large_sum (-(4 * Real.log ε))
    refine ⟨P,hP,(mean_upper P hP).trans_lt ?_⟩
    rw [← Real.exp_log he] at ⊢
    apply Real.exp_lt_exp.mpr
    linarith



  let squareCandidate (n : ℕ) : Prop :=
    (n^2)^3 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d]

  let admissible (n : ℕ) : Prop := (hits n).card ≤ 6*n.factorization 3

  let survivorsThrough (N : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc 0 N).filter admissible

  have period_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 < period P :=
    Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2

  have mass_interval (P : Finset ℕ) (N : ℕ) (hP : ∀ p ∈ P, p.Prime)
      (hN : period P ≤ N) : mass P N ≤ 2 * N * meanWeight P := by
    let d := period P
    have hd : 0 < d := period_pos P hP
    let m := N/d+1
    have hl : N ≤ d*m := by
      change N ≤ d*(N/d+1)
      rw [Nat.mul_add, Nat.mul_one]
      have h := Nat.mod_add_div N d
      have hm := Nat.mod_lt N hd
      omega
    have hu : d*m ≤ 2*N := by
      change d*(N/d+1) ≤ 2*N
      rw [Nat.mul_add, Nat.mul_one]
      have h := Nat.div_mul_le_self N d
      rw [Nat.mul_comm] at h
      change d ≤ N at hN
      omega
    have hmass (j : ℕ) : 0 ≤ mass P j := Finset.sum_nonneg fun n _ => weight_nonneg P n
    have hprod := mass_period P hP 1
    simp only [Nat.mul_one] at hprod
    have hd' : 0 < (period P : ℝ) := by exact_mod_cast hd
    have hmean : 0 ≤ meanWeight P := by
      by_contra! hneg
      linarith [mul_neg_of_pos_of_neg hd' hneg, hmass (period P)]
    calc
      mass P N ≤ mass P (d*m) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc_right hl) (fun n _ _ => weight_nonneg P n)
      _ = (d*m : ℕ) * meanWeight P := mass_period P hP m
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hmean

  have root_weight {n L : ℕ} (hn : n ≠ 0) (hc : admissible n)
      (h3 : ¬ 3^L ∣ n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p%3=1) :
      1 ≤ (2 : ℝ)^(6*L) * weight P n := by
    let Q := P.filter fun p => p ∣ n ∧ ¬ p^2 ∣ n
    have hs : Q ⊆ hits n := by
      intro p hp
      obtain ⟨hmem, h1,h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpprime,hmod⟩ := hP p hmem
      have lo := (hpprime.dvd_iff_one_le_factorization hn).mp h1
      have hi : ¬ 2 ≤ n.factorization p := fun v => h2 ((hpprime.pow_dvd_iff_le_factorization hn).mpr v)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpprime,h1,hn⟩,hmod,by omega⟩
    have hcount := (Finset.card_le_card hs).trans hc
    have hval : ¬ L ≤ n.factorization 3 := fun v => h3 ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr v)
    have hQ : Q.card ≤ 6*L := by omega
    have heq : weight P n = (1/2 : ℝ)^Q.card := by
      simp [weight, ← Finset.prod_filter, Q]
    rw [heq]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hQ)
      (show (0 : ℝ) ≤ 2^(6*L) by positivity)
    rwa [← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow] at h

  have count_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p%3=1)
      (N L : ℕ) (hN : period P ≤ N) :
      ((survivorsThrough N).card : ℝ) ≤ ((1/3 : ℝ)^L + 2*2^(6*L)*meanWeight P) * N := by
    classical
    have point (n : ℕ) (hn : n ∈ Finset.Ioc 0 N) :
        (if admissible n then 1 else 0 : ℝ) ≤ (if 3^L ∣ n then 1 else 0 : ℝ) +
          2^(6*L) * weight P n := by
      have hnon : 0 ≤ (2:ℝ)^(6*L)*weight P n := mul_nonneg (by positivity) (weight_nonneg P n)
      by_cases hc : admissible n
      · by_cases hd : 3^L ∣ n
        · simpa [hc,hd] using hnon
        · simpa [hc,hd] using root_weight (Finset.mem_Ioc.mp hn).1.ne' hc hd P hP
      · by_cases hd : 3^L ∣ n
        · simp only [hc,hd,if_false,if_true]
          linarith
        · simpa only [hc,hd,if_false,zero_add] using hnon
    have count : ((survivorsThrough N).card : ℝ) =
        ∑ n ∈ Finset.Ioc 0 N, (if admissible n then 1 else 0 : ℝ) := by
      exact (Finset.sum_boole (R := ℝ) admissible (Finset.Ioc 0 N)).symm
    have count3 : (∑ n ∈ Finset.Ioc 0 N, (if 3^L ∣ n then 1 else 0 : ℝ)) =
        ((N / 3^L : ℕ) : ℝ) := by simp [Nat.Ioc_filter_dvd_card_eq_div]
    have summed := Finset.sum_le_sum point
    rw [← count, Finset.sum_add_distrib, count3, ← Finset.mul_sum] at summed
    have bound := mass_interval P N (fun p h => (hP p h).1) hN
    have floor_bound : ((N / 3^L : ℕ) : ℝ) ≤ N / (3:ℝ)^L := by
      exact_mod_cast (Nat.cast_div_le (m := N) (n := 3^L) (α := ℝ))
    calc
      _ ≤ ((N / 3^L : ℕ) : ℝ) + 2^(6*L)*mass P N := summed
      _ ≤ (N:ℝ)/(3:ℝ)^L + 2^(6*L)*(2*N*meanWeight P) :=
        add_le_add floor_bound (mul_le_mul_of_nonneg_left bound (by positivity))
      _ = _ := by rw [div_pow]; ring




  /- The valuation sieve has zero natural density among positive square roots. -/
  have sieve_density_zero : Tendsto
      (fun N : ℕ => ((survivorsThrough N).card : ℝ)/N) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨L,hL⟩ : ∃ L : ℕ, (1/3 : ℝ)^L < ε/2 := exists_pow_lt_of_lt_one (by positivity) (by norm_num)
    let C : ℝ := 2*2^(6*L)
    have hC : 0 < C := by dsimp [C]; positivity
    obtain ⟨P,hP,hsmall⟩ := small_mean (ε/(2*C)) (by positivity)
    have hsm : C * meanWeight P < ε/2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall
      linarith
    filter_upwards [eventually_ge_atTop (max 1 (period P))] with N hN
    have posN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1) ((le_max_left ..).trans hN)
    have bound := count_bound P hP N L ((le_max_right ..).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    apply (div_lt_iff₀ posN).mpr
    apply bound.trans_lt
    apply mul_lt_mul_of_pos_right _ posN
    change (1/3 : ℝ)^L + C*meanWeight P < ε
    linarith

  let rootsThrough (N : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc 0 N).filter squareCandidate

  /- The square roots of *all* solutions have zero natural density. -/
  have square_solution_density_zero : Tendsto
      (fun N : ℕ => ((rootsThrough N).card : ℝ)/N) atTop (𝓝 0) := by
    classical
    apply squeeze_zero (fun _ => by positivity) _ sieve_density_zero
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (show rootsThrough N ⊆ survivorsThrough N by
      intro n hn
      obtain ⟨hmem,hc⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hmem, WangSieve.square_root_bound (Finset.mem_Ioc.mp hmem).1.ne' hc⟩)

  let oddSolutionsThrough (X : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc 1 X).filter fun k => Odd k ∧ k^3 ≡ k.divisors.card [MOD ∑ d ∈ k.divisors, d]

  /- The number of possible odd counterexamples up to X is little-o of sqrt X. -/
  have odd_solution_density : Tendsto
      (fun X : ℕ => ((oddSolutionsThrough X).card : ℝ)/X.sqrt) atTop (𝓝 0) := by
    classical
    have hmap {X k : ℕ} (hk : k ∈ oddSolutionsThrough X) :
        k.sqrt ^ 2 = k ∧ k.sqrt ∈ rootsThrough X.sqrt := by
      obtain ⟨hi,hod,hc⟩ := Finset.mem_filter.mp hk
      have hx := Finset.mem_Ioc.mp hi
      obtain ⟨n, hn⟩ := (isSquare_iff_exists_sq _).mp (odd_square hod hc)
      subst k
      rw [Nat.sqrt_eq']
      exact ⟨rfl,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by nlinarith, Nat.le_sqrt'.mpr hx.2⟩,hc⟩⟩
    have lim : Tendsto Nat.sqrt atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      exact (eventually_ge_atTop (b^2)).mono fun _ h => Nat.le_sqrt'.mpr h
    apply squeeze_zero (fun _ => by positivity) _ (square_solution_density_zero.comp lim)
    intro X
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card_of_injOn Nat.sqrt (fun k hk => (hmap hk).2)
      (fun i hi j hj h => by rw [← (hmap hi).1,← (hmap hj).1,h])

  exact ⟨sieve_density_zero, square_solution_density_zero, odd_solution_density⟩

end WangDensity

namespace WangSieve

/-- The full valuation conditions include the zero-density sieve. -/
theorem budget_forces_admissible {n : ℕ} (h : (∑ p ∈ (n).primeFactors.filter (fun p => p%3=1%3), (2*(n).factorization p+1).factorization 3) ≤ 6*n.factorization 3) :
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ 6*n.factorization 3 := by
  let hits (n : ℕ) : Finset ℕ :=
    n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p = 1
  let budget (n l : ℕ) : ℕ :=
    ∑ p ∈ n.primeFactors.filter (fun p => p%l=1%l), (2*n.factorization p+1).factorization l
  let T := n.primeFactors.filter fun p => p%3=1%3
  have hs : hits n ⊆ T := by
    intro p hp
    obtain ⟨hmem,hmod,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hmem,hmod⟩
  have hit (p : ℕ) (hp : p ∈ hits n) : (2*n.factorization p+1).factorization 3 = 1 := by
    rw [(Finset.mem_filter.mp hp).2.2]
    norm_num
  have hc : (hits n).card = ∑ p ∈ hits n, (2*n.factorization p+1).factorization 3 := by
    calc
      _ = ∑ _ ∈ hits n, 1 := by simp
      _ = _ := Finset.sum_congr rfl fun p hp => (hit p hp).symm
  change (hits n).card ≤ 6*n.factorization 3
  apply le_trans (b := budget n 3) _ h
  rw [hc]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

end WangSieve

namespace OMA.R_oeis_a323250_R3

open WangSieve WangDensity

/-- Roots coprime to 3. A prime equal to 1 modulo 3 cannot have an exponent
equal to 1 modulo 3. Every prime also satisfies its full valuation bound. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ 3 ∣ n →
  (∀ p ∈ n.primeFactors, p%3=1 → ¬ 3 ∣ 2*n.factorization p+1) →
  (∀ l : ℕ, l.Prime → (∑ p ∈ (n).primeFactors.filter (fun p => p%l=1%l), (2*(n).factorization p+1).factorization l) ≤ 6*n.factorization l) → ¬ (((n)^2)^3 ≡ ((n)^2).divisors.card [MOD ∑ d ∈ ((n)^2).divisors, d])

/-- Roots divisible by 3. Write the root as 3^a*m with m coprime to 3.
Its cofactor must pass a sixth-power test modulo (3^(2a+1)-1)/2, as well
as the full family of valuation bounds. -/
def H2 : Prop := ∀ a m : ℕ, 0 < a → 0 < m → Odd m → ¬ 3 ∣ m →
  (m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j]) → (∀ l : ℕ, l.Prime →
    (∑ p ∈ (3^a*m).primeFactors.filter (fun p => p%l=1%l), (2*(3^a*m).factorization p+1).factorization l) ≤ 6*(3^a*m).factorization l) → ¬ (((3^a*m)^2)^3 ≡ ((3^a*m)^2).divisors.card [MOD ∑ d ∈ ((3^a*m)^2).divisors, d])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323250.main := by
  let squareCandidate (n : ℕ) : Prop :=
    (n^2)^3 ≡ (n^2).divisors.card [MOD ∑ d ∈ (n^2).divisors, d]
  intro away above k hk hc
  by_contra heven
  have hod := Nat.not_even_iff_odd.mp heven
  obtain ⟨n,rfl⟩ := (isSquare_iff_exists_sq _).mp (WangDensity.odd_square hod hc)
  have hn : 1 < n := by
    by_contra! h
    interval_cases n <;> norm_num at hk
  have hn0 : n ≠ 0 := by omega
  have ho : Odd n := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hod
  have cand : squareCandidate n := hc
  have B (l : ℕ) (hl : l.Prime) := root_budget hn0 hl hc
  by_cases h3 : 3 ∣ n
  · let a := n.factorization 3
    let m := ordCompl[3] n
    have fact : 3^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 3
    have ha : 0 < a := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
    have hm : 0 < m := Nat.pos_of_ne_zero (fun hz => hn0 (fact.symm.trans (by rw [hz, Nat.mul_zero])))
    have hm3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
    have hmo : Odd m := Odd.of_dvd_nat ho (Nat.ordCompl_dvd n 3)
    have cm : squareCandidate (3^a*m) := fact ▸ cand
    exact above a m ha hm hmo hm3 (ternary_test hm3 cm) (by simpa only [fact] using B) cm
  · exact away n hn ho h3 (fun p hp hmod => free_three hn0 h3 cand hp hmod) B cand

end OMA.R_oeis_a323250_R3
