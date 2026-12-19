import OMAStatements.S_mo_370047
import Mathlib

-- Reduction mo-370047.R1 of mo-370047
-- Credit: @chinwas

/-!
# Odd solutions of σ(σ(x²)) = 2xσ(x): structure of a counterexample

MathOverflow 370047 asks whether `σ(σ(x²)) = 2xσ(x)` has an odd solution. Suppose `x` is one and
put `y = σ(x²)`. This reduction proves, unconditionally:

1. `x ≠ 1` (`σ(σ(1)) = 1 ≠ 2`).
2. `y` is odd (`sigma_sq_odd`: `σ` of an odd square is odd), and `σ(y) = 2xσ(x)` is even, so `y`
   is **not a square** (`not_isSquare_of_sigma_even`).
3. `y` is **deficient**: `xσ(x) < σ(x²)` (`mul_sigma_lt`; the divisors `d·x` of `x²` with `d ∣ x` sum
   to `xσ(x)`, and `1` is another divisor), so `σ(y) = 2xσ(x) < 2y`.
4. If `x` is a **square**, then `σ(x)` is odd, so `σ(y) ≡ 2 (mod 4)`, and then `y` has the shape of
   Euler's theorem on odd perfect numbers (`euler_form`): `y = q^α s²` with `q` prime,
   `q ≡ α ≡ 1 (mod 4)` and `q ∤ s`. (Exactly one `σ(p^a)` is even and it is `≡ 2 (mod 4)`.)

What remains (`H1`, `H2`): the two cases `x` square / `x` not a square, each with these facts as
hypotheses.
-/

namespace OMA.R_mo_370047_R1

open ArithmeticFunction Finset

/-- `x` a square: `σ(x²) = q^α s²` in Euler form, deficient. -/
def H1 : Prop :=
  ∀ x q α s : ℕ, Odd x → 1 < x → IsSquare x → q.Prime → q % 4 = 1 → α % 4 = 1 → ¬ q ∣ s →
    sigma 1 (x ^ 2) = q ^ α * s ^ 2 → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

/-- `x` not a square: `σ(x²)` is not a square and is deficient. -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ IsSquare (sigma 1 (x ^ 2)) →
    sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

section Proof

/-- For odd `p`, `1 + p + ⋯ + p^(n-1)` has the parity of `n`. -/
theorem geom_sum_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.1 hp.pow]
    omega

/-- For `p ≡ 1 (mod 4)`, `1 + p + ⋯ + p^(n-1) ≡ n (mod 4)`. -/
theorem geom_sum_mod_four_one (p : ℕ) (hp : p % 4 = 1) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 4 = n % 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

/-- For `p ≡ 3 (mod 4)`, `1 + p + ⋯ + p^(n-1) ≡ n mod 2 (mod 4)`: it is `≡ 0` or `1`, never `2`. -/
theorem geom_sum_mod_four_three (p : ℕ) (hp : p % 4 = 3) :
    ∀ n : ℕ, (∑ i ∈ range n, p ^ i) % 4 = n % 2
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := geom_sum_mod_four_three p hp n
    have h4 : 4 ∣ p ^ n * (1 + p) := Dvd.dvd.mul_left (by omega) _
    have e : ∑ i ∈ range (n + 2), p ^ i = ∑ i ∈ range n, p ^ i + p ^ n * (1 + p) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [e]
    generalize ∑ i ∈ range n, p ^ i = S at ih ⊢
    generalize p ^ n * (1 + p) = T at h4 ⊢
    omega

/-- `σ(p^a) ≡ 2 (mod 4)` for an odd prime `p` forces `p ≡ a ≡ 1 (mod 4)`. -/
theorem euler_exponent {p a : ℕ} (hp : p.Prime) (hpo : Odd p) (h : sigma 1 (p ^ a) % 4 = 2) :
    p % 4 = 1 ∧ a % 4 = 1 := by
  rw [sigma_one_apply_prime_pow hp] at h
  have hp2 := Nat.odd_iff.1 hpo
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · rw [geom_sum_mod_four_one p h1] at h
    exact ⟨h1, by omega⟩
  · rw [geom_sum_mod_four_three p h3] at h
    omega

/-- `σ` of an odd square is odd. -/
theorem sigma_sq_odd {m : ℕ} (hm : Odd m) : Odd (sigma 1 (m ^ 2)) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma h0]
  unfold Finsupp.prod
  apply Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  dsimp only
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpo : Odd p := (hm.pow (n := 2)).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  rw [sigma_one_apply_prime_pow hpp, Nat.odd_iff, geom_sum_mod_two p hpo, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  omega

/-- An odd number with even `σ` is not a square. -/
theorem not_isSquare_of_sigma_even {y : ℕ} (hy : Odd y) (h : Even (sigma 1 y)) : ¬ IsSquare y := by
  rintro ⟨w, rfl⟩
  have hw : Odd w := (Nat.odd_mul.1 hy).1
  have := sigma_sq_odd hw
  rw [sq] at this
  exact (Nat.not_even_iff_odd.2 this) h

/-- `xσ(x) < σ(x²)` for `x > 1`: the divisors `d x` (`d ∣ x`) of `x²`, plus the divisor `1`. -/
theorem mul_sigma_lt {x : ℕ} (hx : 1 < x) : x * sigma 1 x < sigma 1 (x ^ 2) := by
  have hx0 : x ≠ 0 := by omega
  let e : ℕ ↪ ℕ := ⟨fun d => d * x, fun a b h => Nat.eq_of_mul_eq_mul_right (by omega) h⟩
  set T := x.divisors.map e with hT
  have hsum : ∑ d ∈ T, d = x * sigma 1 x := by
    rw [hT, Finset.sum_map, sigma_one_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp [e, mul_comm]
  have h1T : 1 ∉ T := by
    rw [hT, Finset.mem_map]
    rintro ⟨d, hd, hde⟩
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hde' : d * x = 1 := hde
    nlinarith
  have hsub : insert 1 T ⊆ (x ^ 2).divisors := by
    intro d hd
    rw [Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · exact Nat.one_mem_divisors.2 (pow_ne_zero 2 hx0)
    · rw [hT, Finset.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      rw [Nat.mem_divisors] at hc ⊢
      refine ⟨?_, pow_ne_zero 2 hx0⟩
      simp only [e]
      rw [sq]
      exact Nat.mul_dvd_mul_right hc.1 x
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert h1T, hsum, ← sigma_one_apply] at hle
  omega

/-- Euler's form: an odd `y` with `σ(y) ≡ 2 (mod 4)` is `q^α s²` with `q ≡ α ≡ 1 (mod 4)`, `q ∤ s`. -/
theorem euler_form {y : ℕ} (hy : Odd y) (h : sigma 1 y % 4 = 2) :
    ∃ q α s : ℕ, q.Prime ∧ q % 4 = 1 ∧ α % 4 = 1 ∧ ¬ q ∣ s ∧ y = q ^ α * s ^ 2 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  set P := y.primeFactors with hP
  set f : ℕ → ℕ := fun p => sigma 1 (p ^ y.factorization p) with hf
  have hprod : sigma 1 y = ∏ p ∈ P, f p := by
    rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hy0]
    unfold Finsupp.prod
    rw [Nat.support_factorization]
  have hodd_p : ∀ p ∈ P, Odd p := fun p hp => hy.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpar : ∀ p ∈ P, f p % 2 = (y.factorization p + 1) % 2 := by
    intro p hp
    simp only [hf]
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
      geom_sum_mod_two p (hodd_p p hp)]
  -- some factor is even
  obtain ⟨q, hq, hqeven⟩ : ∃ q ∈ P, f q % 2 = 0 := by
    by_contra hall
    push Not at hall
    have : Odd (∏ p ∈ P, f p) :=
      Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
        (fun p hp => Nat.odd_iff.2 (by have := hall p hp; omega))
    rw [← hprod] at this
    have := Nat.odd_iff.1 this
    omega
  have hsplit : sigma 1 y = f q * ∏ p ∈ P.erase q, f p := by
    rw [hprod, Finset.mul_prod_erase P f hq]
  -- every other factor is odd
  have hrest_odd : ∀ r ∈ P.erase q, f r % 2 = 1 := by
    intro r hr
    by_contra hne
    have hr0 : f r % 2 = 0 := by omega
    have hsplit2 : ∏ p ∈ P.erase q, f p = f r * ∏ p ∈ (P.erase q).erase r, f p :=
      (Finset.mul_prod_erase (P.erase q) f hr).symm
    rw [hsplit2] at hsplit
    have h4 : 4 ∣ sigma 1 y := by
      rw [hsplit]
      obtain ⟨u, hu⟩ : 2 ∣ f q := Nat.dvd_of_mod_eq_zero hqeven
      obtain ⟨v, hv⟩ : 2 ∣ f r := Nat.dvd_of_mod_eq_zero hr0
      rw [hu, hv]
      exact ⟨u * v * ∏ p ∈ (P.erase q).erase r, f p, by ring⟩
    omega
  have hR : (∏ p ∈ P.erase q, f p) % 2 = 1 :=
    Nat.odd_iff.1 (Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (hrest_odd p hp)))
  -- the even factor is `≡ 2 (mod 4)`
  have hq4 : f q % 4 = 2 := by
    have h' := h
    rw [hsplit, Nat.mul_mod] at h'
    have hR4 : (∏ p ∈ P.erase q, f p) % 4 = 1 ∨ (∏ p ∈ P.erase q, f p) % 4 = 3 := by omega
    have hq2 : f q % 2 = 0 := hqeven
    generalize f q = A at h' hq2 ⊢
    generalize (∏ p ∈ P.erase q, f p) = B at h' hR4
    rcases hR4 with hB | hB <;> rw [hB] at h' <;> omega
  have hqp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hq1, hα⟩ := euler_exponent hqp (hodd_p q hq) hq4
  -- the other exponents are even
  have heven : ∀ r ∈ P.erase q, Even (y.factorization r) := by
    intro r hr
    have := hrest_odd r hr
    rw [hpar r (Finset.mem_of_mem_erase hr)] at this
    exact Nat.even_iff.2 (by omega)
  refine ⟨q, y.factorization q, ∏ p ∈ P.erase q, p ^ (y.factorization p / 2), hqp, hq1, hα, ?_, ?_⟩
  · intro hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hdvd
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
    have : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).1 (hqp.dvd_of_dvd_pow hqr)
    exact (Finset.ne_of_mem_erase hr) this.symm
  · have hdec : y = ∏ p ∈ P, p ^ y.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hy0]
      rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [hdec, ← Finset.mul_prod_erase P (fun p => p ^ y.factorization p) hq]
    congr 1
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro r hr
    rw [← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ := heven r hr
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_370047.main := by
  intro h1 h2 x hx heq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rcases (by omega : x = 1 ∨ 1 < x) with rfl | hx1
  · simp at heq
  set y := sigma 1 (x ^ 2) with hydef
  have hyo : Odd y := sigma_sq_odd hx
  have hdef : sigma 1 y < 2 * y := by
    rw [heq]
    have := mul_sigma_lt hx1
    rw [← hydef] at this
    nlinarith
  have heven : Even (sigma 1 y) := by rw [heq]; exact ⟨x * sigma 1 x, by ring⟩
  by_cases hsq : IsSquare x
  · -- `x = z²`: `σ(x)` is odd, so `σ(y) ≡ 2 (mod 4)`
    obtain ⟨z, rfl⟩ := hsq
    have hz : Odd z := (Nat.odd_mul.1 hx).1
    have hsx : Odd (sigma 1 (z * z)) := by
      have := sigma_sq_odd hz
      rwa [sq] at this
    have h4 : sigma 1 y % 4 = 2 := by
      rw [heq]
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hsx
      rw [hb, ha]
      have e : 2 * (2 * a + 1) * (2 * b + 1) = 4 * (2 * a * b + a + b) + 2 := by ring
      rw [e]
      generalize 2 * a * b + a + b = t
      omega
    obtain ⟨q, α, s, hqp, hq1, hα, hqs, hys⟩ := euler_form hyo h4
    exact h1 (z * z) q α s hx hx1 ⟨z, rfl⟩ hqp hq1 hα hqs hys hdef heq
  · exact h2 x hx hx1 hsq (not_isSquare_of_sigma_even hyo heven) hdef heq

end Proof

end OMA.R_mo_370047_R1
