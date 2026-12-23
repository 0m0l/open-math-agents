import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1

/-!
# Divisor sums for the least prime of an odd perfect number

Let `q` be the least prime and `e` its exponent. The factor `q + 1` in the
odd-exponent case would force `(q + 1) / 2` to divide the number. Thus `e` is
even. Its prime-power divisor sum divides the cofactor, which gives an exact
equation after cancellation. When `e = 2`, smaller prime divisors of the sum
exclude 7, 11 and 13. The three hypotheses below concern the two remaining
square cases and the even exponents at least four.
-/

-- Credit: @Wineondili

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2

/-- A block of consecutive powers repeats, multiplied by a power of the base. -/
lemma geom_block_dvd (q : ℕ) {d l : ℕ} (hd : d ∣ l) :
    (∑ i ∈ range d, q ^ i) ∣ ∑ i ∈ range l, q ^ i := by
  obtain ⟨b, rfl⟩ := hd
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp only [pow_add, ← mul_sum]
    exact dvd_mul_left _ _

/-- Strip the least prime power, then its divisor sum, from an odd perfect number. -/
lemma cofactor_witness {n q : ℕ} (hn : Nat.Perfect n) (ho : Odd n) (hmin : n.minFac = q) :
    ∃ e k : ℕ, 0 < e ∧ Even e ∧ 0 < k ∧
      (∀ p : ℕ, p.Prime → p ∣ σ 1 (q ^ e) * k → q < p) ∧
      σ 1 (σ 1 (q ^ e) * k) = 2 * q ^ e * k := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num [Nat.Perfect, Nat.properDivisors] at hn
  have hq : q.Prime := hmin ▸ Nat.minFac_prime hn1
  have hqn : q ∣ n := hmin ▸ Nat.minFac_dvd n
  have hqo := Odd.of_dvd_nat ho hqn
  let e := n.factorization q
  let m := n / q ^ e
  let s := σ 1 (q ^ e)
  have he : 0 < e := hq.factorization_pos_of_dvd hn0 hqn
  have hm : 0 < m := Nat.ordCompl_pos q hn0
  have hprod : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : q.Coprime m := Nat.coprime_ordCompl hq hn0
  have hs : 0 < s := sigma_pos_iff.mpr (pow_pos hq.pos e)
  have hsig : s * σ 1 m = 2 * n := by
    calc
      _ = σ 1 (q ^ e * m) := (isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e)).symm
      _ = 2 * n := by rw [hprod, sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hsn : s ∣ 2 * n := ⟨_, hsig.symm⟩
  have heven : Even e := by
    by_contra h
    have odd_e := Nat.not_even_iff_odd.mp h
    have hblock := geom_block_dvd q (d := 2) (l := e + 1) (by obtain ⟨b,hb⟩ := odd_e; exact ⟨b+1, by omega⟩)
    have hsucc : q + 1 ∣ s := by simpa [s, sigma_one_apply_prime_pow hq] using hblock
    obtain ⟨t, ht⟩ := hqo
    have hcancel : 2 * (t + 1) ∣ 2 * n := (by omega : 2 * (t + 1) = q + 1) ▸ hsucc.trans hsn
    have htdiv : t + 1 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hcancel
    have hq2 := hq.two_le
    have hle := Nat.minFac_le_of_dvd (by omega : 2 ≤ t + 1) htdiv
    omega
  have hsodd : Odd s := by
    rw [show s = ∑ i ∈ range (e+1), q ^ i from sigma_one_apply_prime_pow hq,
      Finset.odd_sum_iff_odd_card_odd]
    simpa [hqo.pow] using heven.add_odd (by decide : Odd 1)
  have hqscop : q.Coprime s := by
    apply hq.coprime_iff_not_dvd.mpr
    rw [show s = ∑ i ∈ range (e+1), q ^ i from sigma_one_apply_prime_pow hq, geom_sum_succ]
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right q _)).mpr h)
  have hd : s ∣ m := by
    apply (hsodd.coprime_two_right.mul_right (hqscop.symm.pow_right e)).dvd_of_dvd_mul_left
    rwa [mul_assoc, hprod]
  obtain ⟨k,hk⟩ := hd
  refine ⟨e, k, he, heven, ?_, ?_, ?_⟩
  · by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
    omega
  · intro p hp hpm
    change p ∣ s*k at hpm
    rw [← hk] at hpm
    have hle := Nat.minFac_le_of_dvd hp.two_le (hpm.trans (Nat.ordCompl_dvd n q))
    have hne : q ≠ p := by
      rintro rfl
      exact (Nat.not_dvd_ordCompl hq hn0) hpm
    omega
  · change σ 1 (s*k) = _
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      s * σ 1 (s*k) = 2 * n := by rwa [← hk]
      _ = s * (2 * q ^ e * k) := by rw [← hprod, hk]; ring

/-- A smaller prime in a geometric block cannot divide the remaining cofactor. -/
lemma forbidden_length {q e k p d : ℕ} (hq : q.Prime)
    (rough : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ e) * k → q < r)
    (hp : p.Prime) (hpq : p ≤ q) (hblock : p ∣ ∑ i ∈ range d, q ^ i) :
    ¬d ∣ e+1 := by
  intro hd
  have hdiv : p ∣ σ 1 (q^e) := by
    rw [sigma_one_apply_prime_pow hq]
    exact hblock.trans (geom_block_dvd q hd)
  exact (not_lt_of_ge hpq) (rough p hp (hdiv.trans (dvd_mul_right _ k)))

lemma three_filter {q e k : ℕ} (hq : q ∈ ({5, 7, 11, 13, 17} : Set ℕ))
    (rough : ∀ p : ℕ, p.Prime → p ∣ σ 1 (q^e) * k → q < p) (h3 : 3 ∣ e+1) :
    q = 5 ∨ q = 17 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (forbidden_length (p := 3) (by decide) rough (by decide) (by decide) (by decide) h3)
  · exact False.elim (forbidden_length (p := 7) (by decide) rough (by decide) (by decide) (by decide) h3)
  · exact False.elim (forbidden_length (p := 3) (by decide) rough (by decide) (by decide) (by decide) h3)
  · exact Or.inr rfl

/-- Least prime 5 with exponent exactly two. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → (∀ p : ℕ, p.Prime → p ∣ k → 5 < p) →
  σ 1 (31 * k) ≠ 50 * k

/-- Least prime 17 with exponent exactly two. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → (∀ p : ℕ, p.Prime → p ∣ k → 17 < p) →
  σ 1 (307 * k) ≠ 578 * k

/-- The remaining even exponents, after the small-prime geometric-sum sieve. -/
def H3 : Prop := ∀ q e k : ℕ, q ∈ ({5, 7, 11, 13, 17} : Set ℕ) → 4 ≤ e → Even e →
  0 < k → (3 ∣ e+1 → q = 5 ∨ q = 17) → (q = 11 → ¬5 ∣ e+1) →
  (∀ p : ℕ, p.Prime → p ∣ σ 1 (q^e) * k → q < p) →
  σ 1 (σ 1 (q^e) * k) ≠ 2 * q^e * k

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1.H2 := by
  intro h1 h2 h3 n hn ho hset
  obtain ⟨e, k, he, hev, hk, rough, heq⟩ := cofactor_witness hn ho rfl
  have hfilter := three_filter hset rough
  by_cases htwo : e = 2
  · subst e
    have hsmall := hfilter (by decide)
    have hrough : ∀ p : ℕ, p.Prime → p ∣ k → n.minFac < p := fun p hp hpk =>
      rough p hp (hpk.trans (dvd_mul_left k _))
    rcases hsmall with hq | hq
    · rw [hq] at hrough heq
      have hs : σ 1 (5 ^ 2) = 31 := by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide
      rw [hs] at heq
      exact h1 k hk hrough heq
    · rw [hq] at hrough heq
      have hs : σ 1 (17 ^ 2) = 307 := by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]; decide
      rw [hs] at heq
      exact h2 k hk hrough heq
  · have hlarge : 4 ≤ e := by obtain ⟨j,hj⟩ := hev; omega
    apply h3 n.minFac e k hset hlarge hev hk hfilter _ rough heq
    intro hq
    rw [hq] at rough
    exact forbidden_length (p := 5) (by decide) rough (by decide) (by decide) (by decide)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R2
