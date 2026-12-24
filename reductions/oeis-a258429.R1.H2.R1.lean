import OMAReductions.R_oeis_a258429_R1

/-!
# First-order divisor-product restriction for mixed bases

For a positive exponent k and a base b, the product giving the divisor count
of b^k is 1 + k times the total prime multiplicity of b modulo k^2.
Thus a fixed point of the divisor-count equation has b/k congruent to that
multiplicity modulo k. In the case k^2 divides b, the multiplicity is at
least k. A separate upper bound for the divisor product constrains both
branches in terms of the size of the prime support.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a258429_R1_H2_R1

open scoped BigOperators

/-- Total prime multiplicity of the base. -/
private def multiplicitySum (b : ℕ) : ℕ := ∑ p ∈ b.primeFactors, b.factorization p

private theorem product_mod (k : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) :
    (∏ p ∈ s, (k * e p + 1)) ≡ k * (∑ p ∈ s, e p) + 1 [MOD k * k] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      (k * e a + 1) * (∏ p ∈ s, (k * e p + 1))
          ≡ (k * e a + 1) * (k * (∑ p ∈ s, e p) + 1) [MOD k * k] :=
        ih.mul_left _
      _ = (k * k) * (e a * (∑ p ∈ s, e p)) +
          (k * (e a + ∑ p ∈ s, e p) + 1) := by ring
      _ ≡ k * (e a + ∑ p ∈ s, e p) + 1 [MOD k * k] := Nat.ModEq.modulus_mul_add

/-- Necessary congruence and size constraints for the mixed-base equation. -/
theorem constraints {b k : ℕ} (hb : b ≠ 0) (hk : 0 < k) (hkb : k ∣ b)
    (hdiv : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b)
    (hcard : (b ^ k).divisors.card = b + 1) :
    (b / k ≡ multiplicitySum b [MOD k]) ∧
      2 ^ multiplicitySum b < (k * multiplicitySum b + 1) ^ b.primeFactors.card ∧
      (k * k ∣ b → k ≤ multiplicitySum b ∧ 2 ^ k ≤ b) := by
  have hprod : b + 1 = ∏ p ∈ b.primeFactors, (k * b.factorization p + 1) := by
    have h := Nat.card_divisors (pow_ne_zero k hb)
    rw [Nat.primeFactors_pow b hk.ne', Nat.factorization_pow] at h
    simpa only [hcard, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using h
  have hm : b ≡ k * multiplicitySum b [MOD k * k] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [hprod]
    exact product_mod k b.primeFactors b.factorization
  obtain ⟨v, hv⟩ := hkb
  have hquot : b / k = v := by rw [hv, Nat.mul_div_cancel_left _ hk]
  have hmod : v ≡ multiplicitySum b [MOD k] := by
    have hh : k * v ≡ b [MOD k * k] := by rw [← hv]
    exact Nat.ModEq.mul_left_cancel' hk.ne' (hh.trans hm)
  have hbase : 2 ^ multiplicitySum b ≤ b := by
    calc
      2 ^ multiplicitySum b =
          ∏ p ∈ b.primeFactors, (2 : ℕ) ^ b.factorization p := by
        rw [Finset.prod_pow_eq_pow_sum, multiplicitySum]
      _ ≤ ∏ p ∈ b.primeFactors, p ^ b.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = b := (Nat.prod_primeFactors_pow_factorization hb).symm
  have hsize : b + 1 ≤ (k * multiplicitySum b + 1) ^ b.primeFactors.card := by
    rw [hprod, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have hle : b.factorization p ≤ multiplicitySum b := by
      unfold multiplicitySum
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k hle) 1
  refine ⟨by rw [hquot]; exact hmod, by omega, ?_⟩
  intro hkk
  obtain ⟨d, hd⟩ := hkk
  have hvd : v = k * d := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [← hv, hd]
    ring
  have hmk : k ∣ multiplicitySum b := by
    have hvzero : v ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr ⟨d, hvd⟩
    exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hvzero)
  obtain ⟨q, hq, _, hqd⟩ := hdiv
  have hpos : 0 < multiplicitySum b := by
    have hqle : b.factorization q ≤ multiplicitySum b := by
      unfold multiplicitySum
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hq.mem_primeFactors hqd hb)
    exact (hq.factorization_pos_of_dvd hb hqd).trans_le hqle
  have hle := Nat.le_of_dvd hpos hmk
  exact ⟨hle, (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans hbase⟩

/-- Remaining when the square of the exponent does not divide the base. -/
def H1 : Prop := ∃ J : ℕ, ∀ j b : ℕ,
    let e := ∑ p ∈ b.primeFactors, b.factorization p
    2 ^ j ∣ b →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b) →
    (b ^ (2 ^ j)).divisors.card = b + 1 → (b ^ (2 ^ j) + 1).Prime →
    ¬ (2 ^ j * 2 ^ j) ∣ b → (b / 2 ^ j ≡ e [MOD 2 ^ j]) →
    2 ^ e < (2 ^ j * e + 1) ^ b.primeFactors.card → j ≤ J

/-- Remaining when the square of the exponent divides the base. -/
def H2 : Prop := ∃ J : ℕ, ∀ j b : ℕ,
    let e := ∑ p ∈ b.primeFactors, b.factorization p
    2 ^ j ∣ b →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b) →
    (b ^ (2 ^ j)).divisors.card = b + 1 → (b ^ (2 ^ j) + 1).Prime →
    (2 ^ j * 2 ^ j) ∣ b → (b / 2 ^ j ≡ e [MOD 2 ^ j]) →
    2 ^ e < (2 ^ j * e + 1) ^ b.primeFactors.card →
    2 ^ j ≤ e → 2 ^ (2 ^ j) ≤ b → j ≤ J

theorem main : H1 → H2 → OMA.R_oeis_a258429_R1.H2 := by
  rintro ⟨J₁, h₁⟩ ⟨J₂, h₂⟩
  refine ⟨max J₁ J₂, ?_⟩
  intro j b hd ho hc hp
  have hk : 0 < (2 : ℕ) ^ j := by positivity
  have hb : b ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one (by simpa only [zero_pow hk.ne', zero_add] using hp)
  obtain ⟨hm, hs, ht⟩ := constraints hb hk hd ho hc
  by_cases hsq : (2 ^ j * 2 ^ j) ∣ b
  · obtain ⟨hl, hb'⟩ := ht hsq
    exact (h₂ j b hd ho hc hp hsq hm hs hl hb').trans (le_max_right _ _)
  · exact (h₁ j b hd ho hc hp hsq hm hs).trans (le_max_left _ _)

end OMA.R_oeis_a258429_R1_H2_R1
