import OMAReductions.R_oeis_a242170_R1

/-! Extract primitive prime support using the product of earlier coefficients.
Separate the finite coprime certificates from the large-index obstruction.
-/

/- Primitive support is determined by a prefix product, without factoring it. -/

namespace TrinomialPrefix

open Finset
open OMA.S_oeis_a242170

private def earlierProduct (n : ℕ) : ℕ := ∏ k ∈ range n, centralTrinomial k

theorem positive (n : ℕ) : 0 < centralTrinomial n := by
  unfold centralTrinomial
  have h : (0:ℕ) ∈ range (n/2+1) := by simp
  have h₀ := single_le_sum (f := fun k => n.choose (2*k)*(2*k).choose k)
    (fun _ _ => Nat.zero_le _) h
  simp at h₀
  omega

theorem prefix_positive (n : ℕ) : 0 < earlierProduct n :=
  prod_pos fun k _ => positive k

theorem prime_dvd_prefix {p n : ℕ} (hp : p.Prime) :
    p ∣ earlierProduct n ↔ ∃ k, 0 < k ∧ k < n ∧ p ∣ centralTrinomial k := by
  unfold earlierProduct
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨k,hk,hpdiv⟩
    have hklt := mem_range.mp hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [centralTrinomial,hp.not_dvd_one] at hpdiv
    · exact ⟨k,hkpos,hklt,hpdiv⟩
  · rintro ⟨k,_,hk,hd⟩
    exact ⟨k,mem_range.mpr hk,hd⟩

/-- A coprime divisor certifies a primitive prime without identifying it. -/
theorem of_coprime_divisor {n c : ℕ} (hc : 1 < c) (hd : c ∣ centralTrinomial n)
    (hco : c.Coprime (earlierProduct n)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hc)
  have hnp := (hp.coprime_iff_not_dvd).mp (hco.of_dvd_left hpd)
  refine ⟨p,hp,hpd.trans hd,fun k hk hkn h => ?_⟩
  exact hnp ((prime_dvd_prefix hp).2 ⟨k,hk,hkn,h⟩)

/-- Removing a common gcd cannot remove a prime missing from the old product. -/
theorem survives_removal {t prev p : ℕ} (hp : p.Prime) (ht : p ∣ t) (hprev : ¬p ∣ prev) :
    p ∣ t/t.gcd prev := by
  have he : (t/t.gcd prev)*(t.gcd prev)=t := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [← he] at ht
  exact (hp.dvd_mul.mp ht).resolve_right (fun h => hprev (h.trans (Nat.gcd_dvd_right _ _)))

/-- The existence of a primitive prime is equivalent to a strictly smaller
gcd with the saturated prefix product. -/
theorem primitive_iff_not_dvd (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k) ↔
      ¬ centralTrinomial n ∣ (earlierProduct n)^(centralTrinomial n) := by
  constructor
  · rintro ⟨p,hp,hd,hnew⟩ hbad
    obtain ⟨k,hk,hkn,hkdiv⟩ := (prime_dvd_prefix hp).mp (hp.dvd_of_dvd_pow (hd.trans hbad))
    exact hnew k hk hkn hkdiv
  · intro h
    by_contra! hnone
    apply h
    let t := centralTrinomial n
    have ht : t ≠ 0 := (positive n).ne'
    have hP : earlierProduct n ≠ 0 := (prefix_positive n).ne'
    apply (Nat.factorization_le_iff_dvd ht (pow_ne_zero _ hP)).mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hz : t.factorization p=0
    · rw [hz]
      exact Nat.zero_le _
    have hmem : p ∈ t.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact hz
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hmem
    obtain ⟨k,hk,hkn,hpd'⟩ := hnone p hp hpd
    have hdiv := (prime_dvd_prefix hp).2 ⟨k,hk,hkn,hpd'⟩
    have hfp : 1 ≤ (earlierProduct n).factorization p := by
      have h := (Nat.factorization_le_iff_dvd hp.ne_zero hP).mpr hdiv p
      simpa [hp.factorization_self] using h
    have hc := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) ((hp.pow_dvd_iff_le_factorization ht).2 le_rfl)
    have hl := (Nat.lt_two_pow_self (n := t.factorization p)).le.trans
      (Nat.pow_le_pow_left hp.two_le _)
    exact (hl.trans hc).trans (by simpa using Nat.mul_le_mul_left t hfp)


end TrinomialPrefix

/- Remove the prime-identification requirement by using prefix products. -/

namespace OMA.R_oeis_a242170_R1_H2_R1

open OMA.S_oeis_a242170 TrinomialPrefix

/-- The finite range can be checked with nontrivial coprime divisors. -/
def H1 : Prop := ∀ n : ℕ, 100<n → n≤50000 →
  ∃ c : ℕ, 1<c ∧ c ∣ centralTrinomial n ∧ c.Coprime (earlierProduct n)

/-- On larger indices the previous product must miss some part of the
current coefficient even after its prime exponents are saturated. -/
def H2 : Prop := ∀ n : ℕ, 50000<n →
  ¬ centralTrinomial n ∣ (earlierProduct n)^(centralTrinomial n)

theorem main : H1 → H2 → OMA.R_oeis_a242170_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hsmall : n≤50000
  · obtain ⟨c,hc,hd,hco⟩ := h₁ n hn hsmall
    exact of_coprime_divisor hc hd hco
  exact (primitive_iff_not_dvd n).2 (h₂ n (by omega))


end OMA.R_oeis_a242170_R1_H2_R1
