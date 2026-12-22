import OMAReductions.R_oeis_a093811_R2

/-!
The parent uses a single exponent 50 to establish a large finite cutoff.
A digit moment of 459 can instead be paired with twenty divisor-count
moments of 23. The resulting power of n is 20 + 438 = 458.

The local divisor-count argument is the specialization at 23 of the argument
in the merged parent reduction (following Radcliffe's argument in A093811).
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a093811_R2_H1_R1

open Finset OMA.S_oeis_a093811

private def divisorConstant : ℕ := ((23 : ℕ)^23)^(2^23)

private theorem divisor23 (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 23 ≤ divisorConstant * n := by
  let h : ℕ := 23
  let D := h^h
  let S := n.primeFactors
  have hh : 0 < h := by decide
  have hlocal (p : ℕ) (hp : p ∈ S) (e : ℕ) :
      (e+1)^h ≤ (if p < 2^h then D else 1)*p^e := by
    by_cases hsmall : p < 2^h
    · rw [if_pos hsmall]
      have hpart : e+1 ≤ h*(e/h+1) := by
        have hu := Nat.mod_lt e hh
        have hd := Nat.mod_add_div e h
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlin := hpart.trans (Nat.mul_le_mul_left h (e/h).lt_two_pow_self)
      calc
        (e+1)^h ≤ (h*2^(e/h))^h := Nat.pow_le_pow_left hlin h
        _ = D*2^(e/h*h) := by rw [mul_pow, pow_mul]
        _ ≤ D*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
    · rw [if_neg hsmall, one_mul]
      calc
        (e+1)^h ≤ (2^e)^h := Nat.pow_le_pow_left e.lt_two_pow_self h
        _ = (2^h)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have hcard : (S.filter (· < 2^h)).card ≤ 2^h := by
    apply (card_le_card (t := range (2^h)) ?_).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  change n.divisors.card ^ h ≤ D^(2^h)*n
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (if p < 2^h then D else 1)*p^(n.factorization p) :=
      prod_le_prod' fun p hp => hlocal p hp _
    _ = (∏ p ∈ S, if p < 2^h then D else 1)*n := by
      rw [prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ ≤ _ := by
      rw [← Finset.prod_filter, Finset.prod_const]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (pow_pos hh _) hcard)

private theorem mulFour (a b c d : ℕ) : (a*b)*(c*d) = (a*c)*(b*d) := by
  ac_rfl

private theorem powerFromDivCount (C : ℕ) (divCount : ∀ n : ℕ, 0 < n →
    n.divisors.card^23 ≤ C*n) (n : ℕ) (hn : 0 < n) :
    (digitProductSum n)^459 ≤ (C^20*10^438)*n^458 := by
  let L := (Nat.digits 10 n).length
  have hsum : digitProductSum n ≤ n.divisors.card*9^L := by
    unfold digitProductSum
    apply Finset.sum_le_card_nsmul
    intro d hd
    calc
      _ ≤ 9^(Nat.digits 10 d).length :=
        List.prod_le_pow_card _ _ fun a ha =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) ha)
      _ ≤ 9^L := Nat.pow_le_pow_right (by decide)
        (Nat.le_length_digits_le _ _ _ (Nat.divisor_le hd))
  have hc : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩
  have hdiv : n.divisors.card^459 ≤ C^20*n^20 := by
    calc
      _ ≤ n.divisors.card^(23*20) := Nat.pow_le_pow_right hc (by decide)
      _ = (n.divisors.card^23)^20 := pow_mul _ _ _
      _ ≤ (C*n)^20 := Nat.pow_le_pow_left (divCount n hn) _
      _ = _ := mul_pow _ _ _
  have hd : (9^L)^459 ≤ (10*n)^438 := by
    calc
      _ = (9^459)^L := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (10^438)^L := Nat.pow_le_pow_left (by decide +kernel : (9 : ℕ)^459 ≤ 10^438) _
      _ = (10^L)^438 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.base_pow_length_digits_le 10 n (by decide) hn.ne') _
  calc
    _ ≤ (n.divisors.card*9^L)^459 := Nat.pow_le_pow_left hsum _
    _ ≤ (C^20*n^20)*(10*n)^438 := by rw [mul_pow]; exact Nat.mul_le_mul hdiv hd
    _ = (C^20*10^438)*n^458 := by
      rw [mul_pow, show n^458 = n^20*n^438 from pow_add n 20 438]
      exact mulFour _ _ _ _

set_option maxRecDepth 4096 in
private theorem strictFromPower {K n : ℕ} (hb : (digitProductSum n)^459 ≤ K*n^458)
    (hn : K < n) : digitProductSum n < n := by
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  by_contra! hge
  have hle : n^459 ≤ (digitProductSum n)^459 := Nat.pow_le_pow_left hge 459
  have hlt : (digitProductSum n)^459 < n^459 := calc
    _ ≤ K*n^458 := hb
    _ < n*n^458 := Nat.mul_lt_mul_of_pos_right hn (pow_pos hnpos 458)
    _ = n^459 := (pow_succ' n 458).symm
  exact (Nat.not_lt_of_ge hle) hlt

private theorem strictFromDivCount (C : ℕ)
    (divCount : ∀ n : ℕ, 0 < n → n.divisors.card^23 ≤ C*n)
    (n : ℕ) (hn : C^20 * 10^438 < n) : digitProductSum n < n :=
  strictFromPower (powerFromDivCount C divCount n (Nat.zero_lt_of_lt hn)) hn

/-- The original lower part of the remaining finite interval. -/
def H1 : Prop := ∀ n : ℕ, 798 < n → n < 1000000 → digitProductSum n < n

/-- Only indices at or below the new cutoff still require a check. -/
def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n → n ≤ divisorConstant^20 * 10^438 → digitProductSum n < n

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2.H1 := by
  intro small middle n hn _
  by_cases hc : divisorConstant^20 * 10^438 < n
  · exact strictFromDivCount divisorConstant divisor23 n hc
  by_cases h : n < 1000000
  · exact small n hn h
  · exact middle n (le_of_not_gt h) (le_of_not_gt hc)

end OMA.R_oeis_a093811_R2_H1_R1

