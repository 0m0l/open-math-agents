import OMAReductions.R_oeis_a372030_R2

-- Reduction oeis-a372030.R2.H2.R1 of step oeis-a372030.R2.H2
-- Credit: @a458312

/-!
## It suffices to control the positive errors alone

H1 is an unconditional estimate for absolute deviations in terms of
positive deviations. It exploits injectivity and the rule for odd labels.
H2 is a finite calculation from the exact greedy rule.
H3 asks only about upward excursions of even terms above the line 98i/61.
No restriction on individual errors, or on errors below the line, is imposed.
-/

namespace OMA.R_oeis_a372030_R2_H2_R1
open OMA.S_oeis_a372030 Finset

def H1 : Prop :=
  ∀ n : ℕ, 502 ≤ n →
    let P (k : ℕ) := ∑ i ∈ Icc 1 k, max (0:ℤ) (61*a (2*i)-98*i)
    500*(∑ i ∈ Icc 1 n, |61*(a (2*i):ℤ)-98*i|) ≤ 1500*P n +
      1000*(P (n/3) + P (n/7) + P (n/15) + P (n/31) + P (n/63) +
        P (n/127) + P (n/255) + P (n/511) + P (n/1023)) +
      21*(n:ℤ)^2 - 70000*n + 12650000

def H2 : Prop :=
  ∀ n : ℕ, 249 ≤ n → n ≤ 1150 →
    100*(∑ i ∈ Icc 1 n, |61*(a (2*i):ℤ)-98*i|) ≤ 61*((↑(49*n/61:ℕ):ℤ)^2)

def H3 : Prop :=
  ∀ n : ℕ, 16*(∑ i ∈ Icc 1 n, max (0:ℤ) (61*a (2*i)-98*i)) ≤ (n:ℤ)*(n+976)

lemma subprefix_bound {P : ℕ → ℤ}
    (h : ∀ t : ℕ, 16*P t ≤ (t:ℤ)*(t+976)) (n k : ℕ) :
    16*(k:ℤ)^2*P (n/k) ≤ (n:ℤ)^2 + 976*k*n := by
  have h1 : (k:ℤ)*(↑(n/k:ℕ)) ≤ n := by exact_mod_cast Nat.mul_div_le n k
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
  have h4 := mul_le_mul_of_nonneg_left (h (n/k)) (sq_nonneg (k:ℤ))
  linarith only [h2,h3,h4]

set_option maxHeartbeats 1500000 in
lemma large_mean {P : ℕ → ℤ} {D : ℤ} {n : ℕ}
    (h : ∀ t : ℕ, 16*P t ≤ (t:ℤ)*(t+976))
    (hn : 1100 ≤ n)
    (hc : 500*D ≤ 1500*P n + 1000*(P (n/3) + P (n/7) + P (n/15) +
        P (n/31) + P (n/63) + P (n/127) +
        P (n/255) + P (n/511) + P (n/1023)) +
      21*(n:ℤ)^2 - 70000*n + 12650000) :
    100*D ≤ 61*((↑(49*n/61:ℕ):ℤ)^2) := by
  have h1 := subprefix_bound h n 3
  have h2 := subprefix_bound h n 7
  have h3 := subprefix_bound h n 15
  have h4 := subprefix_bound h n 31
  have h5 := subprefix_bound h n 63
  have h6 := subprefix_bound h n 127
  have h7 := subprefix_bound h n 255
  have h8 := subprefix_bound h n 511
  have h9 := subprefix_bound h n 1023
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h0 := h n
  have hsq := sq_nonneg (n:ℤ)
  have ht := Int.natCast_nonneg n
  have hu : 100*D ≤ 25*(n:ℤ)^2 + 12000*n + 2600000 := by
    linarith only [hc,ht,hsq,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have hl : 49*(n:ℤ)-60 ≤ 61*(↑(49*n/61:ℕ):ℤ) := by omega
  have hl' := pow_le_pow_left₀ (by omega) hl 2
  have hq : (1100:ℤ) ≤ n := by omega
  have hh := mul_le_mul_of_nonneg_left hq ht
  linarith only [hu,hl',hq,hh]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a372030_R2.H2 := by
  intro cost short h m hm
  let n := (61*m+48)/49
  have hn : 249 ≤ n := by unfold n; omega
  have hb : 100*(∑ i ∈ Icc 1 n, |61*(a (2*i):ℤ)-98*i|) ≤ 61*((↑(49*n/61:ℕ):ℤ)^2) := by
    by_cases hsmall : n ≤ 1150
    · exact short n hn hsmall
    · exact large_mean (P:=fun t => ∑ i ∈ Icc 1 t, max (0:ℤ) (61*a (2*i)-98*i))
        h (by omega : 1100 ≤ n) (cost n (by omega))
  rw [show 49*n/61 = m by unfold n; omega] at hb
  exact ⟨n,98,61,by decide,by decide,by decide,by unfold n; omega,hb⟩

end OMA.R_oeis_a372030_R2_H2_R1
