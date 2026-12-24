import OMAReductions.R_oeis_a373443_R1_H2_R1

/-!
# A373443: small square divisors of the discriminant

Source: Somu and Tran, Journal of Integer Sequences 27 (2024), Table 1.
The singular class proof by AI agents by Baris Ari in R1.H2.R1.H2
uses the jump from 3 to 9. We generalize the jump to every odd b ≥ 3,
using CRT with 4k ≡ 1 mod b rather than assuming a nonsingular lift.
The practical multiplier and binary lift are from the parent reduction.

If b² divides 8n+1 and 2b⁴ ≤ n, choose the largest power of two u
with 2(ub)² ≤ n. Then b < 2u, so ub² is practical. A hexagonal
root modulo u and the linear congruence modulo b give k < ub.
Its discriminant is a multiple of b², so the positive remainder is
divisible by ub². Its quotient is small enough for practical closure.

This removes infinitely many classes without testing individual n.
The remaining discriminants are squarefree or have only large squared
prime factors.
-/

namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443Lift A373443LiftBase

private theorem scale (n c : ℕ) (hc : 0 < c) (hn : c ≤ n) :
    ∃ a : ℕ, c * (2^a)^2 ≤ n ∧ n < 4*c * (2^a)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4*c
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨a,hl,hu⟩ := ih (n/4) (by omega) (by omega)
    refine ⟨a+1,?_,?_⟩ <;> rw [pow_succ (2:ℕ) a,mul_pow,← mul_assoc] <;>
      omega

private theorem lift_square {b n k : ℕ} (hb : 3 ≤ b) (ho : Nat.Coprime 2 b)
    (hd : b^2 ∣ 8*n+1) (hk : 4*k ≡ 1 [MOD b]) :
    n ≡ k*(2*k-1) [MOD b^2] := by
  have hk0 : 1 ≤ k := by
    by_contra! h
    have e : k = 0 := by omega
    rw [e,mul_zero,Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1 < b)] at hk
    omega
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ 4*k by omega)).mp hk.symm
  have hsq : b^2 ∣ 8*(k*(2*k-1))+1 := by
    rw [show 8*(k*(2*k-1))+1 = (4*k-1)^2 by
      have := hex_add k
      have he : 4*k-1+1 = 4*k := by omega
      nlinarith [congrArg (fun x : ℕ => x^2) he]]
    exact pow_dvd_pow_of_dvd hdiv 2
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hsq).symm
  exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd (b^2) 8 = 1 from (ho.pow 3 2).symm)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he)

private theorem short_root (a b n : ℕ) (hb : 3 ≤ b) (ho : Nat.Coprime 2 b)
    (hd : b^2 ∣ 8*n+1) :
    ∃ k < 2^a*b, n ≡ k*(2*k-1) [MOD 2^a*b^2] := by
  obtain ⟨l,_,hl⟩ := iterate_lift n 1 ⟨0,by decide,Nat.modEq_one⟩ a
  rw [mul_one] at hl
  obtain ⟨v,hv⟩ := Nat.coprime_two_left.mp ho
  have h1 : 2*(v+1) ≡ 1 [MOD b] := by
    rw [show 2*(v+1) = b+1 by omega]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b+1)).mpr (by simp)).symm
  let z := Nat.chineseRemainder (ho.pow_left a) l ((v+1)^2)
  have hk : 4*z.val ≡ 1 [MOD b] := by
    have hz := (h1.pow 2)
    rw [mul_pow,one_pow] at hz
    exact (z.property.2.mul_left 4).trans hz
  exact ⟨z.val,Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by omega),
    (Nat.modEq_and_modEq_iff_modEq_mul (ho.pow a 2)).mp
      ⟨hl.trans (hex_congr z.property.1).symm,lift_square hb ho hd hk⟩⟩

private theorem square_scale (a b : ℕ) (hb : 3 ≤ b) (h : b ≤ 2*2^a) :
    IsPractical (2^a*b^2) := by
  have h2 : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num)]
    simpa using geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
  have h1 := pracMul (twoPrac a) (show 0 < b by omega) (by rw [h2,pow_succ']; omega)
  have hsum : 2^a*b ≤ ∑ d ∈ (2^a*b).divisors, d :=
    Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ h1.1.ne')
  rw [pow_two,← mul_assoc]
  exact pracMul h1 (by omega) (by have := Nat.le_mul_of_pos_left b (by positivity : 0 < 2^a); omega)

theorem small_square {b n : ℕ} (hb : 3 ≤ b) (ho : Nat.Coprime 2 b)
    (hd : b^2 ∣ 8*n+1) (hn : 2*b^4 ≤ n) : n ∉ S := by
  intro hs
  obtain ⟨a,hl,hu⟩ := scale n (2*b^2) (by positivity)
    (le_trans (by gcongr <;> omega) hn)
  have hbu : b ≤ 2*2^a := by
    apply Nat.mul_self_le_mul_self_iff.mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*b^2 by positivity)
    nlinarith
  obtain ⟨k,hk,hc⟩ := short_root a b n hb ho hd
  have hhex : k*(2*k-1) < n := by
    nlinarith [hex_add k,Nat.mul_self_lt_mul_self hk]
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hhex.le).mp hc.symm
  let m := 2^a*b^2
  change n - k*(2*k-1) = m*q at hq
  have hprac : IsPractical m := square_scale a b hb hbu
  have hqpos := Nat.pos_of_mul_pos_left (show 0 < m*q by omega)
  have hmm : n < m*m := by
    have hbb : 8 ≤ b^2 := by nlinarith
    have hbnd := Nat.mul_le_mul_left ((2^a)^2*b^2) hbb
    unfold m
    nlinarith
  have hqm : q < m := Nat.lt_of_mul_lt_mul_left ((show m*q ≤ n by omega).trans_lt hmm)
  have hsum : m ≤ ∑ d ∈ m.divisors, d := Finset.single_le_sum
    (f := id) (by simp) (m.mem_divisors_self hprac.1.ne')
  exact hs.2 ⟨m*q,k,pracMul hprac hqpos (by omega),by omega⟩

def H1 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    Squarefree (8*n+1) → n ≤ 1332329

def H2 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    (∀ p : ℕ, p.Prime → p^2 ∣ 8*n+1 → n < 2*p^4) →
    (∃ p r : ℕ, p.Prime ∧ 8*n+1 = p^2*r ∧ r < 16*p^2) → n ≤ 1332329

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1.H1 := by
  intro h1 h2 n hn hno
  by_cases hs : Squarefree (8*n+1)
  · exact h1 n hn hno hs
  have large : ∀ p : ℕ, p.Prime → p^2 ∣ 8*n+1 → n < 2*p^4 := by
    intro p hp hd
    have hne : p ≠ 2 := by
      intro h
      rw [h] at hd
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr hne.symm
    exact lt_of_not_ge fun h => small_square hp3 hcop hd h hn
  apply h2 n hn hno large
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  rw [← pow_two] at hd
  have h := large p hp hd
  obtain ⟨r,hr⟩ := hd
  refine ⟨p,r,hp,hr,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := p^2)
  nlinarith

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1
