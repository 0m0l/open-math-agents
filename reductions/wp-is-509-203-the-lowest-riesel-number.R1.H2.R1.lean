import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1
import Mathlib

/-!
# Modular trace certificates for the remaining Riesel candidates
For N odd, if repeated squaring-minus-two from a trace P yields zero after
m steps modulo N, every prime q dividing N admits a quadratic root x of
X^2-PX+1 with exact order 2^(m+2). Frobenius interchanges its two roots or
fixes them, so this order divides q+1 or q-1. Hence q >= 2^(m+2)-1.
If N is smaller than the square of this bound, N is prime. This is the
sufficiency direction of a Lucas-Lehmer-Riesel style test, with arbitrary
initial trace and no Jacobi symbol hypothesis.

For the 41 unresolved k, n>=20 guarantees k+2<=2^n; the search can be
separated into k mod 3 classes (n must have odd parity for k=1 mod 3,
even parity for k=2 mod 3). None of the 41 is divisible by 3.
These are independent certificate-search subproblems, not primality
hypotheses. PrimeGrid's Riesel search still lists all 41 as unresolved.

An alleged proof by Robert Deloin that 31859 is Riesel is not valid:
the eight proposed congruences miss n=36 (and 279 more of 9240 residues).
-/

namespace OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1
open Polynomial

def H1 : Prop := ∀ k ∈ ({38473, 46663, 67117, 129007, 143047, 215443, 226153, 234343, 250027, 325123, 342847, 363343, 364903, 371893, 397027, 409753, 444637, 470173, 477583, 485557, 494743} : Finset ℕ), ∃ n : ℕ, 20 ≤ n ∧ Odd n ∧ 
    ∃ P : ZMod (k*2^n-1), ((fun t : ZMod (k*2^n-1) => t^2-2)^[n-2]) P = 0

def H2 : Prop := ∀ k ∈ ({23669, 31859, 74699, 81041, 121889, 161669, 206231, 245561, 315929, 319511, 324011, 327671, 336839, 344759, 362609, 365159, 368411, 384539, 386801, 474491} : Finset ℕ), ∃ n : ℕ, 20 ≤ n ∧ Even n ∧ 
    ∃ P : ZMod (k*2^n-1), ((fun t : ZMod (k*2^n-1) => t^2-2)^[n-2]) P = 0

theorem trace_iterate {F : Type} [Field F] {x : F} (hx : x ≠ 0) (m : ℕ) :
    ((fun t : F => t^2-2)^[m]) (x+x⁻¹) = x^(2^m) + (x⁻¹)^(2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ), pow_mul, pow_mul]
    have hm : x^(2^m) * (x⁻¹)^(2^m) = 1 := by rw [←mul_pow,mul_inv_cancel₀ hx,one_pow]
    linear_combination 2*hm

theorem map_trace_iterate {R F : Type} [Ring R] [Ring F] (φ : R →+* F) (s : R) (m : ℕ) :
    φ (((fun t : R => t^2-2)^[m]) s) = ((fun t : F => t^2-2)^[m]) (φ s) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply',map_sub,map_pow,map_ofNat,ih]

theorem prime_of_trace (N m : ℕ) (hN : 1<N) (ho : Odd N)
    (hsize : N < (2^(m+2)-1)^2)
    (P : ZMod N) (ht : ((fun t : ZMod N => t^2-2)^[m]) P = 0) :
    N.Prime := by
  by_contra hnon
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ N := Nat.minFac_dvd N
  have hq2 : q ≠ 2 := by
    intro h; rw [h] at hd
    exact ho.not_two_dvd_nat hd
  let : Fact q.Prime := ⟨hq⟩
  let F := AlgebraicClosure (ZMod q)
  let φ : ZMod N →+* F := (algebraMap (ZMod q) F).comp (ZMod.castHom hd (ZMod q))
  let a := φ P
  have haq : a^q = a := by
    dsimp [a,φ]
    rw [← map_pow, ZMod.pow_card]
  let f : F[X] := X^2-C a*X+1
  have hc : f.coeff 2 = 1 := by simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hf : f.degree ≠ 0 := by
    have hd := Polynomial.le_degree_of_ne_zero (show f.coeff 2 ≠ 0 by simp [hc])
    intro h
    rw [h] at hd
    norm_num at hd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f hf
  have hpoly : x^2-a*x+1=0 := by simpa [f,Polynomial.IsRoot] using hx
  have hx0 : x ≠ 0 := by
    intro h; simp [h] at hpoly
  have hsum : x+x⁻¹ = a := by
    apply (mul_right_cancel₀ hx0)
    calc
      (x+x⁻¹)*x = x^2+1 := by rw [add_mul,inv_mul_cancel₀ hx0]; ring
      _ = a*x := by linear_combination hpoly
  have hz : x^(2^m)+(x⁻¹)^(2^m)=0 := by
    rw [←trace_iterate hx0,hsum]
    change ((fun t : F => t^2-2)^[m]) (φ P) = 0
    rw [←map_trace_iterate φ P m,ht,map_zero]
  have hpow : x^(2^(m+1)) = -1 := by
    rw [pow_succ (2:ℕ),pow_mul]
    have hh := congrArg (fun y : F => y*x^(2^m)) hz
    have hmul : (x⁻¹)^(2^m)*x^(2^m)=1 := by rw [←mul_pow,inv_mul_cancel₀ hx0,one_pow]
    rw [add_mul,hmul,zero_mul,←pow_two] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hchar : (2 : F) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (CharP.cast_eq_zero_iff F q 2).mp (by exact_mod_cast h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hone : x^(2^(m+2))=1 := by
    rw [show m+2=(m+1)+1 by omega,pow_succ (2:ℕ),pow_mul,hpow]
    ring
  have hord : orderOf x = 2^(m+2) := by
    apply orderOf_eq_prime_pow (p := 2) (n := m+1)
    · rw [hpow]
      intro h
      apply hchar
      linear_combination -h
    · exact hone
  have hFrob : x^q + (x⁻¹)^q = a := by
    rw [←add_pow_char _ _ q,hsum,haq]
  have hxp : x^q = x ∨ x^q = x⁻¹ := by
    have hm : (x⁻¹)^q*x^q=1 := by rw [←mul_pow,inv_mul_cancel₀ hx0,one_pow]
    have hm' : x*x⁻¹=1 := mul_inv_cancel₀ hx0
    have hm2 := congrArg (fun y : F => y*x^q) hFrob
    rw [add_mul,hm,←pow_two] at hm2
    have hh : (x^q-x)*(x^q-x⁻¹)=0 := by
      linear_combination hm2 - (x^q)*hsum + hm'
    exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp sub_eq_zero.mp
  have hqgt : 1 < q := hq.one_lt
  have hbound : 2^(m+2)-1 ≤ q := by
    rcases hxp with h | h
    · have hxq : x^(q-1)=1 := by
        have he : x^(q-1)*x = 1*x := by
          rw [←pow_succ, Nat.sub_add_cancel hq.one_lt.le, one_mul, h]
        exact mul_right_cancel₀ hx0 he
      have hle := orderOf_le_of_pow_eq_one (by omega : 0<q-1) hxq
      rw [hord] at hle
      omega
    · have hxq : x^(q+1)=1 := by rw [pow_succ,h,inv_mul_cancel₀ hx0]
      have hle := orderOf_le_of_pow_eq_one (by omega : 0<q+1) hxq
      rw [hord] at hle
      omega
  have hmin : q^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnon
  have hsq : (2^(m+2)-1)^2 ≤ q^2 := Nat.pow_le_pow_left hbound 2
  omega

theorem candidate_certificate {k n : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 494743)
    (hn : 20 ≤ n) (P : ZMod (k*2^n-1))
    (hP : ((fun t : ZMod (k*2^n-1) => t^2-2)^[n-2]) P = 0) :
    (k*2^n-1).Prime := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2, by omega⟩
  subst n
  let z := 2^(m+2)
  have hz : 1048576 ≤ z := by
    change 2^20 ≤ 2^(m+2)
    exact Nat.pow_le_pow_right (by decide) hn
  have hzmul : z ≤ k*z := by
    simpa using Nat.mul_le_mul_right z hk
  have hN : 1 < k*z-1 := by omega
  have ho : Odd (k*z-1) := by
    have hd : k*z = k*2^(m+1) + k*2^(m+1) := by
      dsimp [z]
      rw [show m+2=(m+1)+1 by omega, pow_succ]
      ring
    exact ⟨k*2^(m+1)-1,by omega⟩
  have hsize : k*z-1 < (z-1)^2 := by
    have hm : k*z ≤ (z-2)*z := Nat.mul_le_mul_right z (by omega)
    have h₁ : z-1+1=z := by omega
    have h₂ : z-2+2=z := by omega
    calc
      k*z-1 ≤ k*z := Nat.sub_le _ _
      _ ≤ (z-2)*z := hm
      _ < (z-1)^2 := by nlinarith
  exact prime_of_trace _ m hN ho hsize P (by simpa using hP)

theorem main : H1 → H2 → OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H2 := by
  intro h1 h2 k hk
  have hb : ∀ k ∈ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ), 1 ≤ k ∧ k ≤ 494743 := by decide
  obtain ⟨hkl,hku⟩ := hb k hk
  have hpart : ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) = ({38473, 46663, 67117, 129007, 143047, 215443, 226153, 234343, 250027, 325123, 342847, 363343, 364903, 371893, 397027, 409753, 444637, 470173, 477583, 485557, 494743} : Finset ℕ) ∪ ({23669, 31859, 74699, 81041, 121889, 161669, 206231, 245561, 315929, 319511, 324011, 327671, 336839, 344759, 362609, 365159, 368411, 384539, 386801, 474491} : Finset ℕ) := by decide
  rw [hpart] at hk
  rcases Finset.mem_union.mp hk with hk | hk
  · obtain ⟨n,hn,_,P,hP⟩ := h1 k hk
    exact ⟨n,by omega,candidate_certificate hkl hku hn P hP⟩
  · obtain ⟨n,hn,_,P,hP⟩ := h2 k hk
    exact ⟨n,by omega,candidate_certificate hkl hku hn P hP⟩

end OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1
