import OMAReductions.R_oeis_a329107_R1

/-!
# Reduction of A329107 integrality to prime indices and lifting

It suffices to prove the divisibility at primes at least seven and to lift a known
prime-power divisor at a fixed index. The prime-index check controls every first
prime factor at every multiple by a single-digit Lucas identity for the two
central trinomial factors and a factorization into complete blocks. At five, the
normalization removes a power of five, so a separate argument proves cancellation
of each block of five terms directly in the residue field. A central-binomial
transfer modulo 25 then proves that every block of 25 terms also vanishes
modulo 25. A third-order central-binomial transfer proves separate constant and five-times-linear
block cancellations modulo125, hence every integral affine weight whose slope
is divisible by five. An integral bivariate coefficient representation proves
the normalized Lucas identity at every prime, including five.
-/

/-! Unconditional first-factor-of-five divisibility for the normalized Sun sum.
Lucas congruences use Gareth Ma’s mathlib formalization of classical Lucas.
The five-adic expansion is adapted from @perturbedmuffin’s accepted R1.
OpenAI Codex and @follperson proved the normalized residues, the central-binomial
transfers modulo 25 and 125 and the cancellation of the weighted blocks. -/



/-! Single-digit applications of Lucas's classical binomial congruence at five.
The general Lucas theorem used below is mathlib's proof by Gareth Ma. -/
namespace SunFive

theorem choose_digit (a b r s : ℕ) (hr : r < 5) (hs : s < 5) :
    (5*a+r).choose (5*b+s) ≡ a.choose b * r.choose s [MOD 5] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 5*a+r) (k := 5*b+s) (p := 5)
  have hma : (5*a+r)%5 = r := by omega
  have hmb : (5*b+s)%5 = s := by omega
  have hda : (5*a+r)/5 = a := by omega
  have hdb : (5*b+s)/5 = b := by omega
  rw [hma,hmb,hda,hdb] at h
  simpa only [Nat.mul_comm] using h


theorem choose_digit_cast (a b r s : ℕ) (hr : r < 5) (hs : s < 5) :
    ((5*a+r).choose (5*b+s) : ZMod 5) = (a.choose b : ZMod 5) * (r.choose s : ZMod 5) := by
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_digit a b r s hr hs)

theorem central_zero (t : ℕ) :
    (10*t).choose (5*t) ≡ (2*t).choose t [MOD 5] := by
  have hm : 5*(2*t)=10*t := by omega
  simpa only [hm, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one] using
    choose_digit (2*t) t 0 0 (by decide) (by decide)

theorem central_two (t : ℕ) :
    (10*t+4).choose (5*t+2) ≡ (2*t).choose t [MOD 5] := by
  have h := choose_digit (2*t) t 4 2 (by decide) (by decide)
  have h6 : 6 ≡ 1 [MOD 5] := by decide
  have hh : (2*t).choose t * 6 ≡ (2*t).choose t [MOD 5] := by
    simpa using (Nat.ModEq.refl ((2*t).choose t)).mul h6
  have h' : (10*t+4).choose (5*t+2) ≡ (2*t).choose t * 6 [MOD 5] := by
    have hm : 5*(2*t)=10*t := by omega
    norm_num only [hm, Nat.choose] at h
    exact h
  exact h'.trans hh

theorem central_four (t : ℕ) :
    (10*t+8).choose (5*t+4) ≡ 0 [MOD 5] := by
  have h := choose_digit (2*t+1) t 3 4 (by decide) (by decide)
  have heq : 5*(2*t+1)+3 = 10*t+8 := by omega
  simpa only [heq, Nat.choose_eq_zero_of_lt (by decide : 3<4), Nat.mul_zero] using h

theorem half_two (t : ℕ) (ht : Even t) :
    (5*t+2).choose ((5*t+2)/2) ≡ 2 * (5*t).choose ((5*t)/2) [MOD 5] := by
  obtain ⟨u, hu⟩ := ht
  have htop : 5*t+2 = 5*(2*u)+2 := by omega
  have hhalf : (5*t+2)/2 = 5*u+1 := by omega
  have htop0 : 5*t = 10*u := by omega
  have hhalf0 : (5*t)/2 = 5*u := by omega
  rw [hhalf, hhalf0, htop, htop0]
  have h := choose_digit (2*u) u 2 1 (by decide) (by decide)
  have h0 := central_zero u
  have h' : (5*(2*u)+2).choose (5*u+1) ≡ 2*(2*u).choose u [MOD 5] := by
    simpa [Nat.mul_comm] using h
  exact h'.trans ((Nat.ModEq.refl 2).mul h0.symm)

end SunFive


/- The coefficient expansion is adapted from @perturbedmuffin's registered
A329107.R1 proof of five_pow_dvd_T. Here its unique term of least possible
five-adic order also identifies the normalized residue. -/
namespace SunFive
open Polynomial Finset OMA.S_oeis_a329107

private theorem expansion_term (k i : ℕ) :
    (X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X]) =
      X^(2*i)*(C ((5:ℤ)^(k-i))*((X-1)^(k-i)*((k.choose i : ℕ):ℤ[X]))) := by
  rw [mul_pow,C_pow]
  ring

/-- After dividing T_(2l) by 5^l, the residue is the central binomial term. -/
theorem even_remainder (l : ℕ) :
    (5:ℤ)^(l+1) ∣ T (2*l) 5 (-5)-5^l*(-1)^l*((2*l).choose l : ℤ) := by
  classical
  let g (i : ℕ) : ℤ :=
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(2*l-i)*(((2*l).choose i : ℕ):ℤ[X])).coeff (2*l)
  have hexpand : T (2*l) 5 (-5)=∑ i ∈ range (2*l+1), g i := by
    unfold T
    rw [show (X^2+C (5:ℤ)*X+C (-5))=X^2+C 5*(X-1) by rw [map_neg]; ring,
      add_pow,finsetSum_coeff]
  have hgl : g l=5^l*(-1)^l*((2*l).choose l : ℤ) := by
    dsimp [g]
    rw [expansion_term]
    simp [show 2*l-l=l by omega,coeff_X_pow_mul',coeff_zero_eq_eval_zero]
    ring
  have heq : T (2*l) 5 (-5)-5^l*(-1)^l*((2*l).choose l : ℤ) =
      ∑ i ∈ range (2*l+1), (g i-if i=l then 5^l*(-1)^l*((2*l).choose l : ℤ) else 0) := by
    rw [sum_sub_distrib,hexpand]
    simp [show l<2*l+1 by omega]
  rw [heq]
  apply Finset.dvd_sum
  intro i _
  by_cases he : i=l
  · rw [if_pos he,he,hgl,sub_self]
    exact dvd_zero _
  · rw [if_neg he,sub_zero]
    dsimp [g]
    rw [expansion_term,coeff_X_pow_mul',coeff_C_mul]
    split_ifs with hi
    · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
    · exact dvd_zero _

/-- The odd normalized square retains an extra factor of five. -/
theorem normalized_odd (l : ℕ) :
    ((T (2*l+1) 5 (-5)^2 / (5:ℤ)^(2*l+1) : ℤ):ZMod 5)=0 := by
  have hh := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*l+1)
  rw [show (2*l+1)-(2*l+1)/2=l+1 by omega] at hh
  obtain ⟨q,hq⟩ := hh
  have ht : T (2*l+1) 5 (-5)^2 = (5:ℤ)^(2*l+1)*(5*q^2) := by
    rw [hq,mul_pow,← pow_mul,show (l+1)*2=(2*l+1)+1 by omega,pow_succ]
    ring
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  push_cast
  rw [show (5:ZMod 5)=0 by decide,zero_mul]

/-- The even normalized square is a central binomial square modulo five. -/
theorem normalized_even (l : ℕ) :
    ((T (2*l) 5 (-5)^2 / (5:ℤ)^(2*l) : ℤ):ZMod 5)=((2*l).choose l : ZMod 5)^2 := by
  obtain ⟨q,hq⟩ := even_remainder l
  have he : T (2*l) 5 (-5)=(5:ℤ)^l*((-1)^l*((2*l).choose l : ℤ)+5*q) := by
    rw [pow_succ] at hq
    linear_combination hq
  have ht : T (2*l) 5 (-5)^2=(5:ℤ)^(2*l)*((-1)^l*((2*l).choose l : ℤ)+5*q)^2 := by
    rw [he,mul_pow,← pow_mul,Nat.mul_comm l 2]
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  push_cast
  have hs : ((-1:ZMod 5)^l)^2=1 := by
    rw [← pow_mul,Nat.mul_comm l 2,pow_mul]
    norm_num
  rw [show (5:ZMod 5)=0 by decide,zero_mul,add_zero,mul_pow,hs,one_mul]

end SunFive


/-! The first generalized trinomial factor in characteristic five. -/
open Polynomial OMA.S_oeis_a329107
namespace SunFive

theorem signed_first (k : ℕ) :
    (((-1 : ℤ)^k * T k 8 1 : ℤ) : ZMod 5) = ((2*k).choose k : ZMod 5) := by
  have hquad : (X ^ 2 + C (8 : ZMod 5) * X + C 1 : (ZMod 5)[X]) =
      (X + C (-1)) ^ 2 := by
    have h8 : (8 : ZMod 5) = -2 := by decide
    rw [h8]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hcoeff : ((T k 8 1 : ℤ) : ZMod 5) =
      (-1) ^ k * ((2*k).choose k : ZMod 5) := by
    let f : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
    change f (((X^2+C 8*X+C 1 : ℤ[X])^k).coeff k) = _
    rw [← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, map_X, map_C]
    change ((X^2 + C (8 : ZMod 5)*X + C 1 : (ZMod 5)[X])^k).coeff k = _
    rw [hquad, ← pow_mul, coeff_X_add_C_pow, show 2*k-k=k by omega]
  push_cast
  rw [hcoeff, ← mul_assoc, ← mul_pow]
  norm_num
end SunFive


namespace SunFive
open OMA.S_oeis_a329107

section
variable (u : ℕ → ZMod 5)
variable (hu : ∀ k, u k = (((-1:ℤ)^k*T k 8 1*(T k 5 (-5)^2/5^k):ℤ):ZMod 5))
include hu

theorem u_eq (k : ℕ) : u k = ((2*k).choose k : ZMod 5)*
    ((T k 5 (-5)^2/(5:ℤ)^k : ℤ):ZMod 5) := by
  rw [hu,Int.cast_mul,signed_first]

theorem u_odd (k : ℕ) (hk : Odd k) : u k=0 := by
  obtain ⟨l,hl⟩ := hk
  have he : k=2*l+1 := by omega
  rw [u_eq u hu,he,normalized_odd,mul_zero]

theorem u_even (k : ℕ) (hk : Even k) :
    u k = ((2*k).choose k : ZMod 5)*(k.choose (k/2) : ZMod 5)^2 := by
  have he : 2*(k/2)=k := by have hh := Nat.even_iff.mp hk; omega
  have hh := normalized_even (k/2)
  rw [he] at hh
  rw [u_eq u hu,hh]

theorem block_one (t : ℕ) : u (5*t+1)=0 := by
  rcases Nat.even_or_odd t with ht|ht
  · apply u_odd u hu
    apply Nat.odd_iff.mpr
    have hh := Nat.even_iff.mp ht
    omega
  · obtain ⟨a,ha⟩ := ht
    have hk : Even (5*t+1) := Nat.even_iff.mpr (by omega)
    have htop : 5*t+1=5*(2*a+1)+1 := by omega
    have hbot : (5*t+1)/2=5*a+3 := by omega
    have hc : ((5*t+1).choose ((5*t+1)/2) : ZMod 5)=0 := by
      rw [hbot,htop]
      have hh := choose_digit_cast (2*a+1) a 1 3 (by decide) (by decide)
      simpa only [Nat.choose_eq_zero_of_lt (by decide : 1<3),Nat.cast_zero,mul_zero] using hh
    rw [u_even u hu _ hk,hc,zero_pow (by decide : 2≠0),mul_zero]

theorem block_three (t : ℕ) : u (5*t+3)=0 := by
  have hc : ((2*(5*t+3)).choose (5*t+3) : ZMod 5)=0 := by
    have he : 2*(5*t+3)=5*(2*t+1)+1 := by omega
    rw [he]
    have hh := choose_digit_cast (2*t+1) t 1 3 (by decide) (by decide)
    simpa only [Nat.choose_eq_zero_of_lt (by decide : 1<3),Nat.cast_zero,mul_zero] using hh
  rw [u_eq u hu,hc,zero_mul]

theorem block_four (t : ℕ) : u (5*t+4)=0 := by
  have hc : ((2*(5*t+4)).choose (5*t+4) : ZMod 5)=0 := by
    have he : 2*(5*t+4)=10*t+8 := by omega
    rw [he]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_four t)
  rw [u_eq u hu,hc,zero_mul]

theorem block_pair (t : ℕ) : u (5*t)+u (5*t+2)=0 := by
  rcases Nat.even_or_odd t with ht|ht
  · have h0 : Even (5*t) := ht.mul_left 5
    have h2 : Even (5*t+2) := Nat.even_iff.mpr (by have hh := Nat.even_iff.mp ht; omega)
    have hc0 : ((2*(5*t)).choose (5*t) : ZMod 5)=((2*t).choose t : ZMod 5) := by
      have he : 2*(5*t)=10*t := by omega
      rw [he]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_zero t)
    have hc2 : ((2*(5*t+2)).choose (5*t+2) : ZMod 5)=((2*t).choose t : ZMod 5) := by
      have he : 2*(5*t+2)=10*t+4 := by omega
      rw [he]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_two t)
    have hh : ((5*t+2).choose ((5*t+2)/2) : ZMod 5)=
        2*((5*t).choose ((5*t)/2) : ZMod 5) := by
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (half_two t ht)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
    rw [u_even u hu _ h0,u_even u hu _ h2,hc0,hc2,hh]
    calc
      _ = (1+(2:ZMod 5)^2)*
          (((2*t).choose t : ZMod 5)*((5*t).choose ((5*t)/2) : ZMod 5)^2) := by ring
      _ = 0 := by rw [show 1+(2:ZMod 5)^2=0 by decide,zero_mul]
  · have h0 : Odd (5*t) := (by decide : Odd 5).mul ht
    have h2 : Odd (5*t+2) := Nat.odd_iff.mpr (by have hh := Nat.odd_iff.mp ht; omega)
    rw [u_odd u hu _ h0,u_odd u hu _ h2,add_zero]

theorem block_sum (t : ℕ) : ∑ i ∈ Finset.range 5, u (5*t+i)=0 := by
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,zero_add,
    block_one u hu,block_three u hu,block_four u hu,add_zero] using block_pair u hu t

end
end SunFive


/-! Passing a complete-block congruence to the integer numerator. -/
open Finset OMA.S_oeis_a329107
namespace SunFive

theorem sum_blocks {R : Type*} [AddCommMonoid R] (u : ℕ → R)
    (h : ∀ t, ∑ i ∈ range 5, u (5*t+i) = 0) (t : ℕ) :
    ∑ k ∈ range (5*t), u k = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, h, zero_add]

theorem five_dvd_from_blocks (u : ℕ → ZMod 5)
    (hu : ∀ k, u k = (((-1 : ℤ)^k * T k 8 1 * (T k 5 (-5)^2/5^k) : ℤ) : ZMod 5))
    (h : ∀ t, ∑ i ∈ range 5, u (5*t+i) = 0) (n : ℕ) (hn : 5 ∣ n) :
    (5 : ℤ) ∣ (∑ k ∈ range n, (840 * (k : ℤ) + 197) * (-1 : ℤ)^k * 486^(n-1-k) * T k 8 1 * (T k 5 (-5)^2 / 5^k)) := by
  rcases hn with ⟨t, rfl⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range (5*t), (2 : ZMod 5) * u k := by
      apply sum_congr rfl
      intro k _
      rw [hu]
      push_cast
      have h840 : (840 : ZMod 5) = 0 := by decide
      have h197 : (197 : ZMod 5) = 2 := by decide
      have h486 : (486 : ZMod 5) = 1 := by decide
      rw [h840, h197, h486]
      simp only [zero_mul, zero_add, one_pow, mul_one]
      ring
    _ = 0 := by rw [← mul_sum, sum_blocks u h t, mul_zero]

theorem five_dvd_normalized (n : ℕ) (hn : 5 ∣ n) :
    (5 : ℤ) ∣ (∑ k ∈ range n, (840 * (k : ℤ) + 197) * (-1 : ℤ)^k * 486^(n-1-k) * T k 8 1 * (T k 5 (-5)^2 / 5^k)) := by
  let u : ℕ → ZMod 5 := fun k => (((-1:ℤ)^k*T k 8 1*(T k 5 (-5)^2/5^k):ℤ):ZMod 5)
  exact five_dvd_from_blocks u (fun _ => rfl) (block_sum u (fun _ => rfl)) n hn

end SunFive

open Polynomial
namespace SunTrinomial

lemma coeff_expansion_mul {R : Type*} [CommSemiring R] (p a r : ℕ)
    (hp : 0 < p) (hr : r < p) (f g : R[X]) (hg : g.natDegree ≤ 2*r) :
    (expand R p f * g).coeff (p*a+r) = f.coeff a * g.coeff r := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (p*a,r)]
  · rw [coeff_expand_mul' hp]
  · rintro ⟨i,j⟩ hij hne
    have heq : i+j = p*a+r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_expand hp]
    split_ifs with hdvd
    · by_cases hj : g.coeff j = 0
      · simp [hj]
      have hjbound : j ≤ 2*r := (le_natDegree_of_ne_zero hj).trans hg
      have hjmod : j%p = r := by
        have h := congrArg (fun n : ℕ => n%p) heq
        simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hr] using h
      have hjr : j=r := by
        by_cases hjp : j < p
        · simpa [Nat.mod_eq_of_lt hjp] using hjmod
        · have hge : p ≤ j := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : j-p<p)] at hjmod
          omega
      apply (hne ?_).elim
      exact Prod.ext (by omega) hjr
    · simp
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- Generalized central trinomial coefficients satisfy single-digit Lucas congruences. -/
theorem digit_lucas (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p)
    (b c : ZMod p) :
    ((X^2+C b*X+C c : (ZMod p)[X])^(p*a+r)).coeff (p*a+r) =
      ((X^2+C b*X+C c : (ZMod p)[X])^a).coeff a *
      ((X^2+C b*X+C c : (ZMod p)[X])^r).coeff r := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^2+C b*X+C c
  have hfrob (f : (ZMod p)[X]) : expand (ZMod p) p f = f^p := by
    rw [← map_frobenius_expand p f]
    ext i
    simp
  have hF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hFr : (F^r).natDegree ≤ 2*r := by
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left r hF).trans_eq (Nat.mul_comm r 2))
  change (F^(p*a+r)).coeff (p*a+r) = (F^a).coeff a * (F^r).coeff r
  rw [pow_add, Nat.mul_comm p a, pow_mul, ← hfrob]
  simpa only [Nat.mul_comm a p] using coeff_expansion_mul p a r hp.pos hr (F^a) (F^r) hFr

/-- Integer-coefficient version of the digit congruence, expressed in the residue field. -/
theorem digit_lucas_int (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p)
    (b c : ℤ) :
    ((((X^2+C b*X+C c : ℤ[X])^(p*a+r)).coeff (p*a+r) : ℤ) : ZMod p) =
      ((((X^2+C b*X+C c : ℤ[X])^a).coeff a : ℤ) : ZMod p) *
      ((((X^2+C b*X+C c : ℤ[X])^r).coeff r : ℤ) : ZMod p) := by
  have hcast (k i : ℕ) :
      ((((X^2+C b*X+C c : ℤ[X])^k).coeff i : ℤ) : ZMod p) =
        ((X^2+C (b : ZMod p)*X+C (c : ZMod p))^k).coeff i := by
    change (Int.castRingHom (ZMod p)) (((X^2+C b*X+C c : ℤ[X])^k).coeff i) = _
    rw [← coeff_map]
    simp
  rw [hcast, hcast, hcast]
  exact digit_lucas p hp a r hr (b : ZMod p) (c : ZMod p)

end SunTrinomial

namespace SunTrinomial
open OMA.S_oeis_a329107

 theorem T_digit (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) (b c : ℤ) :
    (T (p*a+r) b c : ZMod p) = (T a b c : ZMod p) * (T r b c : ZMod p) :=
  digit_lucas_int p hp a r hr b c

/-- Sun's signed product inherits the digit multiplicativity of its trinomial factors. -/
theorem summand_digit (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) :
    (-1 : ZMod p)^(p*a+r) * (T (p*a+r) 8 1 : ZMod p) *
        (T (p*a+r) 5 (-5) : ZMod p)^2 =
      ((-1 : ZMod p)^a * (T a 8 1 : ZMod p) * (T a 5 (-5) : ZMod p)^2) *
      ((-1 : ZMod p)^r * (T r 8 1 : ZMod p) * (T r 5 (-5) : ZMod p)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : (-1 : ZMod p)^(p*a+r) = (-1 : ZMod p)^a * (-1 : ZMod p)^r := by
    rw [pow_add, pow_mul, ZMod.pow_card]
  rw [hs, T_digit p hp a r hr 8 1, T_digit p hp a r hr 5 (-5)]
  ring

end SunTrinomial

namespace SunTrinomial
open Finset

/-- Break a finite interval into consecutive equal-length blocks. -/
theorem sum_blocks {R : Type*} [AddCommMonoid R] (g : ℕ → R) (p t : ℕ) :
    (∑ k ∈ range (p*t),g k) = ∑ i ∈ range t, ∑ r ∈ range p,g (p*i+r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

/-- A digit-Lucas sequence has a factorized weighted sum over complete blocks.
No inverse is used; in particular the identity includes C=0. -/
theorem weighted_blocks (p : ℕ) (hp : p.Prime) (C A B : ZMod p)
    (f : ℕ → ZMod p)
    (hf : ∀ a r : ℕ, r<p → f (p*a+r)=f a*f r) (t : ℕ) :
    (∑ k ∈ range (p*t), (A*(k:ZMod p)+B)*C^(p*t-1-k)*f k) =
      (∑ i ∈ range t,C^(t-1-i)*f i) *
        ∑ r ∈ range p,(A*(r:ZMod p)+B)*C^(p-1-r)*f r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hFrob : C^p=C := ZMod.pow_card C
  rw [sum_blocks,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hit : i<t := mem_range.mp hi
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrp : r<p := mem_range.mp hr
  have hexp : p*t-1-(p*i+r)=p*(t-1-i)+(p-1-r) := by
    have hsplit : t=(t-1-i)+i+1 := by omega
    have hmul : p*t=p*(t-1-i)+p*i+p := by
      conv_lhs => rw [hsplit]
      ring
    rw [hmul]
    omega
  have hweight : A*((p*i+r:ℕ):ZMod p)+B=A*(r:ZMod p)+B := by
    simp
  rw [hexp,pow_add,pow_mul,hFrob,hf i r hrp,hweight]
  ring

end SunTrinomial


open Polynomial Finset
namespace SunIntegral
variable {R : Type*} [CommRing R]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma linear_coeff (a b : R) (n k : ℕ) :
    ((C a*X+C b)^n).coeff k = (n.choose k : R) * a^k * b^(n-k) := by
  have h := comp_C_mul_X_coeff (p := (X+C b)^n) (r := a) (n := k)
  rw [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow] at h
  rw [h]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma middle (n : ℕ) (a b c d : R) :
    (((C a*X+C b)*(C c*X+C d))^n).coeff n = (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n (a*d) (b*c) := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  rw [linear_coeff, linear_coeff, Nat.sub_sub_self hi', Nat.choose_symm hi']
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma hom_weight (n : ℕ) (t u v : R) :
    (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n (t*u) (t*v) = t^n * (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v := by
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have ei : i+(n-i)=n := by
    have : i≤n := by simpa using hi
    omega
  rw [mul_pow, mul_pow, ← ei]
  simp only [Nat.add_sub_cancel_left, pow_add]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma weight_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (u v : R) :
    f ((fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v) = (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n (f u) (f v) := by simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma swap_coeff (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial m q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (·+·) ha hb
    | monomial l x =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases e : m=j <;> by_cases f : l=i <;> simp [coeff_monomial, e, f]
end SunIntegral
open Polynomial Finset
namespace SunIntegral
variable {R : Type*} [CommRing R]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Algebraic form of the constant-term product identity. Extract the central
coefficient of the same bivariate polynomial in the two possible orders. -/
theorem product_identity (n : ℕ) (u v : R) :
    (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v ^ 2 =
      ((fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n ((C u*X+C v)*(C v*X+C u)) (C (u*v)*(X+1)^2)).coeff n := by
  let U : R[X] := C u*X+1
  let V : R[X] := C v*X+1
  let F : R[X][X] := (C U*X+C V)*(C (C v*U)*X+C (C u*V))
  have hfirst : ((F^n).coeff n).coeff n = (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v ^ 2 := by
    dsimp only [F]
    rw [middle, show U*(C u*V) = (U*V)*C u by ring,
      show V*(C v*U)=(U*V)*C v by ring, hom_weight, ← weight_map C,
      mul_comm,coeff_C_mul]
    have huv : ((U*V)^n).coeff n = (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v := by
      dsimp only [U,V]
      simpa only [mul_one,one_mul,map_one] using middle n u 1 v 1
    rw [huv, pow_two]
  have hswap : Bivariate.swap F =
      (C (C u*X+C v)*X+C (X+1)) *
      (C (C (u*v)*(X+1))*X+C (C v*X+C u)) := by
    dsimp only [F,U,V]
    simp only [map_one, map_add, map_mul, Bivariate.swap_X,
      Bivariate.swap_Y, Bivariate.swap_C_C]
    ring
  rw [← hfirst, ← swap_coeff, map_pow, hswap, middle]
  congr 2
  ring
end SunIntegral
open Polynomial Finset OMA.S_oeis_a329107
namespace SunIntegral
variable {R : Type*} [CommRing R]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma kernel_diag (n : ℕ) :
    (((((X+1)*(C (-(X+1)^2 : R[X])*X+C (-X^2+7*X-1 : R[X])) : R[X][X]))^n).coeff n).coeff n = ((fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n ((-X^2+7*X-1 : R[X])) ((-(X+1)^2 : R[X]))).coeff n := by
  have h := middle n (1 : R[X]) 1 ((-(X+1)^2 : R[X])) ((-X^2+7*X-1 : R[X]))
  simpa only [map_one,one_mul] using congrArg (fun p : R[X] => p.coeff n) h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma base_real (n : ℕ) (u v : ℝ) (hs : u+v=5) (hp : u*v= -5) :
    (T n 5 (-5) : ℝ) = (fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n u v := by
  let f := Int.castRingHom ℝ
  change f (((X^2+C 5*X+C (-5) : ℤ[X])^n).coeff n) = _
  rw [← coeff_map, Polynomial.map_pow]
  have e : Polynomial.map f (X^2+C 5*X+C (-5) : ℤ[X]) = (X+C v)*(X+C u) := by
    have hp' : C u*C v = (-5 : ℝ[X]) := by rw [← C_mul, hp]; norm_num [C_ofNat]
    have hs' : C u+C v = (5 : ℝ[X]) := by rw [← C_add, hs]; norm_num [C_ofNat]
    simp [f]; linear_combination -(X*hs') - hp'
  rw [e]
  simpa only [mul_one,one_mul,map_one] using middle n (1 : ℝ) v 1 u

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma product_real (n : ℕ) (u v : ℝ) (hs : u+v=5) (hp : u*v= -5) :
    (T n 5 (-5) : ℝ)^2 = 5^n * ((fun {S : Type _} [CommRing S] (n : ℕ) (u v : S) => ∑ i ∈ range (n+1), (n.choose i : S)^2*u^i*v^(n-i)) n ((-X^2+7*X-1 : ℝ[X])) ((-(X+1)^2 : ℝ[X]))).coeff n := by
  rw [base_real n u v hs hp, product_identity]
  have hq : u^2+v^2=35 := by linear_combination (u+v+5)*hs - 2*hp 
  have ha : (C u*X+C v)*(C v*X+C u)= (5 : ℝ[X])*(-X^2+7*X-1 : ℝ[X]) := by
    calc _ = C (u*v)*X^2+C (u^2+v^2)*X+C (u*v) := by simp only [map_mul,map_pow,map_add]; ring
         _ = _ := by rw [hp,hq]; norm_num [ C_ofNat]; ring
  have hb : C (u*v)*(X+1)^2 = (5 : ℝ[X])*(-(X+1)^2 : ℝ[X]) := by rw [hp]; norm_num [ C_ofNat]
  rw [ha,hb,hom_weight]
  have hfive : (5 : ℝ[X])=C 5 := by norm_num [C_ofNat]
  rw [hfive,← C_pow, coeff_C_mul]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma integral_kernel_map {S : Type*} [CommRing S] (f : ℤ →+* S) (n : ℕ) :
    f ((((((X+1)*(C (-(X+1)^2 : ℤ[X])*X+C (-X^2+7*X-1 : ℤ[X])) : ℤ[X][X]))^n).coeff n).coeff n)=(((((X+1)*(C (-(X+1)^2 : S[X])*X+C (-X^2+7*X-1 : S[X])) : S[X][X]))^n).coeff n).coeff n := by
  let Kz := ((X+1)*(C (-(X+1)^2 : ℤ[X])*X+C (-X^2+7*X-1 : ℤ[X])) : ℤ[X][X])
  let Ks := ((X+1)*(C (-(X+1)^2 : S[X])*X+C (-X^2+7*X-1 : S[X])) : S[X][X])
  have hK : Polynomial.map (mapRingHom f) Kz=Ks := by
    dsimp [Kz,Ks]
    simp
  change f (((Kz^n).coeff n).coeff n)=((Ks^n).coeff n).coeff n
  rw [←hK,←Polynomial.map_pow,coeff_map,coe_mapRingHom,coeff_map]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- The normalized square has an integral bidegree-(2,2) representative. -/
theorem normalized_square_period (n : ℕ) :
    T n 5 (-5)^2=5^n*(((((X+1)*(C (-(X+1)^2 : ℤ[X])*X+C (-X^2+7*X-1 : ℤ[X])) : ℤ[X][X]))^n).coeff n).coeff n := by
  let u := (5+Real.sqrt 45)/2
  let v := (5-Real.sqrt 45)/2
  have hs : u+v=5 := by dsimp [u,v]; ring
  have hp : u*v= -5 := by dsimp [u,v]; nlinarith [Real.sq_sqrt (show (0:ℝ)≤45 by norm_num)]
  have h := product_real n u v hs hp
  rw [←kernel_diag] at h
  have hm := integral_kernel_map (Int.castRingHom ℝ) n
  rw [←hm] at h
  apply Int.cast_injective (α:=ℝ)
  simpa only [Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.coe_castRingHom] using h
end SunIntegral
open Polynomial Finset OMA.S_oeis_a329107
namespace SunIntegral

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Centered diagonals of every integral polynomial of bidegree at most (2,2)
obey the single-digit Lucas congruence at *every* prime. -/
theorem diagonal_lucas (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p)
    (F : (ZMod p)[X][X]) (ho : F.natDegree≤2) (hi : (Bivariate.swap F).natDegree≤2) :
    ((F^(p*a+r)).coeff (p*a+r)).coeff (p*a+r) =
      ((F^a).coeff a).coeff a * ((F^r).coeff r).coeff r := by
  let : Fact p.Prime := ⟨hp⟩
  have hd (g : (ZMod p)[X][X]) (h : g.natDegree≤2) : (g^r).natDegree≤2*r :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left r h).trans_eq (Nat.mul_comm r 2))
  have hout := hd F ho
  have hin : ((F^r).coeff r).natDegree ≤ 2*r := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [← swap_coeff, map_pow, coeff_eq_zero_of_natDegree_lt ((hd _ hi).trans_lt hj), coeff_zero]
  have outer : ((F^(p*a+r)).coeff (p*a+r)) = ((F^a).coeff a)^p * ((F^r).coeff r) := by
    rw [pow_add, Nat.mul_comm p a, pow_mul, ← map_frobenius_expand, map_expand]
    rw [Nat.mul_comm a p, SunTrinomial.coeff_expansion_mul _ _ _ hp.pos hr _ _ hout, coeff_map]
    rfl
  rw [outer, ← map_frobenius_expand p, map_expand, SunTrinomial.coeff_expansion_mul _ _ _ hp.pos hr _ _ hin, coeff_map]
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma swapped_kernel_degree {R : Type*} [CommRing R] :
    (Bivariate.swap (((X+1)*(C (-(X+1)^2 : R[X])*X+C (-X^2+7*X-1 : R[X])) : R[X][X]))).natDegree≤2 := by
  simp only [ map_add, map_mul, map_sub, map_neg, map_pow, map_one,
    map_ofNat, Bivariate.swap_Y,Bivariate.swap_X]
  compute_degree
end SunIntegral
open Polynomial OMA.S_oeis_a329107
namespace SunIntegral

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
lemma normalized_cast (p n : ℕ) :
    ((T n 5 (-5)^2 / 5^n : ℤ) : ZMod p) =
      (((((X+1)*(C (-(X+1)^2 : (ZMod p)[X])*X+C (-X^2+7*X-1 : (ZMod p)[X])) : (ZMod p)[X][X]))^n).coeff n).coeff n := by
  rw [normalized_square_period,Int.mul_ediv_cancel_left _ (by positivity : (5 : ℤ)^n≠0)]
  simpa only [Int.coe_castRingHom] using integral_kernel_map (Int.castRingHom (ZMod p)) n

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Dividing the square by 5^k preserves the Lucas congruence even at p=5. -/
theorem normalized_lucas (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) :
    ((T (p*a+r) 5 (-5)^2 / 5^(p*a+r) : ℤ) : ZMod p) =
      ((T a 5 (-5)^2/5^a : ℤ) : ZMod p)*((T r 5 (-5)^2/5^r : ℤ) : ZMod p) := by
  rw [normalized_cast,normalized_cast,normalized_cast]
  apply diagonal_lucas p hp a r hr _ _ swapped_kernel_degree
  compute_degree
end SunIntegral

namespace SunTrinomial
open Finset OMA.S_oeis_a329107

/-- The normalized summand is digit-multiplicative at every prime, including five. -/
theorem normalized_summand_digit (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) :
    (-1 : ZMod p)^(p*a+r)*(T (p*a+r) 8 1 : ZMod p)*
        ((T (p*a+r) 5 (-5)^2/5^(p*a+r) : ℤ) : ZMod p) =
      ((-1 : ZMod p)^a*(T a 8 1 : ZMod p)*((T a 5 (-5)^2/5^a : ℤ) : ZMod p))*
      ((-1 : ZMod p)^r*(T r 8 1 : ZMod p)*((T r 5 (-5)^2/5^r : ℤ) : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : (-1 : ZMod p)^(p*a+r)=(-1 : ZMod p)^a*(-1 : ZMod p)^r := by
    rw [pow_add,pow_mul,ZMod.pow_card]
  have ht : (T (p*a+r) 8 1 : ZMod p)=(T a 8 1 : ZMod p)*(T r 8 1 : ZMod p) :=
    digit_lucas_int p hp a r hr 8 1
  rw [hs,ht,SunIntegral.normalized_lucas p hp a r hr]
  ring

/-- No unnormalized scaling or cancellation is required at any prime. -/
theorem normalized_prime_transfer (S : ℕ → ℤ)
    (hS : ∀ n, S n=∑ k ∈ range n,(840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k))
    (p : ℕ) (hp : p.Prime) (hbase : (p:ℤ)∣S p)
    (n : ℕ) (hn : p∣n) : (p:ℤ)∣S n := by
  let f (k : ℕ) : ZMod p := (-1)^k*(T k 8 1 : ZMod p)*
    ((T k 5 (-5)^2/5^k : ℤ) : ZMod p)
  have cast_sum (m : ℕ) : (S m : ZMod p)=
      ∑ k ∈ range m,(840*(k:ZMod p)+197)*486^(m-1-k)*f k := by
    rw [hS]
    dsimp only [f]
    push_cast
    apply sum_congr rfl
    intro k _
    ring
  obtain ⟨t,rfl⟩ := hn
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (S p) p).mpr hbase
  have hb := weighted_blocks p hp 486 840 197 f (normalized_summand_digit p hp) t
  rw [←cast_sum,←cast_sum,hz,mul_zero] at hb
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb
end SunTrinomial

open Polynomial Finset OMA.S_oeis_a329107
namespace SunIntegral

/-- A Frobenius congruence gains one p-adic digit on taking the pth power. -/
theorem lift_powers {R : Type*} [CommRing R] (p : ℕ) (x y : R)
    (h : (p : R) ∣ x-y) (s : ℕ) :
    (p : R)^(s+1) ∣ x^(p^s)-y^(p^s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ p s,pow_mul,pow_mul,← geom_sum₂_mul, pow_succ]
    rw [mul_comm ((p:R) ^ (s+1)) (p:R)]
    apply mul_dvd_mul _ ih
    apply dvd_geom_sum₂_self
    exact (dvd_pow_self (p:R) (by omega : s+1≠0)).trans ih

lemma dilate_pow (p n : ℕ) (F : ℤ[X][X]) : (expand _ p ((F^n).map (expand ℤ p).toRingHom))= ((expand _ p (F.map (expand ℤ p).toRingHom)))^n := by
  simp [Polynomial.map_pow]

lemma dilate_diagonal (p : ℕ) (hp : 0<p) (t : ℕ) (F : ℤ[X][X]) :
    (((expand _ p (F.map (expand ℤ p).toRingHom))).coeff (p*t)).coeff (p*t)=(F.coeff t).coeff t := by
  simp only [coeff_expand_mul' hp,coeff_map]
  change (expand ℤ p (F.coeff t)).coeff (p*t) = _
  rw [coeff_expand_mul' hp]

lemma frob_two (p : ℕ) (hp : p.Prime) (F : ℤ[X][X]) :
    (p : ℤ[X][X]) ∣ F^p-(expand _ p (F.map (expand ℤ p).toRingHom)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let M := mapRingHom f
  have hf (q : ℤ[X]) : M ((expand ℤ p) q) = (M q)^p := by
    change Polynomial.map f _ = _
    rw [map_expand,ZMod.expand_card]
    rfl
  have hm : Polynomial.map M ((expand _ p (F.map (expand ℤ p).toRingHom))) = (Polynomial.map M F)^p := by
    rw [map_expand, ← map_frobenius_expand p, map_expand]
    congr 1
    ext1 i
    simp only [coeff_map, frobenius_def]
    exact hf _
  let G := F^p-(expand _ p (F.map (expand ℤ p).toRingHom))
  have zeroP : Polynomial.map M G=0 := by rw [show G=F^p-(expand _ p (F.map (expand ℤ p).toRingHom)) by rfl,Polynomial.map_sub,Polynomial.map_pow,hm,sub_self]
  change C (C (p : ℤ)) ∣ G
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [C_dvd_iff_dvd_coeff]
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hx := congrArg (fun q : (ZMod p)[X][X] => (q.coeff i).coeff j) zeroP
  simpa [M,f] using hx

/-- Every integral bivariate diagonal obeys the prime-power Gauss congruences. -/
theorem diagonal_gauss (p : ℕ) (hp : p.Prime) (m s : ℕ) (F : ℤ[X][X]) :
    (p : ℤ)^(s+1) ∣ ((F^(p^(s+1)*m)).coeff (p^(s+1)*m)).coeff (p^(s+1)*m) -
      ((F^(p^s*m)).coeff (p^s*m)).coeff (p^s*m) := by
  let t := p^s*m
  have he : p^(s+1)*m = p*t := by dsimp [t]; ring
  have h := lift_powers p ((F^m)^p) ((expand _ p ((F^m).map (expand ℤ p).toRingHom))) (frob_two p hp _) s
  have e1 : ((F^m)^p)^(p^s) = F^(p*t) := by dsimp only [t]; rw [←pow_mul,←pow_mul]; ring_nf
  have e2 : ((expand _ p ((F^m).map (expand ℤ p).toRingHom)))^(p^s) = (expand _ p ((F^t).map (expand ℤ p).toRingHom)) := by rw [←dilate_pow, ←pow_mul, Nat.mul_comm m]
  rw [e1,e2] at h
  have h' : C (C ((p : ℤ)^(s+1))) ∣ F^(p*t)-(expand _ p ((F^t).map (expand ℤ p).toRingHom)) := by simpa only [map_pow,map_natCast] using h
  have hh := (C_dvd_iff_dvd_coeff _ _).mp ((C_dvd_iff_dvd_coeff _ _).mp h' (p*t)) (p*t)
  rw [coeff_sub,coeff_sub,dilate_diagonal p hp.pos] at hh
  rwa [he]
end SunIntegral
open Polynomial OMA.S_oeis_a329107
namespace SunIntegral

/-- The normalized trinomial square satisfies Gauss congruences for all powers
of every prime, including the ramified-looking prime 5. -/
theorem normalized_square_gauss (p : ℕ) (hp : p.Prime) (m s : ℕ) :
    let B := fun k : ℕ => T k 5 (-5)^2/5^k
    (p : ℤ)^(s+1) ∣ B (p^(s+1)*m) - B (p^s*m) := by
  dsimp only
  have hb (t : ℕ) : T t 5 (-5)^2/5^t=(((((X+1)*(C (-(X+1)^2 : ℤ[X])*X+C (-X^2+7*X-1 : ℤ[X])) : ℤ[X][X]))^t).coeff t).coeff t := by
    rw [normalized_square_period,Int.mul_ediv_cancel_left _ (by positivity : (5:ℤ)^t≠0)]
  rw [hb,hb]
  exact diagonal_gauss p hp m s _

/-- The full signed sequence of coefficients in Sun's normalized numerator. -/
theorem summand_gauss (p : ℕ) (hp : p.Prime) (m s : ℕ) :
    let A := fun k : ℕ => (-1:ℤ)^k*T k 8 1*(T k 5 (-5)^2/5^k)
    (p : ℤ)^(s+1) ∣ A (p^(s+1)*m) - A (p^s*m) := by
  let H := fun k : ℕ => (-1:ℤ)^k*T k 8 1
  let B := fun k : ℕ => T k 5 (-5)^2/5^k
  let f : ℤ[X] := X^2+C 8*X+C 1
  let F : ℤ[X][X] := C (C (-1)*f)*X
  have ht (k : ℕ) : ((F^k).coeff k).coeff k = H k := by
    dsimp only [F,H]
    rw [mul_pow,← C_pow,coeff_C_mul_X_pow,if_pos rfl,mul_pow,← C_pow,coeff_C_mul]
    rfl
  let hi := p^(s+1)*m
  let lo := p^s*m
  have h1 : (p:ℤ)^(s+1) ∣ H hi-H lo := by
    simpa only [ht,hi,lo] using diagonal_gauss p hp m s F
  have h2 : (p:ℤ)^(s+1) ∣ B hi-B lo := normalized_square_gauss p hp m s
  change (p:ℤ)^(s+1) ∣ H hi*B hi-H lo*B lo
  rw [show H hi*B hi-H lo*B lo=(H hi-H lo)*B hi+H lo*(B hi-B lo) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
end SunIntegral

/-! The prime-index congruence implies its first digit at all multiples of that prime. -/
namespace SunTrinomial
open Finset OMA.S_oeis_a329107

theorem prime_transfer (S : ℕ → ℤ)
    (hS : ∀ n, S n = ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k))
    (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hbase : (p : ℤ) ∣ S p)
    (n : ℕ) (hn : p ∣ n) : (p : ℤ) ∣ S n := by
  by_cases h : p=5
  · exact (hp5 h).elim
  · exact normalized_prime_transfer S hS p hp hbase n hn

end SunTrinomial

/-! Reconstruct integer divisibility from prime bases and prime-power lifting. -/
namespace SunTrinomial

lemma reconstruct_divisibility (S : ℕ → ℤ)
    (base : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p∣n → (p:ℤ)∣S n)
    (lift : ∀ n p a : ℕ, 1 ≤ n → p.Prime → 1 ≤ a → p^(a+1)∣n →
      (p:ℤ)^a∣S n → (p:ℤ)^(a+1)∣S n) :
    ∀ n : ℕ, 1 ≤ n → (n:ℤ)∣S n := by
  intro n hn
  have all_powers (p : ℕ) (hp : p.Prime) :
      ∀ a : ℕ, p^a∣n → (p:ℤ)^a∣S n := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro hdiv
      by_cases ha : a=0
      · subst a
        simpa only [zero_add,pow_one] using base n hn p hp (by simpa using hdiv)
      · exact lift n p a hn hp (by omega) hdiv
          (ih ((pow_dvd_pow p (Nat.le_succ a)).trans hdiv))
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hdiv
  have h := Int.dvd_natAbs.mpr (all_powers p hp a hdiv)
  exact_mod_cast h

end SunTrinomial

/-! The two small-prime bases for the normalized registered A329107 sum. -/
namespace SunTrinomial
open Polynomial OMA.S_oeis_a329107

lemma trinomial_zero (b c : ℤ) : T 0 b c=1 := by simp [T]

lemma trinomial_one (b c : ℤ) : T 1 b c=b := by
  simp only [T,pow_one,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C]
  norm_num

lemma trinomial_two (b c : ℤ) : T 2 b c=b^2+2*c := by
  have h : (X^2+C b*X+C c : ℤ[X])^2 =
      X^4+C (2*b)*X^3+C (b^2+2*c)*X^2+C (2*b*c)*X+C (c^2) := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  unfold T
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C]
  norm_num

lemma normalized_prime_two : (2 : ℤ) ∣ ∑ k ∈ Finset.range 2,
    (840*k+197)*(-1:ℤ)^k*486^(2-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  norm_num [Finset.sum_range_succ,trinomial_zero,trinomial_one,trinomial_two]

lemma normalized_prime_three : (3 : ℤ) ∣ ∑ k ∈ Finset.range 3,
    (840*k+197)*(-1:ℤ)^k*486^(3-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  norm_num [Finset.sum_range_succ,trinomial_zero,trinomial_one,trinomial_two]

lemma normalized_small_prime (p : ℕ) (hp : p=2 ∨ p=3) :
    (p : ℤ) ∣ ∑ k ∈ Finset.range p,
      (840*k+197)*(-1:ℤ)^k*486^(p-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  rcases hp with rfl | rfl
  · exact normalized_prime_two
  · exact normalized_prime_three

end SunTrinomial



/-! Two-term five-adic expansions of Sun's generalized central trinomial
coefficient. Expansion method follows @perturbedmuffin's registered A329107.R1;
these second-order normalized residues extend the earlier mod-five calculation. -/
namespace SunTwentyFive
open Polynomial Finset OMA.S_oeis_a329107

private theorem expansion_term (k i : ℕ) :
    (X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X]) =
      X^(2*i)*(C ((5:ℤ)^(k-i))*((X-1)^(k-i)*((k.choose i : ℕ):ℤ[X]))) := by
  rw [mul_pow,C_pow]
  ring

private theorem coeff_sub_one_pow (q j : ℕ) :
    ((X-1:ℤ[X])^q).coeff j = (-1)^(q-j)*(q.choose j:ℤ) := by
  simpa [sub_eq_add_neg] using coeff_X_add_C_pow (-1:ℤ) q j

private theorem expansion (k : ℕ) : T k 5 (-5) = ∑ i ∈ range (k+1),
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X])).coeff k := by
  unfold T
  rw [show (X^2+C (5:ℤ)*X+C (-5))=X^2+C 5*(X-1) by rw [map_neg]; ring,
    add_pow,finsetSum_coeff]

private theorem choose_middle (t : ℕ) :
    (2:ℤ)*((2*(t+1)).choose t:ℤ)*((t+2).choose 2:ℤ) =
      (t+1:ℤ)^2*((2*(t+1)).choose (t+1):ℤ) := by
  have h := Nat.choose_succ_right_eq (2*(t+1)) t
  have h' := Nat.choose_succ_right_eq (t+2) 1
  rw [show 2*(t+1)-t=t+2 by omega] at h
  norm_num at h'
  have hz : ((2*(t+1)).choose (t+1):ℤ)*(t+1:ℤ) =
      ((2*(t+1)).choose t:ℤ)*(t+2:ℤ) := by exact_mod_cast h
  have hz' : ((t+2).choose 2:ℤ)*2=(t+2:ℤ)*(t+1:ℤ) := by exact_mod_cast h'
  linear_combination ((2*(t+1)).choose t:ℤ)*hz'-(t+1:ℤ)*hz

 theorem odd_remainder (t : ℕ) :
    (5:ℤ)^(t+2) ∣ T (2*t+1) 5 (-5)-5^(t+1)*(-1)^t*(2*t+1)*((2*t).choose t:ℤ) := by
  classical
  let g (i : ℕ) : ℤ :=
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(2*t+1-i)*(((2*t+1).choose i : ℕ):ℤ[X])).coeff (2*t+1)
  have hg : g t=5^(t+1)*(-1)^t*(2*t+1)*((2*t).choose t:ℤ) := by
    dsimp [g]
    rw [expansion_term]
    simp only [show 2*t+1-t=t+1 by omega, coeff_X_pow_mul',
      show 2*t≤2*t+1 by omega, if_pos, show 2*t+1-2*t=1 by omega,
      coeff_C_mul, coeff_mul_natCast, coeff_sub_one_pow, show t+1-1=t by omega, Nat.choose_one_right]
    have h := Nat.choose_mul_succ_eq (2*t) t
    rw [show 2*t+1-t=t+1 by omega] at h
    have hz : ((2*t).choose t:ℤ)*(2*t+1)=((2*t+1).choose t:ℤ)*(t+1) := by exact_mod_cast h
    push_cast
    linear_combination 5^(t+1)*(-1)^t*hz.symm
  have heq : T (2*t+1) 5 (-5)-5^(t+1)*(-1)^t*(2*t+1)*((2*t).choose t:ℤ)=
      ∑ i ∈ range (2*t+2), (g i-if i=t then g t else 0) := by
    have hx : T (2*t+1) 5 (-5)=∑ i ∈ range (2*t+2),g i := by simpa [g] using expansion (2*t+1)
    rw [sum_sub_distrib,hx]
    simp only [sum_ite_eq',mem_range,show t<2*t+2 by omega,if_true]
    rw [hg]
  rw [heq]
  apply dvd_sum
  intro i _
  by_cases he : i=t
  · simp [he]
  · rw [if_neg he, sub_zero]
    dsimp [g]
    rw [expansion_term, coeff_X_pow_mul', coeff_C_mul]
    split_ifs with hi
    · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
    · exact dvd_zero _

 theorem even_remainder (t : ℕ) :
    (5:ℤ)^(t+2) ∣ 2*T (2*t) 5 (-5)-5^t*(-1)^t*(2-5*(t:ℤ)^2)*((2*t).choose t:ℤ) := by
  classical
  cases t with
  | zero => simp [T]
  | succ t =>
    let g (i : ℕ) : ℤ :=
      ((X^2 : ℤ[X])^i*(C 5*(X-1))^(2*(t+1)-i)*(((2*(t+1)).choose i : ℕ):ℤ[X])).coeff (2*(t+1))
    have hgmain : g (t+1)=5^(t+1)*(-1)^(t+1)*((2*(t+1)).choose (t+1):ℤ) := by
      dsimp [g]
      rw [expansion_term]
      simp [show 2*(t+1)-(t+1)=t+1 by omega, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
      ring
    have hglow : g t=5^(t+2)*(-1)^t*((2*(t+1)).choose t:ℤ)*((t+2).choose 2:ℤ) := by
      dsimp [g]
      rw [expansion_term]
      simp only [show 2*(t+1)-t=t+2 by omega, coeff_X_pow_mul',
        show 2*t≤2*(t+1) by omega, if_pos, show 2*(t+1)-2*t=2 by omega,
        coeff_C_mul, coeff_mul_natCast, coeff_sub_one_pow, show t+2-2=t by omega]
      ring
    have hrem : (5:ℤ)^(t+3) ∣ T (2*(t+1)) 5 (-5)-g (t+1)-g t := by
      have heq : T (2*(t+1)) 5 (-5)-g (t+1)-g t =
          ∑ i ∈ range (2*(t+1)+1), (g i-(if i=t+1 then g (t+1) else 0)-(if i=t then g t else 0)) := by
        have hx : T (2*(t+1)) 5 (-5)=∑ i ∈ range (2*(t+1)+1),g i := expansion _
        rw [sum_sub_distrib,sum_sub_distrib,hx]
        simp only [sum_ite_eq',mem_range,show t+1<2*(t+1)+1 by omega,
          show t<2*(t+1)+1 by omega, if_true]
      rw [heq]
      apply dvd_sum
      intro i _
      by_cases hi : i=t+1
      · simp [hi]
      by_cases hit : i=t
      · simp [hit]
      rw [if_neg hi,if_neg hit,sub_zero,sub_zero]
      dsimp [g]
      rw [expansion_term,coeff_X_pow_mul',coeff_C_mul]
      split_ifs with hle
      · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
      · exact dvd_zero _
    have hmiddle := choose_middle t
    have heq : 2*T (2*(t+1)) 5 (-5)-5^(t+1)*(-1)^(t+1)*(2-5*((t+1:ℕ):ℤ)^2)*((2*(t+1)).choose (t+1):ℤ) =
        2*(T (2*(t+1)) 5 (-5)-g (t+1)-g t) := by
      rw [hgmain,hglow,pow_succ (-1 : ℤ),pow_succ (5 : ℤ)]
      push_cast
      linear_combination 5^(t+1)*(-1)^t*hmiddle*5
    change (5:ℤ)^(t+3) ∣ _
    rw [heq]
    exact hrem.mul_left 2

/-- The normalized even square modulo twenty-five. -/
theorem normalized_even (t : ℕ) :
    ((T (2*t) 5 (-5)^2/(5:ℤ)^(2*t):ℤ):ZMod 25) =
      (1-5*(t:ZMod 25)^2)*((2*t).choose t:ZMod 25)^2 := by
  have hdiv := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*t)
  rw [show 2*t-(2*t)/2=t by omega] at hdiv
  obtain ⟨q,hq⟩ := hdiv
  obtain ⟨r,hr⟩ := even_remainder t
  have he : 2*q-(-1)^t*(2-5*(t:ℤ)^2)*((2*t).choose t:ℤ)=25*r := by
    apply mul_left_cancel₀ (show (5:ℤ)^t≠0 by positivity)
    rw [pow_add] at hr
    rw [hq] at hr
    norm_num at hr
    linear_combination hr
  have ht : T (2*t) 5 (-5)^2=(5:ℤ)^(2*t)*q^2 := by
    rw [hq,mul_pow,←pow_mul,Nat.mul_comm t 2]
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  have he' : 2*(q:ZMod 25)-(-1:ZMod 25)^t*(2-5*(t:ZMod 25)^2)*((2*t).choose t:ZMod 25)=0 := by
    have h := congrArg (fun z:ℤ => (z:ZMod 25)) he
    push_cast at h
    simpa only [show (25:ZMod 25)=0 by decide,zero_mul] using h
  have hs : ((-1:ZMod 25)^t)^2=1 := by
    rw [←pow_mul,Nat.mul_comm t 2,pow_mul]
    norm_num
  have hh := congrArg (fun z:ZMod 25 => z^2) (sub_eq_zero.mp he')
  simp only [mul_pow,hs,one_mul] at hh
  push_cast
  apply (show IsUnit (4:ZMod 25) by decide).mul_left_cancel
  calc
    4*(q:ZMod 25)^2 = (2-5*(t:ZMod 25)^2)^2*((2*t).choose t:ZMod 25)^2 := by simpa only [show (2:ZMod 25)^2=4 by decide] using hh
    _ = 4*((1-5*(t:ZMod 25)^2)*((2*t).choose t:ZMod 25)^2)+25*((t:ZMod 25)^4*((2*t).choose t:ZMod 25)^2) := by ring
    _ = 4*((1-5*(t:ZMod 25)^2)*((2*t).choose t:ZMod 25)^2) := by rw [show (25:ZMod 25)=0 by decide,zero_mul,add_zero]

/-- The normalized odd square modulo twenty-five. -/
theorem normalized_odd (t : ℕ) :
    ((T (2*t+1) 5 (-5)^2/(5:ℤ)^(2*t+1):ℤ):ZMod 25) =
      5*(2*(t:ZMod 25)+1)^2*((2*t).choose t:ZMod 25)^2 := by
  have hdiv := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*t+1)
  rw [show 2*t+1-(2*t+1)/2=t+1 by omega] at hdiv
  obtain ⟨q,hq⟩ := hdiv
  obtain ⟨r,hr⟩ := odd_remainder t
  have he : q-(-1)^t*(2*t+1)*((2*t).choose t:ℤ)=5*r := by
    apply mul_left_cancel₀ (show (5:ℤ)^(t+1)≠0 by positivity)
    rw [show t+2=(t+1)+1 by omega,pow_succ] at hr
    rw [hq] at hr
    linear_combination hr
  have ht : T (2*t+1) 5 (-5)^2=(5:ℤ)^(2*t+1)*(5*q^2) := by
    rw [hq,mul_pow,←pow_mul,show (t+1)*2=(2*t+1)+1 by omega,pow_succ]
    ring
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  have he' : (q:ZMod 25)=(-1:ZMod 25)^t*(2*(t:ZMod 25)+1)*((2*t).choose t:ZMod 25)+5*(r:ZMod 25) := by
    have h := congrArg (fun z:ℤ => (z:ZMod 25)) he
    push_cast at h
    linear_combination h
  have hs : ((-1:ZMod 25)^t)^2=1 := by
    rw [←pow_mul,Nat.mul_comm t 2,pow_mul]
    norm_num
  push_cast
  rw [he']
  have hh : (((-1:ZMod 25)^t*(2*(t:ZMod 25)+1)*((2*t).choose t:ZMod 25))^2)=
      (2*(t:ZMod 25)+1)^2*((2*t).choose t:ZMod 25)^2 := by
    rw [mul_pow,mul_pow,hs,one_mul]
  calc
    _ = 5*((-1:ZMod 25)^t*(2*(t:ZMod 25)+1)*((2*t).choose t:ZMod 25))^2 +
        25*(2*((-1:ZMod 25)^t*(2*(t:ZMod 25)+1)*((2*t).choose t:ZMod 25))*(r:ZMod 25)+5*(r:ZMod 25)^2) := by ring
    _ = _ := by rw [show (25:ZMod 25)=0 by decide,zero_mul,add_zero,hh]; ring

theorem normalized_even_modEq (t : ℕ) :
    T (2*t) 5 (-5)^2/(5:ℤ)^(2*t) ≡
      (1-5*(t:ℤ)^2)*((2*t).choose t:ℤ)^2 [ZMOD 25] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 25).mp
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast] using normalized_even t

theorem normalized_odd_modEq (t : ℕ) :
    T (2*t+1) 5 (-5)^2/(5:ℤ)^(2*t+1) ≡
      5*(2*(t:ℤ)+1)^2*((2*t).choose t:ℤ)^2 [ZMOD 25] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 25).mp
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast] using normalized_odd t
end SunTwentyFive

/-! Finite digit arithmetic for the modulus25 block cancellation in A329107.
The central-binomial transfers are inputs to the final weighted-block lemma. -/
namespace Sun25
open scoped BigOperators

section
variable (digitC digitE : ℕ → ZMod 25)
variable (hC : ∀ r : ℕ, digitC r=((2*r).choose r:ZMod 25))
variable (hE : ∀ r : ℕ, digitE r=(([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[r]! : ℕ))

include hC

lemma digitC_fast_clean (r : ℕ) : digitC r=
    (((2*r).factorial/(r.factorial*r.factorial) : ℕ) : ZMod 25) := by
  rw [hC r]
  rw [Nat.choose_eq_factorial_div_factorial (by omega : r≤2*r)]
  rw [show 2*r-r=r by omega]

include hE

/-- The full scalar digit cancellation for either half of a fifty-term block.
The odd half includes the carry in the high digit and half-index. -/
theorem digit_block_cancel_clean (a : ZMod 25) (b : Fin 2) :
    ∑ r ∈ Finset.range 25,
      (2-5*(r:ZMod 25)) *
      (digitC r+5*(2*a+(b.val:ZMod 25))*digitE r-10*r*digitC (r-1)) *
      (if (25*b.val+r)%2=0 then
        (1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*digitC ((25*b.val+r)/2)^2+
          10*a*digitC ((25*b.val+r)/2)*digitE ((25*b.val+r)/2)
       else 5*((25*b.val+r:ℕ):ZMod 25)^2*digitC ((25*b.val+r)/2)^2)=0 := by
  revert a b
  simp only [digitC_fast_clean digitC hC,hE]
  decide +kernel

/-- Transfer-independent reconstruction of each weighted block cancellation. -/
theorem weighted_block_cancel_clean (a : ZMod 25) (b : Fin 2) (U V : ZMod 25)
    (H B : ℕ → ZMod 25)
    (hH : ∀ r : ℕ, r<25 → H r=
      U*(digitC r+5*(2*a+(b.val:ZMod 25))*digitE r-10*r*digitC (r-1)))
    (hB : ∀ r : ℕ, r<25 → B r=V^2*
      (if (25*b.val+r)%2=0 then
        (1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*digitC ((25*b.val+r)/2)^2+
          10*a*digitC ((25*b.val+r)/2)*digitE ((25*b.val+r)/2)
       else 5*((25*b.val+r:ℕ):ZMod 25)^2*digitC ((25*b.val+r)/2)^2)) :
    ∑ r ∈ Finset.range 25, (2-5*(r:ZMod 25))*H r*B r=0 := by
  calc
    _ = (U*V^2)*(∑ r ∈ Finset.range 25,
      (2-5*(r:ZMod 25)) *
      (digitC r+5*(2*a+(b.val:ZMod 25))*digitE r-10*r*digitC (r-1)) *
      (if (25*b.val+r)%2=0 then
        (1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*digitC ((25*b.val+r)/2)^2+
          10*a*digitC ((25*b.val+r)/2)*digitE ((25*b.val+r)/2)
       else 5*((25*b.val+r:ℕ):ZMod 25)^2*digitC ((25*b.val+r)/2)^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [hH r (Finset.mem_range.mp hr),hB r (Finset.mem_range.mp hr)]
        ring
    _ = 0 := by rw [digit_block_cancel_clean digitC digitE hC hE,mul_zero]

end

/-- The geometric base486 is1+10 modulo25, and10 has square zero. -/
theorem pow486_clean (n : ℕ) : (486:ZMod 25)^n=1+10*(n:ZMod 25) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h486 : (486:ZMod 25)=1+10 := by decide
    have h100 : (10:ZMod 25)^2=0 := by decide
    rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,h486]
    linear_combination (n:ZMod 25)*h100

/-- Exact reduction of the original weight when25 divides the endpoint. -/
theorem weight_reduction_clean (n k : ℕ) (hn : 25∣n) (hk : k<n) :
    (840*(k:ZMod 25)+197)*(486:ZMod 25)^(n-1-k)=2-5*(k:ZMod 25) := by
  obtain ⟨q,hq⟩ := hn
  have h25 : (25:ZMod 25)=0 := by decide
  have hncast : (n:ZMod 25)=0 := by
    have hz : ((25:ℕ):ZMod 25)=0 := by decide
    rw [hq,Nat.cast_mul,hz,zero_mul]
  have heq : (n:ZMod 25)=(k:ZMod 25)+((n-1-k:ℕ):ZMod 25)+1 := by
    have h := congrArg (fun m : ℕ => (m:ZMod 25)) (show n=k+(n-1-k)+1 by omega)
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hd : ((n-1-k:ℕ):ZMod 25)= -(k:ZMod 25)-1 := by
    linear_combination -heq+hncast
  rw [pow486_clean,hd]
  linear_combination -(336*(k:ZMod 25)^2+381*(k:ZMod 25)+71)*h25

/-- The original weight on a block depends only on its low digit. -/
theorem weight_block_digit_clean (n a b r : ℕ) (hn : 25∣n) (hk : 50*a+25*b+r<n) :
    (840*((50*a+25*b+r:ℕ):ZMod 25)+197)*
      (486:ZMod 25)^(n-1-(50*a+25*b+r))=2-5*(r:ZMod 25) := by
  rw [weight_reduction_clean n (50*a+25*b+r) hn hk]
  have h50 : ((50:ℕ):ZMod 25)=0 := by decide
  have h25 : ((25:ℕ):ZMod 25)=0 := by decide
  simp only [Nat.cast_add,Nat.cast_mul,h50,h25,zero_mul,zero_add]

end Sun25

/-! Three finite boundary-coefficient identities for the modulus25 transfer. -/
namespace Sun25
open Polynomial

section
variable (P Epoly : (ZMod 25)[X])
variable (hP_eq : P=(X+1)^2)
variable (hE_eq : Epoly=2*(X^5+X^45)+4*(X^10+X^40)+4*(X^15+X^35)+2*(X^20+X^30))
variable (digitE : ℕ → ZMod 25)
variable (hDigitE : ∀ r : ℕ, digitE r=(([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[r]! : ℕ))

include hP_eq in
private lemma P_coeff_clean (r m : ℕ) : (P^r).coeff m=((2*r).choose m:ZMod 25) := by
  rw [hP_eq]
  rw [← pow_mul,coeff_X_add_one_pow]

private lemma choose_fast (n m : ℕ) : (n.choose m:ZMod 25)=
    if m ≤ n then ((n.factorial/(m.factorial*(n-m).factorial):ℕ):ZMod 25) else 0 := by
  split_ifs with h
  · rw [Nat.choose_eq_factorial_div_factorial h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl

include hP_eq hE_eq hDigitE

theorem boundary_low_clean (r : ℕ) (hr : r < 25) :
    5*(Epoly*P^r).coeff r=5*digitE r := by
  rw [hDigitE r,hE_eq]
  interval_cases r  <;>
    simp only [add_mul,mul_add,mul_assoc,coeff_add,coeff_ofNat_mul,
      coeff_X_pow_mul',P_coeff_clean P hP_eq,choose_fast]  <;> decide +kernel

theorem boundary_high_clean (r : ℕ) (hr : r < 25) :
    5*(Epoly*P^r).coeff (50+r)=5*digitE r := by
  rw [hDigitE r,hE_eq]
  interval_cases r  <;>
    simp only [add_mul,mul_add,mul_assoc,coeff_add,coeff_ofNat_mul,
      coeff_X_pow_mul',P_coeff_clean P hP_eq,choose_fast]  <;> decide +kernel

theorem boundary_center_clean (r : ℕ) (hr : r < 25) :
    5*(Epoly*P^r).coeff (25+r)=10*digitE r := by
  rw [hDigitE r,hE_eq]
  interval_cases r  <;>
    simp only [add_mul,mul_add,mul_assoc,coeff_add,coeff_ofNat_mul,
      coeff_X_pow_mul',P_coeff_clean P hP_eq,choose_fast]  <;> decide +kernel

/-- The three boundary samples assemble into one contracted polynomial. -/
theorem boundary_contract_clean (r : ℕ) (hr : r < 25) :
    contract 25 (X^(25-r)*(5*Epoly*P^r))=C (5*digitE r)*X*P := by
  let F : (ZMod 25)[X] := X^(25-r)*(5*Epoly*P^r)
  have hE : Epoly.natDegree ≤ 45 := by rw [hE_eq]; compute_degree
  have hP : P.natDegree ≤ 2 := by rw [hP_eq]; compute_degree
  have hPr : (P^r).natDegree ≤ 2*r :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left r hP).trans_eq (Nat.mul_comm r 2))
  have h5E : (5*Epoly).natDegree  ≤  45 := by
    have h : (5*Epoly).natDegree  ≤  (5 : (ZMod 25)[X]).natDegree+Epoly.natDegree := natDegree_mul_le
    rw [natDegree_ofNat] at h
    exact h.trans (by omega)
  have hF : F.natDegree < 100 := by
    have hQ : (5*Epoly*P^r).natDegree  ≤  45+2*r :=
      natDegree_mul_le.trans (Nat.add_le_add h5E hPr)
    have h : F.natDegree  ≤  25-r+(45+2*r) :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (25-r)) hQ)
    omega
  have hcoef (m : ℕ) (hm : 1 ≤ m) : F.coeff (m*25)=
      5*(Epoly*P^r).coeff ((m-1)*25+r) := by
    dsimp [F]
    rw [coeff_X_pow_mul',if_pos (by omega : 25-r ≤ m*25)]
    rw [show m*25-(25-r)=(m-1)*25+r by omega,mul_assoc,coeff_ofNat_mul]
  have hright : C (5*digitE r)*X*P=
      C (5*digitE r)*X^1+C (10*digitE r)*X^2+C (5*digitE r)*X^3 := by
    rw [hP_eq]
    simp only [map_mul,map_ofNat]
    ring
  change contract 25 F=_
  rw [hright]
  ext m
  rw [coeff_contract (by decide : 25≠0)]
  simp only [coeff_add,coeff_C_mul_X_pow]
  by_cases hm : m < 4
  · interval_cases m
    · norm_num only
      dsimp [F]
      rw [coeff_X_pow_mul',if_neg (by omega : ¬25-r ≤ 0)]
      simp only [zero_add]
    · norm_num only
      rw [hcoef 1 (by omega)]
      simpa using boundary_low_clean P Epoly hP_eq hE_eq digitE hDigitE r hr
    · norm_num only
      rw [hcoef 2 (by omega)]
      simpa using boundary_center_clean P Epoly hP_eq hE_eq digitE hDigitE r hr
    · norm_num only
      rw [hcoef 3 (by omega)]
      simpa using boundary_high_clean P Epoly hP_eq hE_eq digitE hDigitE r hr
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < m*25)]
    simp only [if_neg (by omega : m≠1),if_neg (by omega : m≠2),
      if_neg (by omega : m≠3),zero_add]

end
end Sun25

/-! A definition-free polynomial transfer for central binomial coefficients.
The polynomial correction is explicit; the digit functions are universally
supplied with their graph equations in the final assembly. -/
open Polynomial
namespace Sun25

lemma poly_twentyfive_clean (P E : (ZMod 25)[X])
    (hP : P=(X+1)^2)
    (hE : E=2*(X^5+X^45)+4*(X^10+X^40)+4*(X^15+X^35)+2*(X^20+X^30)) :
    P^25 = (1+X^25)^2+5*E := by
  rw [hP,hE]
  ring_nf
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] :
      (ofNat(n) : (ZMod 25)[X]) = ((n%25 : ℕ) : (ZMod 25)[X]) :=
    CharP.cast_eq_mod ((ZMod 25)[X]) 25 n
  simp only [ofNat_mod]
  norm_num

lemma add_squarezero_pow_succ_clean {R : Type*} [CommRing R]
    (x y : R) (hy : y^2=0) (a : ℕ) :
    (x+y)^(a+1) = x^(a+1)+(a+1 : ℕ)*x^a*y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ih]
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    linear_combination (((a:R)+1)*x^a)*hy

lemma add_five_pow_succ_clean (x y : (ZMod 25)[X]) (a : ℕ) :
    (x+5*y)^(a+1) = x^(a+1)+C (5*(a+1 : ℕ) : ZMod 25)*x^a*y := by
  have hnil : (5*y)^2=0 := by
    have hh : (25 : (ZMod 25)[X]) = 0 := CharP.ofNat_eq_zero _ 25
    calc (5*y)^2 = 25*y^2 := by ring
         _ = 0 := by rw [hh,zero_mul]
  rw [add_squarezero_pow_succ_clean x (5*y) hnil]
  simp only [map_mul, map_ofNat, map_natCast]
  ring

lemma central_poly_coeff_clean (P : (ZMod 25)[X]) (hP : P=(X+1)^2) (a i : ℕ) :
    (P^a).coeff i = ((2*a).choose i : ZMod 25) := by
  simp only [hP, ← pow_mul, coeff_X_add_one_pow]

lemma base_contract_clean (P : (ZMod 25)[X]) (hP : P=(X+1)^2)
    (c : ℕ → ZMod 25) (hc : ∀ j, c j=((2*j).choose j : ZMod 25))
    (r : ℕ) (hr : r<25) : contract 25 (X^(25-r)*P^r) = C (c r)*X := by
  have hdeg : (P^r).natDegree ≤ 2*r := by
    apply natDegree_pow_le.trans
    have hdegP : P.natDegree ≤ 2 := by rw [hP]; compute_degree
    exact (Nat.mul_le_mul_left r hdegP).trans_eq (Nat.mul_comm r 2)
  ext i
  rw [coeff_contract (by decide : 25≠0), coeff_X_pow_mul', coeff_C_mul]
  by_cases hi : i=1
  · subst i
    rw [if_pos (by omega : 25-r ≤ 1*25)]
    rw [show 1*25-(25-r)=r by omega, central_poly_coeff_clean P hP]
    simp [hc]
  · have hcoeff : (X : (ZMod 25)[X]).coeff i = 0 := by simp [coeff_X, Ne.symm hi]
    rw [hcoeff,mul_zero]
    by_cases hz : i=0
    · subst i
      rw [if_neg (by omega : ¬ (25-r ≤ 0*25))]
    · rw [if_pos (by omega : 25-r ≤ i*25)]
      apply coeff_eq_zero_of_natDegree_lt
      exact hdeg.trans_lt (by omega)

lemma contract_C_mul_clean {R : Type*} [CommSemiring R] (p : ℕ) (hp : p≠0)
    (c : R) (f : R[X]) : contract p (C c*f) = C c*contract p f := by
  ext i
  simp only [coeff_contract hp, coeff_C_mul]

lemma block_power_clean (P E : (ZMod 25)[X]) (hP : P=(X+1)^2)
    (h25 : P^25=(1+X^25)^2+5*E) (a r : ℕ) :
    P^(25*(a+1)+r) = P^r*expand (ZMod 25) 25 (P^(a+1))+
      C (a+1 : ZMod 25)*(5*E*P^r)*expand (ZMod 25) 25 (P^a) := by
  have hR : (1+X^25 : (ZMod 25)[X])^2 = expand (ZMod 25) 25 P := by
    simp only [hP, map_pow, map_add, expand_X, map_one]
    ring
  rw [pow_add, pow_mul, h25, hR, add_five_pow_succ_clean]
  simp only [map_pow, map_mul, map_add, map_one, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one]
  ring

lemma projected_block_clean (P E : (ZMod 25)[X]) (hP : P=(X+1)^2)
    (h25 : P^25=(1+X^25)^2+5*E)
    (c e : ℕ → ZMod 25) (hc : ∀ j, c j=((2*j).choose j : ZMod 25))
    (hb : ∀ r, r<25 → contract 25 (X^(25-r)*(5*E*P^r))=C (5*e r)*X*P)
    (a r : ℕ) (hr : r<25) :
    contract 25 (X^(25-r)*P^(25*(a+1)+r)) =
      C (c r+5*(a+1 : ℕ)*e r)*X*P^(a+1) := by
  calc
    _ = contract 25 ((X^(25-r)*P^r)*expand (ZMod 25) 25 (P^(a+1))+
        C (a+1 : ZMod 25)*((X^(25-r)*(5*E*P^r))*expand (ZMod 25) 25 (P^a))) := by
      congr 1
      rw [block_power_clean P E hP h25]
      ring
    _ = contract 25 (X^(25-r)*P^r)*P^(a+1)+
        C (a+1 : ZMod 25)*(contract 25 (X^(25-r)*(5*E*P^r))*P^a) := by
      rw [contract_add (by decide : 25≠0), contract_C_mul_clean 25 (by decide),
        contract_mul_expand (by decide : 25≠0), contract_mul_expand (by decide : 25≠0)]
    _ = _ := by
      rw [base_contract_clean P hP c hc r hr, hb r hr]
      simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- The arbitrary-block transfer from the explicit polynomial correction and
its finite digit contraction. -/
theorem central_transfer_poly_clean (P E : (ZMod 25)[X]) (hP : P=(X+1)^2)
    (h25 : P^25=(1+X^25)^2+5*E)
    (c e : ℕ → ZMod 25) (hc : ∀ j, c j=((2*j).choose j : ZMod 25))
    (hb : ∀ r, r<25 → contract 25 (X^(25-r)*(5*E*P^r))=C (5*e r)*X*P)
    (a r : ℕ) (hr : r<25) : c (25*a+r)=c a*(c r+5*(a : ZMod 25)*e r) := by
  cases a with
  | zero => simp [hc]
  | succ a =>
    have h := congrArg (fun f : (ZMod 25)[X] => f.coeff (a+2))
      (projected_block_clean P E hP h25 c e hc hb a r hr)
    rw [coeff_contract (by decide : 25≠0), coeff_X_pow_mul',
      if_pos (by omega : 25-r ≤ (a+2)*25),
      show (a+2)*25-(25-r)=25*(a+1)+r by omega, central_poly_coeff_clean P hP] at h
    rw [mul_assoc, coeff_C_mul, show a+2=(a+1)+1 by omega, coeff_X_mul, central_poly_coeff_clean P hP] at h
    simpa only [hc, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, mul_comm] using h

/-- The central-binomial transfer uses only universally supplied digit functions
with their displayed graphs; all polynomial parameters are instantiated locally. -/
theorem central_transfer_clean (c e : ℕ → ZMod 25)
    (hc : ∀ j, c j=((2*j).choose j : ZMod 25))
    (he : ∀ j, e j=(([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[j]! : ℕ))
    (a r : ℕ) (hr : r<25) : c (25*a+r)=c a*(c r+5*(a : ZMod 25)*e r) := by
  let P : (ZMod 25)[X] := (X+1)^2
  let E : (ZMod 25)[X] :=
    2*(X^5+X^45)+4*(X^10+X^40)+4*(X^15+X^35)+2*(X^20+X^30)
  exact central_transfer_poly_clean P E rfl (poly_twentyfive_clean P E rfl rfl)
    c e hc (boundary_contract_clean P E rfl rfl e he) a r hr

/-- A closed form of the modulus-25 transfer, with the correction table displayed. -/
theorem central_binomial_transfer_mod25 (a r : ℕ) (hr : r<25) :
    ((2*(25*a+r)).choose (25*a+r) : ZMod 25) =
      ((2*a).choose a : ZMod 25)*
        (((2*r).choose r : ZMod 25)+5*(a : ZMod 25)*
          (([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[r]! : ℕ)) := by
  exact central_transfer_clean (fun j => ((2*j).choose j : ZMod 25))
    (fun j => (([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[j]! : ℕ))
    (fun _ => rfl) (fun _ => rfl) a r hr

end Sun25

/-! The signed first trinomial factor in Sun's numerator, modulo 25. -/
open Polynomial OMA.S_oeis_a329107

namespace Sun25

/-- At k=0 the second term is zero, so natural subtraction is harmless. -/
theorem signed_first_25 (k : ℕ) :
    (((-1 : ℤ)^k * T k 8 1 : ℤ) : ZMod 25) =
      ((2*k).choose k : ZMod 25) -
      10*(k : ZMod 25)*((2*(k-1)).choose (k-1) : ZMod 25) := by
  cases k with
  | zero => simp [T]
  | succ k =>
    let f : ℤ →+* ZMod 25 := Int.castRingHom (ZMod 25)
    have hmap : ((T (k+1) 8 1 : ℤ) : ZMod 25) =
        ((X^2+C (8:ZMod 25)*X+C 1)^(k+1)).coeff (k+1) := by
      change f (((X^2+C 8*X+C 1 : ℤ[X])^(k+1)).coeff (k+1)) = _
      rw [← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
        Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, map_X, map_C]
      rfl
    have hpoly : (X^2+C (8:ZMod 25)*X+C 1) =
        (X+C (-1:ZMod 25))^2+C 10*X := by
      simp only [map_neg,map_ofNat,map_one]
      ring
    have hnil : (C (10:ZMod 25)*X)*(C 10*X)=0 := by
      calc
        _ = C ((10:ZMod 25)*10)*X^2 := by rw [map_mul]; ring
        _ = 0 := by rw [show (10:ZMod 25)*10=0 by decide]; simp
    have hcoef : ((T (k+1) 8 1 : ℤ) : ZMod 25) =
        (-1 : ZMod 25)^(k+1)*((2*(k+1)).choose (k+1) : ZMod 25) +
        ((k:ZMod 25)+1)*10*((-1:ZMod 25)^k*((2*k).choose k : ZMod 25)) := by
      rw [hmap,hpoly,add_squarezero_pow_succ_clean _ _ (by simpa only [pow_two] using hnil),← pow_mul,← pow_mul,coeff_add]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [coeff_X_add_C_pow,show 2*(k+1)-(k+1)=k+1 by omega]
      have eq : ((↑k+1 : (ZMod 25)[X])*(X+C (-1:ZMod 25))^(2*k)*(C 10*X)) =
          C (((k:ZMod 25)+1)*10)*((X+C (-1:ZMod 25))^(2*k)*X) := by
        simp only [map_mul, map_add, map_natCast, map_one]
        ring
      rw [eq,coeff_C_mul,coeff_mul_X,coeff_X_add_C_pow,show 2*k-k=k by omega]
    have hsq : ((-1:ZMod 25)^k)*(-1)^k=1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [hcoef,pow_succ]
    linear_combination (((2*(k+1)).choose (k+1):ZMod 25) -
      ((k:ZMod 25)+1)*10*((2*k).choose k : ZMod 25))*hsq
end Sun25

/-! Translate the first normalized trinomial factor under the central-binomial digit formula. -/
namespace Sun25
open OMA.S_oeis_a329107

theorem first_block_clean (c e : ℕ → ZMod 25)
    (hc : ∀ j : ℕ, c j=((2*j).choose j : ZMod 25))
    (transfer : ∀ a r : ℕ, r < 25 →
      c (25*a+r) = c a * (c r + 5*(a:ZMod 25)*e r))
    (a r : ℕ) (hr : r < 25) :
    (((-1 : ℤ)^(25*a+r) * T (25*a+r) 8 1 : ℤ) : ZMod 25) =
      c a * (c r + 5*(a:ZMod 25)*e r - 10*(r:ZMod 25)*c (r-1)) := by
  rw [signed_first_25, ←hc, ←hc, transfer a r hr]
  have hcast : ((25*a+r:ℕ):ZMod 25)=r := by
    push_cast
    rw [show (25:ZMod 25)=0 by decide]
    simp
  rw [hcast]
  cases r with
  | zero => simp
  | succ r =>
    rw [show 25*a+(r+1)-1=25*a+r by omega, transfer a r (by omega)]
    push_cast
    ring_nf
    simp [show (50 : ZMod 25) = 0 by decide]
end Sun25

/-! Bridge from the normalized trinomial residues to the finite digit block.
The only digit input is the indicated central-binomial transfer. -/
namespace Sun25
open OMA.S_oeis_a329107

private theorem even_square_correction (a q d e : ZMod 25) :
    (1-5*q^2)*(d+5*a*e)^2 = (1-5*q^2)*d^2+10*a*d*e := by
  calc
    _ = (1-5*q^2)*d^2+10*a*d*e+
        25*(a^2*e^2-2*q^2*a*d*e-5*q^2*a^2*e^2) := by ring
    _ = _ := by rw [show (25:ZMod 25)=0 by decide,zero_mul,add_zero]

private theorem odd_square_correction (a s d e : ZMod 25) :
    5*s^2*(d+5*a*e)^2 = 5*s^2*d^2 := by
  calc
    _ = 5*s^2*d^2+25*(2*s^2*a*d*e+5*s^2*a^2*e^2) := by ring
    _ = _ := by rw [show (25:ZMod 25)=0 by decide,zero_mul,add_zero]

/-- The normalized second factor in either half of a fifty-term block. -/
theorem normalized_B_block (digitC digitE : ℕ → ZMod 25)
    (hcentral : ∀ a r : ℕ, r<25 →
      ((2*(25*a+r)).choose (25*a+r):ZMod 25) =
        ((2*a).choose a:ZMod 25)*(digitC r+5*(a:ZMod 25)*digitE r))
    (a : ℕ) (b : Fin 2) (r : ℕ) (hr : r<25) :
    ((T (50*a+25*b.val+r) 5 (-5)^2/(5:ℤ)^(50*a+25*b.val+r):ℤ):ZMod 25) =
      ((2*a).choose a:ZMod 25)^2*
      (if (25*b.val+r)%2=0 then
        (1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*digitC ((25*b.val+r)/2)^2+
          10*(a:ZMod 25)*digitC ((25*b.val+r)/2)*digitE ((25*b.val+r)/2)
       else 5*((25*b.val+r:ℕ):ZMod 25)^2*digitC ((25*b.val+r)/2)^2) := by
  have hq : (25*b.val+r)/2<25 := by have hb:=b.isLt; omega
  have hcast : ((25*a+(25*b.val+r)/2:ℕ):ZMod 25)=(((25*b.val+r)/2:ℕ):ZMod 25) := by
    push_cast
    rw [show (25:ZMod 25)=0 by decide,zero_mul,zero_add]
  have hcast' (ho : (25*b.val+r)%2≠0) : (2*((25*a+(25*b.val+r)/2:ℕ):ZMod 25)+1)=((25*b.val+r:ℕ):ZMod 25) := by
    rw [hcast]
    have hh := congrArg (fun n:ℕ => (n:ZMod 25))
      (show 2*((25*b.val+r)/2)+1=25*b.val+r by omega)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hh
  by_cases he : (25*b.val+r)%2=0
  · rw [if_pos he]
    have hk : 50*a+25*b.val+r=2*(25*a+(25*b.val+r)/2) := by omega
    rw [hk,SunTwentyFive.normalized_even,hcentral a _ hq,hcast,mul_pow]
    rw [show (1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*
        (((2*a).choose a:ZMod 25)^2*(digitC ((25*b.val+r)/2)+5*(a:ZMod 25)*digitE ((25*b.val+r)/2))^2) =
        ((2*a).choose a:ZMod 25)^2*((1-5*(((25*b.val+r)/2:ℕ):ZMod 25)^2)*
          (digitC ((25*b.val+r)/2)+5*(a:ZMod 25)*digitE ((25*b.val+r)/2))^2) by ring]
    rw [even_square_correction]
  · rw [if_neg he]
    have hk : 50*a+25*b.val+r=2*(25*a+(25*b.val+r)/2)+1 := by omega
    rw [hk,SunTwentyFive.normalized_odd,hcentral a _ hq,hcast' he,mul_pow]
    rw [show 5*((25*b.val+r:ℕ):ZMod 25)^2*
        (((2*a).choose a:ZMod 25)^2*(digitC ((25*b.val+r)/2)+5*(a:ZMod 25)*digitE ((25*b.val+r)/2))^2) =
        ((2*a).choose a:ZMod 25)^2*(5*((25*b.val+r:ℕ):ZMod 25)^2*
          (digitC ((25*b.val+r)/2)+5*(a:ZMod 25)*digitE ((25*b.val+r)/2))^2) by ring]
    rw [odd_square_correction]
end Sun25

/-! Sum the pair of half-block congruences over arbitrary endpoints divisible by 25. -/
namespace Sun25
open OMA.S_oeis_a329107 Finset

/-- The second factor of five is unconditional at every multiple of 25. -/
theorem twentyfive_dvd (n : ℕ) (hn : 25 ∣ n) :
    (25:ℤ) ∣ ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k) := by
  let c (j : ℕ) : ZMod 25 := (2*j).choose j
  let e (j : ℕ) : ZMod 25 :=
    (([0,0,0,0,0,2,4,2,0,0,2,4,2,0,0,3,1,3,0,0,3,1,3,0,0] : List ℕ)[j]! : ℕ)
  let first (k : ℕ) : ZMod 25 := (((-1:ℤ)^k*T k 8 1:ℤ):ZMod 25)
  let second (k : ℕ) : ZMod 25 := ((T k 5 (-5)^2/(5:ℤ)^k:ℤ):ZMod 25)
  have transfer := central_transfer_clean c e (fun _ => rfl) (fun _ => rfl)
  have half_sum (a : ℕ) (b : Fin 2) :
      ∑ r ∈ range 25, (2-5*(r:ZMod 25))* first (50*a+25*b.val+r) *
        second (50*a+25*b.val+r) = 0 := by
    apply weighted_block_cancel_clean c e (fun _ => rfl) (fun _ => rfl) (a:ZMod 25) b ((2*(2*a+b.val)).choose (2*a+b.val)) ((2*a).choose a)
    · intro r hr
      have h := first_block_clean c e (fun _ => rfl) transfer (2*a+b.val) r hr
      rw [show 25*(2*a+b.val)+r=50*a+25*b.val+r by omega] at h
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    · exact normalized_B_block c e transfer a b

  have consecutive_block (t : ℕ) :
      ∑ r ∈ range 25, (2-5*((25*t+r:ℕ):ZMod 25))*first (25*t+r)*second (25*t+r) = 0 := by
    let b : Fin 2 := ⟨t%2, Nat.mod_lt _ (by decide)⟩
    have eq : 25*t=50*(t/2)+25*b.val := by dsimp [b]; omega
    calc
      _ = ∑ r ∈ range 25, (2-5*(r:ZMod 25))*first (50*(t/2)+25*b.val+r)*
            second (50*(t/2)+25*b.val+r) := by
        apply sum_congr rfl
        intro r _
        have e : ((25*t+r:ℕ):ZMod 25)=r := by
          push_cast
          rw [show (25:ZMod 25)=0 by decide,zero_mul,zero_add]
        rw [e, eq]
      _ = 0 := half_sum _ _

  have blocks_total (t : ℕ) :
      ∑ k ∈ range (25*t), (2-5*(k:ZMod 25))*first k*second k=0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih, consecutive_block t, zero_add]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range n, (2-5*(k:ZMod 25))*first k*second k := by
      apply sum_congr rfl
      intro k hk
      rw [← weight_reduction_clean n k hn (mem_range.mp hk)]
      dsimp only [first,second]
      push_cast
      ring
    _ = 0 := by obtain ⟨t,rfl⟩ := hn; exact blocks_total t
end Sun25



namespace Sun125

lemma central_digit_zero (q : ℕ) :
    ((2*(5*q)).choose (5*q) : ZMod 5) = ((2*q).choose q : ZMod 5) := by
  have h := SunFive.choose_digit_cast (2*q) q 0 0 (by decide) (by decide)
  have hmul : 5*(2*q)=2*(5*q) := by omega
  simpa [hmul] using h

lemma central_digit_one (q : ℕ) :
    ((2*(5*q+1)).choose (5*q+1) : ZMod 5) = 2*((2*q).choose q : ZMod 5) := by
  have h := SunFive.choose_digit_cast (2*q) q 2 1 (by decide) (by decide)
  have hmul : 5*(2*q)+2=2*(5*q+1) := by omega
  rw [hmul, show Nat.choose 2 1=2 by decide] at h
  simpa only [Nat.cast_ofNat,mul_comm] using h

lemma central_digit_two (q : ℕ) :
    ((2*(5*q+2)).choose (5*q+2) : ZMod 5) = ((2*q).choose q : ZMod 5) := by
  have h := SunFive.choose_digit_cast (2*q) q 4 2 (by decide) (by decide)
  have hmul : 5*(2*q)+4=2*(5*q+2) := by omega
  rw [hmul, show Nat.choose 4 2=6 by decide] at h
  norm_num only [Nat.cast_ofNat] at h
  simpa only [show (6:ZMod 5)=1 by decide,mul_one] using h

lemma central_digit_three (q : ℕ) :
    ((2*(5*q+3)).choose (5*q+3) : ZMod 5) = 0 := by
  have h := SunFive.choose_digit_cast (2*q+1) q 1 3 (by decide) (by decide)
  have hmul : 5*(2*q+1)+1=2*(5*q+3) := by omega
  rw [hmul, Nat.choose_eq_zero_of_lt (by decide : 1<3)] at h
  simpa only [Nat.cast_zero,mul_zero] using h

/-- The adjacent-binomial term from the second-order lift is again a
central-binomial multiple. This is a uniform identity, not a finite check. -/
theorem adjacent_elimination (a : ℕ) :
    ((a:ZMod 5)-(a.choose 2 : ZMod 5))*((2*(a-1)).choose (a-1) : ZMod 5) =
      3*(a:ZMod 5)*(a+1)*(a+2)*((2*a).choose a : ZMod 5) := by
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] :
      (ofNat(n) : ZMod 5) = ((n%5 : ℕ) : ZMod 5) :=
    CharP.cast_eq_mod (ZMod 5) 5 n
  have hr : a%5<5 := Nat.mod_lt _ (by decide)
  have ha : a=5*(a/5)+a%5 := by omega
  generalize hq : a/5=q at *
  generalize hs : a%5=s at *
  have hchoose := SunFive.choose_digit_cast q 0 s 2 hr (by decide)
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul] at hchoose
  rw [←ha] at hchoose
  have hcast : (a : ZMod 5) = s := by
    rw [ha]
    push_cast
    rw [show (5:ZMod 5)=0 by decide]
    simp
  rw [hchoose,hcast]
  interval_cases s
  · norm_num
  · have hm : a-1=5*q := by omega
    have hc := central_digit_one q
    rw [←ha] at hc
    rw [hm,central_digit_zero,hc]
    norm_num
    ring_nf
    simp only [ofNat_mod]
    all_goals norm_num
  · have hm : a-1=5*q+1 := by omega
    have hc := central_digit_two q
    rw [←ha] at hc
    rw [hm,central_digit_one,hc]
    norm_num
    ring_nf
    simp only [ofNat_mod]
  · norm_num
    ring_nf
    simp only [ofNat_mod]
    all_goals norm_num
  · have hm : a-1=5*q+3 := by omega
    rw [hm,central_digit_three]
    norm_num
    ring_nf
    simp only [ofNat_mod]
    all_goals norm_num

lemma lift_five_congruence (x y : ℤ) (h : (x : ZMod 5)=(y : ZMod 5)) :
    (25 : ZMod 125)*(x : ZMod 125)=25*(y : ZMod 125) := by
  have hz : ((x-y : ℤ) : ZMod 5)=0 := by push_cast; exact sub_eq_zero.mpr h
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) 5).mp hz
  have hd : (125 : ℤ) ∣ 25*(x-y) := ⟨q, by rw [hq]; ring⟩
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (25*(x-y)) 125).mpr hd
  push_cast at hh
  linear_combination hh

lemma adjacent_elimination_125 (a : ℕ) :
    (25 : ZMod 125)*((a : ZMod 125)-(a.choose 2 : ZMod 125))*
        ((2*(a-1)).choose (a-1) : ZMod 125) =
      75*(a : ZMod 125)*(a+1)*(a+2)*((2*a).choose a : ZMod 125) := by
  have h := lift_five_congruence
    (((a : ℤ)-(a.choose 2 : ℤ))*((2*(a-1)).choose (a-1) : ℤ))
    (3*(a : ℤ)*(a+1)*(a+2)*((2*a).choose a : ℤ)) (by
      push_cast
      exact adjacent_elimination a)
  push_cast at h
  linear_combination h

end Sun125

open Polynomial
namespace Sun125

lemma fifth_lift {R : Type*} [CommRing R] [CharP R 125] (x y : R) :
    (x+5*y)^5 = x^5+25*x^4*y := by
  ring_nf
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] : (ofNat(n):R)=((n%125:ℕ):R) :=
    CharP.cast_eq_mod R 125 n
  simp only [ofNat_mod]
  norm_num

lemma fifth_lift_twentyfive {R : Type*} [CommRing R] [CharP R 125] (x y : R) :
    (x+25*y)^5 = x^5 := by
  ring_nf
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] : (ofNat(n):R)=((n%125:ℕ):R) :=
    CharP.cast_eq_mod R 125 n
  simp only [ofNat_mod]
  norm_num

/-- A precision-three freshman identity over every commutative ring of
characteristic125. -/
theorem frobenius_precision_three {R : Type*} [CommRing R] [CharP R 125] (x y : R) :
    (x+y)^125 = (x^5+y^5)^25 := by
  let E := x^4*y+2*x^3*y^2+2*x^2*y^3+x*y^4
  have hbase : (x+y)^5=x^5+y^5+5*E := by dsimp [E]; ring
  have h25 : (x+y)^25=(x^5+y^5)^5+25*(x^5+y^5)^4*E := by
    rw [show 25=5*5 by decide,pow_mul,hbase,fifth_lift]
  rw [show 125=25*5 by decide,pow_mul,h25]
  rw [show 25*(x^5+y^5)^4*E=25*((x^5+y^5)^4*E) by ring,
    fifth_lift_twentyfive, ←pow_mul]

lemma P125_expand_five (P : (ZMod 125)[X]) (hP : P=(X+1)^2) :
    P^125 = expand (ZMod 125) 5 (P^25) := by
  calc
    P^125 = ((X+1)^125 : (ZMod 125)[X])^2 := by
      simp only [hP, ←pow_mul]
    _ = ((X^5+1)^25 : (ZMod 125)[X])^2 := by
      rw [frobenius_precision_three]
      norm_num
    _ = expand (ZMod 125) 5 (P^25) := by
      simp only [hP,map_pow,map_add,expand_X,map_one,←pow_mul]

lemma P25_correction (P E50 : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (hE50 : E50=∑ i ∈ Finset.range 50,
      C ((([0,10,20,20,10,2,15,5,5,15,9,10,20,20,10,24,15,5,5,15,17,10,20,20,10,0,10,20,20,10,17,15,5,5,15,24,10,20,20,10,9,15,5,5,15,2,10,20,20,10] : List ℕ)[i]! : ℕ) : ZMod 125)*X^i) :
    P^25=(1+X^25)^2+5*E50 := by
  rw [hP,hE50]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
  simp only [map_ofNat]
  ring_nf
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] :
      (ofNat(n) : (ZMod 125)[X])=((n%125:ℕ):(ZMod 125)[X]) :=
    CharP.cast_eq_mod ((ZMod 125)[X]) 125 n
  simp only [ofNat_mod]

lemma P125_correction (P E E50 : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h25 : P^25=(1+X^25)^2+5*E50) (hE : E=expand (ZMod 125) 5 E50) :
    P^125=(1+X^125)^2+5*E := by
  rw [P125_expand_five P hP,h25,hE]
  simp only [map_add,map_pow,map_one,map_mul,map_ofNat,expand_X,←pow_mul]

end Sun125

namespace Sun125

lemma cubezero_power {R : Type*} [CommRing R] (x y : R) (hy : y^3=0) (a : ℕ) :
    (x+y)^(a+2) = x^(a+2)+(a+2 : ℕ)*x^(a+1)*y+
      ((a+2).choose 2 : ℕ)*x^a*y^2 := by
  induction a with
  | zero => norm_num; ring
  | succ a ih =>
    have hc : (a+3).choose 2=(a+2).choose 2+(a+2) := by
      simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ (a+2) 1
    rw [pow_succ, ih]
    rw [show a+1+2=a+3 by omega,hc]
    simp only [pow_succ, Nat.cast_add, Nat.cast_ofNat]
    linear_combination (((a+2).choose 2 : R)*x^a)*hy

end Sun125

open Polynomial
namespace Sun125

lemma central_poly_coeff (P : (ZMod 125)[X]) (hP : P=(X+1)^2) (a i : ℕ) :
    (P^a).coeff i = ((2*a).choose i : ZMod 125) := by
  simp only [hP, ← pow_mul, coeff_X_add_one_pow]

lemma base_contract (P : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (c : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (r : ℕ) (hr : r<125) : contract 125 (X^(125-r)*P^r) = C (c r)*X := by
  have hdeg : (P^r).natDegree ≤ 2*r := by
    apply natDegree_pow_le.trans
    have hdegP : P.natDegree ≤ 2 := by rw [hP]; compute_degree
    exact (Nat.mul_le_mul_left r hdegP).trans_eq (Nat.mul_comm r 2)
  ext i
  rw [coeff_contract (by decide : 125≠0), coeff_X_pow_mul', coeff_C_mul]
  by_cases hi : i=1
  · subst i
    rw [if_pos (by omega : 125-r ≤ 1*125)]
    rw [show 1*125-(125-r)=r by omega, central_poly_coeff P hP]
    simp [hc]
  · have hcoeff : (X : (ZMod 125)[X]).coeff i = 0 := by simp [coeff_X, Ne.symm hi]
    rw [hcoeff,mul_zero]
    by_cases hz : i=0
    · subst i
      rw [if_neg (by omega : ¬ (125-r ≤ 0*125))]
    · rw [if_pos (by omega : 125-r ≤ i*125)]
      apply coeff_eq_zero_of_natDegree_lt
      exact hdeg.trans_lt (by omega)

lemma contract_C_mul {R : Type*} [CommSemiring R] (p : ℕ) (hp : p≠0)
    (c : R) (f : R[X]) : contract p (C c*f) = C c*contract p f := by
  ext i
  simp only [coeff_contract hp, coeff_C_mul]


lemma block_power (P E : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h125 : P^125=(1+X^125)^2+5*E) (a r : ℕ) :
    P^(125*(a+2)+r) = P^r*expand (ZMod 125) 125 (P^(a+2))+
      C (a+2 : ZMod 125)*(5*E*P^r)*expand (ZMod 125) 125 (P^(a+1))+
      C ((a+2).choose 2 : ZMod 125)*(25*E^2*P^r)*expand (ZMod 125) 125 (P^a) := by
  have hR : (1+X^125 : (ZMod 125)[X])^2 = expand (ZMod 125) 125 P := by
    simp only [hP,map_pow,map_add,expand_X,map_one]
    ring
  have hnil : (5*E)^3=0 := by
    calc (5*E)^3=125*E^3 := by ring
         _ = 0 := by rw [show (125 : (ZMod 125)[X])=0 from CharP.ofNat_eq_zero _ 125,zero_mul]
  rw [pow_add,pow_mul,h125,hR,cubezero_power _ _ hnil]
  simp only [map_pow,map_add,map_ofNat,map_natCast,Nat.cast_add,Nat.cast_ofNat]
  ring

set_option maxRecDepth 2000 in
lemma projected_block (P E : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h125 : P^125=(1+X^125)^2+5*E)
    (c e f d : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (he : ∀ r, r<125 → contract 125 (X^(125-r)*(5*E*P^r))=
      C (5*e r)*X*P+C (25*d r)*X^2)
    (hf : ∀ r, r<125 → contract 125 (X^(125-r)*(25*E^2*P^r))=
      C (25*f r)*X*P^2-C (25*d r)*X^2*P)
    (a r : ℕ) (hr : r<125) :
    contract 125 (X^(125-r)*P^(125*(a+2)+r)) =
      C (c r+5*(a+2 : ZMod 125)*e r+25*((a+2).choose 2 : ZMod 125)*f r)*X*P^(a+2)+
      C (25*d r*((a+2 : ZMod 125)-((a+2).choose 2 : ZMod 125)))*X^2*P^(a+1) := by
  calc
    _ = contract 125 ((X^(125-r)*P^r)*expand (ZMod 125) 125 (P^(a+2))+
        C (a+2 : ZMod 125)*((X^(125-r)*(5*E*P^r))*expand (ZMod 125) 125 (P^(a+1)))+
        C ((a+2).choose 2 : ZMod 125)*
          ((X^(125-r)*(25*E^2*P^r))*expand (ZMod 125) 125 (P^a))) := by
      apply congrArg (contract 125)
      rw [block_power P E hP h125]
      ring
    _ = contract 125 (X^(125-r)*P^r)*P^(a+2)+
        C (a+2 : ZMod 125)*(contract 125 (X^(125-r)*(5*E*P^r))*P^(a+1))+
        C ((a+2).choose 2 : ZMod 125)*(contract 125 (X^(125-r)*(25*E^2*P^r))*P^a) := by
      rw [contract_add (by decide : 125≠0),contract_add (by decide : 125≠0),
        contract_C_mul 125 (by decide),contract_C_mul 125 (by decide),
        contract_mul_expand (by decide : 125≠0),contract_mul_expand (by decide : 125≠0),
        contract_mul_expand (by decide : 125≠0)]
    _ = _ := by
      rw [base_contract P hP c hc r hr,he r hr,hf r hr]
      simp only [map_add,map_mul,map_sub,map_ofNat,map_natCast,pow_succ]
      ring

lemma shifted_central (P : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (c : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (v u : ℕ) (z : ZMod 125) : ((C z*X^u)*P^v).coeff (v+u)=z*c v := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul,central_poly_coeff P hP,hc]

lemma extract_projection (P : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (c : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (n r : ℕ) (hn : 1≤n) (hr : r<125) (z w : ZMod 125)
    (hproj : contract 125 (X^(125-r)*P^(125*n+r))=
      C z*X*P^n+C w*X^2*P^(n-1)) :
    c (125*n+r)=z*c n+w*c (n-1) := by
  have h := congrArg (fun f : (ZMod 125)[X] => f.coeff (n+1)) hproj
  rw [coeff_contract (by decide : 125≠0),coeff_X_pow_mul',
    if_pos (by omega : 125-r ≤ (n+1)*125),
    show (n+1)*125-(125-r)=125*n+r by omega,central_poly_coeff P hP,coeff_add] at h
  have hfirst := shifted_central P hP c hc n 1 z
  simp only [pow_one] at hfirst
  have hsecond := shifted_central P hP c hc (n-1) 2 w
  rw [show n-1+2=n+1 by omega] at hsecond
  rw [hfirst,hsecond] at h
  simpa only [hc] using h

lemma projected_one (P E : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h125 : P^125=(1+X^125)^2+5*E)
    (c e d : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (he : ∀ r, r<125 → contract 125 (X^(125-r)*(5*E*P^r))=
      C (5*e r)*X*P+C (25*d r)*X^2)
    (r : ℕ) (hr : r<125) :
    contract 125 (X^(125-r)*P^(125+r))=
      C (c r+5*e r)*X*P+C (25*d r)*X^2 := by
  have hR : (1+X^125 : (ZMod 125)[X])^2=expand (ZMod 125) 125 P := by
    simp only [hP,map_pow,map_add,expand_X,map_one]
    ring
  calc
    _ = contract 125 ((X^(125-r)*P^r)*expand (ZMod 125) 125 P+X^(125-r)*(5*E*P^r)) := by
      apply congrArg (contract 125)
      rw [pow_add,h125,hR]
      ring
    _ = contract 125 (X^(125-r)*P^r)*P+contract 125 (X^(125-r)*(5*E*P^r)) := by
      rw [contract_add (by decide : 125≠0),contract_mul_expand (by decide : 125≠0)]
    _ = _ := by
      rw [base_contract P hP c hc r hr,he r hr]
      simp only [map_add,map_mul,map_ofNat]
      ring

lemma raw_transfer (P E : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h125 : P^125=(1+X^125)^2+5*E)
    (c e f d : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (he : ∀ r, r<125 → contract 125 (X^(125-r)*(5*E*P^r))=
      C (5*e r)*X*P+C (25*d r)*X^2)
    (hf : ∀ r, r<125 → contract 125 (X^(125-r)*(25*E^2*P^r))=
      C (25*f r)*X*P^2-C (25*d r)*X^2*P)
    (a r : ℕ) (hr : r<125) :
    c (125*a+r)=c a*(c r+5*(a : ZMod 125)*e r+25*(a.choose 2 : ZMod 125)*f r)+
      25*d r*((a : ZMod 125)-(a.choose 2 : ZMod 125))*c (a-1) := by
  rcases a with _ | _ | a
  · simp [hc]
  · have hp := projected_one P E hP h125 c e d hc he r hr
    have hx := extract_projection P hP c hc 1 r (by decide) hr
      (c r+5*e r) (25*d r) (by simpa using hp)
    simpa [hc,mul_comm] using hx
  · have hp := projected_block P E hP h125 c e f d hc he hf a r hr
    have hx := extract_projection P hP c hc (a+2) r (by omega) hr
      (c r+5*(a+2 : ZMod 125)*e r+25*((a+2).choose 2 : ZMod 125)*f r)
      (25*d r*((a+2 : ZMod 125)-((a+2).choose 2 : ZMod 125))) (by simpa using hp)
    simpa [Nat.succ_eq_add_one,Nat.add_assoc,add_assoc,mul_comm] using hx

theorem central_transfer_from_projections (P E : (ZMod 125)[X]) (hP : P=(X+1)^2)
    (h125 : P^125=(1+X^125)^2+5*E)
    (c e f d : ℕ → ZMod 125) (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (he : ∀ r, r<125 → contract 125 (X^(125-r)*(5*E*P^r))=
      C (5*e r)*X*P+C (25*d r)*X^2)
    (hf : ∀ r, r<125 → contract 125 (X^(125-r)*(25*E^2*P^r))=
      C (25*f r)*X*P^2-C (25*d r)*X^2*P)
    (a r : ℕ) (hr : r<125) :
    c (125*a+r)=c a*(c r+5*(a : ZMod 125)*e r+25*(a.choose 2 : ZMod 125)*f r+
      75*d r*(a : ZMod 125)*(a+1)*(a+2)) := by
  rw [raw_transfer P E hP h125 c e f d hc he hf a r hr]
  have h : (25 : ZMod 125)*((a : ZMod 125)-(a.choose 2 : ZMod 125))*c (a-1)=
      75*(a : ZMod 125)*(a+1)*(a+2)*c a := by
    simpa only [hc] using adjacent_elimination_125 a
  linear_combination d r*h

end Sun125

/-! Definition-free coefficient arithmetic for the modulus125 projections. -/
namespace Sun125
open Polynomial

lemma choose_fast125 (n m : ℕ) : (n.choose m:ZMod 125)=
    if m ≤ n then ((n.factorial/(m.factorial*(n-m).factorial):ℕ):ZMod 125) else 0 := by
  split_ifs with h
  · rw [Nat.choose_eq_factorial_div_factorial h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl

lemma quadratic_coeff125 (P : (ZMod 125)[X]) (hP : P=(X+1)^2) (r m : ℕ) :
    (P^r).coeff m=((2*r).choose m:ZMod 125) := by
  rw [hP,←pow_mul,coeff_X_add_one_pow]

section
variable (P E : (ZMod 125)[X])
variable (hP : P=(X+1)^2)
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
include hP hE

lemma E_mul_coeff125 (r m : ℕ) :
    (E*P^r).coeff m = ∑ i ∈ Finset.range 50,
      (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125) *
        (if 5*i ≤ m then ((2*r).choose (m-5*i):ZMod 125) else 0) := by
  rw [hE,map_sum]
  simp only [map_mul,expand_C,map_pow,expand_X,←pow_mul,
    Finset.sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul',quadratic_coeff125 P hP]

omit hP in
lemma E_degree125 : E.natDegree ≤ 245 := by
  have hbase : (∑ i ∈ Finset.range 50,
      C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i).natDegree ≤ 49 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have h := Finset.mem_range.mp hi; omega)
  rw [hE,natDegree_expand]
  omega

end
end Sun125

/-! The finite first-order correction samples for the modulus125 transfer. -/
namespace Sun125
open Polynomial
section
variable (P E : (ZMod 125)[X])
variable (hP : P=(X+1)^2)
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
variable (e d : ℕ → ZMod 125)
variable (he : ∀ r : ℕ, e r=(([0, 0, 0, 0, 0, 10, 20, 10, 0, 0, 10, 20, 10, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0, 2, 4, 12, 15, 15, 19, 3, 4, 15, 15, 2, 19, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 9, 2, 15, 15, 9, 8, 19, 15, 15, 2, 19, 2, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0, 8, 16, 23, 10, 10, 6, 22, 21, 10, 10, 13, 11, 13, 0, 0, 20, 15, 20, 0, 0, 20, 15, 20, 0, 0, 23, 21, 13, 10, 10, 16, 17, 6, 10, 10, 8, 1, 8, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0] : List ℕ)[r]! : ℕ))
variable (hd : ∀ r : ℕ, d r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 4, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
include hP hE he hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma five_E_samples125 (r : ℕ) (hr : r<125) :
    5*(E*P^r).coeff r=5*e r ∧
    5*(E*P^r).coeff (125+r)=10*e r+25*d r ∧
    5*(E*P^r).coeff (250+r)=5*e r := by
  simp only [he,hd,E_mul_coeff125 P E hP hE,choose_fast125]
  interval_cases r <;> decide +kernel

end
end Sun125

/-! Contracted first-order correction for the modulus125 transfer. -/
namespace Sun125
open Polynomial
section
variable (P E : (ZMod 125)[X])
variable (hP : P=(X+1)^2)
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
variable (e d : ℕ → ZMod 125)
variable (he : ∀ r : ℕ, e r=(([0, 0, 0, 0, 0, 10, 20, 10, 0, 0, 10, 20, 10, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0, 2, 4, 12, 15, 15, 19, 3, 4, 15, 15, 2, 19, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 9, 2, 15, 15, 9, 8, 19, 15, 15, 2, 19, 2, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0, 8, 16, 23, 10, 10, 6, 22, 21, 10, 10, 13, 11, 13, 0, 0, 20, 15, 20, 0, 0, 20, 15, 20, 0, 0, 23, 21, 13, 10, 10, 16, 17, 6, 10, 10, 8, 1, 8, 0, 0, 15, 5, 15, 0, 0, 15, 5, 15, 0, 0] : List ℕ)[r]! : ℕ))
variable (hd : ∀ r : ℕ, d r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 4, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
include hP hE he hd

theorem project_five_E (r : ℕ) (hr : r<125) :
    contract 125 (X^(125-r)*(5*E*P^r))=
      C (5*e r)*X*P+C (25*d r)*X^2 := by
  let F : (ZMod 125)[X] := X^(125-r)*(5*E*P^r)
  have hEd := E_degree125 E hE
  have hPd : P.natDegree ≤ 2 := by rw [hP]; compute_degree
  have hPr : (P^r).natDegree ≤ 2*r :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left r hPd).trans_eq (Nat.mul_comm r 2))
  have h5E : (5*E).natDegree ≤ 245 := by
    have h : (5*E).natDegree ≤ (5 : (ZMod 125)[X]).natDegree+E.natDegree := natDegree_mul_le
    rw [natDegree_ofNat] at h
    exact h.trans (by omega)
  have hF : F.natDegree<500 := by
    have hQ : (5*E*P^r).natDegree ≤ 245+2*r :=
      natDegree_mul_le.trans (Nat.add_le_add h5E hPr)
    have h : F.natDegree ≤ 125-r+(245+2*r) :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (125-r)) hQ)
    omega
  have hcoef (m : ℕ) (hm : 1 ≤ m) : F.coeff (m*125)=
      5*(E*P^r).coeff ((m-1)*125+r) := by
    dsimp [F]
    rw [coeff_X_pow_mul',if_pos (by omega : 125-r ≤ m*125)]
    rw [show m*125-(125-r)=(m-1)*125+r by omega,mul_assoc,coeff_ofNat_mul]
  have hright : C (5*e r)*X*P+C (25*d r)*X^2=
      C (5*e r)*X^1+C (10*e r+25*d r)*X^2+C (5*e r)*X^3 := by
    rw [hP]
    simp only [map_add,map_mul,map_ofNat]
    ring
  have hs := five_E_samples125 P E hP hE e d he hd r hr
  change contract 125 F=_
  rw [hright]
  ext m
  rw [coeff_contract (by decide : 125≠0)]
  simp only [coeff_add,coeff_C_mul_X_pow]
  by_cases hm : m<4
  · interval_cases m
    · norm_num only
      dsimp [F]
      rw [coeff_X_pow_mul',if_neg (by omega : ¬125-r ≤ 0)]
      simp only [zero_add]
    · norm_num only
      rw [hcoef 1 (by omega)]
      simpa using hs.1
    · norm_num only
      rw [hcoef 2 (by omega)]
      simpa using hs.2.1
    · norm_num only
      rw [hcoef 3 (by omega)]
      simpa using hs.2.2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < m*125)]
    simp only [if_neg (by omega : m≠1),if_neg (by omega : m≠2),
      if_neg (by omega : m≠3),zero_add]
end
end Sun125

/-! Sparse weighted square of the fixed modulus125 correction polynomial. -/
namespace Sun125
open Polynomial
section
variable (E : (ZMod 125)[X])
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
include hE

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma weighted_Esq_sparse125 : 25*E^2=100*X^50+25*X^75+50*X^100+50*X^150+100*X^175+25*X^200+100*X^225+100*X^275+25*X^300+100*X^325+50*X^350+50*X^400+25*X^425+100*X^450 := by
  rw [hE,map_sum]
  simp only [map_mul,expand_C,map_pow,expand_X,←pow_mul]
  norm_num [Finset.sum_range_succ]
  ring_nf
  have ofNat_mod (n : ℕ) [n.AtLeastTwo] :
      (ofNat(n) : (ZMod 125)[X])=((n%125:ℕ):(ZMod 125)[X]) :=
    CharP.cast_eq_mod ((ZMod 125)[X]) 125 n
  simp only [ofNat_mod]
  norm_num

lemma weighted_Esq_mul_coeff125 (P : (ZMod 125)[X]) (hP : P=(X+1)^2) (r m : ℕ) :
    (25*E^2*P^r).coeff m=100*(if 50 ≤ m then ((2*r).choose (m-50):ZMod 125) else 0)+
      25*(if 75 ≤ m then ((2*r).choose (m-75):ZMod 125) else 0)+
      50*(if 100 ≤ m then ((2*r).choose (m-100):ZMod 125) else 0)+
      50*(if 150 ≤ m then ((2*r).choose (m-150):ZMod 125) else 0)+
      100*(if 175 ≤ m then ((2*r).choose (m-175):ZMod 125) else 0)+
      25*(if 200 ≤ m then ((2*r).choose (m-200):ZMod 125) else 0)+
      100*(if 225 ≤ m then ((2*r).choose (m-225):ZMod 125) else 0)+
      100*(if 275 ≤ m then ((2*r).choose (m-275):ZMod 125) else 0)+
      25*(if 300 ≤ m then ((2*r).choose (m-300):ZMod 125) else 0)+
      100*(if 325 ≤ m then ((2*r).choose (m-325):ZMod 125) else 0)+
      50*(if 350 ≤ m then ((2*r).choose (m-350):ZMod 125) else 0)+
      50*(if 400 ≤ m then ((2*r).choose (m-400):ZMod 125) else 0)+
      25*(if 425 ≤ m then ((2*r).choose (m-425):ZMod 125) else 0)+
      100*(if 450 ≤ m then ((2*r).choose (m-450):ZMod 125) else 0) := by
  rw [weighted_Esq_sparse125 E hE]
  simp only [add_mul,mul_assoc,coeff_add,coeff_ofNat_mul,
    coeff_X_pow_mul',quadratic_coeff125 P hP]

end
end Sun125

/-! Finite second-order correction samples for the modulus125 transfer. -/
namespace Sun125
open Polynomial
section
variable (P E : (ZMod 125)[X])
variable (hP : P=(X+1)^2)
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
variable (f d : ℕ → ZMod 125)
variable (hf : ∀ r : ℕ, f r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 4, 0, 0, 3, 1, 3, 0, 0, 4, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 0, 0, 4, 3, 4, 0, 0, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
variable (hd : ∀ r : ℕ, d r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 4, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
include hP hE hf hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma twentyfive_Esq_samples125 (r : ℕ) (hr : r<125) :
    (25*E^2*P^r).coeff r=25*f r ∧
    (25*E^2*P^r).coeff (125+r)=100*f r-25*d r ∧
    (25*E^2*P^r).coeff (250+r)=150*f r-50*d r ∧
    (25*E^2*P^r).coeff (375+r)=100*f r-25*d r ∧
    (25*E^2*P^r).coeff (500+r)=25*f r := by
  simp only [hf,hd,weighted_Esq_mul_coeff125 E hE P hP,choose_fast125]
  interval_cases r <;> decide +kernel

end
end Sun125

/-! Contracted second-order correction for the modulus125 transfer. -/
namespace Sun125
open Polynomial
section
variable (P E : (ZMod 125)[X])
variable (hP : P=(X+1)^2)
variable (hE : E=expand (ZMod 125) 5
  (∑ i ∈ Finset.range 50, C (([0, 10, 20, 20, 10, 2, 15, 5, 5, 15, 9, 10, 20, 20, 10, 24, 15, 5, 5, 15, 17, 10, 20, 20, 10, 0, 10, 20, 20, 10, 17, 15, 5, 5, 15, 24, 10, 20, 20, 10, 9, 15, 5, 5, 15, 2, 10, 20, 20, 10] : List ℕ)[i]! : ZMod 125)*X^i))
variable (f d : ℕ → ZMod 125)
variable (hf : ∀ r : ℕ, f r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 4, 0, 0, 3, 1, 3, 0, 0, 4, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 0, 0, 4, 3, 4, 0, 0, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
variable (hd : ∀ r : ℕ, d r=(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 4, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[r]! : ℕ))
include hP hE hf hd

theorem project_twentyfive_E_sq (r : ℕ) (hr : r<125) :
    contract 125 (X^(125-r)*(25*E^2*P^r))=
      C (25*f r)*X*P^2-C (25*d r)*X^2*P := by
  let F : (ZMod 125)[X] := X^(125-r)*(25*E^2*P^r)
  have hEd := E_degree125 E hE
  have hPd : P.natDegree ≤ 2 := by rw [hP]; compute_degree
  have hPr : (P^r).natDegree ≤ 2*r :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left r hPd).trans_eq (Nat.mul_comm r 2))
  have hE2 : (E^2).natDegree ≤ 490 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hEd)
  have h25E2 : (25*E^2).natDegree ≤ 490 := by
    have h : (25*E^2).natDegree ≤ (25 : (ZMod 125)[X]).natDegree+(E^2).natDegree := natDegree_mul_le
    rw [natDegree_ofNat] at h
    exact h.trans (by omega)
  have hF : F.natDegree<750 := by
    have hQ : (25*E^2*P^r).natDegree ≤ 490+2*r :=
      natDegree_mul_le.trans (Nat.add_le_add h25E2 hPr)
    have h : F.natDegree ≤ 125-r+(490+2*r) :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (125-r)) hQ)
    omega
  have hcoef (m : ℕ) (hm : 1 ≤ m) : F.coeff (m*125)=
      (25*E^2*P^r).coeff ((m-1)*125+r) := by
    dsimp [F]
    rw [coeff_X_pow_mul',if_pos (by omega : 125-r ≤ m*125)]
    rw [show m*125-(125-r)=(m-1)*125+r by omega]
  have hright : C (25*f r)*X*P^2-C (25*d r)*X^2*P=
      C (25*f r)*X^1+C (100*f r-25*d r)*X^2+
      C (150*f r-50*d r)*X^3+C (100*f r-25*d r)*X^4+C (25*f r)*X^5 := by
    rw [hP]
    simp only [map_sub,map_mul,map_ofNat]
    ring
  have hs := twentyfive_Esq_samples125 P E hP hE f d hf hd r hr
  change contract 125 F=_
  rw [hright]
  ext m
  rw [coeff_contract (by decide : 125≠0)]
  simp only [coeff_add,coeff_C_mul_X_pow]
  by_cases hm : m<6
  · interval_cases m
    · norm_num only
      dsimp [F]
      rw [coeff_X_pow_mul',if_neg (by omega : ¬125-r ≤ 0)]
      simp only [zero_add]
    · norm_num only
      rw [hcoef 1 (by omega)]
      simpa using hs.1
    · norm_num only
      rw [hcoef 2 (by omega)]
      simpa using hs.2.1
    · norm_num only
      rw [hcoef 3 (by omega)]
      simpa using hs.2.2.1
    · norm_num only
      rw [hcoef 4 (by omega)]
      simpa using hs.2.2.2.1
    · norm_num only
      rw [hcoef 5 (by omega)]
      simpa using hs.2.2.2.2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < m*125)]
    simp only [if_neg (by omega : m≠1),if_neg (by omega : m≠2),
      if_neg (by omega : m≠3),if_neg (by omega : m≠4),
      if_neg (by omega : m≠5),zero_add]
end
end Sun125

open Polynomial
namespace Sun125

/-- The central-binomial transfer modulo125, with all finite digit data explicit. -/
theorem central_transfer (c e f d : ℕ → ZMod 125)
    (hc : ∀ j, c j=((2*j).choose j : ZMod 125))
    (he : ∀ j, e j=(([0,0,0,0,0,10,20,10,0,0,10,20,10,0,0,15,5,15,0,0,15,5,15,0,0,2,4,12,15,15,19,3,4,15,15,2,19,2,0,0,0,0,0,0,0,0,0,0,0,0,17,9,2,15,15,9,8,19,15,15,2,19,2,0,0,15,5,15,0,0,15,5,15,0,0,8,16,23,10,10,6,22,21,10,10,13,11,13,0,0,20,15,20,0,0,20,15,20,0,0,23,21,13,10,10,16,17,6,10,10,8,1,8,0,0,15,5,15,0,0,15,5,15,0,0] : List ℕ)[j]! : ℕ))
    (hf : ∀ j, f j=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,4,0,0,3,1,3,0,0,4,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,2,0,0,4,3,4,0,0,2,4,2,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[j]! : ℕ))
    (hd : ∀ j, d j=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,0,0,2,4,2,0,0,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[j]! : ℕ))
    (a r : ℕ) (hr : r<125) :
    c (125*a+r)=c a*(c r+5*(a : ZMod 125)*e r+25*(a.choose 2 : ZMod 125)*f r+
      75*d r*(a : ZMod 125)*(a+1)*(a+2)) := by
  let P : (ZMod 125)[X] := (X+1)^2
  let E50 : (ZMod 125)[X] := ∑ i ∈ Finset.range 50,
    C ((([0,10,20,20,10,2,15,5,5,15,9,10,20,20,10,24,15,5,5,15,17,10,20,20,10,0,10,20,20,10,17,15,5,5,15,24,10,20,20,10,9,15,5,5,15,2,10,20,20,10] : List ℕ)[i]! : ℕ) : ZMod 125)*X^i
  let E : (ZMod 125)[X] := expand (ZMod 125) 5 E50
  have hPE := P125_correction P E E50 rfl (P25_correction P E50 rfl rfl) rfl
  exact central_transfer_from_projections P E rfl hPE c e f d hc
    (project_five_E P E rfl rfl e d he hd)
    (project_twentyfive_E_sq P E rfl rfl f d hf hd) a r hr

end Sun125

/-! Signed integral expansion for the first generalized central trinomial factor. -/
open Polynomial Finset OMA.S_oeis_a329107

namespace Sun125
theorem signed_trinomial_expansion (k : ℕ) :
    (-1 : ℤ)^k * T k 8 1 =
      ∑ j ∈ range (k+1), (-10 : ℤ)^j * (k.choose j : ℤ) *
        ((2*(k-j)).choose (k-j) : ℤ) := by
  have form : X^2 + C (8:ℤ)*X + C 1 = C 10 * X + (X+C (-1 : ℤ))^2 := by
    simp only [map_one,map_neg,map_ofNat]
    ring
  unfold T
  rw [form,add_pow,finsetSum_coeff,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using mem_range.mp hj
  have term : (C (10 : ℤ)*X)^j*((X+C (-1 : ℤ))^2)^(k-j)*
      ((k.choose j : ℕ) : ℤ[X]) =
      C ((10:ℤ)^j * (k.choose j : ℤ)) * ((X+C (-1 : ℤ))^(2*(k-j))*X^j) := by
    rw [mul_pow,← pow_mul]
    simp only [map_mul,map_pow,map_natCast]
    ring
  rw [term,coeff_C_mul,coeff_mul_X_pow',if_pos hjk,coeff_X_add_C_pow,
    show 2*(k-j)-(k-j)=k-j by omega]
  have hsign : (-1:ℤ)^k * (-1)^(k-j) = (-1)^j := by
    conv_lhs => lhs; rw [show k=j+(k-j) by omega, pow_add]
    rw [mul_assoc, ←mul_pow]
    simp
  rw [show (-10 : ℤ)=(-1)*10 by norm_num,mul_pow]
  linear_combination (10:ℤ)^j*(k.choose j:ℤ)*((2*(k-j)).choose (k-j):ℤ)*hsign

/-- Terms from degree three on vanish modulo 125. -/
theorem signed_first_125 (k : ℕ) :
    (((-1 : ℤ)^k*T k 8 1 : ℤ) : ZMod 125) =
      ((2*k).choose k : ZMod 125) -
      10*(k:ZMod 125)*((2*(k-1)).choose (k-1) : ZMod 125) +
      100*(k.choose 2 : ZMod 125)*((2*(k-2)).choose (k-2) : ZMod 125) := by
  rw [signed_trinomial_expansion,Int.cast_sum]
  push_cast
  let f (j : ℕ) : ZMod 125 := (-10)^j*(k.choose j : ZMod 125)*
      ((2*(k-j)).choose (k-j) : ZMod 125)
  change (∑ j ∈ range (k+1), f j) = _
  have to_three : ∑ j ∈ range (k+1), f j = ∑ j ∈ range 3, f j := by
    rcases le_total (k+1) 3 with h | h
    · apply Finset.sum_subset (range_mono h)
      intro j _ hj
      have hjk : k < j := by simp only [mem_range,not_lt] at hj; omega
      simp [f,Nat.choose_eq_zero_of_lt hjk]
    · symm
      apply Finset.sum_subset (range_mono h)
      intro j _ hj
      have hj3 : 3 ≤ j := by simpa using hj
      have hz : (-10:ZMod 125)^j=0 := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hj3
        rw [ht,pow_add,show (-10 : ZMod 125)^3=0 by decide,zero_mul]
      simp [f,hz]
  rw [to_three]
  simp [Finset.sum_range_succ,f]
  ring
end Sun125

namespace Sun125
open OMA.S_oeis_a329107

private theorem choose_step_cast (n j : ℕ) :
    (n.choose (j+1) : ZMod 125) * ↑(j+1 : ℕ) =
    (n.choose j : ZMod 125) * ((n:ZMod 125)-(j:ZMod 125)) := by
  by_cases hj : j ≤ n
  · have h := congrArg (fun t : ℕ => (t : ZMod 125)) (Nat.choose_succ_right_eq n j)
    simpa only [Nat.cast_mul,Nat.cast_sub hj] using h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<j+1),Nat.choose_eq_zero_of_lt (by omega : n<j)]

theorem choose_low_congr {m n : ℕ} (hm : (m:ZMod 125) = n) (j : ℕ) (hj : j ≤ 4) :
    (m.choose j : ZMod 125) = n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu : IsUnit ((j+1:ℕ) : ZMod 125) := by
      apply (ZMod.isUnit_iff_coprime _ _).2
      have : j ≤ 3 := by omega
      interval_cases j <;> decide
    apply hu.mul_right_cancel
    rw [choose_step_cast,choose_step_cast,hm,ih (by omega)]

theorem cast_digit (a r : ℕ) : ((125*a+r : ℕ) : ZMod 125)=r := by
  push_cast
  rw [show (125 : ZMod 125) = 0 by decide,zero_mul,zero_add]

private theorem ten_weight (c e f d a b : ZMod 125) :
    10*(c+5*a*e+25*b*f+75*d*a*(a+1)*(a+2)) = 10*(c+5*a*e) := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (2*b*f+6*d*a*(a+1)*(a+2))*h

private theorem hundred_weight (c e f d a b : ZMod 125) :
    100*(c+5*a*e+25*b*f+75*d*a*(a+1)*(a+2)) = 100*c := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (4*a*e+20*b*f+60*d*a*(a+1)*(a+2))*h

/-- The signed first trinomial on a complete low-digit block. -/
theorem signed_block (c e f d : ℕ → ZMod 125)
    (hc : ∀ j, c j = ((2*j).choose j : ZMod 125))
    (ht : ∀ a r : ℕ, r<125 → c (125*a+r) = c a *
      (c r+5*(a:ZMod 125)*e r+25*(a.choose 2:ZMod 125)*f r+
        75*d r*(a:ZMod 125)*(a+1)*(a+2))) (a r : ℕ) (hr : r < 125) :
    (((-1:ℤ)^(125*a+r)*T (125*a+r) 8 1 : ℤ) : ZMod 125) =
      c a*((c r+5*(a:ZMod 125)*e r+25*(a.choose 2:ZMod 125)*f r+
        75*d r*(a:ZMod 125)*(a+1)*(a+2)) -
        10*(r:ZMod 125)*(c (r-1)+5*(a:ZMod 125)*e (r-1)) +
        100*(r.choose 2:ZMod 125)*c (r-2)) := by
  have one : 10*(r:ZMod 125)*c (125*a+r-1) =
      c a*(10*r*(c (r-1)+5*(a:ZMod 125)*e (r-1))) := by
    by_cases hz : r=0
    · simp [hz]
    rw [show 125*a+r-1=125*a+(r-1) by omega,ht a (r-1) (by omega)]
    linear_combination (r:ZMod 125)*c a*
      ten_weight (c (r-1)) (e (r-1)) (f (r-1)) (d (r-1)) a (a.choose 2)
  have two : 100*(r.choose 2:ZMod 125)*c (125*a+r-2) =
      c a*(100*(r.choose 2:ZMod 125)*c (r-2)) := by
    by_cases hz : r<2
    · simp [Nat.choose_eq_zero_of_lt hz]
    rw [show 125*a+r-2=125*a+(r-2) by omega,ht a (r-2) (by omega)]
    linear_combination (r.choose 2:ZMod 125)*c a*
      hundred_weight (c (r-2)) (e (r-2)) (f (r-2)) (d (r-2)) a (a.choose 2)
  rw [signed_first_125,←hc,←hc,←hc,cast_digit,
    choose_low_congr (cast_digit a r) 2 (by decide),one,two,ht a r hr]
  ring
end Sun125

namespace Sun125

theorem choose_two_value (n : ℕ) :
    (n.choose 2 : ZMod 125) = 63*(n:ZMod 125)*(n-1) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := congrArg (fun t : ℕ => (t : ZMod 125)) (Nat.choose_succ_right_eq (n+1) 1)
    simp only [Nat.choose_one_right,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    push_cast
    have hchar : (125 : ZMod 125)=0 := by decide
    linear_combination 63*h - ((n+1).choose 2 : ZMod 125)*hchar

set_option maxRecDepth 4000 in
theorem weight_digit (n a r : ℕ) (hn : 125 ∣ n) (hr : r<125) (hk : 125*a+r<n) :
    (840*((125*a+r:ℕ):ZMod 125)+197)*(486:ZMod 125)^(n-1-(125*a+r)) =
    (840*(r:ZMod 125)+197)*(486:ZMod 125)^(124-r) := by
  obtain ⟨q,rfl⟩ := hn
  rw [cast_digit,show 125*q-1-(125*a+r)=125*(q-(a+1))+(124-r) by omega,
    pow_add,pow_mul,show (486:ZMod 125)^125=1 by decide,one_pow,one_mul]

end Sun125

/-! Three-term five-adic coefficient expansion, extending the modulo25
calculation. The expansion method originates in @perturbedmuffin's registered
A329107.R1; Sun's generalized central trinomial coefficient is unchanged. -/
namespace Sun125Residues
open Polynomial Finset OMA.S_oeis_a329107

private theorem expansion_term (k i : ℕ) :
    (X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X]) =
      X^(2*i)*(C ((5:ℤ)^(k-i))*((X-1)^(k-i)*((k.choose i : ℕ):ℤ[X]))) := by
  rw [mul_pow,C_pow]
  ring

private theorem expansion (k : ℕ) : T k 5 (-5) = ∑ i ∈ range (k+1),
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X])).coeff k := by
  unfold T
  rw [show (X^2+C (5:ℤ)*X+C (-5))=X^2+C 5*(X-1) by rw [map_neg]; ring,
    add_pow,finsetSum_coeff]

private theorem term_coeff (k i : ℕ) (hi : 2*i≤k) :
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X])).coeff k =
      5^(k-i)*(-1)^i*(k.choose (k-2*i):ℤ)*((2*i).choose i:ℤ) := by
  rw [expansion_term,coeff_X_pow_mul',if_pos hi,coeff_C_mul,coeff_mul_natCast]
  have hc : ((X-1:ℤ[X])^(k-i)).coeff (k-2*i)=
      (-1)^i*((k-i).choose i:ℤ) := by
    have h := coeff_X_add_C_pow (-1:ℤ) (k-i) (k-2*i)
    have hb : (k-i).choose (k-2*i)=(k-i).choose i := by
      simpa only [show k-i-i=k-2*i by omega] using
        (Nat.choose_symm (show i≤k-i by omega))
    simpa only [map_neg,map_one,sub_eq_add_neg,
      show k-i-(k-2*i)=i by omega,hb] using h
  rw [hc]
  have hbin := Nat.choose_mul (n:=k) (k:=2*i) (s:=i) (by omega : i≤2*i)
  rw [show 2*i-i=i by omega] at hbin
  have hcast : (k.choose (2*i):ℤ)*((2*i).choose i:ℤ)=
      (k.choose i:ℤ)*((k-i).choose i:ℤ) := by exact_mod_cast hbin
  rw [Nat.choose_symm hi]
  linear_combination 5^(k-i)*(-1)^i*hcast.symm

/-- The remainder after the three lowest-valuation terms. -/
theorem trinomial_remainder (t s : ℕ) (hs : s≤1) :
    (5:ℤ)^(t+s+5) ∣ T (2*(t+2)+s) 5 (-5)-
      5^(t+s+2)*(-1)^t*
        (((2*(t+2)+s).choose s:ℤ)*((2*(t+2)).choose (t+2):ℤ)-
          5*((2*(t+2)+s).choose (s+2):ℤ)*((2*(t+1)).choose (t+1):ℤ)+
          25*((2*(t+2)+s).choose (s+4):ℤ)*((2*t).choose t:ℤ)) := by
  classical
  let k := 2*(t+2)+s
  let g (i : ℕ) : ℤ :=
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X])).coeff k
  have hg2 : g (t+2)=5^(t+s+2)*(-1)^t*(k.choose s:ℤ)*((2*(t+2)).choose (t+2):ℤ) := by
    dsimp [g]
    rw [term_coeff _ _ (by dsimp [k]; omega)]
    dsimp [k]
    rw [show 2*(t+2)+s-(t+2)=t+s+2 by omega,
      show 2*(t+2)+s-2*(t+2)=s by omega, pow_add (-1:ℤ) t 2]
    norm_num
  have hg1 : g (t+1)= -(5^(t+s+2)*(-1)^t*5*(k.choose (s+2):ℤ)*((2*(t+1)).choose (t+1):ℤ)) := by
    dsimp [g]
    rw [term_coeff _ _ (by dsimp [k]; omega)]
    dsimp [k]
    rw [show 2*(t+2)+s-(t+1)=(t+s+2)+1 by omega,
      show 2*(t+2)+s-2*(t+1)=s+2 by omega,pow_succ,pow_succ]
    ring
  have hg0 : g t=5^(t+s+2)*(-1)^t*25*(k.choose (s+4):ℤ)*((2*t).choose t:ℤ) := by
    dsimp [g]
    rw [term_coeff _ _ (by dsimp [k]; omega)]
    dsimp [k]
    rw [show 2*(t+2)+s-t=(t+s+2)+2 by omega,
      show 2*(t+2)+s-2*t=s+4 by omega,pow_add]
    norm_num only [show (5:ℤ)^2=25 by norm_num]
    ring
  have hrem : (5:ℤ)^(t+s+5) ∣ T k 5 (-5)-g (t+2)-g (t+1)-g t := by
    have heq : T k 5 (-5)-g (t+2)-g (t+1)-g t =
        ∑ i ∈ range (k+1), (g i-(if i=t+2 then g (t+2) else 0)-
          (if i=t+1 then g (t+1) else 0)-(if i=t then g t else 0)) := by
      have hx : T k 5 (-5)=∑ i ∈ range (k+1),g i := expansion _
      rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,hx]
      simp only [sum_ite_eq',mem_range,show t+2<k+1 by dsimp [k]; omega,
        show t+1<k+1 by dsimp [k]; omega,show t<k+1 by dsimp [k]; omega,if_true]
    rw [heq]
    apply dvd_sum
    intro i _
    by_cases hi2 : i=t+2
    · simp [hi2]
    by_cases hi1 : i=t+1
    · simp [hi1]
    by_cases hi0 : i=t
    · simp [hi0]
    rw [if_neg hi2,if_neg hi1,if_neg hi0,sub_zero,sub_zero,sub_zero]
    dsimp [g]
    rw [expansion_term,coeff_X_pow_mul',coeff_C_mul]
    split_ifs with hle
    · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by dsimp [k] at hle ⊢; omega)) _
    · exact dvd_zero _
  have heq : T (2*(t+2)+s) 5 (-5)-
      5^(t+s+2)*(-1)^t*
        (((2*(t+2)+s).choose s:ℤ)*((2*(t+2)).choose (t+2):ℤ)-
          5*((2*(t+2)+s).choose (s+2):ℤ)*((2*(t+1)).choose (t+1):ℤ)+
          25*((2*(t+2)+s).choose (s+4):ℤ)*((2*t).choose t:ℤ)) =
      T k 5 (-5)-g (t+2)-g (t+1)-g t := by
    rw [hg2,hg1,hg0]
    dsimp [k]
    ring
  rw [heq]
  exact hrem

/-- The normalized square, with the first three central-binomial terms explicit. -/
theorem normalized_add_two (t s : ℕ) (hs : s≤1) :
    ((T (2*(t+2)+s) 5 (-5)^2/(5:ℤ)^(2*(t+2)+s):ℤ):ZMod 125) =
      5^s*(((2*(t+2)+s).choose s:ZMod 125)*((2*(t+2)).choose (t+2):ZMod 125)-
        5*((2*(t+2)+s).choose (s+2):ZMod 125)*((2*(t+1)).choose (t+1):ZMod 125)+
        25*((2*(t+2)+s).choose (s+4):ZMod 125)*((2*t).choose t:ZMod 125))^2 := by
  let A : ℤ :=
    ((2*(t+2)+s).choose s:ℤ)*((2*(t+2)).choose (t+2):ℤ)-
      5*((2*(t+2)+s).choose (s+2):ℤ)*((2*(t+1)).choose (t+1):ℤ)+
      25*((2*(t+2)+s).choose (s+4):ℤ)*((2*t).choose t:ℤ)
  have hdiv := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*(t+2)+s)
  rw [show 2*(t+2)+s-(2*(t+2)+s)/2=t+s+2 by omega] at hdiv
  obtain ⟨q,hq⟩ := hdiv
  obtain ⟨r,hr⟩ := trinomial_remainder t s hs
  have he : q-(-1)^t*A=125*r := by
    apply mul_left_cancel₀ (show (5:ℤ)^(t+s+2)≠0 by positivity)
    change T (2*(t+2)+s) 5 (-5)-5^(t+s+2)*(-1)^t*A=5^(t+s+5)*r at hr
    rw [show t+s+5=(t+s+2)+3 by omega,pow_add,hq] at hr
    norm_num only [show (5:ℤ)^3=125 by norm_num] at hr
    linear_combination hr
  have ht : T (2*(t+2)+s) 5 (-5)^2=(5:ℤ)^(2*(t+2)+s)*(5^s*q^2) := by
    rw [hq,mul_pow,←pow_mul,show (t+s+2)*2=(2*(t+2)+s)+s by omega,pow_add]
    ring
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  have hecast : (q:ZMod 125)=(-1:ZMod 125)^t*(A:ZMod 125) := by
    have h := congrArg (fun z:ℤ => (z:ZMod 125)) he
    push_cast at h
    rw [show (125:ZMod 125)=0 by decide,zero_mul] at h
    exact sub_eq_zero.mp h
  have hsign : ((-1:ZMod 125)^t)^2=1 := by
    rw [←pow_mul,Nat.mul_comm t 2,pow_mul]
    norm_num
  push_cast
  rw [hecast,mul_pow,hsign,one_mul]
  simp only [A,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]

/-- Uniform truncation; the binomial factors automatically suppress negative
predecessor indices at t=0 and t=1 despite natural truncated subtraction. -/
theorem normalized (t s : ℕ) (hs : s≤1) :
    ((T (2*t+s) 5 (-5)^2/(5:ℤ)^(2*t+s):ℤ):ZMod 125) =
      5^s*(((2*t+s).choose s:ZMod 125)*((2*t).choose t:ZMod 125)-
        5*((2*t+s).choose (s+2):ZMod 125)*((2*(t-1)).choose (t-1):ZMod 125)+
        25*((2*t+s).choose (s+4):ZMod 125)*((2*(t-2)).choose (t-2):ZMod 125))^2 := by
  rcases t with _|(_|t)
  · interval_cases s <;> norm_num [T,pow_succ,Polynomial.coeff_mul,Polynomial.coeff_X,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Nat.choose]
  · interval_cases s <;> norm_num [T,pow_succ,Polynomial.coeff_mul,Polynomial.coeff_X,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Nat.choose]
  · simpa only [show t+1+1=t+2 by omega,
      show t+2-1=t+1 by omega,show t+2-2=t by omega] using normalized_add_two t s hs

private theorem square_expansion (a b c : ZMod 125) :
    (a-5*b+25*c)^2=a^2-10*a*b+25*b^2+50*a*c := by
  calc
    _ = a^2-10*a*b+25*b^2+50*a*c+125*(5*c^2-2*b*c) := by ring
    _ = _ := by rw [show (125:ZMod 125)=0 by decide,zero_mul,add_zero]

private theorem five_square_expansion (a b c : ZMod 125) :
    5*(a-5*b+25*c)^2=5*a^2-50*a*b := by
  calc
    _ = 5*a^2-50*a*b+125*(b^2+2*a*c-10*b*c+25*c^2) := by ring
    _ = _ := by rw [show (125:ZMod 125)=0 by decide,zero_mul,add_zero]

/-- Expanded even form used by the block polynomial. -/
theorem normalized_even (t : ℕ) :
    ((T (2*t) 5 (-5)^2/(5:ℤ)^(2*t):ℤ):ZMod 125) =
      ((2*t).choose t:ZMod 125)^2-
      10*((2*t).choose 2:ZMod 125)*((2*t).choose t:ZMod 125)*((2*(t-1)).choose (t-1):ZMod 125)+
      25*((2*t).choose 2:ZMod 125)^2*((2*(t-1)).choose (t-1):ZMod 125)^2+
      50*((2*t).choose 4:ZMod 125)*((2*t).choose t:ZMod 125)*((2*(t-2)).choose (t-2):ZMod 125) := by
  have h := normalized t 0 (by decide)
  simp only [Nat.add_zero,Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul] at h
  rw [h]
  simp only [mul_assoc]
  rw [square_expansion]
  ring

/-- Expanded odd form; the third truncation term disappears after multiplying by5. -/
theorem normalized_odd (t : ℕ) :
    ((T (2*t+1) 5 (-5)^2/(5:ℤ)^(2*t+1):ℤ):ZMod 125) =
      5*(2*(t:ZMod 125)+1)^2*((2*t).choose t:ZMod 125)^2-
      50*(2*(t:ZMod 125)+1)*((2*t+1).choose 3:ZMod 125)*((2*t).choose t:ZMod 125)*((2*(t-1)).choose (t-1):ZMod 125) := by
  have h := normalized t 1 (by decide)
  norm_num only [Nat.choose_one_right,pow_one] at h
  rw [h]
  simp only [mul_assoc]
  rw [five_square_expansion]
  push_cast
  ring
end Sun125Residues

namespace Sun125Residues
open OMA.S_oeis_a329107

private theorem ten_product (a b x y : ZMod 125) :
    10*(a+25*x)*(b+25*y)=10*a*b := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (2*a*y+2*b*x+50*x*y)*h

private theorem five_square (a x : ZMod 125) :
    5*(a+25*x)^2=5*a^2 := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (2*a*x+25*x^2)*h

private theorem twentyfive_square (a x : ZMod 125) :
    25*(a+5*x)^2=25*a^2 := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (2*a*x+5*x^2)*h

private theorem fifty_product (a b x y : ZMod 125) :
    50*(a+5*x)*(b+5*y)=50*a*b := by
  have h : (125:ZMod 125)=0 := by decide
  linear_combination (2*a*y+2*b*x+10*x*y)*h

/-- Abstract precision form of the second-factor block transfer. -/
theorem block_of_precision (c F L : ℕ → ZMod 125)
    (hc : ∀ j, c j=((2*j).choose j:ZMod 125))
    (u : ℕ) (b : Fin 2) (r : ℕ) (hr : r < 125)
    (ht : ∀ j, j<125 → c (125*u+j)=c u*F j)
    (h10 : ∀ i j, 10*F i*F j=10*L i*L j)
    (h5 : ∀ i, 5*(F i)^2=5*(L i)^2)
    (h25 : ∀ i, 25*(F i)^2=25*(c i)^2)
    (h50 : ∀ i j, 50*F i*F j=50*c i*c j) :
    ((T (125*(2*u+b.val)+r) 5 (-5)^2/(5:ℤ)^(125*(2*u+b.val)+r):ℤ):ZMod 125) =
      (c u)^2 *
      (if (b.val+r)%2=0 then
        (F ((125*b.val+r)/2))^2-
          10*(r.choose 2:ZMod 125)*L ((125*b.val+r)/2)*L ((125*b.val+r)/2-1)+
          25*(r.choose 2:ZMod 125)^2*(c ((125*b.val+r)/2-1))^2+
          50*(r.choose 4:ZMod 125)*c ((125*b.val+r)/2)*c ((125*b.val+r)/2-2)
       else 5*(r:ZMod 125)^2*(L ((125*b.val+r)/2))^2-
          50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c ((125*b.val+r)/2)*c ((125*b.val+r)/2-1)) := by
  let s := (125*b.val+r)/2
  let k := 125*(2*u+b.val)+r
  have hs : s<125 := by dsimp [s]; have hb:=b.isLt; omega
  have hkcast : (k:ZMod 125)=r := Sun125.cast_digit _ _
  have ht0 : c (125*u+s)=c u*F s := ht s hs
  have one : 10*(r.choose 2:ZMod 125)*c (125*u+s)*c (125*u+s-1) =
      (c u)^2*(10*(r.choose 2:ZMod 125)*L s*L (s-1)) := by
    by_cases hp : 1 ≤ s
    · rw [show 125*u+s-1=125*u+(s-1) by omega,ht0,ht (s-1) (by omega)]
      calc
        _ = (c u)^2*(r.choose 2:ZMod 125)*(10*F s*F (s-1)) := by ring
        _ = _ := by rw [h10]; ring
    · have hz : r<2 := by dsimp [s] at hp; omega
      rw [Nat.choose_eq_zero_of_lt hz,Nat.cast_zero]
      ring
  have two : 25*(r.choose 2:ZMod 125)^2*(c (125*u+s-1))^2 =
      (c u)^2*(25*(r.choose 2:ZMod 125)^2*(c (s-1))^2) := by
    by_cases hp : 1 ≤ s
    · rw [show 125*u+s-1=125*u+(s-1) by omega,ht (s-1) (by omega)]
      calc
        _ = (c u)^2*(r.choose 2:ZMod 125)^2*(25*(F (s-1))^2) := by ring
        _ = _ := by rw [h25]; ring
    · have hz : r<2 := by dsimp [s] at hp; omega
      rw [Nat.choose_eq_zero_of_lt hz,Nat.cast_zero]
      ring
  have three : 50*(r.choose 4:ZMod 125)*c (125*u+s)*c (125*u+s-2) =
      (c u)^2*(50*(r.choose 4:ZMod 125)*c s*c (s-2)) := by
    by_cases hp : 2 ≤ s
    · rw [show 125*u+s-2=125*u+(s-2) by omega,ht0,ht (s-2) (by omega)]
      calc
        _ = (c u)^2*(r.choose 4:ZMod 125)*(50*F s*F (s-2)) := by ring
        _ = _ := by rw [h50]; ring
    · have hz : r<4 := by dsimp [s] at hp; omega
      rw [Nat.choose_eq_zero_of_lt hz,Nat.cast_zero]
      ring
  have odd_one : 50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c (125*u+s)*c (125*u+s-1) =
      (c u)^2*(50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1)) := by
    by_cases hp : 1 ≤ s
    · rw [show 125*u+s-1=125*u+(s-1) by omega,ht0,ht (s-1) (by omega)]
      calc
        _ = (c u)^2*(r:ZMod 125)*(r.choose 3:ZMod 125)*(50*F s*F (s-1)) := by ring
        _ = _ := by rw [h50]; ring
    · have hz : r<3 := by dsimp [s] at hp; omega
      rw [Nat.choose_eq_zero_of_lt hz,Nat.cast_zero]
      ring
  by_cases he : (b.val+r)%2=0
  · rw [if_pos he]
    have hk : k=2*(125*u+s) := by dsimp [k,s]; omega
    have hbase : ((T k 5 (-5)^2/(5:ℤ)^k:ℤ):ZMod 125) =
        c (125*u+s)^2-
        10*(k.choose 2:ZMod 125)*c (125*u+s)*c (125*u+s-1)+
        25*(k.choose 2:ZMod 125)^2*c (125*u+s-1)^2+
        50*(k.choose 4:ZMod 125)*c (125*u+s)*c (125*u+s-2) := by
      simpa only [hk,hc] using normalized_even (125*u+s)
    rw [Sun125.choose_low_congr hkcast 2 (by decide),Sun125.choose_low_congr hkcast 4 (by decide)] at hbase
    change ((T k 5 (-5)^2/(5:ℤ)^k:ℤ):ZMod 125)=_
    rw [hbase,one,two,three,ht0]
    ring
  · rw [if_neg he]
    have hk : k=2*(125*u+s)+1 := by dsimp [k,s]; omega
    have hbase : ((T k 5 (-5)^2/(5:ℤ)^k:ℤ):ZMod 125) =
        5*(k:ZMod 125)^2*c (125*u+s)^2-
        50*(k:ZMod 125)*(k.choose 3:ZMod 125)*c (125*u+s)*c (125*u+s-1) := by
      simpa only [hk,hc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using normalized_odd (125*u+s)
    rw [hkcast,Sun125.choose_low_congr hkcast 3 (by decide)] at hbase
    change ((T k 5 (-5)^2/(5:ℤ)^k:ℤ):ZMod 125)=_
    rw [hbase,odd_one,ht0]
    calc
      _ = (c u)^2*((r:ZMod 125)^2*(5*(F s)^2)-
          50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1)) := by ring
      _ = _ := by rw [h5]; ring

/-- Full normalized second-factor transfer from the central-binomial lift.
The two displayed functions are local polynomial abbreviations, not definitions. -/
theorem normalized_block (c e f d : ℕ → ZMod 125)
    (hc : ∀ j, c j=((2*j).choose j:ZMod 125))
    (ht : ∀ a j : ℕ, j<125 → c (125*a+j)=c a*
      (c j+5*(a:ZMod 125)*e j+25*(a.choose 2:ZMod 125)*f j+
        75*d j*(a:ZMod 125)*(a+1)*(a+2)))
    (u : ℕ) (b : Fin 2) (r : ℕ) (hr : r < 125) :
    let F : ℕ → ZMod 125 := fun j =>
      c j+5*(u:ZMod 125)*e j+25*(u.choose 2:ZMod 125)*f j+
        75*d j*(u:ZMod 125)*(u+1)*(u+2)
    let L : ℕ → ZMod 125 := fun j => c j+5*(u:ZMod 125)*e j
    ((T (125*(2*u+b.val)+r) 5 (-5)^2/(5:ℤ)^(125*(2*u+b.val)+r):ℤ):ZMod 125) =
      (c u)^2 *
      (if (b.val+r)%2=0 then
        (F ((125*b.val+r)/2))^2-
          10*(r.choose 2:ZMod 125)*L ((125*b.val+r)/2)*L ((125*b.val+r)/2-1)+
          25*(r.choose 2:ZMod 125)^2*(c ((125*b.val+r)/2-1))^2+
          50*(r.choose 4:ZMod 125)*c ((125*b.val+r)/2)*c ((125*b.val+r)/2-2)
       else 5*(r:ZMod 125)^2*(L ((125*b.val+r)/2))^2-
          50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c ((125*b.val+r)/2)*c ((125*b.val+r)/2-1)) := by
  let F : ℕ → ZMod 125 := fun j =>
    c j+5*(u:ZMod 125)*e j+25*(u.choose 2:ZMod 125)*f j+
      75*d j*(u:ZMod 125)*(u+1)*(u+2)
  let L : ℕ → ZMod 125 := fun j => c j+5*(u:ZMod 125)*e j
  let D : ℕ → ZMod 125 := fun j =>
    (u.choose 2:ZMod 125)*f j+3*d j*(u:ZMod 125)*(u+1)*(u+2)
  have hF (j : ℕ) : F j=L j+25*D j := by dsimp [F,L,D]; ring
  have hF' (j : ℕ) : F j=c j+5*((u:ZMod 125)*e j+5*D j) := by
    rw [hF]
    dsimp [L]
    ring
  apply block_of_precision c F L hc u b r hr
  · intro j hj
    exact ht u j hj
  · intro i j
    rw [hF i,hF j]
    exact ten_product _ _ _ _
  · intro i
    rw [hF i]
    exact five_square _ _
  · intro i
    rw [hF' i]
    exact twentyfive_square _ _
  · intro i j
    rw [hF' i,hF' j]
    exact fifty_product _ _ _ _
end Sun125Residues

/-! The polynomial coordinate ring q0+5q1X+25q2X²+25q3X³.
The product law discards only explicit multiples of125. -/
namespace Sun125Poly
open Finset

theorem mul_eval (a b c d e f g h t : ZMod 125) :
    (a+5*b*t+25*c*t^2+25*d*t^3)*(e+5*f*t+25*g*t^2+25*h*t^3) =
      a*e+5*(a*f+b*e)*t+25*(a*g+b*f+c*e)*t^2+25*(a*h+d*e)*t^3 := by
  have hz : (125:ZMod 125)=0 := by decide
  linear_combination ((b*g+c*f)*t^3+(b*h+d*f+5*c*g)*t^4+
    (5*c*h+5*d*g)*t^5+5*d*h*t^6)*hz

set_option maxRecDepth 12000 in
theorem sum_eval (w : ℕ → ZMod 125) (H G : ℕ → Fin 4 → ZMod 125)
    (h0 : ∑ r ∈ range 125, w r*(H r 0*G r 0)=0)
    (h1 : 5*(∑ r ∈ range 125, w r*(H r 0*G r 1+H r 1*G r 0))=0)
    (h2 : 25*(∑ r ∈ range 125, w r*(H r 0*G r 2+H r 1*G r 1+H r 2*G r 0))=0)
    (h3 : 25*(∑ r ∈ range 125, w r*(H r 0*G r 3+H r 3*G r 0))=0)
    (t : ZMod 125) :
    ∑ r ∈ range 125, w r*
      (H r 0+5*H r 1*t+25*H r 2*t^2+25*H r 3*t^3)*
      (G r 0+5*G r 1*t+25*G r 2*t^2+25*G r 3*t^3)=0 := by
  have fac (a b : ZMod 125) (v : ℕ → ZMod 125) :
      (∑ r ∈ range 125,a*v r*b)=a*(∑ r ∈ range 125,v r)*b := by
    rw [←sum_mul,←mul_sum]
  calc
    _ = ∑ r ∈ range 125,
      (w r*(H r 0*G r 0)+5*(w r*(H r 0*G r 1+H r 1*G r 0))*t+
       25*(w r*(H r 0*G r 2+H r 1*G r 1+H r 2*G r 0))*t^2+
       25*(w r*(H r 0*G r 3+H r 3*G r 0))*t^3) := by
      apply sum_congr rfl
      intro r _
      rw [mul_assoc,mul_eval]
      ring
    _ = (∑ r ∈ range 125,w r*(H r 0*G r 0))+
        (5*∑ r ∈ range 125,w r*(H r 0*G r 1+H r 1*G r 0))*t+
        (25*∑ r ∈ range 125,w r*(H r 0*G r 2+H r 1*G r 1+H r 2*G r 0))*t^2+
        (25*∑ r ∈ range 125,w r*(H r 0*G r 3+H r 3*G r 0))*t^3 := by
      simp only [sum_add_distrib]
      rw [fac,fac,fac]
    _ = 0 := by rw [h0,h1,h2,h3]; ring
end Sun125Poly



namespace Sun125
open Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem choose_fast (n m : ℕ) : (n.choose m:ZMod 125)=
    if m≤n then ((n.factorial/(m.factorial*(n-m).factorial):ℕ):ZMod 125) else 0 := by
  split_ifs with h
  · rw [Nat.choose_eq_factorial_div_factorial h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl

set_option maxRecDepth 12000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem moment_cancel_poly (c e f d : ℕ → ZMod 125)
    (hc : ∀ r, c r=((2*r).choose r : ZMod 125))
    (he : ∀ r : ℕ, e r=(([0,0,0,0,0,10,20,10,0,0,10,20,10,0,0,15,5,15,0,0,15,5,15,0,0,2,4,12,15,15,19,3,4,15,15,2,19,2,0,0,0,0,0,0,0,0,0,0,0,0,17,9,2,15,15,9,8,19,15,15,2,19,2,0,0,15,5,15,0,0,15,5,15,0,0,8,16,23,10,10,6,22,21,10,10,13,11,13,0,0,20,15,20,0,0,20,15,20,0,0,23,21,13,10,10,16,17,6,10,10,8,1,8,0,0,15,5,15,0,0,15,5,15,0,0] : List ℕ)[r]! : ℕ))
    (hf : ∀ r : ℕ, f r=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,4,0,0,3,1,3,0,0,4,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,2,0,0,4,3,4,0,0,2,4,2,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[r]! : ℕ))
    (hd : ∀ r : ℕ, d r=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,0,0,2,4,2,0,0,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[r]! : ℕ))
    (u : ZMod 125) (b moment : Fin 2) :
    let F (z : ZMod 125) (j : ℕ) :=
      c j+5*z*e j+25*(63*z*(z-1))*f j+75*d j*z*(z+1)*(z+2)
    let L (z : ZMod 125) (j : ℕ) := c j+5*z*e j
    ∑ r ∈ range 125, (if moment=0 then 1 else 5*(r:ZMod 125))*486^(124-r) *
      (F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
        100*(r.choose 2:ZMod 125)*c (r-2)) *
      (let s := (125*b.val+r)/2
       if (125*b.val+r)%2=0 then
         F u s^2-10*(r.choose 2:ZMod 125)*L u s*L u (s-1)+
           25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
             2*(r.choose 4:ZMod 125)*c s*c (s-2))
       else 5*(r:ZMod 125)^2*L u s^2-
         50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1)) = 0 := by
  let F (z : ZMod 125) (j : ℕ) :=
    c j+5*z*e j+25*(63*z*(z-1))*f j+75*d j*z*(z+1)*(z+2)
  let L (z : ZMod 125) (j : ℕ) := c j+5*z*e j
  let E (q : Fin 4 → ZMod 125) := q 0+5*q 1*u+25*q 2*u^2+25*q 3*u^3
  let M (q v : Fin 4 → ZMod 125) : Fin 4 → ZMod 125 :=
    ![q 0*v 0,q 0*v 1+q 1*v 0,q 0*v 2+q 1*v 1+q 2*v 0,q 0*v 3+q 3*v 0]
  let FV (a z : ZMod 125) (j : ℕ) : Fin 4 → ZMod 125 :=
    ![F z j,
      a*e j+5*63*a*(2*z-1)*f j+15*d j*a*(3*z^2+6*z+2),
      63*a^2*f j+3*d j*a^2*(3*z+3),3*d j*a^3]
  let LV (a z : ZMod 125) (j : ℕ) : Fin 4 → ZMod 125 :=
    ![c j+5*z*e j,a*e j,0,0]
  let H (bb : Fin 2) (r : ℕ) (i : Fin 4) :=
    FV 2 bb.val r i-10*(r:ZMod 125)*LV 2 bb.val (r-1) i+
      if i=0 then 100*(r.choose 2:ZMod 125)*c (r-2) else 0
  let G (bb : Fin 2) (r : ℕ) (i : Fin 4) :=
    let s := (125*bb.val+r)/2
    if (125*bb.val+r)%2=0 then
      M (FV 1 0 s) (FV 1 0 s) i-
        10*(r.choose 2:ZMod 125)*M (LV 1 0 s) (LV 1 0 (s-1)) i+
        if i=0 then 25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
          2*(r.choose 4:ZMod 125)*c s*c (s-2)) else 0
    else 5*(r:ZMod 125)^2*M (LV 1 0 s) (LV 1 0 s) i-
      if i=0 then 50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1) else 0
  let w (r : ℕ) : ZMod 125 := (if moment=0 then 1 else 5*(r:ZMod 125))*486^(124-r)
  have hFV (a z : ZMod 125) (j : ℕ) : F (a*u+z) j=E (FV a z j) := by
    dsimp [F,E,FV]
    ring
  have hLV (a z : ZMod 125) (j : ℕ) : L (a*u+z) j=E (LV a z j) := by
    dsimp [L,E,LV]
    ring
  have hFu (j : ℕ) : F u j=E (FV 1 0 j) := by simpa using hFV 1 0 j
  have hLu (j : ℕ) : L u j=E (LV 1 0 j) := by simpa using hLV 1 0 j
  have hM (q v : Fin 4 → ZMod 125) : E q*E v=E (M q v) := by
    exact Sun125Poly.mul_eval _ _ _ _ _ _ _ _ _
  have hH (r : ℕ) :
      F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
        100*(r.choose 2:ZMod 125)*c (r-2)=E (H b r) := by
    rw [hFV,hLV]
    dsimp [H,E]
    ring
  have hG (r : ℕ) :
      (let s := (125*b.val+r)/2
       if (125*b.val+r)%2=0 then
         F u s^2-10*(r.choose 2:ZMod 125)*L u s*L u (s-1)+
           25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
             2*(r.choose 4:ZMod 125)*c s*c (s-2))
       else 5*(r:ZMod 125)^2*L u s^2-
         50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1))=E (G b r) := by
    let s := (125*b.val+r)/2
    have hFF := hM (FV 1 0 s) (FV 1 0 s)
    have hLL := hM (LV 1 0 s) (LV 1 0 (s-1))
    have hLS := hM (LV 1 0 s) (LV 1 0 s)
    change (if (125*b.val+r)%2=0 then _ else _)=_
    split_ifs with hp
    · simp only [hFu,hLu]
      dsimp [G,E]
      simp only [if_pos hp]
      dsimp [E] at hFF hLL
      linear_combination hFF-10*(r.choose 2:ZMod 125)*hLL
    · simp only [hLu]
      dsimp [G,E]
      simp only [if_neg hp]
      dsimp [E] at hLS
      linear_combination 5*(r:ZMod 125)^2*hLS
  have h0 (bb : Fin 2) : ∑ r ∈ range 125,w r*(H bb r 0*G bb r 0)=0 := by
    fin_cases bb <;> fin_cases moment <;>
      simp only [w,H,G,M,FV,LV,F,hc,choose_fast,he,hf,hd] <;> decide +kernel
  have h1 (bb : Fin 2) : 5*(∑ r ∈ range 125,w r*(H bb r 0*G bb r 1+H bb r 1*G bb r 0))=0 := by
    fin_cases bb <;> fin_cases moment <;>
      simp only [w,H,G,M,FV,LV,F,hc,choose_fast,he,hf,hd] <;> decide +kernel
  have h2 (bb : Fin 2) : 25*(∑ r ∈ range 125,w r*(H bb r 0*G bb r 2+H bb r 1*G bb r 1+H bb r 2*G bb r 0))=0 := by
    fin_cases bb <;> fin_cases moment <;>
      simp only [w,H,G,M,FV,LV,F,hc,choose_fast,he,hf,hd] <;> decide +kernel
  have h3 (bb : Fin 2) : 25*(∑ r ∈ range 125,w r*(H bb r 0*G bb r 3+H bb r 3*G bb r 0))=0 := by
    fin_cases bb <;> fin_cases moment <;>
      simp only [w,H,G,M,FV,LV,F,hc,choose_fast,he,hf,hd] <;> decide +kernel
  change ∑ r ∈ range 125,w r*
    (F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
      100*(r.choose 2:ZMod 125)*c (r-2))*_=0
  have hh := Sun125Poly.sum_eval w (H b) (G b) (h0 b) (h1 b) (h2 b) (h3 b) u
  change (∑ r ∈ range 125,w r*E (H b r)*E (G b r))=0 at hh
  convert hh using 1
  apply sum_congr rfl
  intro r _
  rw [hH,hG]
end Sun125

namespace Sun125
open Finset
set_option maxHeartbeats 0 in
theorem weighted_cancel_poly (c e f d : ℕ → ZMod 125)
    (hc : ∀ r, c r=((2*r).choose r : ZMod 125))
    (he : ∀ r : ℕ, e r=(([0,0,0,0,0,10,20,10,0,0,10,20,10,0,0,15,5,15,0,0,15,5,15,0,0,2,4,12,15,15,19,3,4,15,15,2,19,2,0,0,0,0,0,0,0,0,0,0,0,0,17,9,2,15,15,9,8,19,15,15,2,19,2,0,0,15,5,15,0,0,15,5,15,0,0,8,16,23,10,10,6,22,21,10,10,13,11,13,0,0,20,15,20,0,0,20,15,20,0,0,23,21,13,10,10,16,17,6,10,10,8,1,8,0,0,15,5,15,0,0,15,5,15,0,0] : List ℕ)[r]! : ℕ))
    (hf : ∀ r : ℕ, f r=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,4,0,0,3,1,3,0,0,4,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,2,0,0,4,3,4,0,0,2,4,2,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[r]! : ℕ))
    (hd : ∀ r : ℕ, d r=(([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,0,0,2,4,2,0,0,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[r]! : ℕ))
    (u : ZMod 125) (b : Fin 2) :
    let F (z : ZMod 125) (j : ℕ) :=
      c j+5*z*e j+25*(63*z*(z-1))*f j+75*d j*z*(z+1)*(z+2)
    let L (z : ZMod 125) (j : ℕ) := c j+5*z*e j
    ∑ r ∈ range 125, (840*(r:ZMod 125)+197)*486^(124-r) *
      (F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
        100*(r.choose 2:ZMod 125)*c (r-2)) *
      (let s := (125*b.val+r)/2
       if (125*b.val+r)%2=0 then
         F u s^2-10*(r.choose 2:ZMod 125)*L u s*L u (s-1)+
           25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
             2*(r.choose 4:ZMod 125)*c s*c (s-2))
       else 5*(r:ZMod 125)^2*L u s^2-
         50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1)) = 0 := by
  have h0 := moment_cancel_poly c e f d hc he hf hd u b 0
  have h1 := moment_cancel_poly c e f d hc he hf hd u b 1
  dsimp only at h0 h1 ⊢
  let F (z : ZMod 125) (j : ℕ) :=
    c j+5*z*e j+25*(63*z*(z-1))*f j+75*d j*z*(z+1)*(z+2)
  let L (z : ZMod 125) (j : ℕ) := c j+5*z*e j
  calc
    _ = 197*(∑ r ∈ range 125, (1 : ZMod 125)*486^(124-r) *
      (F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
        100*(r.choose 2:ZMod 125)*c (r-2)) *
      (let s := (125*b.val+r)/2
       if (125*b.val+r)%2=0 then
         F u s^2-10*(r.choose 2:ZMod 125)*L u s*L u (s-1)+
           25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
             2*(r.choose 4:ZMod 125)*c s*c (s-2))
       else 5*(r:ZMod 125)^2*L u s^2-
         50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1)))+168*(∑ r ∈ range 125, (5*(r:ZMod 125))*486^(124-r) *
      (F (2*u+b.val) r-10*(r:ZMod 125)*L (2*u+b.val) (r-1)+
        100*(r.choose 2:ZMod 125)*c (r-2)) *
      (let s := (125*b.val+r)/2
       if (125*b.val+r)%2=0 then
         F u s^2-10*(r.choose 2:ZMod 125)*L u s*L u (s-1)+
           25*((r.choose 2:ZMod 125)^2*c (s-1)^2+
             2*(r.choose 4:ZMod 125)*c s*c (s-2))
       else 5*(r:ZMod 125)^2*L u s^2-
         50*(r:ZMod 125)*(r.choose 3:ZMod 125)*c s*c (s-1))) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro r _
      ring
    _ = 0 := by simpa using congrArg₂ (fun x y : ZMod 125 => 197*x+168*y) h0 h1
end Sun125




namespace Sun125
open OMA.S_oeis_a329107 Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Every affine weight with slope divisible by five has the same 125-divisibility. -/
theorem arbitrary_weight_dvd (α β : ℤ) (n : ℕ) (hn : 125∣n) :
    (125 : ℤ) ∣ ∑ k ∈ range n, (α+5*β*(k:ℤ))*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k) := by
  let c (j : ℕ) : ZMod 125 := (2*j).choose j
  let e (j : ℕ) : ZMod 125 := (([0,0,0,0,0,10,20,10,0,0,10,20,10,0,0,15,5,15,0,0,15,5,15,0,0,2,4,12,15,15,19,3,4,15,15,2,19,2,0,0,0,0,0,0,0,0,0,0,0,0,17,9,2,15,15,9,8,19,15,15,2,19,2,0,0,15,5,15,0,0,15,5,15,0,0,8,16,23,10,10,6,22,21,10,10,13,11,13,0,0,20,15,20,0,0,20,15,20,0,0,23,21,13,10,10,16,17,6,10,10,8,1,8,0,0,15,5,15,0,0,15,5,15,0,0] : List ℕ)[j]! : ℕ)
  let f (j : ℕ) : ZMod 125 := (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,4,0,0,3,1,3,0,0,4,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,2,0,0,4,3,4,0,0,2,4,2,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[j]! : ℕ)
  let d (j : ℕ) : ZMod 125 := (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,0,0,2,4,2,0,0,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[j]! : ℕ)
  let first (k : ℕ) : ZMod 125 := (((-1:ℤ)^k*T k 8 1 : ℤ) : ZMod 125)
  let second (k : ℕ) : ZMod 125 := ((T k 5 (-5)^2/(5:ℤ)^k : ℤ) : ZMod 125)
  have transfer := central_transfer c e f d (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  have choose_two_field (j : ℕ) :
      (j.choose 2 : ZMod 125)=63*(j : ZMod 125)*((j : ZMod 125)-1) := by
    cases j with
    | zero => norm_num
    | succ j => simpa using choose_two_value (j+1)
  have half_sum (u : ℕ) (b moment : Fin 2) :
      ∑ r ∈ range 125, (if moment=0 then 1 else 5*(r : ZMod 125))*486^(124-r)*
        first (125*(2*u+b.val)+r)*second (125*(2*u+b.val)+r)=0 := by
    have hz := moment_cancel_poly c e f d (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (u : ZMod 125) b moment
    have hsum := congrArg (fun x : ZMod 125 => (c (2*u+b.val)*(c u)^2)*x) hz
    rw [mul_zero] at hsum
    refine Eq.trans ?_ hsum
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    have hH := signed_block c e f d (fun _ => rfl) transfer (2*u+b.val) r (mem_range.mp hr)
    have hB := Sun125Residues.normalized_block c e f d (fun _ => rfl) transfer u b r (mem_range.mp hr)
    dsimp only [first,second]
    rw [hH,hB]
    rw [choose_two_field (2*u+b.val),choose_two_field u]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hparity : (b.val+r)%2=(125*b.val+r)%2 := by omega
    rw [hparity]
    split_ifs <;> ring
  have consecutive_block (a : ℕ) (moment : Fin 2) :
      ∑ r ∈ range 125,
        (if moment=0 then 1 else 5*(((125*a+r)%125 : ℕ) : ZMod 125))*486^(124-(125*a+r)%125)*
          first (125*a+r)*second (125*a+r)=0 := by
    let b : Fin 2 := ⟨a%2,Nat.mod_lt _ (by decide)⟩
    have ha : a=2*(a/2)+b.val := by dsimp [b]; omega
    calc
      _ = ∑ r ∈ range 125, (if moment=0 then 1 else 5*(r : ZMod 125))*486^(124-r)*
          first (125*(2*(a/2)+b.val)+r)*second (125*(2*(a/2)+b.val)+r) := by
        apply sum_congr rfl
        intro r hr
        have hm : (125*a+r)%125=r := by
          have hrr := mem_range.mp hr
          omega
        rw [hm]
        nth_rw 1 [ha]
        nth_rw 2 [ha]
      _ = 0 := half_sum _ _ moment
  have blocks_total (q : ℕ) (moment : Fin 2) :
      ∑ k ∈ range (125*q), (if moment=0 then 1 else 5*((k%125 : ℕ) : ZMod 125))*486^(124-k%125)*
        first k*second k=0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,sum_range_add,ih,consecutive_block q moment,zero_add]
  have total_moment (moment : Fin 2) :
      ∑ k ∈ range n, (if moment=0 then 1 else 5*(k : ZMod 125))*486^(n-1-k)*
        first k*second k=0 := by
    calc
      _ = ∑ k ∈ range n, (if moment=0 then 1 else 5*((k%125 : ℕ) : ZMod 125))*
          486^(124-k%125)*first k*second k := by
        apply sum_congr rfl
        intro k hk
        have heq : 125*(k/125)+k%125=k := by omega
        have hcast : (k : ZMod 125)=((k%125 : ℕ) : ZMod 125) := by
          nth_rw 1 [←heq]
          exact cast_digit _ _
        rw [hcast]
        have hpow : (486 : ZMod 125)^(n-1-k)=486^(124-k%125) := by
          obtain ⟨q,rfl⟩ := hn
          have hbound := mem_range.mp hk
          rw [show 125*q-1-k=125*(q-(k/125+1))+(124-k%125) by omega,
            pow_add,pow_mul,show (486:ZMod 125)^125=1 by decide,one_pow,one_mul]
        rw [hpow]
      _ = 0 := by obtain ⟨q,rfl⟩ := hn; exact blocks_total q moment
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).mp
  rw [Int.cast_sum]
  have hz0 := total_moment 0
  have hz1 := total_moment 1
  simp only [reduceIte,Fin.isValue] at hz0 hz1
  calc
    _ = (α : ZMod 125)*(∑ k ∈ range n, 486^(n-1-k)*first k*second k)+
        (β : ZMod 125)*(∑ k ∈ range n, 5*(k : ZMod 125)*486^(n-1-k)*first k*second k) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      dsimp only [first,second]
      push_cast
      ring
    _ = 0 := by simpa using congrArg₂ (fun x y : ZMod 125 => (α : ZMod 125)*x+(β : ZMod 125)*y) hz0 hz1

end Sun125
namespace Sun125
open OMA.S_oeis_a329107 Finset

/-- The third factor of five is unconditional at every multiple of125. -/
theorem one_twenty_five_dvd (n : ℕ) (hn : 125∣n) :
    (125 : ℤ) ∣ ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k) := by
  have h := arbitrary_weight_dvd 197 168 n hn
  convert h using 1
  apply sum_congr rfl
  intro k _
  ring
end Sun125


/-! Uniform weighted Cartier transfer modulo 25.
The operators used in its proof are local constructions; there are no new
global helper definitions or new hypotheses in the registered reduction. -/
open Polynomial Finset OMA.S_oeis_a329107
namespace SunCartier

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem weighted_sum_transfer (n : ℕ) : (25:ℤ) ∣
    (∑ k ∈ range (5*n),(840*(k:ℤ)+197)*(-1:ℤ)^k*486^(5*n-1-k)*T k 8 1*
      (T k 5 (-5)^2/5^k)) -
    5*(∑ k ∈ range n,(840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*T k 8 1*
      (T k 5 (-5)^2/5^k)) := by
  classical
  -- GroupAlgebra
  let phi {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) : AddMonoidAlgebra K G →ₐ[K] AddMonoidAlgebra K G :=
    AddMonoidAlgebra.mapDomainAlgHom K K f
  
  let cartier {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) (hf : Function.Injective f) :
      AddMonoidAlgebra K G →ₗ[K] AddMonoidAlgebra K G :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain f hf ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  
  let constantTerm {K G : Type} [CommRing K] [AddCommGroup G] : AddMonoidAlgebra K G →ₗ[K] K :=
    (Finsupp.lapply 0).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  
  have phi_single {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) (g : G) (c : K) :
      phi f (AddMonoidAlgebra.single g c)=AddMonoidAlgebra.single (f g) c := by simp [phi]
  
  have cartier_coefficient {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) (hf : Function.Injective f)
      (u : AddMonoidAlgebra K G) (g : G) :
      (cartier f hf u).coeff g=u.coeff (f g) := rfl
  
  have constantTerm_apply {K G : Type} [CommRing K] [AddCommGroup G] (u : AddMonoidAlgebra K G) :
      constantTerm u=u.coeff 0 := rfl
  
  have cartier_mul_left {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) (hf : Function.Injective f)
      (u v : AddMonoidAlgebra K G) :
      cartier f hf (phi f u*v)=u*cartier f hf v := by
    induction u using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add,add_mul,hu,hw]
    | single g c =>
      ext h
      simp only [cartier_coefficient,phi_single,AddMonoidAlgebra.coeff_single_mul_apply]
      simp only [map_add,map_neg]
  
  have cartier_adjoint {K G : Type} [CommRing K] [AddCommGroup G] (f : G →+ G) (hf : Function.Injective f)
      (u v : AddMonoidAlgebra K G) :
      constantTerm (phi f u*v)=constantTerm (u*cartier f hf v) := by
    have h := congrArg (fun w : AddMonoidAlgebra K G => w.coeff 0) (cartier_mul_left f hf u v)
    simpa only [cartier_coefficient,map_zero,constantTerm_apply] using h

  -- EulerAlgebra
  let eulerLinear {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) : AddMonoidAlgebra K G →ₗ[K] AddMonoidAlgebra K G := by
    classical
    exact {
      toFun := fun u => .ofCoeff (Finsupp.onFinset u.coeff.support
        (fun g => h g*u.coeff g) (fun g hg => by
          apply Finsupp.mem_support_iff.mpr
          intro hz
          rw [hz,mul_zero] at hg
          exact hg rfl))
      map_add' := fun u v => by
        ext g
        change h g*(u+v).coeff g=h g*u.coeff g+h g*v.coeff g
        simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using mul_add (h g) (u.coeff g) (v.coeff g)
      map_smul' := fun c u => by
        ext g
        change h g*(c • u).coeff g=c • (h g*u.coeff g)
        simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
        ring }
  
  have euler_coefficient {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) (u : AddMonoidAlgebra K G) (g : G) :
      (eulerLinear h u).coeff g=h g*u.coeff g := rfl
  
  have euler_single {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) (g : G) (c : K) :
      eulerLinear h (AddMonoidAlgebra.single g c)=AddMonoidAlgebra.single g (h g*c) := by
    ext k
    simp only [euler_coefficient]
    by_cases hk : g=k <;> simp [hk]
  
  have euler_mul {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) (u v : AddMonoidAlgebra K G) :
      eulerLinear h (u*v)=u*eulerLinear h v+v*eulerLinear h u := by
    induction u using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw =>
      simp only [add_mul,map_add,hu,hw,mul_add]
      ring
    | single g c =>
      induction v using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add v w hv hw =>
        simp only [mul_add,map_add,hv,hw,add_mul]
        ring
      | single k d =>
        rw [AddMonoidAlgebra.single_mul_single,euler_single,euler_single,euler_single,
          AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,add_comm k g,←AddMonoidAlgebra.single_add,map_add]
        congr 1
        ring
  
  let eulerDerivation {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) :
      Derivation K (AddMonoidAlgebra K G) (AddMonoidAlgebra K G) := {
    toLinearMap := eulerLinear h
    map_one_eq_zero' := by
      rw [show (1:AddMonoidAlgebra K G)=AddMonoidAlgebra.single 0 1 by rfl,euler_single,map_zero,zero_mul,AddMonoidAlgebra.single_zero]
    leibniz' := fun u v => by simpa only [smul_eq_mul] using euler_mul h u v
  
  }
  have eulerDerivation_apply {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) (u : AddMonoidAlgebra K G) :
      eulerDerivation h u=eulerLinear h u := rfl
  
  have euler_constantTerm_zero {K G : Type} [CommRing K] [AddCommGroup G] (h : G →+ K) (u : AddMonoidAlgebra K G) :
      constantTerm (eulerDerivation h u)=0 := by
    simp only [constantTerm_apply,eulerDerivation_apply,euler_coefficient,map_zero,zero_mul]

  -- Embedding
  
  let zVar (K : Type) [CommRing K] : (AddMonoidAlgebra K (ℤ × ℤ × ℤ)) := AddMonoidAlgebra.single (1,0,0) 1
  let tVar (K : Type) [CommRing K] : (AddMonoidAlgebra K (ℤ × ℤ × ℤ)) := AddMonoidAlgebra.single (0,1,0) 1
  let xVar (K : Type) [CommRing K] : (AddMonoidAlgebra K (ℤ × ℤ × ℤ)) := AddMonoidAlgebra.single (0,0,1) 1
  
  let embed (K : Type) [CommRing K] : K[X][X][X] →+* (AddMonoidAlgebra K (ℤ × ℤ × ℤ)) :=
    eval₂RingHom (eval₂RingHom (eval₂RingHom (algebraMap K ((AddMonoidAlgebra K (ℤ × ℤ × ℤ)))) (tVar K)) (xVar K)) (zVar K)
  
  have scalar_single {K : Type} [CommRing K] (c : K) :
      algebraMap K ((AddMonoidAlgebra K (ℤ × ℤ × ℤ))) c=AddMonoidAlgebra.single 0 c := rfl
  
  have embed_monomial {K : Type} [CommRing K] (a b c : ℕ) (d : K) :
      embed K (monomial a (monomial b (monomial c d)))=
        AddMonoidAlgebra.single ((a:ℤ),(c:ℤ),(b:ℤ)) d := by
    simp [embed,zVar,tVar,xVar,scalar_single,eval₂_monomial,AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
  
  have embed_coefficient_nat {K : Type} [CommRing K] (P : K[X][X][X]) (a b c : ℕ) :
      (embed K P).coeff ((a:ℤ),(b:ℤ),(c:ℤ))=((P.coeff a).coeff c).coeff b := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_add,hp,hq]
    | monomial n p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_add] using congrArg₂ (·+·) hp hq
      | monomial m p =>
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simpa only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_add] using congrArg₂ (·+·) hp hq
        | monomial l d =>
          rw [embed_monomial]
          by_cases hn : n=a <;> by_cases hm : m=c <;> by_cases hl : l=b <;>
            simp [coeff_monomial,AddMonoidAlgebra.coeff_single,
              Prod.mk.injEq,hn,hm,hl]
  
  have embed_negative {K : Type} [CommRing K] (P : K[X][X][X]) (g : (ℤ × ℤ × ℤ))
      (hg : g.1<0 ∨ g.2.1<0 ∨ g.2.2<0) : (embed K P).coeff g=0 := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,add_zero]
    | monomial n p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,zero_add] using congrArg₂ (·+·) hp hq
      | monomial m p =>
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simpa only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,zero_add] using congrArg₂ (·+·) hp hq
        | monomial l d =>
          rw [embed_monomial,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
          apply if_neg
          intro he
          have h1 := congrArg Prod.fst he
          have h2 := congrArg (fun v : (ℤ × ℤ × ℤ) => v.2.1) he
          have h3 := congrArg (fun v : (ℤ × ℤ × ℤ) => v.2.2) he
          dsimp only at h1 h2 h3
          omega

  -- Coefficients
  have shifted_coefficient {R : Type} [CommRing R] (b : R) (n k : ℕ) :
      (((X+1)^2+C b*X : R[X])^n).coeff k =
        ∑ i ∈ range (n+1), b^i*(n.choose i : R)*
          (if i≤k then ((2*(n-i)).choose (k-i) : R) else 0) := by
    rw [show (X+1)^2+C b*X=(C b*X+(X+1)^2 : R[X]) by ring,
      add_pow,finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have ht : (C b*X)^i*((X+1)^2)^(n-i)*((n.choose i : ℕ):R[X]) =
        C (b^i*(n.choose i : R))*((X+1)^(2*(n-i))*X^i) := by
      rw [mul_pow,←pow_mul]
      simp only [map_mul,map_pow,map_natCast]
      ring
    rw [ht,coeff_C_mul,coeff_mul_X_pow']
    split_ifs <;> simp only [coeff_X_add_one_pow,mul_zero]
  
  have kernel_power {R : Type} [CommRing R] (K : R[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n : ℕ) :
      K^n = ∑ i ∈ range (n+1),
        C (C ((9:R)^i*(-1)^(n-i)*(n.choose i : R))*X^i*(X+1)^(2*(n-i)))*
          (X+1)^(n+(n-i)) := by
    have hf : K=(X+1)*(C (9*X)+C (-(X+1)^2)*(X+1)) := by
      rw [hK]
      simp only [map_neg,map_add,map_sub,map_pow,map_mul,map_one,map_ofNat]
      ring
    rw [hf,mul_pow,add_pow (C (9*X) : R[X][X]) (C (-(X+1)^2)*(X+1)),mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i≤n := by simpa using hi
    rw [mul_pow,←map_pow,←map_pow]
    rw [pow_add]
    rw [neg_pow]
    simp only [mul_pow,←pow_mul,map_mul,map_pow,map_neg,map_natCast,map_one,map_ofNat]
    ring
  
  have kernel_coefficient {R : Type} [CommRing R] (K : R[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n k l : ℕ) :
      ((K^n).coeff k).coeff l =
        ∑ i ∈ range (n+1), (9:R)^i*(-1)^(n-i)*(n.choose i : R)*
          ((2*n-i).choose k : R)*
          (if i≤l then ((2*(n-i)).choose (l-i) : R) else 0) := by
    rw [kernel_power K hK,finsetSum_coeff,finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have hi' : i≤n := by simpa using hi
    rw [show n+(n-i)=2*n-i by omega,coeff_C_mul,coeff_X_add_one_pow]
    have hcast : (((2*n-i).choose k : ℕ) : R[X])=C (((2*n-i).choose k : ℕ) : R) := by simp
    rw [mul_comm,hcast,coeff_C_mul]
    have ht : C ((9:R)^i*(-1)^(n-i)*(n.choose i : R))*X^i*(X+1)^(2*(n-i)) =
        C ((9:R)^i*(-1)^(n-i)*(n.choose i : R))*((X+1)^(2*(n-i))*X^i) := by
      simp only [map_mul,map_pow,map_neg,map_one,map_ofNat,map_natCast]
      ring
    rw [ht,coeff_C_mul,coeff_mul_X_pow']
    split_ifs <;> simp only [coeff_X_add_one_pow,mul_zero]
    all_goals ring
  
  have shifted_coefficient_outside {R : Type} [CommRing R] (b : R) (n k : ℕ)
      (hk : 2*n<k) : (((X+1)^2+C b*X : R[X])^n).coeff k=0 := by
    rw [shifted_coefficient]
    apply sum_eq_zero
    intro i hi
    have hin : i≤n := by simpa using hi
    rw [if_pos (by omega : i≤k),Nat.choose_eq_zero_of_lt (by omega : 2*(n-i)<k-i)]
    simp
  
  have kernel_coefficient_outside {R : Type} [CommRing R] (K : R[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n k l : ℕ)
      (hbound : 2*n<k ∨ 2*n<l) : ((K^n).coeff k).coeff l=0 := by
    rw [kernel_coefficient K hK]
    apply sum_eq_zero
    intro i hi
    have hin : i≤n := by simpa using hi
    rcases hbound with hk | hl
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*n-i<k)]
      simp
    · rw [if_pos (by omega : i≤l),Nat.choose_eq_zero_of_lt (by omega : 2*(n-i)<l-i)]
      simp

  -- PolynomialModel
  let mainPoly {R : Type} [CommRing R] (K : R[X][X]) : R[X][X][X] :=
    C K*Polynomial.map ((Polynomial.C : R[X] →+* R[X][X]).comp
      (Polynomial.C : R →+* R[X])) ((X+1)^2-10*X)
  
  let lambda {R : Type} [CommRing R] (K : R[X][X]) : (AddMonoidAlgebra R (ℤ × ℤ × ℤ)) :=
    AddMonoidAlgebra.single (-1,-1,-1) 1*embed R (mainPoly K)
  
  have mainPoly_coefficient {R : Type} [CommRing R] (K : R[X][X]) (n a b c : ℕ) :
      (((mainPoly K^n).coeff a).coeff c).coeff b =
        (((X+1)^2-10*X : R[X])^n).coeff a*((K^n).coeff c).coeff b := by
    have hp : mainPoly K^n=C (K^n)*Polynomial.map
        ((Polynomial.C : R[X] →+* R[X][X]).comp (Polynomial.C : R →+* R[X]))
        (((X+1)^2-10*X)^n) := by
      calc
        _ = (C K : R[X][X][X])^n*(Polynomial.map
            ((Polynomial.C : R[X] →+* R[X][X]).comp (Polynomial.C : R →+* R[X]))
            ((X+1)^2-10*X))^n := by
          simpa only [mainPoly] using (_root_.mul_pow (C K : R[X][X][X])
            (Polynomial.map ((Polynomial.C : R[X] →+* R[X][X]).comp (Polynomial.C : R →+* R[X]))
              ((X+1)^2-10*X)) n)
        _ = _ := by rw [←map_pow,←Polynomial.map_pow]
    rw [hp,coeff_C_mul,coeff_map]
    change (((K^n)*C (C ((((X+1)^2-10*X : R[X])^n).coeff a))).coeff c).coeff b = _
    rw [mul_comm (K^n),coeff_C_mul,coeff_C_mul]
  
  have lambda_coefficient {R : Type} [CommRing R] (K : R[X][X]) (n : ℕ) (g : (ℤ × ℤ × ℤ)) :
      ((lambda K)^n).coeff g=(embed R (mainPoly K^n)).coeff
        (g.1+n,g.2.1+n,g.2.2+n) := by
    dsimp only [lambda]
    rw [mul_pow,AddMonoidAlgebra.single_pow,one_pow,←map_pow,
      AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
    congr 1
    ext <;> simp <;> ring
  
  have embed_coefficient_nonnegative {R : Type} [CommRing R] (P : R[X][X][X]) (g : (ℤ × ℤ × ℤ))
      (hg : 0≤g.1 ∧ 0≤g.2.1 ∧ 0≤g.2.2) :
      (embed R P).coeff g=((P.coeff g.1.toNat).coeff g.2.2.toNat).coeff g.2.1.toNat := by
    rcases g with ⟨z,t,x⟩
    rcases hg with ⟨hz,ht,hx⟩
    have hz' : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
    have ht' : (t.toNat:ℤ)=t := Int.toNat_of_nonneg ht
    have hx' : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx
    simpa only [hz',ht',hx'] using embed_coefficient_nat P z.toNat t.toNat x.toNat
  
  have lambda_coefficient_nat {R : Type} [CommRing R] (K : R[X][X])
      (n a b c : ℕ) :
      ((lambda K)^n).coeff ((a:ℤ)-n,(b:ℤ)-n,(c:ℤ)-n)=
        (((X+1)^2-10*X : R[X])^n).coeff a*((K^n).coeff c).coeff b := by
    rw [lambda_coefficient]
    simp only [sub_add_cancel]
    rw [embed_coefficient_nat,mainPoly_coefficient]

  -- FiniteEuler
  have signed_coefficient {R : Type} [CommRing R] (n k : ℕ) :
      (((X+1)^2-10*X : R[X])^n).coeff k =
        ∑ i ∈ range (n+1), (-10:R)^i*(n.choose i : R)*
          (if i≤k then ((2*(n-i)).choose (k-i) : R) else 0) := by
    simpa only [map_neg,map_ofNat,sub_eq_add_neg,neg_mul] using shifted_coefficient (-10:R) n k
  
  have choose_fast (n k : ℕ) : (n.choose k : ZMod 25)=
      if k≤n then ((n.factorial/(k.factorial*(n-k).factorial) : ℕ) : ZMod 25) else 0 := by
    split_ifs with h
    · rw [Nat.choose_eq_factorial_div_factorial h]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      rfl
  
  
  have cartier_euler_cells (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1)))
      (i j k : Fin 3) :
      (∑ r ∈ range 5, (840*(r:ZMod 25)+197)*486^(4-r)*
        (((X+1)^2-10*X : (ZMod 25)[X])^(5+r)).coeff (r+5*i.val)*
        ((K^(5+r)).coeff (r+5*k.val)).coeff (r+5*j.val)) =
        (10+20*((k.val : ZMod 25)-1))*
          (((X+1)^2-10*X : (ZMod 25)[X])^1).coeff i.val*
          ((K^1).coeff k.val).coeff j.val := by
    simp only [signed_coefficient,kernel_coefficient K hK,choose_fast]
    revert i j k
    decide +kernel
  
  have signed_coefficient_outside {R : Type} [CommRing R] (n k : ℕ)
      (hk : 2*n<k) : (((X+1)^2-10*X : R[X])^n).coeff k=0 := by
    simpa only [map_neg,map_ofNat,sub_eq_add_neg,neg_mul] using shifted_coefficient_outside (-10:R) n k hk
  
  
  have cartier_euler_coefficients (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1)))
      (i j k : ℕ) :
      (∑ r ∈ range 5, (840*(r:ZMod 25)+197)*486^(4-r)*
        (((X+1)^2-10*X : (ZMod 25)[X])^(5+r)).coeff (r+5*i)*
        ((K^(5+r)).coeff (r+5*k)).coeff (r+5*j)) =
        (10+20*((k : ZMod 25)-1))*
          (((X+1)^2-10*X : (ZMod 25)[X])^1).coeff i*
          ((K^1).coeff k).coeff j := by
    by_cases hi : i<3
    · by_cases hj : j<3
      · by_cases hk : k<3
        · exact cartier_euler_cells K hK ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
        · rw [kernel_coefficient_outside K hK 1 k j (Or.inl (by omega)),mul_zero]
          apply sum_eq_zero
          intro r hr
          have hr5 : r<5 := mem_range.mp hr
          rw [kernel_coefficient_outside K hK (5+r) (r+5*k) (r+5*j) (Or.inl (by omega)),mul_zero]
      · rw [kernel_coefficient_outside K hK 1 k j (Or.inr (by omega)),mul_zero]
        apply sum_eq_zero
        intro r hr
        have hr5 : r<5 := mem_range.mp hr
        rw [kernel_coefficient_outside K hK (5+r) (r+5*k) (r+5*j) (Or.inr (by omega)),mul_zero]
    · rw [signed_coefficient_outside 1 i (by omega),mul_zero,zero_mul]
      apply sum_eq_zero
      intro r hr
      have hr5 : r<5 := mem_range.mp hr
      rw [signed_coefficient_outside (5+r) (r+5*i) (by omega),mul_zero,zero_mul]
  
  have weighted_first_five (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) :
      (∑ r ∈ range 5,(840*(r:ZMod 25)+197)*486^(4-r)*
        (((X+1)^2-10*X : (ZMod 25)[X])^r).coeff r*
        ((K^r).coeff r).coeff r)=10 := by
    simp only [signed_coefficient,kernel_coefficient K hK,choose_fast]
    decide +kernel

  -- Support
  have lambda_coefficient_outside {R : Type} [CommRing R] (K : R[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n : ℕ) (g : (ℤ × ℤ × ℤ))
      (hout : ¬(-(n:ℤ)≤g.1 ∧ g.1≤n ∧ -(n:ℤ)≤g.2.1 ∧ g.2.1≤n ∧
        -(n:ℤ)≤g.2.2 ∧ g.2.2≤n)) : ((lambda K)^n).coeff g=0 := by
    rw [lambda_coefficient]
    by_cases hneg : g.1+n<0 ∨ g.2.1+n<0 ∨ g.2.2+n<0
    · exact embed_negative _ _ hneg
    · have hnonneg : 0≤g.1+n ∧ 0≤g.2.1+n ∧ 0≤g.2.2+n := by omega
      rw [embed_coefficient_nonnegative _ _ hnonneg,mainPoly_coefficient]
      have hz : (((g.1+n).toNat : ℕ):ℤ)=g.1+n := Int.toNat_of_nonneg hnonneg.1
      have ht : (((g.2.1+n).toNat : ℕ):ℤ)=g.2.1+n := Int.toNat_of_nonneg hnonneg.2.1
      have hx : (((g.2.2+n).toNat : ℕ):ℤ)=g.2.2+n := Int.toNat_of_nonneg hnonneg.2.2
      have hhigh : (n:ℤ)<g.1 ∨ (n:ℤ)<g.2.1 ∨ (n:ℤ)<g.2.2 := by omega
      rcases hhigh with hh | hh | hh
      · rw [signed_coefficient_outside n (g.1+n).toNat (by omega),zero_mul]
      · rw [kernel_coefficient_outside K hK n (g.2.2+n).toNat (g.2.1+n).toNat
          (Or.inr (by omega)),mul_zero]
      · rw [kernel_coefficient_outside K hK n (g.2.2+n).toNat (g.2.1+n).toNat
          (Or.inl (by omega)),mul_zero]
  
  have lambda_constantTerm {R : Type} [CommRing R] (K : R[X][X]) (n : ℕ) :
      constantTerm ((lambda K)^n)=
        (((X+1)^2-10*X : R[X])^n).coeff n*((K^n).coeff n).coeff n := by
    rw [constantTerm_apply,show (0:(ℤ × ℤ × ℤ))=((0:ℤ),0,0) by rfl]
    simpa only [sub_self] using lambda_coefficient_nat K n n n n
  
  have lambda_five_coefficient {R : Type} [CommRing R] (K : R[X][X]) (r i j k : ℕ) :
      ((lambda K)^(5+r)).coeff
        (5*((i:ℤ)-1),5*((j:ℤ)-1),5*((k:ℤ)-1)) =
        (((X+1)^2-10*X : R[X])^(5+r)).coeff (r+5*i)*
          ((K^(5+r)).coeff (r+5*k)).coeff (r+5*j) := by
    have hi : ((r+5*i:ℕ):ℤ)-((5+r:ℕ):ℤ)=5*((i:ℤ)-1) := by push_cast; ring
    have hj : ((r+5*j:ℕ):ℤ)-((5+r:ℕ):ℤ)=5*((j:ℤ)-1) := by push_cast; ring
    have hk : ((r+5*k:ℕ):ℤ)-((5+r:ℕ):ℤ)=5*((k:ℤ)-1) := by push_cast; ring
    simpa only [hi,hj,hk] using lambda_coefficient_nat K (5+r) (r+5*i) (r+5*j) (r+5*k)

  -- Frobenius25
  let timesFive (G : Type) [AddCommGroup G] : G →+ G := {
    toFun g := 5 • g
    map_zero' := by simp
    map_add' := fun g h => by simp
  
  }
  have timesFive_apply {G : Type} [AddCommGroup G] (g : G) :
      timesFive G g=5 • g := rfl
  
  have scalar_fifth (c : ZMod 25) : ∃ d : ZMod 25,c^5-c=5*d := by
    revert c
    decide +kernel
  
  have frobenius_error {G : Type} [AddCommGroup G] (u : AddMonoidAlgebra (ZMod 25) G) :
      ∃ v : AddMonoidAlgebra (ZMod 25) G,u^5-phi (timesFive G) u=5*v := by
    induction u using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0,by simp⟩
    | add u v hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      refine ⟨a+b+u^4*v+2*u^3*v^2+2*u^2*v^3+u*v^4,?_⟩
      rw [map_add]
      calc
        _ = (u^5-phi (timesFive G) u)+(v^5-phi (timesFive G) v)+
            5*(u^4*v+2*u^3*v^2+2*u^2*v^3+u*v^4) := by ring
        _ = _ := by rw [ha,hb]; ring
    | single g c =>
      obtain ⟨d,hd⟩ := scalar_fifth c
      refine ⟨AddMonoidAlgebra.single (5 • g) d,?_⟩
      rw [AddMonoidAlgebra.single_pow,phi_single,timesFive_apply,←AddMonoidAlgebra.single_sub,hd]
      simp only [AddMonoidAlgebra.ofNat_def,AddMonoidAlgebra.single_mul_single,zero_add]
  
  have frobenius_squarezero {G : Type} [AddCommGroup G]
      (u : AddMonoidAlgebra (ZMod 25) G) : (u^5-phi (timesFive G) u)^2=0 := by
    obtain ⟨v,hv⟩ := frobenius_error u
    have h25 : (25:AddMonoidAlgebra (ZMod 25) G)=0 := by
      simp only [AddMonoidAlgebra.ofNat_def,show (25:ZMod 25)=0 by decide,AddMonoidAlgebra.single_zero]
    rw [hv,mul_pow,show (5:AddMonoidAlgebra (ZMod 25) G)^2=25 by ring,h25,zero_mul]

  -- ConcreteBasic
  have five_injective : Function.Injective (timesFive (ℤ × ℤ × ℤ)) := by
    change Function.Injective (fun g : (ℤ × ℤ × ℤ) => (5:ℕ) • g)
    exact IsAddTorsionFree.nsmul_right_injective (by decide : (5:ℕ)≠0)
  
  let C5 : (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)) →ₗ[ZMod 25] (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)) :=
    cartier (timesFive (ℤ × ℤ × ℤ)) five_injective
  
  let thirdCoordinate : (ℤ × ℤ × ℤ) →+ ZMod 25 := {
    toFun g := g.2.2
    map_zero' := by rfl
    map_add' := fun g h => by simp
  
  }
  let DX : Derivation (ZMod 25) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) :=
    eulerDerivation thirdCoordinate
  
  let blockPoly (K : (ZMod 25)[X][X]) : (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)) :=
    ∑ r ∈ range 5,algebraMap (ZMod 25) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)))
      ((840*(r:ZMod 25)+197)*486^(4-r))*(lambda K)^r
  
  have C5_coefficient (u : (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) (g : (ℤ × ℤ × ℤ)) :
      (C5 u).coeff g=u.coeff (5 • g) := rfl
  
  have DX_coefficient (u : (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) (g : (ℤ × ℤ × ℤ)) :
      (DX u).coeff g=(g.2.2 : ZMod 25)*u.coeff g := rfl
  
  have scalar_coefficient (a : ZMod 25) (u : (AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) (g : (ℤ × ℤ × ℤ)) :
      (algebraMap (ZMod 25) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))) a*u).coeff g=a*u.coeff g := by
    rw [scalar_single,AddMonoidAlgebra.coeff_single_zero_mul]
  
  have blockPoly_coefficient (K : (ZMod 25)[X][X]) (g : (ℤ × ℤ × ℤ)) :
      (blockPoly K).coeff g=∑ r ∈ range 5,(840*(r:ZMod 25)+197)*486^(4-r)*((lambda K)^r).coeff g := by
    classical
    simp [blockPoly]
  
  have C5_blockPoly (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) : C5 (blockPoly K)=10 := by
    ext g
    rw [C5_coefficient,blockPoly_coefficient]
    by_cases hg : g=0
    · subst g
      simp only [nsmul_zero]
      have hct (r : ℕ) : ((lambda K)^r).coeff 0=
          (((X+1)^2-10*X : (ZMod 25)[X])^r).coeff r*((K^r).coeff r).coeff r :=
        lambda_constantTerm K r
      have hright : (10:(AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))).coeff 0=10 := by
        simp only [AddMonoidAlgebra.ofNat_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,↓reduceIte]
      rw [hright]
      simpa only [hct,mul_assoc] using weighted_first_five K hK
    · have hright : (10:(AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ))).coeff g=0 := by
        simp [AddMonoidAlgebra.ofNat_def,AddMonoidAlgebra.coeff_single,hg]
      rw [hright]
      apply sum_eq_zero
      intro r hr
      have hr5 : r<5 := mem_range.mp hr
      have hz : ((lambda K)^r).coeff (5 • g)=0 := by
        apply lambda_coefficient_outside K hK
        intro hb
        simp [nsmul_eq_mul] at hb
        apply hg
        ext <;> dsimp <;> omega
      rw [hz,mul_zero]

  -- ConcreteEuler
  have power_block_coefficient (K : (ZMod 25)[X][X]) (g : (ℤ × ℤ × ℤ)) :
      (C5 ((lambda K)^5*blockPoly K)).coeff g=
        ∑ r ∈ range 5,(840*(r:ZMod 25)+197)*486^(4-r)*
          ((lambda K)^(5+r)).coeff (5 • g) := by
    classical
    have term (r : ℕ) : (lambda K)^5*(algebraMap (ZMod 25) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)))
        ((840*(r:ZMod 25)+197)*486^(4-r))*(lambda K)^r)=
        algebraMap (ZMod 25) ((AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)))
        ((840*(r:ZMod 25)+197)*486^(4-r))*(lambda K)^(5+r) := by rw [pow_add]; ring
    simp only [C5_coefficient,blockPoly,mul_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    apply sum_congr rfl
    intro r hr
    rw [term,scalar_coefficient]
  
  have euler_rhs_coefficient (K : (ZMod 25)[X][X]) (g : (ℤ × ℤ × ℤ)) :
      ((10:(AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)))*lambda K+20*DX (lambda K)).coeff g=
        (10+20*(g.2.2:ZMod 25))*(lambda K).coeff g := by
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.ofNat_def,
      AddMonoidAlgebra.coeff_single_zero_mul,DX_coefficient]
    ring
  
  have C5_euler_nat (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (i j k : ℕ) :
      (C5 ((lambda K)^5*blockPoly K)).coeff ((i:ℤ)-1,(j:ℤ)-1,(k:ℤ)-1)=
        ((10:(AddMonoidAlgebra (ZMod 25) (ℤ × ℤ × ℤ)))*lambda K+20*DX (lambda K)).coeff
          ((i:ℤ)-1,(j:ℤ)-1,(k:ℤ)-1) := by
    rw [power_block_coefficient]
    have hf : (5:ℕ) • (((i:ℤ)-1,(j:ℤ)-1,(k:ℤ)-1):(ℤ × ℤ × ℤ))=
        (5*((i:ℤ)-1),5*((j:ℤ)-1),5*((k:ℤ)-1)) := by ext <;> simp
    rw [hf]
    simp only [lambda_five_coefficient,←mul_assoc]
    rw [cartier_euler_coefficients K hK,euler_rhs_coefficient]
    have hl := lambda_coefficient_nat K 1 i j k
    simp only [pow_one,Nat.cast_one] at hl ⊢
    rw [hl]
    push_cast
    ring
  
  have C5_euler (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) :
      C5 ((lambda K)^5*blockPoly K)=10*lambda K+20*DX (lambda K) := by
    ext g
    by_cases hlo : -1≤g.1 ∧ -1≤g.2.1 ∧ -1≤g.2.2
    · let i := (g.1+1).toNat
      let j := (g.2.1+1).toNat
      let k := (g.2.2+1).toNat
      have hi : (i:ℤ)-1=g.1 := by dsimp [i]; omega
      have hj : (j:ℤ)-1=g.2.1 := by dsimp [j]; omega
      have hk : (k:ℤ)-1=g.2.2 := by dsimp [k]; omega
      have hg : g=((i:ℤ)-1,(j:ℤ)-1,(k:ℤ)-1) := by ext <;> simp [hi,hj,hk]
      rw [hg]
      exact C5_euler_nat K hK i j k
    · have hnegative : g.1< -1 ∨ g.2.1< -1 ∨ g.2.2< -1 := by omega
      have hz : (lambda K).coeff g=0 := by
        simpa only [pow_one] using lambda_coefficient_outside K hK 1 g (by omega)
      rw [power_block_coefficient,euler_rhs_coefficient,hz,mul_zero]
      apply sum_eq_zero
      intro r hr
      have hr5 : r<5 := mem_range.mp hr
      have hc : ((lambda K)^(5+r)).coeff (5 • g)=0 := by
        apply lambda_coefficient_outside K hK
        intro hb
        simp at hb
        omega
      rw [hc,mul_zero]

  -- CartierImplication
  have squarezero_power {R : Type} [CommRing R]
      (x y : R) (hy : y^2=0) (a : ℕ) :
      (x+y)^(a+1)=x^(a+1)+(a+1 : ℕ)*x^a*y := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ,ih]
      simp only [pow_succ,Nat.cast_add,Nat.cast_one]
      linear_combination (((a:R)+1)*x^a)*hy
  
  
  have cartier_block {R : Type} [CommRing R] [Algebra (ZMod 25) R]
      (phi : R →ₐ[ZMod 25] R) (C : R →ₗ[ZMod 25] R)
      (ct : R →ₗ[ZMod 25] ZMod 25) (D : Derivation (ZMod 25) R R)
      (adjoint : ∀ u v, ct (phi u*v)=ct (u*C v))
      (exact_zero : ∀ u, ct (D u)=0) (x B : R)
      (nilpotent : (x^5-phi x)^2=0) (base : C B=10)
      (euler : C ((x^5-phi x)*B)=20*D x) (a : ℕ) :
      ct (x^(5*a)*B)=10*ct (x^a) := by
    have scalar (n : ℕ) (u : R) : ct ((n:R)*u)=(n:ZMod 25)*ct u := by
      simpa only [Algebra.smul_def,map_natCast,smul_eq_mul] using map_smul ct (n:ZMod 25) u
    have first (n : ℕ) : ct ((phi x)^n*B)=10*ct (x^n) := by
      rw [←map_pow,adjoint,base,mul_comm]
      simpa only [Nat.cast_ofNat] using scalar 10 (x^n)
    cases a with
    | zero => simpa using first 0
    | succ a =>
      have hpow : x^(5*(a+1))=(phi x)^(a+1)+(a+1:ℕ)*(phi x)^a*(x^5-phi x) := by
        calc
          _ = (x^5)^(a+1) := by rw [pow_mul]
          _ = (phi x+(x^5-phi x))^(a+1) := by congr 1; ring
          _ = _ := squarezero_power _ _ nilpotent a
      have hz := exact_zero (x^(a+1))
      rw [D.leibniz_pow] at hz
      simp only [nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel] at hz
      rw [scalar] at hz
      rw [hpow,add_mul,map_add,first]
      suffices ct ((a+1:ℕ)*(phi x)^a*(x^5-phi x)*B)=0 by rw [this,add_zero]
      rw [show (a+1:ℕ)*(phi x)^a*(x^5-phi x)*B=
        ((a+1:ℕ):R)*((phi x)^a*((x^5-phi x)*B)) by push_cast; ring,
        scalar,←map_pow,adjoint,euler]
      have h20 : ct ((20:R)*(x^a*D x))=20*ct (x^a*D x) := by
        simpa only [Nat.cast_ofNat] using scalar 20 (x^a*D x)
      rw [show x^a*(20*D x)=(20:R)*(x^a*D x) by ring,h20]
      calc
        _ = 20*(((a+1:ℕ):ZMod 25)*ct (x^a*D x)) := by push_cast; ring
        _ = 0 := by rw [hz,mul_zero]

  -- WeightedTransfer
  have sum_five_blocks {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
      (∑ k ∈ range (5*n),f k)=∑ a ∈ range n,∑ r ∈ range 5,f (5*a+r) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,
        sum_range_succ (fun a => ∑ r ∈ range 5,f (5*a+r)) n]
  
  
  have weighted_transfer (A : ℕ → ZMod 25)
      (block : ∀ a, (∑ r ∈ range 5,(840*(r:ZMod 25)+197)*486^(4-r)*A (5*a+r))=10*A a)
      (n : ℕ) :
      (∑ k ∈ range (5*n),(840*(k:ZMod 25)+197)*486^(5*n-1-k)*A k) =
        5*∑ k ∈ range n,(840*(k:ZMod 25)+197)*486^(n-1-k)*A k := by
    have scalar_pow (m : ℕ) : (5:ZMod 25)*486^m=5 := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,←mul_assoc,ih]; decide
    have first : (∑ k ∈ range (5*n),(840*(k:ZMod 25)+197)*486^(5*n-1-k)*A k)=
        ∑ a ∈ range n,10*A a := by
      rw [sum_five_blocks]
      apply sum_congr rfl
      intro a ha
      rw [←block a]
      apply sum_congr rfl
      intro r hr
      have han : a<n := mem_range.mp ha
      have hr5 : r<5 := mem_range.mp hr
      have hexp : 5*n-1-(5*a+r)=5*(n-1-a)+(4-r) := by omega
      have hweight : (840*((5*a+r:ℕ):ZMod 25)+197)=840*(r:ZMod 25)+197 := by
        push_cast
        have hz : (4200:ZMod 25)=0 := by decide
        linear_combination (a:ZMod 25)*hz
      rw [hweight,hexp,pow_add,pow_mul,show (486:ZMod 25)^5=1 by decide,one_pow,one_mul]
    rw [first,mul_sum]
    apply sum_congr rfl
    intro k hk
    calc
      _ = (5:ZMod 25)*(840*(k:ZMod 25)+197)*486^(n-1-k)*A k := by
        have hz : (4200:ZMod 25)=0 := by decide
        have hconst : (985:ZMod 25)=10 := by decide
        rw [show (5:ZMod 25)*(840*(k:ZMod 25)+197)=10 by
          linear_combination (k:ZMod 25)*hz+hconst]
        have hp := scalar_pow (n-1-k)
        have hp2 : (10:ZMod 25)*486^(n-1-k)=10 := by linear_combination 2*hp
        rw [hp2]
      _ = _ := by ring

  -- GenericTransfer
  have cartier_weighted_transfer {R : Type} [CommRing R] [Algebra (ZMod 25) R]
      (phi : R →ₐ[ZMod 25] R) (C : R →ₗ[ZMod 25] R)
      (ct : R →ₗ[ZMod 25] ZMod 25) (D : Derivation (ZMod 25) R R)
      (adjoint : ∀ u v, ct (phi u*v)=ct (u*C v))
      (exact_zero : ∀ u, ct (D u)=0) (x B : R)
      (nilpotent : (x^5-phi x)^2=0) (base : C B=10)
      (euler : C ((x^5-phi x)*B)=20*D x)
      (graph : B=∑ r ∈ range 5,algebraMap (ZMod 25) R
        ((840*(r:ZMod 25)+197)*486^(4-r))*x^r) (n : ℕ) :
      (∑ k ∈ range (5*n),(840*(k:ZMod 25)+197)*486^(5*n-1-k)*ct (x^k)) =
        5*∑ k ∈ range n,(840*(k:ZMod 25)+197)*486^(n-1-k)*ct (x^k) := by
    apply weighted_transfer
    intro a
    calc
      _ = ct (x^(5*a)*B) := by
        rw [graph,mul_sum,map_sum]
        apply sum_congr rfl
        intro r hr
        rw [show x^(5*a)*(algebraMap (ZMod 25) R
          ((840*(r:ZMod 25)+197)*486^(4-r))*x^r)=
          algebraMap (ZMod 25) R ((840*(r:ZMod 25)+197)*486^(4-r))*x^(5*a+r) by
            rw [pow_add]; ring]
        rw [←Algebra.smul_def,map_smul,smul_eq_mul]
      _ = _ := cartier_block phi C ct D adjoint exact_zero x B nilpotent base euler a

  -- NormalizedLink
  have signed_center (n : ℕ) :
      (((X+1)^2-10*X : (ZMod 25)[X])^n).coeff n=
        (-1:ZMod 25)^n*(T n 8 1 : ZMod 25) := by
    let P : ℤ[X] := X^2+C 8*X+C 1
    let f := Int.castRingHom (ZMod 25)
    have form : (X+1)^2-10*X=(Polynomial.map f P).comp (C (-1)*X) := by
      simp [P,f]
      ring
    rw [form,←pow_comp,comp_C_mul_X_coeff,←Polynomial.map_pow,coeff_map]
    have ht : f ((P^n).coeff n)=(T n 8 1 : ZMod 25) := rfl
    rw [ht]
    ring
  
  have normalized_coefficient (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n : ℕ) :
      constantTerm ((lambda K)^n)=
        (((-1:ℤ)^n*T n 8 1*(T n 5 (-5)^2/5^n) : ℤ) : ZMod 25) := by
    rw [lambda_constantTerm,signed_center]
    have hb : ((T n 5 (-5)^2/5^n : ℤ) : ZMod 25)=((K^n).coeff n).coeff n := by
      simpa only [hK] using SunIntegral.normalized_cast 25 n
    rw [←hb]
    push_cast
    ring

  -- ActualTransfer
  have C5_euler_error (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) :
      C5 (((lambda K)^5-phi (timesFive (ℤ × ℤ × ℤ)) (lambda K))*blockPoly K)=20*DX (lambda K) := by
    rw [sub_mul,map_sub,C5_euler K hK]
    have hm : C5 (phi (timesFive (ℤ × ℤ × ℤ)) (lambda K)*blockPoly K)=lambda K*C5 (blockPoly K) :=
      cartier_mul_left (timesFive (ℤ × ℤ × ℤ)) five_injective _ _
    rw [hm,C5_blockPoly K hK]
    ring
  
  have concrete_weighted_transfer (K : (ZMod 25)[X][X])
      (hK : K=(X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))) (n : ℕ) :
      (∑ k ∈ range (5*n),(840*(k:ZMod 25)+197)*486^(5*n-1-k)*constantTerm ((lambda K)^k)) =
        5*∑ k ∈ range n,(840*(k:ZMod 25)+197)*486^(n-1-k)*constantTerm ((lambda K)^k) := by
    exact cartier_weighted_transfer (phi (timesFive (ℤ × ℤ × ℤ))) C5 constantTerm DX
      (cartier_adjoint (timesFive (ℤ × ℤ × ℤ)) five_injective)
      (euler_constantTerm_zero thirdCoordinate) (lambda K) (blockPoly K)
      (frobenius_squarezero _) (C5_blockPoly K hK) (C5_euler_error K hK) rfl n

  let K : (ZMod 25)[X][X] := (X+1)*(C (-(X+1)^2)*X+C (-X^2+7*X-1))
  let S (m : ℕ) : ℤ := ∑ k ∈ range m,(840*(k:ℤ)+197)*(-1:ℤ)^k*486^(m-1-k)*T k 8 1*
    (T k 5 (-5)^2/5^k)
  have hcast (m : ℕ) : (S m : ZMod 25)=
      ∑ k ∈ range m,(840*(k:ZMod 25)+197)*486^(m-1-k)*constantTerm ((lambda K)^k) := by
    dsimp only [S]
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro k hk
    rw [normalized_coefficient K rfl]
    push_cast
    ring
  have ht := concrete_weighted_transfer K rfl n
  change (25:ℤ) ∣ S (5*n)-5*S n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hcast,hcast]
  exact sub_eq_zero.mpr ht

end SunCartier

namespace OMA.R_oeis_a329107_R1_H1_R2
open Finset OMA.S_oeis_a329107

/-- The prime-index congruence at the remaining primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
  (p:ℤ) ∣ ∑ k ∈ range p, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(p-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)

/-- Lift a known factor through higher prime powers. At five the first required lift is from 125 to 625. -/
def H2 : Prop :=
  let S (n : ℕ) : ℤ := ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)
  ∀ n p a : ℕ, 1 ≤ n → p.Prime → 1 ≤ a → (p ≠ 5 ∨ 3 ≤ a) → p^(a+1)∣n →
    (p:ℤ)^a∣S n → (p:ℤ)^(a+1)∣S n

theorem main : H1 → H2 → OMA.R_oeis_a329107_R1.H1 := by
  intro h1 h2
  let S (n : ℕ) : ℤ := ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)
  have lift (n p a : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (ha : 1 ≤ a)
      (hpn : p^(a+1) ∣ n) (hsmall : (p:ℤ)^a ∣ S n) : (p:ℤ)^(a+1) ∣ S n := by
    by_cases good : p ≠ 5 ∨ 3 ≤ a
    · exact h2 n p a hn hp ha good hpn hsmall
    · push Not at good
      obtain ⟨rfl,ha'⟩ := good
      have small : a=1 ∨ a=2 := by omega
      rcases small with rfl | rfl
      · exact Sun25.twentyfive_dvd n hpn
      · exact Sun125.one_twenty_five_dvd n hpn
  apply SunTrinomial.reconstruct_divisibility S _ lift
  intro n _ p hp hpn
  apply SunTrinomial.normalized_prime_transfer S (fun _ => rfl) p hp _ n hpn
  by_cases hp5 : p=5
  · subst p
    exact SunFive.five_dvd_normalized 5 (by decide)
  by_cases hp7 : 7 ≤ p
  · exact h1 p hp hp7
  · have hsmall : p=2 ∨ p=3 := by
      have := hp.two_le
      have h4 : p≠4 := by rintro rfl; norm_num at hp
      have h6 : p≠6 := by rintro rfl; norm_num at hp
      omega
    exact SunTrinomial.normalized_small_prime p hsmall
end OMA.R_oeis_a329107_R1_H1_R2


