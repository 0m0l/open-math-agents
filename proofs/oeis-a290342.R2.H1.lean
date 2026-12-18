import OMAReductions.R_oeis_a290342_R2
import Mathlib

/-!
# A290342.R2.H1. A positive triangular summand with positive norm remainder
Credit: @jmillertasirio

Count x² + 2y² + T_z = n with x,y signed and z nonnegative, weighting
each solution by (-1)^y. The generating series is the cube of the Euler
product at -q. Thus the signed count vanishes off the triangular numbers
and has absolute value 2s+1 at T_s. This identity was suggested in
@MMexicann's A290342 project note of December 12. We prove it coefficient
by coefficient in the ring of polynomials modulo X^(n+1).

For nontriangular n there is a representation by the three-square theorem.
If all had z = 0, reduction modulo 4 would force the same sign for all of
them. For n = T_s the z = 0 points number at most 2*(floor(s/2)+1), and
there is only one point with x = y = 0. This proves the required strict
inequalities, treating n = 3 directly. Positivity of y is a separate step.

Reused from this repository at 4d614dff6d0d852ea1a7c84b9658fae20d8c6363:
* Finite Jacobi identities and truncation lemmas by @ysanatomic, from
  proofs/CongruentNumber.Tunnell_even.R1.H1.lean, lines 1715–2175,
  2186–2191 and 2222–2280. The Gauss specialization adapts that method.
* Legendre's theorem by @northwind-forge, proofs/oeis-a275678.R2.H1.lean,
  lines 27–271 (PR 210530).
-/

namespace MixedJacobi

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced

/- Finite Jacobi cubic identity by differentiating the Gaussian binomial theorem. -/

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
  have left : ∏ j ∈ range n, (f j).eval t =
      (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
    have hr := prod_range_reflect (fun j => (f j).eval t) n
    rw [← hr]
    convert reflected_fac n using 1
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
  calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
       _ = _ := by rw [ht,pow_succ]; ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp

end TunnellCubicFinite

/- Truncate the centered finite Jacobi identities at arbitrary degree. -/

namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
    (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
      ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
  let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
  change _ = ∑ k ∈ range (d+1), f k
  change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
  have htail (k : ℕ) (hk : d < k) : f k = 0 := by
    have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
    simp [f,hpow]
  have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
      ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range,not_lt] at hk
    rw [htail k (by omega),zero_mul,zero_mul]
  rw [fac_stable q hq (n:=N) (by omega)] at h
  calc
    _ = (fac q d)^2 * fac q d := by ring
    _ = _ := by
      rw [h,sum_mul,hs]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

noncomputable def trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

lemma nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega

end TunnellTruncated

end MixedJacobi

namespace MixedJacobi

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end ThreeSquares

end MixedJacobi

namespace MixedJacobi

/- Gauss's triangular-number product. Evaluate the same finite expansion
at +T^(-n), then pair equidistant indices around the half-integer centre. -/
open Finset TunnellQBin

def plus {R : Type*} [CommRing R] (t : R) (n : ℕ) := ∏ i ∈ range n, (1+t^(i+1))

namespace Gauss
open Polynomial TunnellCubicFinite
open LaurentPolynomial hiding C

lemma reflection (n : ℕ) :
    ∏ i ∈ range n, (1 + (T (-((i:ℤ)+1)) : L)) =
      T (-((n+1).choose 2 : ℤ)) * plus q n := by
  induction n with
  | zero => simp [plus]
  | succ n ih =>
    rw [prod_range_succ, ih, show plus q (n+1) = plus q n*(1+q^(n+1)) from prod_range_succ _ _]
    have hp : (1 + (T (-((n:ℤ)+1)) : L)) =
        T (-((n:ℤ)+1))*(1+q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_add,← T_add,neg_add_cancel,T_zero]
      ring
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [hp,ht]
    ring

lemma sides (n : ℕ) :
    (∏ j ∈ range (2*n+1), (1 + q^j*T (-(n:ℤ)))) =
      T (-((n+1).choose 2 : ℤ)) * (2 * plus q n ^ 2) := by
  let f (j : ℕ) : L := 1+q^j*T (-(n:ℤ))
  have ev (j : ℕ) : f j = 1+T ((j:ℤ)-n) := by
    simp only [f,q,T_pow,mul_one,← T_add,sub_eq_add_neg]
  have left : ∏ j ∈ range n, f j = T (-((n+1).choose 2 : ℤ))*plus q n := by
    rw [← prod_range_reflect f n, ← reflection]
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, f (n+1+j) = plus q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  change (∏ j ∈ range (2*n+1), f j) = _
  rw [show 2*n+1=n+1+n by omega, prod_range_add, prod_range_succ, left, right, ev]
  rw [sub_self,T_zero]
  ring

noncomputable def term (n r : ℕ) : L :=
  T ((n+1).choose 2:ℤ)*((q^(r.choose 2)*choose q (2*n+1) r)*T (-(n:ℤ))^r)

lemma clean (n r : ℕ) : term n r =
    T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) * choose q (2*n+1) r := by
  simp only [term,q,T_pow,mul_one,sub_eq_add_neg,T_add,mul_neg,mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma pair (n k : ℕ) (hk : k ≤ n) :
    term n (n-k) + term n (n+1+k) =
      2 * (q^((k+1).choose 2)*choose q (2*n+1) (n+1+k)) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  rw [clean,clean,eL,eR,hc]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  ring

lemma laurent (n : ℕ) : plus q n ^ 2 =
    ∑ k ∈ range (n+1), q^((k+1).choose 2) * choose q (2*n+1) (n+1+k) := by
  have h := (sides n).symm.trans (expansion_eval q (T (-(n:ℤ))) (2*n+1))
  have e := congrArg (fun u:L => T ((n+1).choose 2:ℤ) * u) h
  rw [← mul_assoc, ← T_add, add_neg_cancel,T_zero,one_mul,mul_sum] at e
  change _ = ∑ r ∈ range (2*n+1+1), term n r at e
  rw [show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at e
  apply mul_left_cancel₀ (show (2:L) ≠ 0 by
    intro hh
    have h2 : (2 : ℤ[X]) = 0 := Polynomial.toLaurent_injective (by rw [map_ofNat,map_zero]; exact hh)
    norm_num at h2)
  rw [e,← sum_range_reflect (term n) (n+1), ←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using pair n k (by omega)

theorem finite {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    plus t N ^ 2 = ∑ k ∈ range (N+1), t^((k+1).choose 2) * choose t (2*N+1) (N+1+k) := by
  have hp : plus (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1),
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [plus, map_pow, map_prod, map_one, map_sum, map_mul, map_add,
      map_choose, toLaurent_X] using laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hx : g X = t := by simp [g]
  simpa only [plus, map_pow, map_prod, map_one, map_sum, map_mul, map_add,
    map_choose, hx] using congrArg g hp

end Gauss

end MixedJacobi

namespace MixedJacobi

open Finset TunnellQBin TunnellTruncated
section Products
variable {R : Type*} [CommRing R]

lemma plus_mul (t : R) (d : ℕ) : plus t d * fac t d = fac (t^2) d := by
  unfold plus fac
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [pow_right_comm]
  ring

lemma triangular_prod (t : R) (d : ℕ) (ht : t^(d+1) = 0) :
    (∑ k ∈ range (d+1), t^((k+1).choose 2)) * fac t d = fac (t^2) d ^ 2 := by
  let N := 2*d
  have he := Gauss.finite t N
  have ht2 : (t^2)^(d+1) = 0 := by rw [pow_right_comm, ht]; norm_num
  have h1 : plus t N * fac t d = fac (t^2) d := by
    have h := plus_mul t N
    rwa [fac_stable t ht (n:=N) (by unfold N; omega),
      fac_stable (t^2) ht2 (n:=N) (by unfold N; omega)] at h
  have h2 : plus t N ^ 2 * fac t d = ∑ k ∈ range (d+1), t^((k+1).choose 2) := by
    rw [he, sum_mul]
    have hN : 2*d ≤ N := le_rfl
    trans ∑ k ∈ range (N+1), t^((k+1).choose 2)
    · apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      by_cases e : k ≤ d
      · rw [mul_assoc, choose_stable t ht _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) ht,
          zero_mul,zero_mul]
    · symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      rw [mem_range] at hk
      exact pow_eq_zero_of_le (by have := triangle_ge k; omega) ht
  rw [← h2, ← h1]
  ring

lemma fac_sign (t : R) (d : ℕ) (ht : t^(d+1)=0) :
    fac (-t) d * fac t d * fac ((t^2)^2) d = fac (t^2) d ^ 3 := by
  have ht2 : (t^2)^(d+1) = 0 := by rw [pow_right_comm, ht]; norm_num
  have hn : (-t)^(d+1) = 0 := by rw [neg_pow,ht,mul_zero]
  have e1 := fac_even_odd t d
  have e2 := fac_even_odd (-t) d
  have e3 := fac_even_odd (t^2) d
  rw [fac_stable t ht (by omega : d ≤ 2*d)] at e1
  rw [fac_stable (-t) hn (by omega : d ≤ 2*d), neg_sq] at e2
  rw [fac_stable (t^2) ht2 (by omega : d ≤ 2*d)] at e3
  have ho : (∏ i ∈ range d, (1-(-t)^(2*i+1))) * (∏ i ∈ range d, (1-t^(2*i+1))) =
      ∏ i ∈ range d, (1-(t^2)^(2*i+1)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩), pow_right_comm t 2]
    ring
  rw [e1,e2]
  calc
    _ = fac (t^2) d ^ 2 * (fac ((t^2)^2) d * ((∏ i ∈ range d, (1-(-t)^(2*i+1))) *
        (∏ i ∈ range d, (1-t^(2*i+1))))) := by ring
    _ = _ := by rw [ho, ← e3]; ring

def sgn (y : ℤ) : ℤ := if y%2 = 0 then 1 else -1

lemma sign_eq (y : ℤ) : (y.negOnePow : ℤ) = sgn y := by
  unfold sgn
  split_ifs with h
  · rw [(Int.negOnePow_eq_one_iff y).mpr (by exact Int.even_iff.mpr h)]
    rfl
  · rw [(Int.negOnePow_eq_neg_one_iff y).mpr (by exact Int.odd_iff.mpr (by omega))]
    rfl

lemma unsign (t : R) (y : ℤ) : (sgn y : R) * (-t)^(y.natAbs^2) = t^(y.natAbs^2) := by
  unfold sgn
  split_ifs with h
  · have he : Even y.natAbs := Nat.even_iff.mpr (by omega)
    rw [Even.neg_pow (he.pow_of_ne_zero (by decide))]
    simp
  · have ho : Odd y.natAbs := Nat.odd_iff.mpr (by omega)
    rw [Odd.neg_pow (show Odd (y.natAbs^2) from ho.pow)]
    simp

end Products

end MixedJacobi

namespace MixedJacobi

open Finset TunnellQBin TunnellTruncated

def tri (k : ℕ) := (k+1).choose 2

def weight (k : ℕ) : ℤ := (-1 : ℤ)^k * (2*(k:ℤ)+1) * (-1 : ℤ)^(tri k)

abbrev Point := ℤ × ℤ × ℕ

def val (p : Point) := p.1.natAbs^2 + 2*p.2.1.natAbs^2 + tri p.2.2

noncomputable def box (d : ℕ) : Finset Point :=
  Icc (-(d:ℤ)) (d:ℤ) ×ˢ Icc (-(d:ℤ)) (d:ℤ) ×ˢ range (d+1)

noncomputable def shell (d : ℕ) := (box d).filter (fun p => d = val p)

lemma mixed {R : Type*} [CommRing R] (t : R) (d : ℕ) (ht : t^(d+1)=0) :
    (∑ p ∈ box d, (sgn p.2.1 : R) * t^(val p)) =
      ∑ k ∈ range (d+1), (weight k : R) * t^(tri k) := by
  have ht2 : (t^2)^(d+1) = 0 := by rw [pow_right_comm, ht]; norm_num
  have ht4 : ((t^2)^2)^(d+1) = 0 := by rw [pow_right_comm, ht2]; norm_num
  have hn : (-t)^(d+1) = 0 := by rw [neg_pow,ht,mul_zero]
  have A := theta_stabilized (-t) d (2*d) le_rfl hn (TunnellBalanced.balanced _ _)
  have B := theta_stabilized (t^2) d (2*d) le_rfl ht2 (TunnellBalanced.balanced _ _)
  have C := triangular_prod t d ht
  have W := cubic_stabilized (-t) d (2*d) le_rfl hn (TunnellCubicFinite.cubic _ _)
  simp only [neg_sq,sign_eq,unsign] at A
  simp only [sign_eq] at B
  let X := ∑ x ∈ Icc (-(d:ℤ)) (d:ℤ), t^(x.natAbs^2)
  let Y := ∑ y ∈ Icc (-(d:ℤ)) (d:ℤ), (sgn y : R)*(t^2)^(y.natAbs^2)
  let Z := ∑ k ∈ range (d+1), t^(tri k)
  have form : (∑ p ∈ box d, (sgn p.2.1 : R) * t^(val p)) = X * (Y * Z) := by
    unfold box X Y Z
    rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [sum_product, sum_mul, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [val,pow_add,pow_mul]
    ring
  have ew : (∑ k ∈ range (d+1), (weight k : R) * t^(tri k)) = fac (-t) d ^ 3 := by
    rw [W]
    apply sum_congr rfl
    intro k _
    unfold weight tri
    push_cast
    rw [neg_pow t]
    ring
  rw [form, ew]
  have U := fac_unit (t^2) ⟨d+1,ht2⟩ d
  have V := fac_unit ((t^2)^2) ⟨d+1,ht4⟩ d
  have F := fac_unit t ⟨d+1,ht⟩ d
  apply ((U.mul V).mul F).mul_right_cancel
  calc
    _ = (X * fac (t^2) d) * (Y * fac ((t^2)^2) d) * (Z * fac t d) := by ring
    _ = fac (-t) d ^ 2 * fac (t^2) d ^ 2 * fac (t^2) d ^ 2 := by
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) A.symm B.symm) C
    _ = fac (-t) d ^ 2 * fac (t^2) d * (fac (t^2) d ^ 3) := by ring
    _ = _ := by rw [← fac_sign t d ht]; ring

open Polynomial in
lemma count (d : ℕ) :
    (∑ p ∈ shell d, sgn p.2.1) = ∑ k ∈ range (d+1), if d = tri k then weight k else 0 := by
  let f : ℤ[X] := ∑ p ∈ box d, (sgn p.2.1 : ℤ[X]) * X^(val p)
  let g : ℤ[X] := ∑ k ∈ range (d+1), (weight k : ℤ[X]) * X^(tri k)
  have eq : trunc d f = trunc d g := by
    simp only [f,g,map_sum,map_mul,map_intCast,map_pow]
    exact mixed _ d (nilpotent_trunc d)
  have dv : X^(d+1) ∣ f - g := (AdjoinRoot.mk_eq_mk).mp eq
  have cc := X_pow_dvd_iff.mp dv d (by omega)
  rw [coeff_sub,sub_eq_zero] at cc
  simp only [f,g,finsetSum_coeff,coeff_intCast_mul, coeff_X_pow, Int.cast_id,
    mul_ite,mul_one,mul_zero] at cc
  simpa only [shell,sum_filter] using cc

end MixedJacobi

namespace MixedJacobi

open Finset

lemma twice_tri (s : ℕ) : 2 * tri s = s * (s+1) := by
  induction s with
  | zero => simp [tri]
  | succ s ih =>
    have h : tri (s+1) = s+1+tri s := by
      unfold tri
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [h]
    linarith

lemma tri_eq (s : ℕ) : tri s = s*(s+1)/2 := by
  rw [← twice_tri]; omega

lemma tri_inj {a b : ℕ} (h : tri a = tri b) : a = b := by
  have e := twice_tri a
  rw [h,twice_tri] at e
  rcases lt_trichotomy a b with h'|h'|h'
  · nlinarith
  · exact h'
  · nlinarith

lemma sq8 (a : ℤ) : (a^2 % 8 = 0 ∧ a%4 = 0) ∨
    (a^2 % 8 = 1 ∧ a%2 = 1) ∨ (a^2 % 8 = 4 ∧ a%4 = 2) := by
  rw [sq, Int.mul_emod]
  have h : a%8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have h' : 0 ≤ a%8 := Int.emod_nonneg _ (by decide)
  interval_cases e : a%8 <;> norm_num <;> omega

lemma chooseParity (n : ℕ) :
    ∃ a b c : ℤ, a%2=1 ∧ b%2=1 ∧ c%4=0 ∧ a^2+b^2+c^2=16*(n:ℤ)+2 := by
  have ok : ¬∃ s t : ℕ, 16*n+2 = 4^s*(8*t+7) := by
    rintro ⟨_|s,t,e⟩
    · simp only [pow_zero,one_mul] at e
      omega
    · rw [pow_succ' 4,mul_assoc] at e
      omega
  obtain ⟨a,b,c,eq⟩ := ThreeSquares.three_squares _ ok
  have e : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=16*(n:ℤ)+2 := by exact_mod_cast eq
  have ha := sq8 a
  have hb := sq8 b
  have hc := sq8 c
  have pat : ((a:ℤ)%2=1 ∧ (b:ℤ)%2=1 ∧ (c:ℤ)%4=0) ∨
      ((a:ℤ)%2=1 ∧ (c:ℤ)%2=1 ∧ (b:ℤ)%4=0) ∨
      ((b:ℤ)%2=1 ∧ (c:ℤ)%2=1 ∧ (a:ℤ)%4=0) := by omega
  rcases pat with h|h|h
  · exact ⟨a,b,c,h.1,h.2.1,h.2.2,e⟩
  · exact ⟨a,c,b,h.1,h.2.1,h.2.2,by linarith⟩
  · exact ⟨b,c,a,h.1,h.2.1,h.2.2,by linarith⟩

lemma baseRep (n : ℕ) : ∃ p : Point, val p = n := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := chooseParity n
  obtain ⟨x,hx⟩ : (4:ℤ) ∣ c := by omega
  obtain ⟨u,hu⟩ : (2:ℤ) ∣ a+b := by omega
  obtain ⟨v,hv⟩ : (2:ℤ) ∣ a-b := by omega
  rw [show a = u+v by omega,show b = u-v by omega,hx] at e
  have e' : u^2+v^2+8*x^2=8*(n:ℤ)+1 := by linarith
  obtain ⟨r,w,hr,hw,eq⟩ : ∃ r w : ℤ, r%4=0 ∧ w%2=1 ∧
      r^2+w^2+8*x^2=8*(n:ℤ)+1 := by
    have h := sq8 u
    have k := sq8 v
    by_cases h' : u%4 = 0
    · exact ⟨u,v,h',by omega,e'⟩
    exact ⟨v,u,by omega,by omega,by linarith⟩
  obtain ⟨y,ey⟩ : (4:ℤ) ∣ r := by omega
  obtain ⟨z,hz⟩ : ∃ z : ℕ, w.natAbs = 2*z+1 := ⟨w.natAbs/2,by omega⟩
  have ew : w^2 = (2*(z:ℤ)+1)^2 := by rw [← Int.natAbs_sq w,hz];push_cast;rfl
  rw [ey,ew] at eq
  refine ⟨(x,y,z),?_⟩
  change x.natAbs^2+2*y.natAbs^2+tri z = n
  have ht := twice_tri z
  zify at ht ⊢
  rw [sq_abs,sq_abs]
  linarith

lemma shell_iff {n : ℕ} {p : Point} : p ∈ shell n ↔ n = val p := by
  rw [shell, mem_filter, and_iff_right_of_imp]
  intro h
  have h' := h
  unfold val at h'
  have ht : p.2.2 ≤ tri p.2.2 := TunnellTruncated.triangle_ge _
  have hx : p.1.natAbs ≤ p.1.natAbs^2 := by rw [sq];exact Nat.le_mul_self _
  have hy : p.2.1.natAbs ≤ p.2.1.natAbs^2 := by rw [sq];exact Nat.le_mul_self _
  simp only [box,mem_product,mem_Icc,mem_range]
  omega

lemma populated (n : ℕ) : (shell n).Nonempty := by
  obtain ⟨p,h⟩ := baseRep n
  exact ⟨p,shell_iff.mpr h.symm⟩

end MixedJacobi

namespace MixedJacobi

open Finset

noncomputable def edge (n : ℕ) := (shell n).filter (fun p => p.2.2 = 0)

lemma edge_norm {n : ℕ} {p : Point} (hp : p ∈ edge n) :
    p.1^2 + 2*p.2.1^2 = (n:ℤ) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  have h := shell_iff.mp ha
  rw [val, hb, show tri 0 = 0 from rfl, add_zero] at h
  zify at h
  rwa [sq_abs,sq_abs,eq_comm] at h

lemma same_parity {n : ℕ} {p q : Point} (hp : p ∈ edge n) (hq : q ∈ edge n) :
    p.2.1%2 = q.2.1%2 := by
  have e := edge_norm hp
  have f := edge_norm hq
  have a := sq8 p.1
  have b := sq8 p.2.1
  have c := sq8 q.1
  have d := sq8 q.2.1
  omega

lemma one_sign {n : ℕ} (h : shell n = edge n) :
    (∑ p ∈ shell n, sgn p.2.1) ≠ 0 := by
  obtain ⟨p,hp⟩ := populated n
  have hpos := card_pos.mpr (populated n)
  have eq (q : Point) (hq : q ∈ shell n) : sgn q.2.1 = sgn p.2.1 := by
    rw [h] at hp hq
    unfold sgn
    rw [same_parity hq hp]
  rw [sum_eq_card_nsmul eq, nsmul_eq_mul]
  have sn : sgn p.2.1 ≠ 0 := by unfold sgn; split <;> decide
  exact mul_ne_zero (by omega) sn

/-- On the triangular input T_s, the magnitude of the signed count
is 2s+1. Thus there are at least that many signed representations. -/
lemma large_shell (s : ℕ) : 2*s+1 ≤ (shell (tri s)).card := by
  have h := count (tri s)
  have hs : s ∈ range (tri s+1) := mem_range.mpr (Nat.lt_succ_of_le (TunnellTruncated.triangle_ge s))
  rw [sum_eq_single_of_mem s hs, if_pos rfl] at h
  · have e : |weight s| = 2*(s:ℤ)+1 := by simp [weight,abs_of_nonneg (by omega : (0:ℤ) ≤ 2*s+1)]
    have bound := abs_sum_le_sum_abs (fun p : Point => sgn p.2.1) (shell (tri s))
    have em (y : ℤ) : |sgn y| = 1 := by unfold sgn; split <;> norm_num
    rw [h,e] at bound
    simp only [em, sum_const, nsmul_eq_mul, mul_one] at bound
    omega
  · intro k _ hk
    exact if_neg (fun he => hk (tri_inj he.symm))

/-- For edge points, sign(x) and floor((y+floor(s/2))/2) determine the
point. There are at most two signs and at most floor(s/2)+1 such indices. -/
lemma small_edge (s : ℕ) : (edge (tri s)).card ≤ 2*(s/2+1) := by
  let index (p : Point) := (decide (p.1 < 0), (p.2.1+((s/2:ℕ):ℤ)).toNat / 2)
  let target := (univ : Finset Bool) ×ˢ range (s/2+1)
  have bound (p : Point) (hp : p ∈ edge (tri s)) :
      -((s/2:ℕ):ℤ) ≤ p.2.1 ∧ p.2.1 ≤ ((s/2:ℕ):ℤ) := by
    have eq := edge_norm hp
    have e := twice_tri s
    zify at e
    have l : 2*p.2.1 ≤ (s:ℤ) := by
      by_contra! h
      nlinarith [sq_nonneg p.1, show (s:ℤ)+1 ≤ 2*p.2.1 by omega]
    have r : -2*p.2.1 ≤ (s:ℤ) := by
      by_contra! h
      nlinarith [sq_nonneg p.1, show (s:ℤ)+1 ≤ -2*p.2.1 by omega]
    omega
  have size : target.card = 2*(s/2+1) := by simp [target]
  rw [← size]
  apply card_le_card_of_injOn index
  · intro p hp
    have b := bound p hp
    simp only [target,index,Finset.mem_coe,mem_product,mem_univ,true_and,mem_range]
    omega
  · intro p hp q hq he
    have b := bound p hp
    have c := bound q hq
    have par := same_parity hp hq
    simp only [index,Prod.mk.injEq,decide_eq_decide] at he
    have hy : p.2.1 = q.2.1 := by omega
    have a := edge_norm hp
    have d := edge_norm hq
    rw [hy] at a
    have hx : p.1 = q.1 := by
      have hsq : p.1^2 = q.1^2 := by omega
      have := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      omega
    have hz : p.2.2 = q.2.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    exact Prod.ext hx (Prod.ext hy hz)

end MixedJacobi

namespace MixedJacobi

open Finset

theorem positive (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 0 < x^2 + 2*y^2 ∧ 0 < z ∧ x^2 + 2*y^2 + tri z = n := by
  by_cases h : n = 3
  · exact ⟨0,1,1,by decide,by decide,by rw [h]; decide⟩
  by_contra! bad
  have splitRep (p : Point) (hp : p ∈ shell n) : p ∈ edge n ∨
      (p.1 = 0 ∧ p.2.1 = 0 ∧ n = tri p.2.2) := by
    by_cases hz : p.2.2 = 0
    · exact Or.inl (mem_filter.mpr ⟨hp,hz⟩)
    right
    have e := shell_iff.mp hp
    unfold val at e
    have zero : p.1.natAbs^2 + 2*p.2.1.natAbs^2 = 0 := by
      by_contra hne
      exact bad _ _ _ (Nat.pos_of_ne_zero hne) (by omega) e.symm
    rw [zero,zero_add] at e
    have hx : p.1.natAbs = 0 := by nlinarith
    have hy : p.2.1.natAbs = 0 := by nlinarith
    exact ⟨Int.natAbs_eq_zero.mp hx,Int.natAbs_eq_zero.mp hy,e⟩
  by_cases ht : ∃ s, n = tri s
  · obtain ⟨s,rfl⟩ := ht
    have big := large_shell s
    have low := small_edge s
    have sub : shell (tri s) ⊆ insert ((0,0,s) : Point) (edge (tri s)) := by
      intro p hp
      rcases splitRep p hp with he|⟨hx,hy,eq⟩
      · exact mem_insert_of_mem he
      · exact mem_insert.mpr (Or.inl (Prod.ext hx (Prod.ext hy (tri_inj eq).symm)))
    have l := (card_le_card sub).trans (card_insert_le _ _)
    have t : 3 ≤ s := by
      by_contra! he
      interval_cases s <;> simp [tri] at hn h
    omega
  · have e : shell n = edge n := by
      refine Subset.antisymm (fun p hp => ?_) (filter_subset _ _)
      rcases splitRep p hp with he|⟨_,_,eq⟩
      · exact he
      · exact False.elim (ht ⟨_,eq⟩)
    apply one_sign e
    rw [count]
    exact sum_eq_zero (fun k _ => if_neg (fun eq => ht ⟨k,eq⟩))

end MixedJacobi

theorem OMA.solution : OMA.R_oeis_a290342_R2.H1 := by
  intro n hn
  obtain ⟨x,y,z,hm,hz,e⟩ := MixedJacobi.positive n hn
  rw [MixedJacobi.tri_eq] at e
  exact ⟨_,z,hm,hz,e,fun _ hp hi => OMA.R_oeis_a290342_R2.even_valuations_of_norm hp hi x y⟩
