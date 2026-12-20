import OMAReductions.R_oeis_a003273_R1
import Mathlib

/-!
# A reduction of the vanishing implication in Tunnell's theorem

J. B. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*,
Invent. Math. **72** (1983), 323–334. See p. 323 for the coefficients A, B,
§1 for the twisted series and Theorem 3 on pp. 328–329 for the central values.
https://doi.org/10.1007/BF01389327
https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=7

This is a conditional formalization of a known result. The three remaining
inputs are a weight-two inversion law and two comparisons of periods. With
c = 2π/√N, the period P(k) is c times the integral of the scaled kernel from
1 to infinity. We prove that the central value is (1 + ε) P(k). For sign +1,
Tunnell's formulas motivate the comparisons by eliminating the common period
constant between two twists. For sign -1 inversion alone gives the zero.

The proof supplies a linear growth bound from finite Jacobi identities,
analytic continuation, the evaluation at the center, and the nonzero
reference coefficients A(1), A(3), B(1), B(5).
-/

namespace OMA.R_oeis_a003273_R1_H2_R1

open scoped PowerSeries.WithPiTopology

/-- Fricke inversion on the imaginary axis for the quadratic twists of the
level-32 weight-two eta product, in the coordinate scaled by the conductor. -/
def H1 : Prop := ∀ k : ℕ, Squarefree k →
  let Y : Polynomial ℤ := Polynomial.X
  let a := fun m : ℕ ↦ jacobiSym k m *
    (Y * ∏ j ∈ Finset.Icc 1 m, ((1-Y^(4*j))^2 * (1-Y^(8*j))^2)).coeff m
  let c := if Odd k then Real.pi / (2 * Real.sqrt 2 * k) else Real.pi / (2 * k)
  let ε : ℂ := if k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 then 1 else -1
  let f := fun x : ℝ ↦ ∑' n : ℕ, (a n : ℂ) * (Real.exp (-(c * n) * x) : ℂ)
  ∀ x : ℝ, 0 < x → f (1 / x) = ε * (x : ℂ)^2 * f x

/-- Odd twists. Compare the exponentially convergent periods within each
positive-sign square class at 2, using the coefficients of g θ₂. -/
def H2 : Prop :=
  let X : PowerSeries ℤ := PowerSeries.X
  let g := X * ((∏' j : ℕ, (1-X^(8*(j+1)))) * (∏' j : ℕ, (1-X^(16*(j+1)))))
  let b := fun d : ℕ ↦ PowerSeries.coeff d (g * ∑' x : ℤ,
    PowerSeries.monomial (2*x.natAbs^2) (1:ℤ))
  let Y : Polynomial ℤ := Polynomial.X
  let a := fun k m : ℕ ↦ jacobiSym k m *
    (Y * ∏ j ∈ Finset.Icc 1 m, ((1-Y^(4*j))^2 * (1-Y^(8*j))^2)).coeff m
  let c := fun k : ℕ ↦ if Odd k then Real.pi / (2 * Real.sqrt 2 * k) else Real.pi / (2 * k)
  let P := fun k : ℕ ↦ ∑' n : ℕ, (a k n : ℂ) / (n : ℂ) * (Real.exp (-(c k * n)) : ℂ)
  ∀ d r : ℕ, Squarefree d → Squarefree r → d % 8 = r % 8 → (r % 8 = 1 ∨ r % 8 = 3) →
    (b r : ℂ)^2 * (Real.sqrt d : ℂ) * P d = (b d : ℂ)^2 * (Real.sqrt r : ℂ) * P r

/-- Even twists. Compare the periods for 2d and 2r using g θ₄. The common
factor √2 cancels, so the square roots are of the odd parts d and r. -/
def H3 : Prop :=
  let X : PowerSeries ℤ := PowerSeries.X
  let g := X * ((∏' j : ℕ, (1-X^(8*(j+1)))) * (∏' j : ℕ, (1-X^(16*(j+1)))))
  let b := fun d : ℕ ↦ PowerSeries.coeff d (g * ∑' x : ℤ,
    PowerSeries.monomial (4*x.natAbs^2) (1:ℤ))
  let Y : Polynomial ℤ := Polynomial.X
  let a := fun k m : ℕ ↦ jacobiSym k m *
    (Y * ∏ j ∈ Finset.Icc 1 m, ((1-Y^(4*j))^2 * (1-Y^(8*j))^2)).coeff m
  let c := fun k : ℕ ↦ if Odd k then Real.pi / (2 * Real.sqrt 2 * k) else Real.pi / (2 * k)
  let P := fun k : ℕ ↦ ∑' n : ℕ, (a k n : ℂ) / (n : ℂ) * (Real.exp (-(c k * n)) : ℂ)
  ∀ d r : ℕ, Squarefree d → Squarefree r → d % 8 = r % 8 → (r % 8 = 1 ∨ r % 8 = 5) →
    (b r : ℂ)^2 * (Real.sqrt d : ℂ) * P (2*d) = (b d : ℂ)^2 * (Real.sqrt r : ℂ) * P (2*r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3157f5388bd2437c220f446d318f28795b0a07d/proofs/CongruentNumber.Tunnell_odd.R1.H2.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326560
-- Finite Jacobi identities adapted from @oneski as in @Qwert-ly's reduction
-- of oeis-a003273.R1.H3. Only the elementary polynomial argument is used here.

namespace TunnellJacobi

open Polynomial Finset

set_option maxHeartbeats 1600000 in
/-- The q-binomial theorem together with the stability properties needed
when working modulo powers of X. The recursion is uniform over rings. -/
theorem qbinomial :
  ∃ choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R,
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
  (∀ {R : Type} [CommRing R] (q : R) (n k : ℕ), k ≤ n →
    choose q n k * fac q k * fac q (n-k) = fac q n) ∧
  (∀ {R : Type} [CommRing R] (q : R) (n : ℕ),
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k) ∧
  (∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ {n : ℕ}, d ≤ n → fac q n = fac q d) ∧
  (∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ n k : ℕ, k ≤ n → d ≤ k → d ≤ n-k → choose q n k * fac q d = 1) ∧
  (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) ∧
  (∀ {R : Type} [CommRing R] (q t : R) (n : ℕ),
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k) := by
  let choose {R : Type} [CommRing R] (q : R) (n : ℕ) : ℕ → R :=
    Nat.rec (motive := fun _ => ℕ → R)
      (fun k => Nat.casesOn k 1 (fun _ => 0))
      (fun i row k => Nat.casesOn k 1 (fun j => row (j+1) + q^(i-j)*row j)) n
  have choose_nil {R : Type} [CommRing R] (q : R) (k : ℕ) : choose q 0 (k+1) = 0 := rfl
  have choose_step {R : Type} [CommRing R] (q : R) (n k : ℕ) :
      choose q (n+1) (k+1) = choose q n (k+1) + q^(n-k)*choose q n k := rfl
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

  have choose_zero {R : Type} [CommRing R] (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

  have choose_above {R : Type} [CommRing R] (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
    induction n generalizing k with
    | zero => cases k <;> first | rfl | omega
    | succ n ih =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [choose_step, ih (by omega), ih (by omega), mul_zero, add_zero]

  have choose_self {R : Type} [CommRing R] (q : R) (n : ℕ) : choose q n n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [choose_step, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

  have factorial_formula {R : Type} [CommRing R] (q : R) (n k : ℕ) (hk : k ≤ n) :
      choose q n k * fac q k * fac q (n-k) = fac q n := by
    induction n generalizing k with
    | zero =>
      obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
      simp [choose_zero,fac]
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
      rw [choose_step, Nat.succ_sub_succ_eq_sub]
      calc
        _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
            q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
            have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
              simpa only [← step] using fac_succ q (n-(l+1))
            rw [hfac,fac_succ q l]
            ring
        _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

  let product {R : Type} [CommRing R] (q : R) (n : ℕ) : R[X] :=
    ∏ i ∈ range n, (1 + C (q^i) * X)

  have product_coeff {R : Type} [CommRing R] (q : R) (n k : ℕ) :
      (product q n).coeff k = q^(k.choose 2)*choose q n k := by
    induction n generalizing k with
    | zero =>
      cases k <;> simp [product,choose_zero,choose_nil,Polynomial.coeff_one]
    | succ n ih =>
      have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
        unfold product; rw [prod_range_succ]
        change product q n*(1+C (q^n)*X) = _
        ring
      rw [e,coeff_add,coeff_C_mul]
      cases k with
      | zero => simp [choose_zero,ih]
      | succ k =>
        rw [Polynomial.coeff_mul_X,ih,ih,choose_step]
        by_cases h : k ≤ n
        · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
          have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
          rw [mul_add]
          congr 1
          rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
        · rw [choose_above _ (by omega : n < k)]
          simp

  have expansion {R : Type} [CommRing R] (q : R) (n : ℕ) :
      (∏ j ∈ range n, (1 + C (q^j)*X)) =
        ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
    ext k
    change (product q n).coeff k = _
    rw [product_coeff, finsetSum_coeff]
    simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases hk : k < n+1
    · simp [hk]
    · simp [hk, choose_above q (show n < k by omega)]

  have fac_unit {R : Type} [CommRing R] (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [fac_succ]
      exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

  have fac_stable {R : Type} [CommRing R] (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
      fac q n = fac q d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
        sub_zero,mul_one,ih (by omega)]

  have choose_stable {R : Type} [CommRing R] (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
      (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
    apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
    have h := factorial_formula q n k hk
    rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
    simpa only [one_mul] using h

  have map_choose {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
      f (choose q n k) = choose (f q) n k := by
    induction n generalizing k with
    | zero => cases k <;> simp [choose_zero,choose_nil]
    | succ n ih => cases k <;> simp [choose_zero,choose_step,ih]

  have expansion_eval {R : Type} [CommRing R] (q t : R) (n : ℕ) :
      (∏ j ∈ range n, (1 + q^j*t)) =
        ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
    have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
    simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

  exact ⟨@choose, @factorial_formula, @expansion, @fac_stable, @choose_stable,
    @map_choose, @expansion_eval⟩

end TunnellJacobi

namespace TunnellJacobi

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

open Polynomial

/-- The centered finite product identity, first in a field and then by specialization. -/
theorem balanced (choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R)
    (expansion_eval : ∀ {R : Type} [CommRing R] (q t : R) (n : ℕ),
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k)
    (map_choose : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) :
    ∀ {R : Type} [CommRing R] (t : R) (N : ℕ),
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
      t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * choose (t^2) (2*N) k := by
  have balanced_field {K : Type} [Field K] (t : K) (ht : t ≠ 0) (N : ℕ) :
      (∏ i ∈ range N, (1-t^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
          t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * choose (t^2) (2*N) k := by
    rw [←product_side t ht N, expansion_eval, Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
        (-1:K)^k * (-1:K)^N := by
      rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
        Int.cast_negOnePow_natCast]
    rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
    ring
  intro R _ t N
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    map_choose,hxt] using congrArg g hpoly

end TunnellJacobi

namespace TunnellJacobi

open Finset Polynomial
open LaurentPolynomial hiding C

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

set_option maxHeartbeats 2500000 in
/-- Differentiate the finite q-binomial identity at a root in the Laurent
polynomials, pair opposite terms, then specialize the resulting identity. -/
theorem cubic (choose : ∀ {R : Type} [CommRing R], R → ℕ → ℕ → R) :
    let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
    (∀ {R : Type} [CommRing R] (q : R) (n k : ℕ), k ≤ n →
    choose q n k * fac q k * fac q (n-k) = fac q n) →
    (∀ {R : Type} [CommRing R] (q : R) (n : ℕ),
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k) →
    (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n k : ℕ),
    f (choose q n k) = choose (f q) n k) →
    ∀ {R : Type} [CommRing R] (q : R) (N : ℕ),
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * choose q (2*N+1) (N+1+k) := by
  intro fac factorial_formula expansion map_choose
  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) :
      fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..
  let q : LaurentPolynomial ℤ := T 1

  have fac_ne (n : ℕ) : fac q n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj he
    have e : (1 : ℤ[X]) = X^(j+1) := by
      apply Polynomial.toLaurent_injective
      simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
    have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
    simp at c

  have choose_symm (m k : ℕ) (hk : k ≤ m) :
      choose q m k = choose q m (m-k) := by
    have a := factorial_formula q m k hk
    have b := factorial_formula q m (m-k) (by omega)
    rw [Nat.sub_sub_self hk, mul_right_comm] at b
    exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

  have weighted_expansion (n : ℕ) (t : LaurentPolynomial ℤ) :
      t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
        ∑ k ∈ range (n+1), (k:LaurentPolynomial ℤ)*(q^(k.choose 2)*choose q n k)*t^k := by
    rw [expansion, map_sum, eval_finsetSum, mul_sum]
    exact sum_congr rfl fun k _ => derivative_monom _ _ _

  have reflected_fac (n : ℕ) :
      ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : LaurentPolynomial ℤ)) =
        (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [prod_range_succ, ih, fac_succ, pow_succ]
      have hp : (1 - (T (-((n:ℤ)+1)) : LaurentPolynomial ℤ)) =
        -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
        simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
        ring
      rw [hp]
      have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
        ring
      have ht : (T (-((n+1+1).choose 2:ℤ)) : LaurentPolynomial ℤ) =
          T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
        rw [← T_add,he,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [ht]
      ring

  have weighted_root (n : ℕ) :
      let t : LaurentPolynomial ℤ := -T (-(n:ℤ))
      t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
        (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
    dsimp only
    let t : LaurentPolynomial ℤ := -T (-(n:ℤ))
    let f (j : ℕ) : Polynomial (LaurentPolynomial ℤ) := 1+C (q^j)*X
    change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
    have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
      simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
    have ht : t*q^n = -1 := by
      simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
    have center : (f n).eval t = 0 := by simp [ev]
    have dc : (f n).derivative.eval t = q^n := by
      simp only [f, derivative_add, derivative_one, zero_add, derivative_C_mul, derivative_X,
        mul_one, eval_C]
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

  let weight (n r : ℕ) : LaurentPolynomial ℤ :=
    (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
      ((r:LaurentPolynomial ℤ)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

  have weight_clean (n r : ℕ) : weight n r =
      (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
        (r:LaurentPolynomial ℤ) * choose q (2*n+1) r := by
    simp only [weight,q,neg_pow (T (-(n:ℤ)) : LaurentPolynomial ℤ),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
      mul_neg, mul_comm (r:ℤ) (n:ℤ)]
    ring

  have weight_pair (n k : ℕ) (hk : k ≤ n) :
      weight n (n-k) + weight n (n+1+k) =
        (-1)^k*(2*k+1:LaurentPolynomial ℤ)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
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
    have sign (a b : ℕ) : (-1:LaurentPolynomial ℤ)^(a+a+b) = (-1)^b := by
      rw [← two_mul, pow_add,pow_mul]
      norm_num
    rw [weight_clean,weight_clean,eL,eR, hc,
      show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
      show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
    rw [show (q^((k+1).choose 2):LaurentPolynomial ℤ)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
    rw [Nat.cast_sub hk]
    push_cast
    ring

  have cubic_laurent (n : ℕ) : fac q n ^ 2 =
      ∑ k ∈ range (n+1), (-1)^k * (2*k+1:LaurentPolynomial ℤ) * q^((k+1).choose 2) *
        choose q (2*n+1) (n+1+k) := by
    have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
    have h' := congrArg (fun u:LaurentPolynomial ℤ => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
    rw [mul_sum] at h'
    change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
    have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:LaurentPolynomial ℤ) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
      calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
           _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
    rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
    rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

  intro R _ q N
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp

end TunnellJacobi

namespace TunnellJacobi

open Finset Polynomial

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

set_option maxHeartbeats 1800000 in
/-- The two Jacobi product identities modulo X^(d+1), with no infinite products. -/
theorem congruences :
    (∀ d : ℕ,
      (X : ℤ[X])^(d+1) ∣
        (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
        ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)) ∧
    (∀ d : ℕ,
      (X : ℤ[X])^(d+1) ∣
        (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
        (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
        ∏ t ∈ Icc 1 d, (1-X^(8*t))) := by
  obtain ⟨choose, factorial_formula, expansion, fac_stable, choose_stable, map_choose,
    expansion_eval⟩ := qbinomial
  let fac {R : Type} [CommRing R] (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))
  change ∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ {n : ℕ}, d ≤ n → fac q n = fac q d at fac_stable
  change ∀ {R : Type} [CommRing R] (q : R) {d : ℕ}, q^(d+1) = 0 →
    ∀ n k : ℕ, k ≤ n → d ≤ k → d ≤ n-k → choose q n k * fac q d = 1 at choose_stable
  have fac_succ {R : Type} [CommRing R] (q : R) (n : ℕ) :
      fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..
  have cubic_stabilized {R : Type} [CommRing R] (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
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

  have map_fac {R : Type} [CommRing R] {S : Type} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
      f (fac q n) = fac (f q) n := by simp [fac]

  have poly_fac (s n : ℕ) :
      fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
    induction n with
    | zero => simp [fac]
    | succ n ih =>
      rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

  let trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

  have nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
    rw [← map_pow]
    exact AdjoinRoot.mk_self

  have trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
    rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

  have cubic_congruence
      (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
        fac q N ^ 2 = ∑ k ∈ range (N+1),
          ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
      ∀ d : ℕ,
        (X : ℤ[X])^(d+1) ∣
          (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
          ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2) := by
    intro d
    let t := trunc d
    let q := (X:ℤ[X])^8
    apply (AdjoinRoot.mk_eq_mk).mp
    change t _ = t _
    have he := congrArg t (hc (2*d))
    change t (fac q (2*d)^2) = t (∑ k ∈ range (2*d+1),
      ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2)*choose q (2*(2*d)+1) (2*d+1+k)) at he
    simp only [map_pow,map_fac,map_sum,map_mul,map_add,map_neg,map_one,map_ofNat,map_natCast,map_choose] at he
    have hh := cubic_stabilized (t q) d (2*d) (by omega) (trunc_pow d 8 (by decide)) he
    rw [← poly_fac]
    simp only [map_pow,map_fac,map_sum,map_mul]
    apply hh.trans
    apply sum_congr rfl
    intro k _
    have hcst (a : ℤ) : t (C a) = (a : _) := by
      rw [show C a = (a : ℤ[X]) by simp, map_intCast]
    simp only [hcst]
    push_cast
    dsimp only [q]
    rw [map_pow,← pow_mul]

  have fac_even_odd {R : Type} [CommRing R] (t : R) (N : ℕ) :
      fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
    induction N with
    | zero => simp [fac]
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
        ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
      ring

  have centered_sum {R : Type} [CommRing R] (N : ℕ) (f : ℤ → R) :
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

  have theta_stabilized {R : Type} [CommRing R] (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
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

  have theta_congruence
      (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
        (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
          (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
            choose (t^2) (2*N) k) : ∀ d : ℕ,
        (X : ℤ[X])^(d+1) ∣
          (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
          (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
          ∏ t ∈ Icc 1 d, (1-X^(8*t)) := by
    intro d
    apply (AdjoinRoot.mk_eq_mk).mp
    change trunc d _ = trunc d _
    have he := theta_stabilized (trunc d (X^4)) d (2*d) (by omega) (trunc_pow d 4 (by decide)) (hc d (2*d))
    rw [← poly_fac,← poly_fac]
    have hh : trunc d (X^8) = (trunc d (X^4))^2 := by rw [← map_pow,← pow_mul]
    simp only [map_pow,map_mul,map_sum,map_fac] at he ⊢
    rw [he]
    congr 1
    · apply sum_congr rfl
      intro j _
      have hC : trunc d (C (j.negOnePow : ℤ)) = ((j.negOnePow:ℤ) : _) := by
        rw [show C (j.negOnePow:ℤ) = ((j.negOnePow:ℤ):ℤ[X]) by simp, map_intCast]
      rw [hC,← pow_mul]
    · rw [← pow_mul]

  exact ⟨cubic_congruence (fun N => cubic (@choose) (@factorial_formula) (@expansion)
      (@map_choose) (Polynomial.X ^ 8) N),
    theta_congruence (fun d N => balanced (@choose) (@expansion_eval) (@map_choose)
      (trunc d (Polynomial.X ^ 4)) N)⟩

theorem unary_to_lattice (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  obtain ⟨h₁, h₂⟩ := congruences
  let f (a : ℕ) : ℤ[X] := ∏ t ∈ Icc 1 d, (1-X^(a*t))
  let c (k : ℕ) : ℤ[X] := C ((-1:ℤ)^k*(2*k+1))*X^(8*(k+1).choose 2)
  let g (j : ℤ) : ℤ[X] := C (j.negOnePow:ℤ)*X^(4*j.natAbs^2)
  let S := ∑ k ∈ range (d+1), c k
  let T := ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), g j
  have hc : X^(d+1) ∣ f 8 ^ 3 - S := h₁ d
  have ht : X^(d+1) ∣ f 4 ^ 2 - T * f 8 := h₂ d
  have hd : X^(d+1) ∣ X*f 4^2*f 8^2 - X*S*T := by
    have h := dvd_add (ht.mul_left (X * f 8 ^2)) (hc.mul_left (X*T))
    convert h using 1
    ring
  have he := X_pow_dvd_iff.1 hd d (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hf : (∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)) =
      f 4^2 * f 8^2 := by simp only [f, prod_mul_distrib, prod_pow]
  rw [hf, ←mul_assoc, he]
  have hm (k : ℕ) (j : ℤ) : (X*c k*g j).coeff d =
    if (2*k+1)^2+4*j.natAbs^2=d then (((k:ℤ)+j).negOnePow:ℤ)*(2*k+1) else 0 := by
    have hp : X*c k*g j = C (((-1:ℤ)^k*(2*k+1))*(j.negOnePow:ℤ)) *
      X^(1+8*(k+1).choose 2+4*j.natAbs^2) := by
      simp only [c,g,map_mul,pow_add,pow_one]
      ring
    rw [hp,exponent_eq,coeff_C_mul_X_pow]
    simp only [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
  simp only [S,T,mul_sum,sum_mul,finsetSum_coeff,hm]
  exact Finset.sum_comm

end TunnellJacobi

section Bounds

open Finset

/-- Each vertical line meets a circle in at most two points. -/
private lemma slice_card (d k : ℕ) (S : Finset ℤ) :
    (S.filter fun j ↦ (2*k+1)^2 + 4*j.natAbs^2 = d).card ≤ 2 := by
  let T := S.filter fun j ↦ (2*k+1)^2 + 4*j.natAbs^2 = d
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [h]
  have sub : T ⊆ {u, -u} := by
    intro j hj
    have ha := (mem_filter.mp hj).2
    have hb := (mem_filter.mp hu).2
    have e : j.natAbs ^ 2 = u.natAbs ^ 2 := by omega
    have ej : j.natAbs = u.natAbs := by
      simpa only [pow_two, Nat.sqrt_eq] using congrArg Nat.sqrt e
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))

/-- A linear coefficient bound, uniform in the twisting parameter, including
the bad primes. Only the finite Jacobi identities and a lattice count enter. -/
theorem twist_bound (k d : ℕ) :
    let X := (Polynomial.X : Polynomial ℤ)
    let a := jacobiSym k d *
      (X * ∏ j ∈ Icc 1 d, ((1-X^(4*j))^2 * (1-X^(8*j))^2)).coeff d
    ‖(a : ℂ)‖ ≤ 2 * (d : ℝ) := by
  dsimp only
  rw [TunnellJacobi.unary_to_lattice, Complex.norm_intCast]
  suffices h : |jacobiSym k d * (∑ i ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      if (2*i+1)^2 + 4*j.natAbs^2 = d then
        (((i:ℤ)+j).negOnePow : ℤ) * (2*i+1) else 0)| ≤ 2 * (d:ℤ) by
    exact_mod_cast h
  have hjac : |jacobiSym k d| ≤ 1 := by
    rcases jacobiSym.trichotomy k d with h|h|h <;> simp [h]
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hjac (abs_nonneg _)) ?_
  rw [one_mul]
  let S := Icc (-(d:ℤ)) (d:ℤ)
  let w (i : ℕ) (j : ℤ) : ℤ :=
    if (2*i+1)^2 + 4*j.natAbs^2 = d then
      (((i:ℤ)+j).negOnePow : ℤ) * (2*i+1) else 0
  have bound (i : ℕ) : |∑ j ∈ S, w i j| ≤ 2 * (d.sqrt:ℤ) := by
    let T := S.filter fun j ↦ (2*i+1)^2 + 4*j.natAbs^2 = d
    have ht : T.card ≤ 2 := slice_card d i S
    unfold w
    rw [← sum_filter]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum
        (g := fun _ : ℤ ↦ (d.sqrt:ℤ)) ?_) ?_)
    · intro j hj
      have h := (mem_filter.mp hj).2
      have hi := Nat.le_sqrt'.mpr (show (2*i+1)^2 ≤ d by omega)
      have hv : |(((i:ℤ)+j).negOnePow : ℤ)| = 1 := by
        rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl
      rw [abs_mul, hv, one_mul, abs_of_nonneg (by positivity)]
      exact_mod_cast hi
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have hsub : range d.sqrt ⊆ range (d+1) := range_mono (by have := Nat.sqrt_le_self d; omega)
  change |∑ i ∈ range (d+1), ∑ j ∈ S, w i j| ≤ _
  rw [← sum_subset hsub (f := fun i ↦ ∑ j ∈ S, w i j) (by
    intro i _ hi
    rw [mem_range] at hi
    apply sum_eq_zero
    intro j _
    exact if_neg fun h ↦ hi (by
      have := Nat.le_sqrt'.mpr (show (2*i+1)^2 ≤ d by omega)
      omega))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ bound i).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hs : (d.sqrt:ℤ) * (d.sqrt:ℤ) ≤ d := by exact_mod_cast Nat.sqrt_le d
  nlinarith

end Bounds

section Mellin

open Filter Set MeasureTheory Asymptotics

section Analysis

variable {a : ℕ → ℂ} {c : ℝ}

/-- Absolute convergence majorant on every closed positive ray. -/
private lemma exp_majorant {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ ↦ (2 * (n : ℝ)) * Real.exp (-r * n)) := by
  simpa only [pow_one, mul_assoc] using
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hr).mul_left 2

private lemma kernel_dom (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c)
    (n : ℕ) {t x : ℝ} (ht : t ≤ x) :
    ‖a n * (Real.exp (-(c * n) * x) : ℂ)‖ ≤ 2 * (n : ℝ) * Real.exp (-(c * t) * n) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (ha n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  calc
    _ ≤ -(c * n) * t := mul_le_mul_of_nonpos_left ht (by simp; positivity)
    _ = _ := by ring

private lemma kernel_sum (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ a n * (Real.exp (-(c * n) * x) : ℂ)) :=
  (exp_majorant (mul_pos hc hx)).of_norm_bounded fun n ↦ kernel_dom ha hc n le_rfl

private lemma kernel_continuous (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(c * n) * x) : ℂ)) (Ioi 0) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  change 0 < t at ht
  refine ⟨Ioi (t/2), isOpen_Ioi, half_lt_self ht, ?_⟩
  exact continuousOn_tsum (f := fun (n : ℕ) (x : ℝ) ↦ a n * (Real.exp (-(c * n) * x) : ℂ))
    (fun _ ↦ by fun_prop) (exp_majorant (mul_pos hc (half_pos ht)))
    (fun n _ hx ↦ kernel_dom ha hc n (le_of_lt hx.2))

/-- Split off a common exponential using n ≥ 1 on the support. -/
private lemma kernel_decay (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c) (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(c * n) * x) : ℂ)) =O[atTop]
      (fun x : ℝ ↦ x ^ r) := by
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) r).isBigO
  rw [isBigO_iff]
  refine ⟨∑' n : ℕ, 2 * (n : ℝ) * Real.exp (-(c/2) * n), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h := (kernel_sum ha hc (show 0 < x by linarith)).norm
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_
    ((exp_majorant (half_pos hc)).mul_right _))
  intro n
  refine (kernel_dom ha hc n (le_refl x)).trans ?_
  rw [mul_assoc (2 * (n:ℝ)), ← Real.exp_add]
  by_cases hn : n = 0
  · simp [hn]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₁ : (n : ℝ) ≤ x*n := le_mul_of_one_le_left (by positivity) hx
  have h₂ : x ≤ x*n := le_mul_of_one_le_right (by linarith) hn'
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le]

/-- The right half-plane in the problem is sufficient even with the elementary
linear coefficient bound. -/
private lemma dirichlet_majorant (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c)
    {r : ℝ} (hr : 2 < r) :
    Summable fun n : ℕ ↦ ‖a n‖ / (c * n) ^ r := by
  have h0 : a 0 = 0 := norm_le_zero_iff.mp (by simpa using ha 0)
  have h := (Real.summable_one_div_nat_rpow.mpr (show 1 < r - 1 by linarith)).mul_left
    (2 / c ^ r)
  refine h.of_nonneg_of_le (fun n ↦ by positivity) ?_
  intro n
  by_cases hn : n = 0
  · simp [h0, hn, Real.zero_rpow (show r - 1 ≠ 0 by linarith)]
  have hn' : 0 < (n:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (ha n) (by positivity : 0 ≤ (c*n)^r)).trans ?_
  rw [Real.mul_rpow hc.le hn'.le, Real.rpow_sub hn', Real.rpow_one]
  exact le_of_eq (by field_simp)

end Analysis

open Set MeasureTheory

/-- Splitting a weight-two Mellin integral at its fixed point. The substitution
t ↦ 1 / t turns the small half into the large half times the root number. -/
private lemma split_center {f : ℝ → ℂ} {ε : ℂ} (hi : IntegrableOn f (Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → f (1 / x) = ε * (x : ℂ)^2 * f x) :
    mellin f 1 = (1 + ε) * ∫ x : ℝ in Ioi 1, f x := by
  have hsmall : (∫ t : ℝ in Ioo 0 1, f t) = ε * ∫ t : ℝ in Ioi 1, f t := by
    have h1 := integral_comp_rpow_Ioi ((Ioo (0 : ℝ) 1).indicator f)
      (show (-1:ℝ) ≠ 0 by norm_num)
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self)] at h1
    rw [← h1, ← integral_const_mul]
    let g := fun t : ℝ ↦ ε * f t
    have h2 : (∫ t : ℝ in Ioi 0, (Ioi 1).indicator g t) = ∫ t : ℝ in Ioi 1, g t := by
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
    change _ = ∫ t : ℝ in Ioi 1, g t
    rw [← h2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    dsimp only
    rw [Real.rpow_neg_one, ← one_div, abs_neg, abs_one, one_mul]
    have he : 1/t ∈ Ioo (0:ℝ) 1 ↔ 1 < t := by
      simp only [mem_Ioo, one_div_pos.mpr ht, true_and, div_lt_iff₀ ht, one_mul]
    by_cases h : 1 < t
    · rw [indicator_of_mem (he.mpr h), indicator_of_mem (show t ∈ Ioi 1 from h), hfe t ht,
        show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      dsimp [g]
      field_simp
    · rw [indicator_of_notMem (mt he.mp h), indicator_of_notMem (show t ∉ Ioi 1 from h), smul_zero]
  have split := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := 1))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, integral_Ioc_eq_integral_Ioo, hsmall] at split
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, split]
  ring

/-- Termwise integration above the fixed point gives an exponentially convergent
series. The convention for the term n = 0 agrees with LSeries.term. -/
private lemma upper_half {a : ℕ → ℂ} {c : ℝ} (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ))
    (hc : 0 < c) :
    (c : ℂ) * (∫ t : ℝ in Ioi 1, ∑' n : ℕ, a n * (Real.exp (-(c * n) * t) : ℂ)) =
      ∑' n : ℕ, a n / (n : ℂ) * (Real.exp (-(c * n)) : ℂ) := by
  have h0 : a 0 = 0 := norm_le_zero_iff.mp (by simpa using ha 0)
  let g (n : ℕ) (t : ℝ) := a n * (Real.exp (-(c * n) * t) : ℂ)
  have hi (n : ℕ) : IntegrableOn (g n) (Ioi 1) := by
    by_cases hn : n = 0
    · simp [g, hn, h0]
    have hn' : -(c * (n:ℝ)) < 0 := by simpa using mul_pos hc (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n:ℝ))
    exact (integrableOn_exp_mul_Ioi hn' 1).ofReal.const_mul (a n)
  have hs : Summable fun n : ℕ ↦ ∫ t : ℝ in Ioi 1, ‖g n t‖ := by
    have base : Summable fun n : ℕ ↦ (2/c) * Real.exp (-c * n) := by
      simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left (2/c)
    refine base.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    intro n
    by_cases hn : n = 0
    · simp only [hn, g, h0, zero_mul, norm_zero, integral_zero]
      positivity
    have hn' : 0 < (n:ℝ) := by positivity
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hc hn')),
      mul_one, neg_div_neg_eq, neg_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (ha n) (by positivity : 0 ≤ Real.exp (-(c*n)) / (c*n)))
    exact le_of_eq (by field_simp)
  have h := hasSum_integral_of_summable_integral_norm (F := g) hi hs
  rw [← (h.mul_left (c:ℂ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [g, hn, h0]
  have hn' : 0 < (n:ℝ) := by positivity
  dsimp only [g]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hc hn')), mul_one, neg_div_neg_eq,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp


/-- A weight-two inversion law and a linear bound suffice for continuation
and the central-value formula. The scaling c is 2π divided by the square root
of the conductor in the application. -/
theorem continue_of_inversion {a : ℕ → ℂ} {c : ℝ} {ε : ℂ}
    (ha : ∀ n, ‖a n‖ ≤ 2 * (n : ℝ)) (hc : 0 < c) (he : ε ≠ 0)
    (hfe : let f := fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(c * n) * x) : ℂ)
           ∀ x : ℝ, 0 < x → f (1 / x) = ε * (x : ℂ)^2 * f x) :
    ∃ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re → L s = LSeries a s) ∧
      L 1 = (1 + ε) * ∑' n : ℕ, a n / (n : ℂ) * (Real.exp (-(c * n)) : ℂ) := by
  let f := fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(c * n) * x) : ℂ)
  have hi : LocallyIntegrableOn f (Ioi 0) :=
    (kernel_continuous ha hc).locallyIntegrableOn measurableSet_Ioi
  have htop (r : ℝ) : (fun x ↦ f x - 0) =O[atTop] (fun x : ℝ ↦ x ^ r) := by
    simp only [sub_zero]
    exact kernel_decay ha hc r
  let P : WeakFEPair ℂ := {
    f := f, g := f, k := 2, ε := ε, f₀ := 0, g₀ := 0
    hf_int := hi, hg_int := hi, hk := by norm_num, hε := he
    h_feq := by
      intro x hx
      rw [smul_eq_mul, Real.rpow_two, Complex.ofReal_pow]
      exact hfe x hx
    hf_top := htop, hg_top := htop }
  have strong : IsStrongFEPair P := ⟨rfl,rfl⟩
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let L := fun s : ℂ ↦ (c:ℂ)^s * (Complex.Gamma s)⁻¹ * P.Λ s
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · exact ((differentiable_id.const_cpow (Or.inl hc')).mul
      Complex.differentiable_one_div_Gamma).mul strong.differentiable_Λ
  · intro s hs
    have hs' : 0 < s.re := by linarith
    have h0 : a 0 = 0 := norm_le_zero_iff.mp (by simpa using ha 0)
    have h := hasSum_mellin (a := a) (p := fun n ↦ c * n) (F := f) (s := s)
      (fun n ↦ by by_cases hn : n = 0
                  · exact Or.inl (hn ▸ h0)
                  · exact Or.inr (by positivity))
      hs' (fun _ ht ↦ (kernel_sum ha hc ht).hasSum) (dirichlet_majorant ha hc hs)
    change (c:ℂ)^s * (Complex.Gamma s)⁻¹ * P.Λ s = _
    rw [strong.Λ_eq]
    symm
    apply HasSum.tsum_eq
    refine (h.mul_left ((c:ℂ)^s * (Complex.Gamma s)⁻¹)).congr_fun (fun n ↦ ?_)
    simp only [LSeries.term_def]
    by_cases hn : n = 0
    · simp [hn, h0]
    rw [if_neg hn, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
    have hm := Complex.Gamma_ne_zero_of_re_pos hs'
    have hcS : (c:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hc')
    field_simp
  · have int : IntegrableOn f (Ioi 0) := by
      simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using
        (strong.hasMellin 1).1
    have center : P.Λ 1 = (1 + ε) * ∫ x : ℝ in Ioi 1, f x :=
      ((strong.hasMellin 1).2.symm).trans (split_center int hfe)
    dsimp only [L]
    rw [Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one, center, mul_left_comm,
      ← upper_half ha hc]

end Mellin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ecba35639aebb8ef086cbd1c383d1c4693d135e/proofs/oeis-a003273.R1.H1.lean (via LTS Wiki)
-- Coefficientwise summability argument by @Qwert-ly.
private lemma coeff_tsum_theta (c d : ℕ) (hc : 0 < c) :
    PowerSeries.coeff d (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) =
      ∑ x ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), if c * x.natAbs ^ 2 = d then (1 : ℤ) else 0 := by
  have hfin : ∀ n : ℕ, ∀ x : ℤ, x ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) →
      PowerSeries.coeff n (PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) = 0 := by
    intro n x hx
    rw [PowerSeries.coeff_monomial, if_neg]
    intro heq
    apply hx
    have hle : x.natAbs ≤ n := by nlinarith
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsumm : Summable (fun x : ℤ => PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro n
    exact (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
      (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) (hfin n)).summable
  have hhas : HasSum (fun x : ℤ => PowerSeries.coeff d (PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)))
      (PowerSeries.coeff d (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ))) :=
    (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp hsumm.hasSum d
  have hhas2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := Finset.Icc (-(d : ℤ)) (d : ℤ)) (hfin d)
  have heq := hhas.unique hhas2
  rw [heq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_monomial]
  by_cases h : c * x.natAbs ^ 2 = d
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- All factors above the truncation degree can be discarded even in the
presence of an arbitrary series multiplier. -/
private lemma discard_product (p : PowerSeries ℤ) {d c : ℕ} (hd : d < c) :
    PowerSeries.coeff d (p * ∏' j : ℕ, (1 - PowerSeries.X ^ (c * (j+1)))) =
      PowerSeries.coeff d p := by
  let f (j : ℕ) := (1 : PowerSeries ℤ) - PowerSeries.X ^ (c * (j+1))
  have hm : Multipliable f := by
    simp only [f, sub_eq_add_neg]
    apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
    norm_cast
    nlinarith
  have hf (s : Finset ℕ) : PowerSeries.coeff d (p * ∏ j ∈ s, f j) = PowerSeries.coeff d p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, mul_comm (f i), ← mul_assoc]
      dsimp only [f] at ih ⊢
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by nlinarith), sub_zero, ih]
  have ht : Filter.Tendsto (fun s : Finset ℕ ↦ PowerSeries.coeff d (p * ∏ j ∈ s, f j))
      Filter.atTop (nhds (PowerSeries.coeff d (p * ∏' j, f j))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) d).tendsto _).comp
      (hm.hasProd.const_mul p)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.Eventually.of_forall
    (fun s ↦ (hf s).symm)))

/-- Nonzero reference coefficients at the odd indices 1, 3 and the even-twist
indices 1, 5. This avoids any nonvanishing assumption on a reference L-value. -/
theorem reference_coefficients :
    let X : PowerSeries ℤ := PowerSeries.X
    let g := X * ((∏' j : ℕ, (1-X^(8*(j+1)))) * (∏' j : ℕ, (1-X^(16*(j+1)))))
    let b := fun c d : ℕ ↦ PowerSeries.coeff d (g * ∑' x : ℤ,
      PowerSeries.monomial (c*x.natAbs^2) (1:ℤ))
    b 2 1 = 1 ∧ b 2 3 = 2 ∧ b 4 1 = 1 ∧ b 4 5 = 2 := by
  intro X g b
  have small (c d : ℕ) (hc : 0 < c) (hd : d < 8) :
      b c (d+1) = ∑ x ∈ Finset.Icc (-(d:ℤ)) (d:ℤ),
        if c*x.natAbs^2 = d then (1:ℤ) else 0 := by
    dsimp only [b, g, X]
    rw [mul_assoc, ← pow_one (PowerSeries.X : PowerSeries ℤ),
      PowerSeries.coeff_X_pow_mul, pow_one, mul_comm, ← mul_assoc, discard_product _ (by omega : d < 16),
      discard_product _ hd, coeff_tsum_theta c d hc]
  have h₁ := small 2 0 (by decide) (by decide)
  have h₂ := small 2 2 (by decide) (by decide)
  have h₃ := small 4 0 (by decide) (by decide)
  have h₄ := small 4 4 (by decide) (by decide)
  exact ⟨h₁.trans (by decide), h₂.trans (by decide), h₃.trans (by decide), h₄.trans (by decide)⟩

private lemma period_zero {x y : ℤ} {d r : ℕ} {u v : ℂ}
    (hd : 0 < d) (hx : x = 0) (hy : y ≠ 0)
    (h : (y : ℂ)^2 * (Real.sqrt d : ℂ) * u = (x : ℂ)^2 * (Real.sqrt r : ℂ) * v) :
    u = 0 := by
  rw [hx, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hy))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)).ne'))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a003273_R1.H2 := by
  intro fr cmpOdd cmpEven k hk X g theta coeff Y₀ a₀ cont hb
  let b := fun t d : ℕ ↦ PowerSeries.coeff d (g * ∑' x : ℤ,
    PowerSeries.monomial (t*x.natAbs^2) (1:ℤ))
  change b (if Odd k then 2 else 4) (if Odd k then k else k/2) = 0 at hb
  let Y : Polynomial ℤ := Polynomial.X
  let a := fun k m : ℕ ↦ jacobiSym k m *
    (Y * ∏ j ∈ Finset.Icc 1 m, ((1-Y^(4*j))^2 * (1-Y^(8*j))^2)).coeff m
  let c := fun k : ℕ ↦ if Odd k then Real.pi / (2 * Real.sqrt 2 * k) else Real.pi / (2 * k)
  let P := fun k : ℕ ↦ ∑' n : ℕ, (a k n : ℂ) / (n : ℂ) * (Real.exp (-(c k * n)) : ℂ)
  let ε : ℂ := if k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 then 1 else -1
  have hkpos := Nat.pos_of_ne_zero hk.ne_zero
  have hc : 0 < c k := by dsimp only [c]; split <;> positivity
  have he : ε ≠ 0 := by dsimp only [ε]; split <;> norm_num
  obtain ⟨L, hL, center⟩ := continue_of_inversion (a := fun n ↦ (a k n : ℂ))
    (fun n ↦ twist_bound k n) hc he (fr k hk)
  refine ⟨L, hL, ?_⟩
  change L 1 = (1 + ε) * P k at center
  rw [center]
  by_cases hs : k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3
  swap
  · simp [ε, hs]
  suffices P k = 0 by rw [this, mul_zero]
  obtain ⟨h₁, h₃, h₂, h₁₀⟩ : b 2 1 = 1 ∧ b 2 3 = 2 ∧ b 4 1 = 1 ∧ b 4 5 = 2 :=
    reference_coefficients
  by_cases ho : Odd k
  · rw [if_pos ho, if_pos ho] at hb
    obtain ⟨n, hn⟩ := ho
    rcases (show k % 8 = 1 ∨ k % 8 = 3 by omega) with hm | hm
    · exact period_zero hkpos hb (show b 2 1 ≠ 0 by omega)
        (cmpOdd k 1 hk squarefree_one hm (by decide))
    · exact period_zero hkpos hb (show b 2 3 ≠ 0 by omega)
        (cmpOdd k 3 hk Nat.prime_three.squarefree hm (by decide))
  · rw [if_neg ho, if_neg ho] at hb
    have heq : 2 * (k / 2) = k :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
    have hd := hk.squarefree_of_dvd (show k/2 ∣ k from ⟨2, by omega⟩)
    have hdpos : 0 < k/2 := by omega
    suffices P (2*(k/2)) = 0 by rwa [heq] at this
    rcases (show k/2 % 8 = 1 ∨ k/2 % 8 = 5 by omega) with hm | hm
    · exact period_zero hdpos hb (show b 4 1 ≠ 0 by omega)
        (cmpEven (k/2) 1 hd squarefree_one hm (by decide))
    · exact period_zero hdpos hb (show b 4 5 ≠ 0 by omega)
        (cmpEven (k/2) 5 hd (by decide : Nat.Prime 5).squarefree hm (by decide))

end OMA.R_oeis_a003273_R1_H2_R1
