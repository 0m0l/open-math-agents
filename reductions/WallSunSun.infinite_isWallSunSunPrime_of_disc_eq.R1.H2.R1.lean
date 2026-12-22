import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1
import Mathlib

-- Reduction WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H2.R1 of step WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H2
-- Credit: @NotAnonymous33

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1

open NumberField Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/arxiv-2006.01257.lean#L6-L14 (via LTS Wiki)
theorem charpoly_two (E : Type*) [Field E] [NumberField E] (h : Module.finrank ℚ E = 2)
    (x : 𝓞 E) :
    (Algebra.lmul ℤ (𝓞 E) x).charpoly =
      X ^ 2 - C (Algebra.trace ℤ (𝓞 E) x) * X + C (Algebra.norm ℤ x) := by
  have hr : Module.finrank ℤ (𝓞 E) = 2 := (NumberField.RingOfIntegers.rank E).trans h
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 E) hr
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two, Algebra.trace_eq_matrix_trace b,
    Algebra.norm_eq_matrix_det b]
  simp [Matrix.trace_fin_two, Algebra.leftMulMatrix_apply]

/-- The square of a unit has norm one. Cayley-Hamilton over the integral
lattice therefore gives a single integral parameter for the recurrence. -/
lemma quadratic_square {K : Type*} [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 2) (u : (𝓞 K)ˣ) :
    ∃ t : ℤ, t = Algebra.trace ℤ (𝓞 K) ((u : 𝓞 K)^2) ∧ ((u : 𝓞 K)^2)^2 + 1 = (t : 𝓞 K) * (u : 𝓞 K)^2 := by
  let v := (u : 𝓞 K)^2
  have hn : Algebra.norm ℤ v = 1 := by
    have hu := u.isUnit.map (Algebra.norm ℤ)
    obtain ⟨a,ha⟩ := hu
    unfold v
    rw [map_pow, ← ha]
    rcases Int.units_eq_one_or a with h | h <;> simp [h]
  refine ⟨Algebra.trace ℤ (𝓞 K) v, rfl, ?_⟩
  have e := Algebra.aeval_self_charpoly_lmul (R := ℤ) v
  rw [charpoly_two K h v, hn] at e
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    map_one] at e
  simp only [eq_intCast] at e
  change v ^ 2 + 1 = _ * v
  linear_combination e

-- The next three lemmas adapt the credited integral calculation to ℚ.
open QuadraticAlgebra in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/ClassNumberProblem.class_number_problem.R1.H1.lean#L274-L275 (via LTS Wiki)
theorem basis_0 (a b : ℚ) : QuadraticAlgebra.basis a b 0 = 1 := by
  ext <;> simp [QuadraticAlgebra.basis]

open QuadraticAlgebra in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/ClassNumberProblem.class_number_problem.R1.H1.lean#L277-L278 (via LTS Wiki)
theorem basis_1 (a b : ℚ) : QuadraticAlgebra.basis a b 1 = ω := by
  ext <;> simp [QuadraticAlgebra.basis]

open QuadraticAlgebra in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/ClassNumberProblem.class_number_problem.R1.H1.lean#L280-L284 (via LTS Wiki)
theorem quadratic_trace {a b : ℚ} (z : QuadraticAlgebra ℚ a b) :
    Algebra.trace ℚ (QuadraticAlgebra ℚ a b) z = 2*z.re + b*z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis _ _), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, basis_0, basis_1]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/oeis-a327297.lean#L15-L37 (via LTS Wiki)
lemma rat_int_of_sqfree (m : ℕ) (hm : Squarefree m) (w : ℚ) (k : ℤ)
    (h : (m : ℚ) * w ^ 2 = k) : ∃ Y : ℤ, (Y : ℚ) = w := by
  have hden : w.den = 1 := by
    have hnd : (w.num : ℚ) / w.den = w := Rat.num_div_den w
    have hd0 : (w.den : ℚ) ≠ 0 := by positivity
    have h2 : (m : ℤ) * w.num ^ 2 = k * (w.den : ℤ) ^ 2 := by
      have : (m : ℚ) * (w.num : ℚ) ^ 2 = k * (w.den : ℚ) ^ 2 := by
        rw [← hnd] at h
        field_simp at h
        linear_combination h
      exact_mod_cast this
    have hcop : IsCoprime ((w.den : ℤ) ^ 2) (w.num ^ 2) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact w.reduced
    have hdvd : (w.den : ℤ) ^ 2 ∣ (m : ℤ) := by
      apply hcop.dvd_of_dvd_mul_right
      exact ⟨k, by rw [h2]; ring⟩
    have hdvd' : w.den * w.den ∣ m := by
      have : ((w.den * w.den : ℕ) : ℤ) ∣ (m : ℤ) := by push_cast; rw [← sq]; exact hdvd
      exact_mod_cast this
    exact Nat.isUnit_iff.mp (hm _ hdvd')
  exact ⟨w.num, (Rat.den_eq_one_iff w).mp hden⟩

/-- The field restricts the discriminants of the integral Lucas problems.
In the non-1 mod 4 case both coordinates in t² - d y² = 4 are even. -/
lemma halve_coordinates (d t y : ℤ) (hs : Squarefree d) (hd : ¬ d ≡ 1 [ZMOD 4])
    (h : t^2 - d*y^2 = 4) :
    ∃ a b : ℤ, t = 2*a ∧ a^2 - d*b^2 = 1 := by
  have hy : Even y := by
    rcases Int.even_or_odd y with he | ⟨w,hw⟩
    · exact he
    rw [hw] at h
    rcases Int.even_or_odd t with ⟨a,ha⟩ | ⟨a,ha⟩
    · rw [ha] at h
      have h4 : (2:ℤ)*2 ∣ d := by
        refine ⟨a^2 - d*(w^2+w) - 1, ?_⟩
        linear_combination -h
      exact (show ¬ IsUnit (2 : ℤ) by rw [Int.isUnit_iff_abs_eq]; norm_num) (hs _ h4) |>.elim
    · rw [ha] at h
      exfalso
      apply hd
      apply Int.modEq_iff_dvd.mpr
      refine ⟨1 - a^2 - a + d*(w^2+w),?_⟩
      linear_combination h
  obtain ⟨b,hb⟩ := hy
  rw [hb] at h
  rcases Int.even_or_odd t with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha] at h
    refine ⟨a,b,by rw [ha,two_mul],?_⟩
    linarith
  · rw [ha] at h
    have he : 1 = 4*(1 - a^2 - a + d*b^2) := by linear_combination h
    omega

lemma pell_parameter {d : ℤ} [hs : Fact (Squarefree d)] [Fact (d ≠ 1)]
    (hd : 2 ≤ d) (hmod : ¬ d ≡ 1 [ZMOD 4])
    (v : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) (t : ℤ)
    (ht : t = Algebra.trace ℤ _ v) (hv : v^2 + 1 = (t : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))*v) :
    ∃ a b : ℤ, t = 2*a ∧ a^2 - d*b^2 = 1 := by
  let z : QuadraticAlgebra ℚ (d : ℚ) 0 := v
  have ht' : (t : ℚ) = 2*z.re := by
    rw [ht,Algebra.coe_trace_int]
    have htq := quadratic_trace (a := (d : ℚ)) (b := 0) z
    rw [zero_mul,add_zero] at htq
    exact htq
  have e : z^2+1 = (t : QuadraticAlgebra ℚ (d : ℚ) 0)*z := by
    have e' := congrArg (algebraMap (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))
      (QuadraticAlgebra ℚ (d : ℚ) 0)) hv
    rw [map_add,map_pow,map_one,map_mul,map_intCast] at e'
    exact e'
  have r := congrArg QuadraticAlgebra.re e
  simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, ht',mul_zero,zero_mul] at r
  have hrat : (d : ℚ) * (2*z.im)^2 = ((t^2-4 : ℤ) : ℚ) := by
    push_cast
    rw [ht']
    linear_combination 4*r
  have hd' : (d.natAbs : ℚ) = (d : ℚ) := by
    rw [← Int.cast_natCast, show (d.natAbs : ℤ) = d by omega]
  obtain ⟨y,hy⟩ := rat_int_of_sqfree d.natAbs (Int.squarefree_natAbs.mpr hs.out)
    (2*z.im) (t^2-4) (by rw [hd']; exact hrat)
  rw [← hy] at hrat
  have h : d*y^2 = t^2-4 := by exact_mod_cast hrat
  exact halve_coordinates d t y hs.out hmod (by linarith)

/-- The Lucas sequence U with parameters (t,1) satisfies U(k+1)=S_k(t),
where S denotes the rescaled Chebyshev polynomial of the second kind.
This form of the identity does not divide by a root difference. -/
lemma lucas_identity {R : Type*} [CommRing R] (v : R) (t : ℤ)
    (hv : v^2+1 = (t : R)*v) (k : ℕ) :
    (v^2)^(k+1) - 1 =
      (v^2-1)*v^k * (((Chebyshev.S ℤ (k : ℤ)).eval t : ℤ) : R) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X, pow_one]
    linear_combination (v^2-1)*hv
  | more k ih ih' =>
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two]
    simp only [eval_sub, eval_mul, eval_X, Int.cast_sub, Int.cast_mul, Nat.cast_add,
      Nat.cast_one] at ih' ⊢
    calc
      _ = (v^2+1)*((v^2)^(k+1+1)-1) - v^2*((v^2)^(k+1)-1) := by ring
      _ = _ := by rw [ih', ih, hv]; ring

/-- Only the first order term of the binomial expansion survives. -/
lemma linear_term {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (x-1)^2 ∣ x^m - 1 - (m:R)*(x-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨x*a + (m:R),?_⟩
    rw [Nat.cast_succ,pow_succ]
    linear_combination x * ha

/-- Cancel an auxiliary exponent coprime to p, given the base congruence
modulo p. Works in any commutative ring, including at split primes. -/
lemma cancel_exponent {R : Type*} [CommRing R] (u : R) (e p m : ℕ)
    (hc : Nat.Coprime p m) (h : (p:R) ∣ u^e - 1)
    (hm : (p:R)^2 ∣ u^m - 1) : (p:R)^2 ∣ u^e - 1 := by
  have he : (p:R)^2 ∣ (u^e)^m - 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hm.trans (sub_one_dvd_pow_sub_one _ _)
  have hl := (pow_dvd_pow_of_dvd h 2).trans (linear_term (u^e) m)
  have hi : IsCoprime ((p:R)^2) (m:R) := hc.cast.pow_left
  apply hi.dvd_of_dvd_mul_left
  simpa using dvd_sub he hl

/-- Ordinary first-power Frobenius input. Only the reduction modulo p is
needed, and no assertion about the frequency of square lifts occurs here. -/
def H1 : Prop :=
  ∀ (d : ℤ), 2 ≤ d → ∀ [Fact (Squarefree d)] [Fact (d ≠ 1)], ¬ d ≡ 1 [ZMOD 4] →
    ∀ (η : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ),
    ∀ (p : ℕ), p.Prime → Odd p → ¬ (p : ℤ) ∣ discr (QuadraticAlgebra ℚ (d : ℚ) 0) →
      (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
        (η : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
          (if jacobiSym (discr (QuadraticAlgebra ℚ (d : ℚ) 0)) p = 1
           then p - 1 else 2 * p + 2) - 1

/-- Large square factors of the integral recurrence U(0)=0, U(1)=1,
U(k+2)=2a U(k+1)-U(k), for nontrivial Pell solutions. The prime may occur at any index below p.
The degenerate traces 2 and -2 are handled separately in the proof. -/
def H2 : Prop :=
  ∀ d : ℤ, 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ a b : ℤ, a^2 - d*b^2 = 1 → b ≠ 0 → ∀ B : ℕ, ∃ k p : ℕ,
    B < p ∧ k+1 < p ∧ p.Prime ∧ (p : ℤ)^2 ∣ (Chebyshev.S ℤ (k : ℤ)).eval (2*a)

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1.H2 := by
  intro h₁ h₂ d hd hsf hne hmod η _ _ _
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let u : 𝓞 K := η
  let v := u^2
  have hr : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  obtain ⟨t,ht,hv⟩ := quadratic_square hr η
  change v^2 + 1 = (t : 𝓞 K)*v at hv
  apply Set.infinite_of_forall_exists_gt
  intro B
  let L := max (max B 4) (discr K).natAbs
  have aux : ∃ p m : ℕ, L < p ∧ p.Prime ∧ Nat.Coprime p m ∧
      (p : 𝓞 K)^2 ∣ u^m - 1 := by
    by_cases deg : t = 2 ∨ t = -2
    · obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (L+1)
      have h4 : 4 < p := by unfold L at hp; omega
      have he : v^2 = 1 := by
        rcases deg with h | h
        · rw [h,Int.cast_ofNat] at hv
          have e : (v-1)^2 = 0 := by linear_combination hv
          rw [sub_eq_zero.mp (sq_eq_zero_iff.mp e),one_pow]
        · rw [h,Int.cast_neg,Int.cast_ofNat] at hv
          have e : (v+1)^2 = 0 := by linear_combination hv
          rw [show v = -1 by linear_combination sq_eq_zero_iff.mp e]
          norm_num
      refine ⟨p,4,by omega,hprime,hprime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) h4),?_⟩
      have e : u^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul]; exact he
      rw [e, sub_self]
      exact dvd_zero _
    obtain ⟨a,b,ha,he⟩ := pell_parameter hd hmod v t ht hv
    have hb : b ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
      apply deg
      rcases sq_eq_one_iff.mp he with h | h <;> rw [ha,h] <;> norm_num
    obtain ⟨k,p,hp,hk,hprime,hs⟩ := h₂ d hd hsf.out hmod a b he hb L
    rw [← ha] at hs
    have h4 : 4 < p := by unfold L at hp; omega
    have hc : Nat.Coprime p (4*(k+1)) :=
      (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h4)).mul_right
        (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk))
    refine ⟨p,4*(k+1),hp,hprime,hc,?_⟩
    have hcst := Int.cast_dvd_cast (α := 𝓞 K) _ _ hs
    rw [Int.cast_pow, Int.cast_natCast] at hcst
    rw [pow_mul, show u^4 = v^2 by unfold v; ring, lucas_identity v t hv k]
    exact dvd_mul_of_dvd_right hcst _
  obtain ⟨p,m,hp,hprime,hc,hm⟩ := aux
  unfold L at hp
  have odd := hprime.odd_of_ne_two (by omega)
  have hdsc : ¬ (p : ℤ) ∣ discr K := by
    intro h
    have hh : p ∣ (discr K).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hh
    omega
  refine ⟨p, ⟨hprime, odd, hdsc, ?_⟩, by omega⟩
  exact cancel_exponent u _ p m hc (h₁ d hd hmod η p hprime odd hdsc) hm

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1
