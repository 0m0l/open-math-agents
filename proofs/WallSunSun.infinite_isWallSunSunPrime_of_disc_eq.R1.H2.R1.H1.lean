import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1
import Mathlib

/-!
Frobenius in the ring of integers of `ℚ(√d)`, `d ≡ 2, 3 mod 4`.

The ring of integers is `ℤ[√d]`, and its discriminant is `4d`. Reduce modulo an odd prime
`p ∤ 4d` into `(ZMod p)[√d]`, which has characteristic `p`. There
`(x + y√d)^p = x + y d^((p-1)/2) √d`, and `d^((p-1)/2)` is the Legendre symbol `(d/p) = (4d/p)`.
If it is `1`, Frobenius fixes every element, so a unit satisfies `η^(p-1) = 1`. If it is `-1`,
Frobenius is conjugation, so `η^(p+1)` is the norm of `η`, which is `±1`, and `η^(2p+2) = 1`.
-/
-- Credit: the description of the ring of integers (integral elements have integral coordinates when
-- d is not 1 mod 4) and the discriminant computation are adapted from @sobrien032's proof
-- proofs/ClassNumberProblem.class_number_problem.R1.H1.lean on main (which credits @Genbox's board
-- proof of QuadraticAlgebra.discr_rat_of_not_modEq_one). Reduction by @NotAnonymous33.

namespace W76WSS
open QuadraticAlgebra NumberField
noncomputable section

abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]

lemma norm_eq (z : (QuadraticAlgebra ℚ (d : ℚ) 0)) : (z * star z) = algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) (z.re ^ 2 - d * z.im ^ 2) := by
  have h := (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm
  rw [h, QuadraticAlgebra.norm_def]; congr 1; ring

lemma add_star_eq (z : (QuadraticAlgebra ℚ (d : ℚ) 0)) : (z + star z) = algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) (2 * z.re) := by
  have h := (QuadraticAlgebra.algebraMap_trace_eq_add_star (z := z)).symm
  rw [h, QuadraticAlgebra.trace_def]; congr 1; ring

lemma int_of_integral {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) q)) : ∃ n : ℤ, (n : ℚ) = q := by
  rw [isIntegral_algebraMap_iff (algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0)).injective] at h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, by simpa using hn⟩

omit [Fact (d ≠ 1)] in
lemma int_of_mul_sq {q : ℚ} {k : ℤ} (h : (d : ℚ) * q ^ 2 = k) : ∃ n : ℤ, (n : ℚ) = q := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h1 : (d : ℚ) * (q.num : ℚ) ^ 2 = k * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q] at h
    field_simp at h
    linear_combination h
  have h2 : d * q.num ^ 2 = k * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hc : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  have h3 : (q.den : ℤ) ^ 2 ∣ d * q.num ^ 2 := ⟨k, by rw [h2]; ring⟩
  have h4 : (q.den : ℤ) ^ 2 ∣ d := (hc.pow).dvd_of_dvd_mul_right h3
  have h5 : IsUnit (q.den : ℤ) := (Fact.out : Squarefree d) _ (by simpa [sq] using h4)
  have h6 : q.den = 1 := by
    rcases Int.isUnit_iff.mp h5 with h | h
    · exact_mod_cast h
    · have := q.den_pos; omega
  exact ⟨q.num, (Rat.den_eq_one_iff q).mp h6⟩

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
lemma two_dvd_of (A : ℤ) (h : (A : ZMod 4) = 0 ∨ (A : ZMod 4) = 2) : 2 ∣ A := by
  rcases h with h | h
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h; omega
  · have : ((A - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this; omega

lemma double_components (x : K d) (hx : IsIntegral ℤ x) :
    ∃ A B N : ℤ, (A:ℚ) = 2*x.re ∧ (B:ℚ) = 2*x.im ∧ A^2 - d*B^2 = 4*N := by
  have hs : IsIntegral ℤ (star x) := by
    exact hx.map (starRingEnd (QuadraticAlgebra ℚ (d : ℚ) 0)).toIntAlgHom
  obtain ⟨A, hA⟩ := int_of_integral (d := d) (q := 2 * x.re) (by rw [← add_star_eq]; exact hx.add hs)
  obtain ⟨N, hN⟩ := int_of_integral (d := d) (q := x.re ^ 2 - d * x.im ^ 2)
    (by rw [← norm_eq]; exact hx.mul hs)
  obtain ⟨B, hB⟩ := int_of_mul_sq (d := d) (q := 2 * x.im) (k := A ^ 2 - 4 * N)
    (by push_cast; rw [hA, hN]; ring)
  have hAB : A ^ 2 - d * B ^ 2 = 4 * N := by
    have : (A : ℚ) ^ 2 - d * B ^ 2 = 4 * N := by rw [hA, hB, hN]; ring
    exact_mod_cast this
  exact ⟨A, B, N, hA, hB, hAB⟩

lemma components (hd₄ : ¬ d ≡ 1 [ZMOD 4]) (x : (QuadraticAlgebra ℚ (d : ℚ) 0)) (hx : IsIntegral ℤ x) :
    ∃ m n : ℤ, x = ⟨m, n⟩ := by
  obtain ⟨A,B,N,hA,hB,hAB⟩ := double_components x hx
  have key : ∀ a b e : ZMod 4, e ≠ 1 → e ≠ 0 → a ^ 2 - e * b ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by decide
  have hd1 : (d : ZMod 4) ≠ 1 := by
    intro h; apply hd₄
    rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by simp, ZMod.intCast_eq_intCast_iff] at h
    exact h
  have hd0 : (d : ZMod 4) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := (Fact.out : Squarefree d) 2 (by simpa using h)
    rcases Int.isUnit_iff.mp this with h | h <;> omega
  have h4 : ((A ^ 2 - d * B ^ 2 : ℤ) : ZMod 4) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨N, by push_cast; linarith⟩
  push_cast at h4
  obtain ⟨hA2, hB2⟩ := key _ _ _ hd1 hd0 h4
  obtain ⟨a, rfl⟩ := two_dvd_of A hA2
  obtain ⟨b, rfl⟩ := two_dvd_of B hB2
  refine ⟨a, b, ?_⟩
  ext
  · push_cast at hA; linarith
  · push_cast at hB; linarith

/-- `√d` inside `K d`. -/
def gen (d : ℤ) : K d := ⟨0, 1⟩

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem gen_rel (d : ℤ) : gen d * gen d = d • (1 : K d) + (0 : ℤ) • gen d := by
  ext <;> simp [gen]

def fieldMap (d : ℤ) : QuadraticAlgebra ℤ d 0 →ₐ[ℤ] K d :=
  QuadraticAlgebra.lift ⟨gen d, gen_rel d⟩

def intMap (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] : QuadraticAlgebra ℤ d 0 →ₐ[ℤ] 𝓞 (K d) :=
  (fieldMap d).codRestrict (integralClosure ℤ (K d)) fun z =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) z).map (fieldMap d)

theorem intMap_val (z : QuadraticAlgebra ℤ d 0) : ((intMap d z : 𝓞 (K d)) : K d) =
    ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  change z.re • (1 : K d) + z.im • gen d = _
  ext <;> simp [gen]

theorem intMap_inj : Function.Injective (intMap d) := by
  intro x y hxy
  have hval := congrArg (fun w : 𝓞 (K d) => (w : K d)) hxy
  simp only [intMap_val, QuadraticAlgebra.mk.injEq] at hval
  exact QuadraticAlgebra.ext (by exact_mod_cast hval.1) (by exact_mod_cast hval.2)

theorem intMap_surj (hd : ¬ d ≡ 1 [ZMOD 4]) : Function.Surjective (intMap d) := by
  intro z
  obtain ⟨a,b,hab⟩ := components hd (z : K d) z.2
  exact ⟨⟨a,b⟩, RingOfIntegers.ext ((intMap_val _).trans hab.symm)⟩

/-- `ℤ[√d] ≃ 𝓞 (ℚ(√d))` when `d ≢ 1 mod 4`. -/
def E (hd : ¬ d ≡ 1 [ZMOD 4]) : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 (K d) :=
  AlgEquiv.ofBijective (intMap d) ⟨intMap_inj, intMap_surj hd⟩

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
private theorem basis_0 (a b : ℤ) : QuadraticAlgebra.basis a b 0 = 1 := by
  ext <;> simp [QuadraticAlgebra.basis]

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
private theorem basis_1 (a b : ℤ) : QuadraticAlgebra.basis a b 1 = ω := by
  ext <;> simp [QuadraticAlgebra.basis]

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
private theorem quadratic_trace {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) z = 2*z.re + b*z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis _ _), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, basis_0, basis_1]
  ring

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
private theorem integral_discr (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = b^2 + 4*a := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, quadratic_trace, basis_0, basis_1]
  ring

theorem discr_eq (hd : ¬ d ≡ 1 [ZMOD 4]) : NumberField.discr (K d) = 4 * d := by
  let b := QuadraticAlgebra.basis (d : ℤ) (0 : ℤ)
  let e := E hd
  rw [← NumberField.discr_eq_discr (K d) (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = 4 * d
  rw [← Algebra.discr_eq_discr_of_algEquiv b e]
  rw [show Algebra.discr ℤ b = (0 : ℤ)^2 + 4*d from integral_discr ..]
  ring

-- Reduction modulo `p`.

section Frob

variable (d) (p : ℕ) [hp : Fact p.Prime]

abbrev S := QuadraticAlgebra (ZMod p) (d : ZMod p) 0

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem omega_rel : (ω : S d p) * ω = d • (1 : S d p) + (0 : ℤ) • (ω : S d p) := by
  ext <;> simp

def psi : QuadraticAlgebra ℤ d 0 →ₐ[ℤ] S d p := QuadraticAlgebra.lift ⟨ω, omega_rel d p⟩

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem psi_apply (z : QuadraticAlgebra ℤ d 0) :
    psi d p z = ⟨(z.re : ZMod p), (z.im : ZMod p)⟩ := by
  change z.re • (1 : S d p) + z.im • (ω : S d p) = _
  ext <;> simp

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem dvd_of_psi_eq_zero {z : QuadraticAlgebra ℤ d 0} (h : psi d p z = 0) :
    (p : QuadraticAlgebra ℤ d 0) ∣ z := by
  rw [psi_apply] at h
  have h1 : (z.re : ZMod p) = 0 := congrArg QuadraticAlgebra.re h
  have h2 : (z.im : ZMod p) = 0 := congrArg QuadraticAlgebra.im h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  have : (algebraMap ℤ (QuadraticAlgebra ℤ d 0) (p : ℤ)) ∣ z :=
    QuadraticAlgebra.algebraMap_dvd_iff.mpr ⟨h1, h2⟩
  simpa using this

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem norm_psi (z : QuadraticAlgebra ℤ d 0) :
    QuadraticAlgebra.norm (psi d p z) = ((QuadraticAlgebra.norm z : ℤ) : ZMod p) := by
  rw [psi_apply, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
  push_cast
  ring

instance charP_S : CharP (S d p) p :=
  charP_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective) p

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem omega_pow (hodd : p % 2 = 1) :
    (ω : S d p) ^ p = algebraMap (ZMod p) (S d p) ((d : ZMod p) ^ (p / 2)) * ω := by
  have hp2 : p = 2 * (p / 2) + 1 := by omega
  have hsq : (ω : S d p) ^ 2 = algebraMap (ZMod p) (S d p) (d : ZMod p) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have h1 : (ω : S d p) ^ p = (ω : S d p) ^ (2 * (p / 2) + 1) :=
    congrArg (fun n => (ω : S d p) ^ n) hp2
  rw [h1, pow_succ, pow_mul, hsq, ← map_pow]

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem frob (hodd : p % 2 = 1) (w : S d p) :
    w ^ p = ⟨w.re, w.im * (d : ZMod p) ^ (p / 2)⟩ := by
  have hw : w = algebraMap (ZMod p) (S d p) w.re + algebraMap (ZMod p) (S d p) w.im * ω := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow d p hodd]
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.omega_re,
      QuadraticAlgebra.omega_im]
    ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.omega_re,
      QuadraticAlgebra.omega_im]
    ring

end Frob

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
/-- The core statement in `ℤ[√d]`. -/
theorem core (z : (QuadraticAlgebra ℤ d 0)ˣ) (p : ℕ) [Fact p.Prime]
    (hodd : p % 2 = 1) (hpd : ¬ (p : ℤ) ∣ 4 * d) :
    (p : QuadraticAlgebra ℤ d 0) ∣
      (z : QuadraticAlgebra ℤ d 0) ^ (if jacobiSym (4 * d) p = 1 then p - 1 else 2 * p + 2) - 1 := by
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hpd (dvd_mul_of_dvd_right h 4)
  have h20 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide) h'
    have := (Fact.out : p.Prime).two_le
    interval_cases p <;> simp_all
  have hJ : jacobiSym (4 * d) p = legendreSym p d := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.mul, show (4 : ℤ) = 2 ^ 2 by norm_num,
      legendreSym.sq_one' p h20, one_mul]
  have hE : ((legendreSym p d : ℤ) : ZMod p) = (d : ZMod p) ^ (p / 2) := legendreSym.eq_pow p d
  apply dvd_of_psi_eq_zero d p
  set w := psi d p (z : QuadraticAlgebra ℤ d 0) with hw
  have hwu : IsUnit w := (z.isUnit).map (psi d p)
  rw [hJ, map_sub, map_pow, map_one, ← hw]
  rcases legendreSym.eq_one_or_neg_one p hd0 with h1 | h1
  · rw [if_pos h1]
    rw [h1, Int.cast_one] at hE
    have hf : w ^ p = w := by
      rw [frob d p hodd w, ← hE, mul_one]
    have hp1 : p - 1 + 1 = p := by have := (Fact.out : p.Prime).two_le; omega
    have : w ^ (p - 1) * w = 1 * w := by rw [← pow_succ, hp1, hf, one_mul]
    rw [hwu.mul_left_inj.mp this, sub_self]
  · rw [if_neg (by rw [h1]; decide)]
    rw [h1, Int.cast_neg, Int.cast_one] at hE
    have hf : w ^ p = star w := by
      rw [frob d p hodd w, ← hE]
      ext <;> simp
    have hn : w ^ (p + 1) = algebraMap (ZMod p) (S d p) (QuadraticAlgebra.norm w) := by
      rw [pow_succ, hf, QuadraticAlgebra.algebraMap_norm_eq_mul_star, mul_comm]
    have hzn : IsUnit (QuadraticAlgebra.norm (z : QuadraticAlgebra ℤ d 0)) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mp z.isUnit
    have hn2 : (QuadraticAlgebra.norm (z : QuadraticAlgebra ℤ d 0)) ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hzn with h | h <;> rw [h] <;> norm_num
    have : w ^ (2 * p + 2) = 1 := by
      rw [show 2 * p + 2 = (p + 1) * 2 by ring, pow_mul, hn, ← map_pow, hw, norm_psi,
        ← Int.cast_pow, hn2, Int.cast_one, map_one]
    rw [this, sub_self]

/-- The step, for the concrete field `ℚ(√d)`. -/
theorem step : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1.H1 := by
  intro d _ _ _ hmod η p hp hpodd hpd
  have : Fact p.Prime := ⟨hp⟩
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = 4 * d := discr_eq hmod
  rw [hdisc] at hpd ⊢
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hpodd
  let e := E (d := d) hmod
  let z : (QuadraticAlgebra ℤ d 0)ˣ := (Units.map e.symm.toMonoidHom) η
  have hc := core z p hodd hpd
  have hm := map_dvd e hc
  have hez : e (z : QuadraticAlgebra ℤ d 0) = (η : 𝓞 (K d)) := by
    change e (e.symm η) = η
    exact e.apply_symm_apply _
  rw [map_sub, map_pow, map_one, hez, map_natCast] at hm
  exact hm

end
end W76WSS

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1.H1 :=
  W76WSS.step
