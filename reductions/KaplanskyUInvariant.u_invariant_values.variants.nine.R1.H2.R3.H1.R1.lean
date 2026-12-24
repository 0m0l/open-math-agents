import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3
import Mathlib

/-!
# Reduction R1.H2.R3.H1.R1 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.H1`

The polynomial obstruction of R1.H2.R3 says that the nine-form stays anisotropic over the quadric
chart `L(√δ)` of the ten-form, written in real and imaginary parts. We reduce it to the three
statements of reduction R2.H2.R1 (Izhboldin 2001, Theorem 7.3, Case 4): essentiality over
`E = FractionRing (MvPolynomial (Fin 9) K)` (`H1`), the generic hyperplane `w` not similar to `a`
modulo `I^4` (`H2`, Lemma 7.9), and anisotropy over the quadric of such a nine-form (`H3`, Case 3).
The body is reduction R2.H2.R1 verbatim; `main` turns a polynomial pair `(U, V)` into the isotropic
vector `U + ω V` with the coordinate lemma `split_form` of R1.H2.R3.
-/

/-!
# Reduction R2.H2.R1 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R2.H2`

We reduce Izhboldin's 10-form anisotropy preservation theorem (`R2.H2`) to three strictly smaller
mathematical lemmas:
1. `H1`: Persistence of essentiality (anisotropy, non-Pfister-neighbor property, and Clifford
   index `>= 4`) of a 9-form `a` over the multivariate rational function field
   `E = FractionRing (MvPolynomial (Fin 9) K)`.
2. `H2`: Existence over `E = FractionRing (MvPolynomial (Fin 9) K)` of an anisotropic 9-dimensional
   hyperplane `w` of `b_E` that is not similar to `a_E` modulo `I^4(E)` (Izhboldin 2001, Lemma 7.6).
3. `H3`: Anisotropy preservation of an essential 9-form `a` over the 9-form quadric function field
   `Q_w` of any anisotropic 9-form `w` not similar to `a` modulo `I^4` (Izhboldin 2001, Theorem 7.3).

Inside this reduction file we prove from scratch:
- `anisotropic_tenForm_chart_of_isotropic` (over any base field of char != 2, via Chevalley-Warning
  and binary subform specialization),
- `anisotropy_of_isotropic_extension` (descent from any field extension making `b` isotropic back
  to the affine 10-form quadric chart `Q`),
- Field structure on the 9-form quadric chart `Q_w` (via anisotropy persistence over `MvPolynomial`)
  and construction of an explicit nonzero isotropic vector of `b` over `Q_w`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H1_R1

/-- Essentiality of a 9-form persists over `FractionRing (MvPolynomial (Fin 9) K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
    (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    let E := FractionRing (MvPolynomial (Fin 9) K)
    (∀ x : Fin 9 → E, (∑ i, algebraMap K E (a i) * x i ^ 2) = 0 → x = 0) ∧
    (∀ c : E, c ≠ 0 → ∀ u : Fin 4 → E, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap K E (a i) * x i ^ 2) ∧
    (∀ p q : E, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even
        (QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i))) ≃ₐ[E]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra E p 0 q)))

/-- Over `E = FractionRing (MvPolynomial (Fin 9) K)`, an anisotropic 10-form `b` splits off a
nondegenerate anisotropic 9-dimensional hyperplane `w` not similar to `a_E` modulo `I^4(E)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ b : Fin 10 → K, (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      let E := FractionRing (MvPolynomial (Fin 9) K)
      ∃ (c : E) (w : Fin 9 → E) (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E)),
        (∀ i, w i ≠ 0) ∧
        (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) ∧
        (∀ x : Fin 10 → E, (∑ j, algebraMap K E (b j) * (T x j) ^ 2) =
          c * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2) ∧
        (∀ lam : E, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
          (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
          ∀ e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
            ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
            ¬ ∀ x, (∑ i, algebraMap K E (a i) * (x.1 i) ^ 2) -
                lam * (∑ i, w i * (x.2.1 i) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
              (∑ k, cp k * ∑ t : Fin 4 → Bool, (∏ j, if t j then u k j else 1) * ((e x).1 k t) ^ 2) +
                ∑ j, ((e x).2 j).1 * ((e x).2 j).2)

/-- Izhboldin's 9-form anisotropy theorem (2001, Theorem 7.3): an essential 9-form `a` stays
anisotropic over the 9-form quadric function field `Q_w` of any anisotropic 9-form `w` not similar
to `a` modulo `I^4`. -/
def H3 : Prop :=
  ∀ (E : Type) [Field E] [NeZero (2 : E)] (a : Fin 9 → E),
    (∀ i, a i ≠ 0) →
    (∀ x : Fin 9 → E, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
    (∀ c : E, c ≠ 0 → ∀ u : Fin 4 → E, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) →
    (∀ p q : E, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a) ≃ₐ[E]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra E p 0 q))) →
    ∀ w : Fin 9 → E, (∀ i, w i ≠ 0) →
      (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) →
      (∀ lam : E, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
          ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
          ¬ ∀ x, (∑ i, a i * (x.1 i) ^ 2) -
              lam * (∑ i, w i * (x.2.1 i) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ t : Fin 4 → Bool, (∏ j, if t j then u k j else 1) * ((e x).1 k t) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
      let Rw := MvPolynomial (Fin 7) E
      let Lw := FractionRing Rw
      let δw : Lw := - (algebraMap E Lw (w 7))⁻¹ *
        (algebraMap E Lw (w 8) +
          ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
            (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
      let Qw := QuadraticAlgebra Lw δw 0
      ∀ x : Fin 9 → Qw, (∑ i, algebraMap E Qw (a i) * x i ^ 2) = 0 → x = 0


/-! Detecting isotropy of a diagonal form over an affine quadric chart. -/


/-- An anisotropic diagonal form becomes isotropic over an extension obtained by
adjoining a square root precisely when it has orthogonal vectors whose values
have ratio the negative of the radicand. This formulation also works for the
quadratic algebra before its field structure is installed. -/
theorem isotropy_over_quadratic_iff {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (δ : F) (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    (∃ z : I → QuadraticAlgebra F δ 0, z ≠ 0 ∧
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = 0) ↔
      ∃ x y : I → F, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  classical
  have hreal (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re =
        (∑ i, a i * (z i).re ^ 2) + δ * (∑ i, a i * (z i).im ^ 2) := by
    change QuadraticAlgebra.reₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  have himag (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im =
        2 * (∑ i, a i * (z i).re * (z i).im) := by
    change QuadraticAlgebra.imₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  constructor
  · rintro ⟨z, hz, hzero⟩
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    have hr : (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0 := by
      rw [← hreal z, hzero, QuadraticAlgebra.re_zero]
    have hi : 2 * (∑ i, a i * x i * y i) = 0 := by
      rw [← himag z, hzero, QuadraticAlgebra.im_zero]
    have hy : y ≠ 0 := by
      intro hy
      have hx : x = 0 := ha x (by simpa [hy] using hr)
      apply hz
      funext i
      apply QuadraticAlgebra.ext
      · exact congrFun hx i
      · exact congrFun hy i
    exact ⟨x, y, hy, by linear_combination hr, (mul_eq_zero.mp hi).resolve_left (NeZero.ne 2)⟩
  · rintro ⟨x, y, hy, hr, hi⟩
    let z : I → QuadraticAlgebra F δ 0 := fun i => ⟨x i, y i⟩
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      exact congrArg QuadraticAlgebra.im (congrFun hz i)
    · apply QuadraticAlgebra.ext
      · rw [hreal]
        change (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0
        linear_combination hr
      · rw [himag]
        change 2 * (∑ i, a i * x i * y i) = 0
        rw [hi, mul_zero]

/-- For integral coefficients and radicand, a common denominator turns an
orthogonal pair over the fraction field into an orthogonal pair over the ring. -/
theorem orthogonalPair_fractionRing_iff {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I] (δ : R) (a : I → R) :
    (∃ x y : I → F, y ≠ 0 ∧
      (∑ i, algebraMap R F (a i) * x i ^ 2) =
        -(algebraMap R F δ) * (∑ i, algebraMap R F (a i) * y i ^ 2) ∧
      (∑ i, algebraMap R F (a i) * x i * y i) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  let f := algebraMap R F
  have hfinj := IsFractionRing.injective R F
  constructor
  · rintro ⟨x, y, hy, heq, horth⟩
    let vec := Sum.elim x y
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors R) vec
    have hdnz : f (d : R) ≠ 0 := by
      exact (map_ne_zero_iff f hfinj).2 (nonZeroDivisors.ne_zero d.2)
    have hx (i : I) : ∃ w : R, f w = f (d : R) * x i := by
      simpa only [vec, Sum.elim_inl, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inl i) from hd (Sum.inl i))
    have hy' (i : I) : ∃ w : R, f w = f (d : R) * y i := by
      simpa only [vec, Sum.elim_inr, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inr i) from hd (Sum.inr i))
    choose X hX using hx
    choose Y hY using hy'
    have hscale (u v : I → F) :
        (∑ i, f (a i) * (f (d : R) * u i) * (f (d : R) * v i)) =
          f (d : R) ^ 2 * (∑ i, f (a i) * u i * v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · intro hzero
      apply hy
      funext i
      have hi := hY i
      rw [congrFun hzero i, Pi.zero_apply, map_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hdnz
    · apply hfinj
      change f (∑ i, a i * X i ^ 2) = f (-δ * ∑ i, a i * Y i ^ 2)
      simp only [map_sum, map_mul, map_neg, map_pow, hX, hY]
      have hs (u : I → F) :
          (∑ i, f (a i) * (f (d : R) * u i) ^ 2) =
            f (d : R) ^ 2 * (∑ i, f (a i) * u i ^ 2) := by
        simpa only [pow_two, mul_assoc] using hscale u u
      rw [hs, hs]
      change (∑ i, f (a i) * x i ^ 2) = -f δ * (∑ i, f (a i) * y i ^ 2) at heq
      rw [heq]
      ring
    · apply hfinj
      change f (∑ i, a i * X i * Y i) = f 0
      simp only [map_sum, map_mul, map_zero, hX, hY, hscale]
      rw [show (∑ i, f (a i) * x i * y i) = 0 from horth, mul_zero]
  · rintro ⟨x, y, hy, heq, horth⟩
    refine ⟨f ∘ x, f ∘ y, ?_, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      apply hfinj
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hz i
    · simpa only [Function.comp_apply, map_sum, map_mul, map_pow, map_neg] using congrArg f heq
    · simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using congrArg f horth

/-- With polynomial coefficients and radicand, the possible isotropic vectors
over a quadratic extension of the fraction field are detected entirely by
two polynomial vector equations. -/
theorem isotropy_over_integral_radicand_iff
    {R F I : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [NeZero (2 : F)] [Fintype I] (δ : R) (a : I → R)
    (ha : ∀ x : I → F, (∑ i, algebraMap R F (a i) * x i ^ 2) = 0 → x = 0) :
    let Q := QuadraticAlgebra F (algebraMap R F δ) 0
    (∃ z : I → Q, z ≠ 0 ∧
      (∑ i, algebraMap F Q (algebraMap R F (a i)) * z i ^ 2) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 :=
  (isotropy_over_quadratic_iff (algebraMap R F δ) (fun i => algebraMap R F (a i)) ha).trans
    (orthogonalPair_fractionRing_iff (F := F) δ a)

open Polynomial
open scoped Polynomial

/-- If the radicand has a nonzero square value at zero, an orthogonal
polynomial witness would specialize to an isotropic vector over the base field. -/
theorem noOrthogonalPair_of_square_at_zero {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : F[X]) (s : F) (hs : s ≠ 0) (hδ : δ.eval 0 = s ^ 2) :
    ¬ ∃ x y : I → F[X], y ≠ 0 ∧
      (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
      (∑ i, C (a i) * x i * y i) = 0 := by
  classical
  let W (n : ℕ) : Prop := ∃ (x y : I → F[X]) (j : I), y j ≠ 0 ∧
    (y j).natDegree = n ∧
    (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
    (∑ i, C (a i) * x i * y i) = 0
  rintro ⟨x, y, hy, hratio, horth⟩
  have hex : ∃ n, W n := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    exact ⟨_, x, y, j, hj, rfl, hratio, horth⟩
  obtain ⟨p, q, j, hj, hdeg, hr, ho⟩ := Nat.find_spec hex
  let f := evalRingHom (0 : F)
  have evratio : (∑ i, a i * f (p i) ^ 2) = -(s ^ 2) * (∑ i, a i * f (q i) ^ 2) := by
    simpa only [map_sum, map_mul, map_pow, map_neg, f, coe_evalRingHom, eval_C, hδ] using
      congrArg f hr
  have evorth : (∑ i, a i * f (p i) * f (q i)) = 0 := by
    simpa only [map_sum, map_mul, map_zero, f, coe_evalRingHom, eval_C] using congrArg f ho
  have iso (t : F) (ht : t ^ 2 = s ^ 2) : (fun i => f (p i) + t * f (q i)) = 0 := by
    apply ha
    calc
      (∑ i, a i * (f (p i) + t * f (q i)) ^ 2) =
          (∑ i, a i * f (p i) ^ 2) + t ^ 2 * (∑ i, a i * f (q i) ^ 2) +
            (2 * t) * (∑ i, a i * f (p i) * f (q i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [evratio, ht, evorth]; ring
  have evzero (i : I) : f (p i) = 0 ∧ f (q i) = 0 := by
    have hplus : f (p i) + s * f (q i) = 0 := congrFun (iso s rfl) i
    have hminus : f (p i) + (-s) * f (q i) = 0 := congrFun (iso (-s) (by ring)) i
    have htwo : (2 : F) * s * f (q i) = 0 := by linear_combination hplus - hminus
    have hq := (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero (NeZero.ne 2) hs)
    exact ⟨by simpa [hq] using hplus, hq⟩
  have dvdP (i : I) : X ∣ p i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).1)
  have dvdQ (i : I) : X ∣ q i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).2)
  choose p' hp' using dvdP
  choose q' hq' using dvdQ
  have hj' : q' j ≠ 0 := by
    intro h
    exact hj (by simp [hq' j, h])
  have hlt : (q' j).natDegree < Nat.find hex := by
    rw [hq' j, natDegree_X_mul hj'] at hdeg
    omega
  apply (Nat.find_min hex hlt)
  have scale (u v : I → F[X]) :
      (∑ i, C (a i) * (X * u i) * (X * v i)) =
        X ^ 2 * (∑ i, C (a i) * u i * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have squareScale (u : I → F[X]) :
      (∑ i, C (a i) * (X * u i) ^ 2) = X ^ 2 * (∑ i, C (a i) * u i ^ 2) := by
    simpa only [pow_two, mul_assoc] using scale u u
  have hX : (X : F[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨p', q', j, hj', rfl, ?_, ?_⟩
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', squareScale] at hr
    rwa [mul_left_comm (X ^ 2)]
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', scale] at ho
    simpa only [mul_zero] using ho

/-- Restrict to a line through the specialization point and a point where a
nonzero witness coordinate remains nonzero. -/
theorem noOrthogonalPair_of_square_at_point {F I J : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    ¬ ∃ x y : I → MvPolynomial J F, y ≠ 0 ∧
      (∑ i, MvPolynomial.C (a i) * x i ^ 2) =
        -δ * (∑ i, MvPolynomial.C (a i) * y i ^ 2) ∧
      (∑ i, MvPolynomial.C (a i) * x i * y i) = 0 := by
  rintro ⟨x, y, hy, hratio, horth⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨other, hother⟩ : ∃ other : J → F, MvPolynomial.eval other (y j) ≠ 0 := by
    by_contra! h
    exact hj (MvPolynomial.funext fun u => by simpa using h u)
  let line (k : J) : F[X] := C (point k) + C (other k - point k) * X
  let g : MvPolynomial J F →ₐ[F] F[X] := MvPolynomial.aeval line
  have ev0 (p : MvPolynomial J F) : (g p).eval 0 = MvPolynomial.eval point p := by
    change ((Polynomial.aeval (0 : F)).comp g) p = _
    rw [show (Polynomial.aeval (0 : F)).comp g = MvPolynomial.aeval point by
      ext k
      simp [g, line]]
    rfl
  have ev1 (p : MvPolynomial J F) : (g p).eval 1 = MvPolynomial.eval other p := by
    change ((Polynomial.aeval (1 : F)).comp g) p = _
    rw [show (Polynomial.aeval (1 : F)).comp g = MvPolynomial.aeval other by
      ext k
      simp [g, line]]
    rfl
  have hc (c : F) : g (MvPolynomial.C c) = C c := by simp [g]
  apply noOrthogonalPair_of_square_at_zero a ha (g δ) s hs ((ev0 δ).trans hδ)
  refine ⟨g ∘ x, g ∘ y, ?_, ?_, ?_⟩
  · intro hzero
    apply hother
    rw [← ev1]
    have h := congrFun hzero j
    change g (y j) = 0 at h
    rw [h, eval_zero]
  · simpa only [map_sum, map_mul, map_pow, map_neg, hc, Function.comp_apply] using
      congrArg g hratio
  · simpa only [map_sum, map_mul, map_zero, hc, Function.comp_apply] using congrArg g horth

/-- Anisotropy over an infinite field persists in a multivariate
rational function field. -/
theorem anisotropic_fractionRing_mvPolynomial {F I J E : Type*}
    [Field F] [Infinite F] [Fintype I] [Field E] [Algebra (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (x : I → E) (hx : (∑ i, algebraMap (MvPolynomial J F) E (MvPolynomial.C (a i)) *
      x i ^ 2) = 0) : x = 0 := by
  classical
  let R := MvPolynomial J F
  let f := algebraMap R E
  let D := nonZeroDivisors R
  let d := IsLocalization.commonDenom D Finset.univ x
  let y (i : I) := IsLocalization.integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : f (d : R) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2)
  have hy (i : I) : f (y i) = f (d : R) * x i := by
    simpa only [y, d, D, f, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hp : (∑ i, MvPolynomial.C (a i) * y i ^ 2) = 0 := by
    apply IsFractionRing.injective R E
    change f (∑ i, MvPolynomial.C (a i) * y i ^ 2) = f 0
    simp only [map_sum, map_mul, map_pow, map_zero, hy]
    calc
      (∑ i, f (MvPolynomial.C (a i)) * (f (d : R) * x i) ^ 2) =
          f (d : R) ^ 2 * (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) = 0 from hx, mul_zero]
  have heval (point : J → F) : (fun i => MvPolynomial.eval point (y i)) = 0 := by
    apply ha
    simpa only [map_sum, map_mul, map_pow, map_zero, MvPolynomial.eval_C] using congrArg (MvPolynomial.eval point) hp
  funext i
  have hi : y i = 0 := MvPolynomial.funext fun point => by
    simpa only [Pi.zero_apply, map_zero] using congrFun (heval point) i
  have hm := hy i
  rw [hi, map_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hd

/-- The quadric chart cannot make a diagonal form isotropic if the radicand
takes a nonzero square value at a base-field point. -/
theorem anisotropic_chart_of_square_at_point {F I J E : Type*}
    [Field F] [NeZero (2 : F)] [Infinite F] [Fintype I] [Field E] [NeZero (2 : E)]
    [Algebra (MvPolynomial J F) E] [IsFractionRing (MvPolynomial J F) E]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    let R := MvPolynomial J F
    let Q := QuadraticAlgebra E (algebraMap R E δ) 0
    ∀ z : I → Q,
      (∑ i, algebraMap E Q (algebraMap R E (MvPolynomial.C (a i))) * z i ^ 2) = 0 →
        z = 0 := by
  dsimp only
  intro z hz
  by_contra hne
  have hbase := anisotropic_fractionRing_mvPolynomial (J := J) (E := E) a ha
  exact noOrthogonalPair_of_square_at_point a ha δ point s hs hδ
    ((isotropy_over_integral_radicand_iff δ (fun i => MvPolynomial.C (a i)) hbase).mp
      ⟨z, hne, hz⟩)

/-- Over an infinite field a nondegenerate isotropic diagonal form has an
isotropic vector with all coordinates nonzero. Reflect an initial isotropic
vector in a vector chosen outside the finitely many polynomial zero sets. -/
theorem exists_isotropic_all_coordinates {F I : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] [Nontrivial I]
    (b : I → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : I → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∑ i, b i * x i ^ 2) = 0 := by
  classical
  obtain ⟨x, hx, hq⟩ := hiso
  let q (v : I → F) := ∑ i, b i * v i ^ 2
  let B (v : I → F) := ∑ i, b i * x i * v i
  let qP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i) * MvPolynomial.X i ^ 2
  let BP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i * x i) * MvPolynomial.X i
  let P (i : I) := MvPolynomial.C (x i) * qP - 2 * BP * MvPolynomial.X i
  have eqQ (v : I → F) : MvPolynomial.eval v qP = q v := by simp [qP, q]
  have eqB (v : I → F) : MvPolynomial.eval v BP = B v := by simp [BP, B]
  have eqP (v : I → F) (i : I) :
      MvPolynomial.eval v (P i) = x i * q v - 2 * B v * v i := by
    simp [P, eqQ, eqB]
  have qsingle (j : I) : q (Pi.single j 1) = b j := by
    simp [q, Pi.single_apply, apply_ite]
  have bsingle (j : I) : B (Pi.single j 1) = b j * x j := by
    simp [B, Pi.single_apply, mul_ite]
  have hqP : qP ≠ 0 := by
    intro he
    obtain ⟨j⟩ := (inferInstance : Nonempty I)
    have hn := eqQ (Pi.single j 1)
    rw [he, map_zero, qsingle] at hn
    exact hb j hn.symm
  have hP (i : I) : P i ≠ 0 := by
    by_cases hxi : x i = 0
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      have hji : j ≠ i := by rintro rfl; exact hj hxi
      let v : I → F := Pi.single j 1 + Pi.single i 1
      have hvi : v i = 1 := by simp [v, hji.symm]
      have hBv : B v = b j * x j := by
        have hadd : B v = B (Pi.single j 1) + B (Pi.single i 1) := by
          simp [v, B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, bsingle, bsingle, hxi, mul_zero, add_zero]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hxi, zero_mul, hBv, hvi, mul_one, zero_sub] at hp
      exact (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2) (mul_ne_zero (hb j) hj))) hp.symm
    · obtain ⟨j, hji⟩ := exists_ne i
      let v : I → F := Pi.single j 1
      have hvi : v i = 0 := by simp [v, hji.symm]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hvi, mul_zero, sub_zero, qsingle j] at hp
      exact (mul_ne_zero hxi (hb j)) hp.symm
  let avoid : MvPolynomial I F := qP * ∏ i, P i
  have hAvoid : avoid ≠ 0 := mul_ne_zero hqP (Finset.prod_ne_zero_iff.mpr fun i _ => hP i)
  obtain ⟨v, hv⟩ : ∃ v : I → F, MvPolynomial.eval v avoid ≠ 0 := by
    by_contra! h
    exact hAvoid (MvPolynomial.funext fun u => by simpa using h u)
  simp only [avoid, map_mul, map_prod, eqQ, eqP] at hv
  have hqv : q v ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hvP (i : I) : x i * q v - 2 * B v * v i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2 i (Finset.mem_univ i)
  let c := 2 * B v / q v
  have hc : c * q v = 2 * B v := div_mul_cancel₀ _ hqv
  let w (i : I) := x i - c * v i
  refine ⟨w, ?_, ?_⟩
  · intro i h
    have hm : w i * q v = x i * q v - 2 * B v * v i := by
      dsimp only [w]
      rw [sub_mul]
      congr 1
      linear_combination v i * hc
    exact hvP i (by simpa [h] using hm.symm)
  · calc
      (∑ i, b i * w i ^ 2) = q x + c ^ 2 * q v - (2 * c) * B v := by
        simp only [w, q, B, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        change q x = 0 at hq
        rw [hq]
        linear_combination c * hc

/-- An isotropic ten-form over an infinite base field supplies a nonzero
square specialization of the radicand in its standard affine chart. -/
theorem tenForm_nonzero_square_specialization {F : Type*} [Field F] [Infinite F]
    [NeZero (2 : F)] (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let δ : MvPolynomial (Fin 8) F := MvPolynomial.C (-((b 9)⁻¹)) *
      (MvPolynomial.C (b 8) +
        ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
    ∃ point : Fin 8 → F, ∃ s : F, s ≠ 0 ∧ MvPolynomial.eval point δ = s ^ 2 := by
  obtain ⟨x, hn, h⟩ := exists_isotropic_all_coordinates b hb hiso
  let point (i : Fin 8) := x i.castSucc.castSucc / x 8
  let s := x 9 / x 8
  refine ⟨point, s, div_ne_zero (hn 9) (hn 8), ?_⟩
  have hnormalized :
      (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) + b 8 + b 9 * s ^ 2 = 0 := by
    let y (i : Fin 10) := x i / x 8
    have hy : (∑ i, b i * y i ^ 2) = 0 := by
      simp only [y, div_pow, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hy
    have h8 : y 8 = 1 := div_self (hn 8)
    have hy' : (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) +
        b 8 * y 8 ^ 2 + b 9 * y 9 ^ 2 = 0 := hy
    simpa only [h8, one_pow, mul_one] using hy'
  simp only [map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp [hb 9]
  linear_combination -hnormalized

/-- Over an infinite base field, the affine chart of an isotropic ten-form
preserves anisotropy of every diagonal form over the base field. -/
theorem anisotropic_tenForm_chart_of_isotropic {F I : Type*} [Field F]
    [Infinite F] [NeZero (2 : F)] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : I → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  dsimp only
  let R := MvPolynomial (Fin 8) F
  let E := FractionRing R
  let d : R := MvPolynomial.C (-((b 9)⁻¹)) *
    (MvPolynomial.C (b 8) +
      ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
  have hd : algebraMap R E d = -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2) := by
    have hC (x : F) : algebraMap R E (MvPolynomial.C x) = algebraMap F E x := by
      rw [IsScalarTower.algebraMap_apply F R E]
      rfl
    simp only [d, map_mul, map_add, map_sum, map_pow, hC, map_neg, map_inv₀]
  have : NeZero (2 : E) := ⟨by
    have h := (algebraMap F E).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h⟩
  obtain ⟨point, s, hs, hpoint⟩ := tenForm_nonzero_square_specialization b hb hiso
  have hchart := anisotropic_chart_of_square_at_point (E := E) a ha d point s hs hpoint
  have toChart (u v : E) (he : u = v)
      (hh : ∀ x : I → QuadraticAlgebra E u 0,
        (∑ i, algebraMap F (QuadraticAlgebra E u 0) (a i) * x i ^ 2) = 0 → x = 0) :
      ∀ x : I → QuadraticAlgebra E v 0,
        (∑ i, algebraMap F (QuadraticAlgebra E v 0) (a i) * x i ^ 2) = 0 → x = 0 := by
    subst v
    exact hh
  apply toChart _ _ hd
  exact hchart





open MvPolynomial

/-- A diagonal quadratic form in more than two variables is isotropic over
a finite field, by the unary Chevalley–Warning theorem. -/
theorem infinite_of_anisotropic {F ι : Type*} [Field F] [Fintype ι]
    (hι : 2 < Fintype.card ι) (a : ι → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) : Infinite F := by
  classical
  by_contra! hn
  let := Fintype.ofFinite F
  let : CharP F (ringChar F) := ringChar.charP F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let f : ι → MvPolynomial ι F := fun i => MvPolynomial.C (a i) * MvPolynomial.X i ^ 2
  have hdeg (s : Finset ι) : (∑ i ∈ s, f i).totalDegree ≤ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (totalDegree_add _ _).trans (max_le ?_ ih)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
  let P : MvPolynomial ι F := ∑ i, f i
  have heval (x : ι → F) : eval x P = ∑ i, a i * x i ^ 2 := by
    simp [P, f, map_sum]
  have hdiv := char_dvd_card_solutions (ringChar F)
    (f := P) ((hdeg Finset.univ).trans_lt hι)
  let : Unique { x : ι → F // eval x P = 0 } :=
    { default := ⟨0, by rw [heval]; simp⟩
      uniq := fun x => Subtype.ext (ha x (by simpa only [heval] using x.property)) }
  rw [Fintype.card_unique] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

/-- The already isotropic ten-form chart preserves the anisotropy of a nine-form
over any base field of characteristic different from two. -/
theorem anisotropic_tenForm_chart_of_isotropic_any {F : Type*} [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F) (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : Fin 9 → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  let : Infinite F := infinite_of_anisotropic (by simp) a ha
  exact anisotropic_tenForm_chart_of_isotropic a ha b hb hiso

/- Scalar extension of affine quadric charts and descent of anisotropy. -/


private abbrev R (F : Type*) [Field F] := MvPolynomial (Fin 8) F
private abbrev E (F : Type*) [Field F] := FractionRing (R F)

private noncomputable def radicand {F : Type*} [Field F] (b : Fin 10 → F) : E F :=
  -((algebraMap F (E F) (b 9))⁻¹) *
    (algebraMap F (E F) (b 8) +
      ∑ i : Fin 8, algebraMap F (E F) (b i.castSucc.castSucc) *
        (algebraMap (R F) (E F) (MvPolynomial.X i)) ^ 2)

private abbrev Chart {F : Type*} [Field F] (b : Fin 10 → F) :=
  QuadraticAlgebra (E F) (radicand b) 0

private noncomputable def rationalMap (F G : Type*) [Field F] [Field G] [Algebra F G] :
    E F →+* E G :=
  IsFractionRing.map (j := MvPolynomial.map (σ := Fin 8) (algebraMap F G))
    (MvPolynomial.map_injective _ (algebraMap F G).injective)

private theorem rationalMap_polynomial (F G : Type*) [Field F] [Field G] [Algebra F G]
    (p : R F) : rationalMap F G (algebraMap (R F) (E F) p) =
      algebraMap (R G) (E G) (MvPolynomial.map (algebraMap F G) p) :=
  IsLocalization.map_eq (M := nonZeroDivisors (R F)) (T := nonZeroDivisors (R G))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (MvPolynomial.map_injective _ (algebraMap F G).injective)) p

theorem rationalMap_coeff (F G : Type*) [Field F] [Field G] [Algebra F G]
    (x : F) : rationalMap F G (algebraMap F (E F) x) =
      algebraMap G (E G) (algebraMap F G x) := by
  simp only [IsScalarTower.algebraMap_apply F (R F) (E F),
    IsScalarTower.algebraMap_apply G (R G) (E G)]
  exact (rationalMap_polynomial F G (MvPolynomial.C x)).trans (by simp)

private theorem rationalMap_radicand (F G : Type*) [Field F] [Field G] [Algebra F G]
    (b : Fin 10 → F) :
    rationalMap F G (radicand b) = radicand (algebraMap F G ∘ b) := by
  simp [radicand, rationalMap_coeff, rationalMap_polynomial]

/-- The affine quadric chart embeds in the chart for the scalar-extended form. -/
private noncomputable def chartMap (F G : Type*) [Field F] [Field G] [Algebra F G]
    (b : Fin 10 → F) : Chart b →+* Chart (algebraMap F G ∘ b) where
  toFun x := ⟨rationalMap F G x.re, rationalMap F G x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_add' x y := by ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    rationalMap_radicand]

theorem chartMap_injective (F G : Type*) [Field F] [Field G] [Algebra F G]
    (b : Fin 10 → F) : Function.Injective (chartMap F G b) := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact (rationalMap F G).injective (congrArg QuadraticAlgebra.re h)
  · exact (rationalMap F G).injective (congrArg QuadraticAlgebra.im h)

/-- If the nine-form remains anisotropic over a field that makes the ten-form
isotropic, it remains anisotropic over the original ten-form chart. -/
theorem anisotropy_of_isotropic_extension (F G : Type*)
    [Field F] [Field G] [Algebra F G] [NeZero (2 : G)]
    (a : Fin 9 → F) (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (haG : ∀ x : Fin 9 → G, (∑ i, algebraMap F G (a i) * x i ^ 2) = 0 → x = 0)
    (hbG : ∃ x : Fin 10 → G, x ≠ 0 ∧
      (∑ i, algebraMap F G (b i) * x i ^ 2) = 0) :
    ∀ x : Fin 9 → Chart b, (∑ i, algebraMap F (Chart b) (a i) * x i ^ 2) = 0 → x = 0 := by
  let bG := algebraMap F G ∘ b
  let f := chartMap F G b
  have hcoe (x : F) : f (algebraMap F (Chart b) x) =
      algebraMap G (Chart bG) (algebraMap F G x) := by
    rw [IsScalarTower.algebraMap_apply F (E F) (Chart b),
      IsScalarTower.algebraMap_apply G (E G) (Chart bG)]
    apply QuadraticAlgebra.ext
    · exact rationalMap_coeff F G x
    · exact map_zero _
  have hpres := anisotropic_tenForm_chart_of_isotropic_any
    (algebraMap F G ∘ a) haG bG (fun i => by simpa [bG] using (algebraMap F G).injective.ne (hb i)) hbG
  intro x hx
  have hm : (∑ i, algebraMap G (Chart bG) (algebraMap F G (a i)) * (f (x i)) ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_zero, hcoe] using congrArg f hx
  have hz : (fun i => f (x i)) = 0 := hpres _ hm
  funext i
  apply chartMap_injective F G b
  simpa using congrFun hz i

/-- It suffices to preserve anisotropy over a field that makes the
nine-dimensional coordinate hyperplane of the ten-form isotropic.
This construction applies after choosing a basis adapted to a hyperplane. -/
theorem anisotropy_of_hyperplane_isotropic (F G : Type*)
    [Field F] [Field G] [Algebra F G] [NeZero (2 : G)]
    (a : Fin 9 → F) (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (haG : ∀ x : Fin 9 → G, (∑ i, algebraMap F G (a i) * x i ^ 2) = 0 → x = 0)
    (h : ∃ x : Fin 9 → G, x ≠ 0 ∧
      (∑ i, algebraMap F G (b i.castSucc) * x i ^ 2) = 0) :
    ∀ x : Fin 9 → Chart b, (∑ i, algebraMap F (Chart b) (a i) * x i ^ 2) = 0 → x = 0 := by
  obtain ⟨x, hx, hq⟩ := h
  apply anisotropy_of_isotropic_extension F G a b hb haG
  refine ⟨Fin.snoc x 0, ?_, ?_⟩
  · intro hz
    apply hx
    funext i
    simpa using congrFun hz i.castSucc
  · rw [Fin.sum_univ_castSucc]
    simpa only [Fin.snoc_castSucc, show (9 : Fin 10) = Fin.last 9 from rfl,
      Fin.snoc_last, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hq





private lemma not_isSquare_radicand_nine {E : Type*} [Field E]
    (w : Fin 9 → E) (hw_ne : ∀ i, w i ≠ 0)
    (hw : ∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) :
    let Rw := MvPolynomial (Fin 7) E
    let Lw := FractionRing Rw
    let δw : Lw := - (algebraMap E Lw (w 7))⁻¹ *
      (algebraMap E Lw (w 8) +
        ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
          (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
    ∀ r : Lw, r ^ 2 ≠ δw + 0 * r := by
  intro Rw Lw δw r hr
  have hu2 : r ^ 2 = δw := by simpa using hr
  let x : Fin 9 → Lw := fun i =>
    if h : i.val < 7 then algebraMap Rw Lw (MvPolynomial.X ⟨i.val, h⟩)
    else if i.val = 7 then r else 1
  have hsum : (∑ i : Fin 9, algebraMap E Lw (w i) * x i ^ 2) = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h7 : x (Fin.castSucc (Fin.last 7)) = r := by simp [x]
    have h8 : x (Fin.last 8) = 1 := by simp [x]
    have hk : ∀ k : Fin 7, x k.castSucc.castSucc = algebraMap Rw Lw (MvPolynomial.X k) := fun k => by
      simp [x, k.isLt]
    simp only [hk, h7, h8, one_pow, mul_one, hu2]
    have hw7 : algebraMap E Lw (w 7) ≠ 0 := map_ne_zero_iff (algebraMap E Lw) (algebraMap E Lw).injective |>.mpr (hw_ne 7)
    change (∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) * (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
      algebraMap E Lw (w 7) * δw + algebraMap E Lw (w 8) = 0
    simp only [δw]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hw7, neg_one_mul]
    ring
  let : Infinite E := infinite_of_anisotropic (by simp) w hw
  have hsum' : (∑ i : Fin 9, algebraMap Rw Lw (MvPolynomial.C (w i)) * x i ^ 2) = 0 := by
    have hc : ∀ i : Fin 9, algebraMap Rw Lw (MvPolynomial.C (w i)) = algebraMap E Lw (w i) :=
      fun i => (IsScalarTower.algebraMap_apply E Rw Lw (w i)).symm
    simp only [hc]
    exact hsum
  have hx0 := anisotropic_fractionRing_mvPolynomial (J := Fin 7) (E := Lw) w hw x hsum'
  have h1 : x (Fin.last 8) = 0 := congrFun hx0 (Fin.last 8)
  simp [x] at h1

private lemma quadric_nine_isotropic {E : Type*} [Field E]
    (w : Fin 9 → E) (hw_ne : ∀ i, w i ≠ 0) :
    let Rw := MvPolynomial (Fin 7) E
    let Lw := FractionRing Rw
    let δw : Lw := - (algebraMap E Lw (w 7))⁻¹ *
      (algebraMap E Lw (w 8) +
        ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
          (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
    let Qw := QuadraticAlgebra Lw δw 0
    ∃ v : Fin 9 → Qw, v ≠ 0 ∧ (∑ i, algebraMap E Qw (w i) * v i ^ 2) = 0 := by
  intro Rw Lw δw Qw
  let v : Fin 9 → Qw := fun i =>
    if h : i.val < 7 then algebraMap Lw Qw (algebraMap Rw Lw (MvPolynomial.X ⟨i.val, h⟩))
    else if i.val = 7 then QuadraticAlgebra.omega else 1
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h1 : v (Fin.last 8) = 0 := congrFun hv0 (Fin.last 8)
    simp [v] at h1
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h7 : v (Fin.castSucc (Fin.last 7)) = QuadraticAlgebra.omega := by simp [v]
    have h8 : v (Fin.last 8) = 1 := by simp [v]
    have hk : ∀ k : Fin 7, v k.castSucc.castSucc =
        algebraMap Lw Qw (algebraMap Rw Lw (MvPolynomial.X k)) := fun k => by simp [v, k.isLt]
    simp only [hk, h7, h8, one_pow, mul_one]
    have hom2 : (QuadraticAlgebra.omega : Qw) ^ 2 = algebraMap Lw Qw δw := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δw) (b := (0 : Lw)))
    rw [hom2]
    have hEQw : ∀ r : E, algebraMap E Qw r = algebraMap Lw Qw (algebraMap E Lw r) := fun r =>
      IsScalarTower.algebraMap_apply E Lw Qw r
    have hterm : ∀ k : Fin 7,
        algebraMap Lw Qw (algebraMap E Lw (w k.castSucc.castSucc)) *
          (algebraMap Lw Qw (algebraMap Rw Lw (MvPolynomial.X k))) ^ 2 =
        algebraMap Lw Qw (algebraMap E Lw (w k.castSucc.castSucc) *
          (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) := fun k => by
      rw [map_mul, map_pow]
    simp only [hEQw, hterm, ← map_mul, ← map_sum, ← map_add]
    have h0 : (∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
        (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
        algebraMap E Lw (w 7) * δw + algebraMap E Lw (w 8) = 0 := by
      have hw7 : algebraMap E Lw (w 7) ≠ 0 :=
        (map_ne_zero_iff (algebraMap E Lw) (algebraMap E Lw).injective).mpr (hw_ne 7)
      simp only [δw]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hw7, neg_one_mul]
      ring
    change algebraMap Lw Qw ((∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
        (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
        algebraMap E Lw (w 7) * δw + algebraMap E Lw (w 8)) = 0
    rw [h0, map_zero]

private lemma isotropic_of_hyperplane_isometry {K E G : Type*}
    [Field K] [Field E] [Field G] [Algebra K E] [Algebra E G] [Algebra K G] [NeZero (2 : E)]
    (hKQw : ∀ x : K, algebraMap K G x = algebraMap E G (algebraMap K E x))
    (b : Fin 10 → K) (c : E) (w : Fin 9 → E) (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E))
    (hT : ∀ x : Fin 10 → E, (∑ j, algebraMap K E (b j) * (T x j) ^ 2) =
      c * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2)
    (v : Fin 9 → G) (hv_ne : v ≠ 0)
    (hv_sum : (∑ i, algebraMap E G (w i) * v i ^ 2) = 0) :
    ∃ y : Fin 10 → G, y ≠ 0 ∧ (∑ j, algebraMap K G (b j) * y j ^ 2) = 0 := by
  let u0 : Fin 10 → G := Fin.cons 0 v
  let M : Fin 10 → Fin 10 → E := fun j k => T (Pi.single k 1) j
  let y : Fin 10 → G := fun j => ∑ k : Fin 10, algebraMap E G (M j k) * u0 k
  have hcoeff : ∀ (k₁ k₂ : Fin 10),
      (∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ * M j k₂)) =
        if k₁ = k₂ then (if hk : k₁ = 0 then c else w (k₁.pred hk)) else 0 := by
    intro k₁ k₂
    by_cases heq : k₁ = k₂
    · subst heq
      rw [if_pos rfl]
      refine Fin.cases ?_ ?_ k₁
      · rw [dif_pos rfl]
        have h1 := hT (Pi.single (M := fun _ : Fin 10 => E) (0 : Fin 10) (1 : E))
        have hL : (∑ j : Fin 10, algebraMap K E (b j) * (T (Pi.single (M := fun _ : Fin 10 => E) 0 1) j) ^ 2) =
            ∑ j : Fin 10, algebraMap K E (b j) * (M j 0 * M j 0) := by
          apply Finset.sum_congr rfl; intro j _; rw [sq]
        rw [hL] at h1
        have h0 : Pi.single (M := fun _ : Fin 10 => E) (0 : Fin 10) (1 : E) 0 = 1 :=
          Pi.single_eq_same (M := fun _ : Fin 10 => E) (0 : Fin 10) (1 : E)
        have hrest : (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) (0 : Fin 10) (1 : E) i.succ) ^ 2) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (Fin.succ_ne_zero i), zero_pow (by decide : 2 ≠ 0), mul_zero]
        rw [h0, one_pow, mul_one, hrest, add_zero] at h1
        exact h1
      · intro i
        rw [dif_neg (Fin.succ_ne_zero i), Fin.pred_succ]
        have h1 := hT (Pi.single (M := fun _ : Fin 10 => E) i.succ (1 : E))
        have hL : (∑ j : Fin 10, algebraMap K E (b j) * (T (Pi.single (M := fun _ : Fin 10 => E) i.succ 1) j) ^ 2) =
            ∑ j : Fin 10, algebraMap K E (b j) * (M j i.succ * M j i.succ) := by
          apply Finset.sum_congr rfl; intro j _; rw [sq]
        rw [hL] at h1
        have h0 : Pi.single (M := fun _ : Fin 10 => E) i.succ (1 : E) 0 = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (Fin.succ_ne_zero i).symm (1 : E)
        rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h1
        rw [Finset.sum_eq_single i] at h1
        · simpa [Pi.single_eq_same] using h1
        · intro j _ hji
          rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (fun h => hji (Fin.succ_inj.mp h)), zero_pow (by decide : 2 ≠ 0), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [if_neg heq]
      have hadd := hT (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) + Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E))
      have h1 := hT (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E))
      have h2 := hT (Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E))
      have hpol_L : (∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ + M j k₂) ^ 2) -
          (∑ j : Fin 10, algebraMap K E (b j) * (M j k₁) ^ 2) -
          (∑ j : Fin 10, algebraMap K E (b j) * (M j k₂) ^ 2) =
          2 * ∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ * M j k₂) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have hTadd : ∀ j, T (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) + Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E)) j = M j k₁ + M j k₂ := fun j => by
        simp [map_add, M]
      simp only [hTadd] at hadd
      have hpol_R : (c * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) 0 + Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) 0) ^ 2 +
          ∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) i.succ + Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) i.succ) ^ 2) -
          (c * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) 0) ^ 2 + ∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) i.succ) ^ 2) -
          (c * (Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) 0) ^ 2 + ∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) i.succ) ^ 2) = 0 := by
        have h0 : Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) 0 * Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) 0 = 0 := by
          by_cases h10 : k₁ = 0
          · rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (by omega : (0 : Fin 10) ≠ k₂), mul_zero]
          · rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (Ne.symm h10), zero_mul]
        have hi : ∀ i : Fin 9, Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) i.succ * Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) i.succ = 0 := fun i => by
          by_cases h1i : k₁ = i.succ
          · have h2i : i.succ ≠ k₂ := fun h => heq (h1i.trans h)
            rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) h2i, mul_zero]
          · rw [Pi.single_eq_of_ne (M := fun _ : Fin 10 => E) (Ne.symm h1i), zero_mul]
        have hsum0 : (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) i.succ + Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) i.succ) ^ 2) -
            (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₁ (1 : E) i.succ) ^ 2) -
            (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k₂ (1 : E) i.succ) ^ 2) = 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_eq_zero; intro i _
          linear_combination 2 * w i * hi i
        linear_combination 2 * c * h0 + hsum0
      have h2mul : (2 : E) * ∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ * M j k₂) = 0 := by
        rw [← hpol_L, hadd, h1, h2]
        simpa [Pi.add_apply] using hpol_R
      exact (mul_eq_zero.mp h2mul).resolve_left (NeZero.ne (2 : E))
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    let N : Fin 10 → Fin 10 → E := fun k j => T.symm (Pi.single (M := fun _ : Fin 10 => E) j 1) k
    have hNM : ∀ k r : Fin 10, (∑ j : Fin 10, N k j * M j r) = if k = r then 1 else 0 := fun k r => by
      have h1 : T.symm (T (Pi.single (M := fun _ : Fin 10 => E) r (1 : E))) k =
          Pi.single (M := fun _ : Fin 10 => E) r (1 : E) k := by simp
      have h2 : T (Pi.single (M := fun _ : Fin 10 => E) r (1 : E)) =
          ∑ j : Fin 10, M j r • Pi.single (M := fun _ : Fin 10 => E) j (1 : E) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply, M]
      rw [h2, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
      simpa [Pi.single_apply, eq_comm, N, mul_comm] using h1
    apply hv_ne
    funext i
    have h0 : (∑ j : Fin 10, algebraMap E G (N i.succ j) * y j) = 0 := by
      simp [hy0]
    have h0' : (∑ k : Fin 10, (∑ j : Fin 10, algebraMap E G (N i.succ j) * (algebraMap E G (M j k) * u0 k))) = 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin 10,
          (∑ k : Fin 10, algebraMap E G (N i.succ j) * (algebraMap E G (M j k) * u0 k)) =
            algebraMap E G (N i.succ j) * y j := fun j => (Finset.mul_sum _ _ _).symm
      simp only [hinner]
      exact h0
    have hterm : ∀ k : Fin 10,
        (∑ j : Fin 10, algebraMap E G (N i.succ j) * (algebraMap E G (M j k) * u0 k)) =
          (if i.succ = k then 1 else 0) * u0 k := fun k => by
      have h1 : (∑ j : Fin 10, algebraMap E G (N i.succ j) * (algebraMap E G (M j k) * u0 k)) =
          algebraMap E G (∑ j : Fin 10, N i.succ j * M j k) * u0 k := by
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; rw [map_mul, mul_assoc]
      rw [h1, hNM i.succ k]
      split_ifs <;> simp
    simp only [hterm] at h0'
    rw [Finset.sum_eq_single i.succ] at h0'
    · simpa [u0] using h0'
    · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i.succ) hi
  · have hexp : (∑ j : Fin 10, algebraMap K G (b j) * (y j) ^ 2) =
        ∑ k₁ : Fin 10, ∑ k₂ : Fin 10,
          algebraMap E G (∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ * M j k₂)) * (u0 k₁ * u0 k₂) := by
      have hL : ∀ j : Fin 10, algebraMap K G (b j) * (y j) ^ 2 =
          ∑ k₁ : Fin 10, ∑ k₂ : Fin 10,
            algebraMap E G (algebraMap K E (b j) * (M j k₁ * M j k₂)) * (u0 k₁ * u0 k₂) := fun j => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k₂ _
        rw [map_mul, map_mul, hKQw]
        ring
      simp only [hL]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k₂ _
      rw [map_sum, Finset.sum_mul]
    rw [hexp]
    have hdiag : ∀ k₁ : Fin 10,
        (∑ k₂ : Fin 10, algebraMap E G (∑ j : Fin 10, algebraMap K E (b j) * (M j k₁ * M j k₂)) * (u0 k₁ * u0 k₂)) =
          (if hk : k₁ = 0 then algebraMap E G c else algebraMap E G (w (k₁.pred hk))) * (u0 k₁) ^ 2 := fun k₁ => by
      rw [Finset.sum_eq_single k₁]
      · rw [hcoeff k₁ k₁, if_pos rfl, sq]
        split_ifs <;> rfl
      · intro k₂ _ hk2
        rw [hcoeff k₁ k₂, if_neg (Ne.symm hk2), map_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    simp only [hdiag]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, u0, Fin.cons_zero, Fin.cons_succ,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    exact hv_sum

/-- The parent statement of the copied reduction, proved from `H1`, `H2`, `H3`. -/
theorem chart_anisotropy : H1 → H2 → H3 →
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ x : Fin 9 → Q, (∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2) = 0 → x = 0 := by
  intro hH1 hH2 hH3
  intro K _ _ a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  intro R L δ Q
  -- Step 1: Extract `E = FractionRing (MvPolynomial (Fin 9) K)`, where `a_E` stays essential (`hH1`),
  -- and `b_E` splits off a non-`I^4`-similar anisotropic 9-form `w` (`hH2`).
  let E := FractionRing (MvPolynomial (Fin 9) K)
  have : NeZero (2 : E) := ⟨by
    have h2 : (2 : E) = algebraMap K E 2 := (map_ofNat (algebraMap K E) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (NeZero.ne (2 : K))⟩
  obtain ⟨haE_aniso, haE_npn, haE_cl⟩ := hH1 K a ha_ne ha_aniso ha_npn ha_cl
  obtain ⟨c, w, T, hw_ne, hw_aniso, hT, hw_notI4⟩ := hH2 K a ha_ne ha_aniso ha_cl b hb_aniso
  have haE_ne : ∀ i : Fin 9, algebraMap K E (a i) ≠ 0 :=
    fun i => (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (ha_ne i)
  -- Step 2: By `hH3`, `a_E` remains anisotropic over the 9-form quadric function field `Qw` of `w`!
  let Rw := MvPolynomial (Fin 7) E
  let Lw := FractionRing Rw
  let δw : Lw := - (algebraMap E Lw (w 7))⁻¹ *
    (algebraMap E Lw (w 8) +
      ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
        (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
  let Qw := QuadraticAlgebra Lw δw 0
  have haQw : ∀ x : Fin 9 → Qw, (∑ i, algebraMap E Qw (algebraMap K E (a i)) * x i ^ 2) = 0 → x = 0 :=
    hH3 E (fun i => algebraMap K E (a i)) haE_ne haE_aniso haE_npn haE_cl w hw_ne hw_aniso hw_notI4
  -- Step 3: `Qw` is a field extending `K` of characteristic `!= 2`!
  have _ : Fact (∀ r : Lw, r ^ 2 ≠ δw + 0 * r) := ⟨not_isSquare_radicand_nine w hw_ne hw_aniso⟩
  let _ : Algebra K Qw := ((algebraMap E Qw).comp (algebraMap K E)).toAlgebra
  have hKQw : ∀ x : K, algebraMap K Qw x = algebraMap E Qw (algebraMap K E x) := fun _ => rfl
  have : NeZero (2 : Qw) := ⟨by
    have h2 : (2 : Qw) = algebraMap K Qw 2 := (map_ofNat (algebraMap K Qw) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K Qw) (algebraMap K Qw).injective).mpr (NeZero.ne (2 : K))⟩
  have haQw' : ∀ x : Fin 9 → Qw, (∑ i, algebraMap K Qw (a i) * x i ^ 2) = 0 → x = 0 := haQw
  -- Step 4: `w` (and hence `b`) is isotropic over `Qw`!
  obtain ⟨v, hv_ne, hv_sum⟩ := quadric_nine_isotropic w hw_ne
  have hb_iso_Qw : ∃ y : Fin 10 → Qw, y ≠ 0 ∧ (∑ j, algebraMap K Qw (b j) * y j ^ 2) = 0 :=
    isotropic_of_hyperplane_isometry hKQw b c w T hT v hv_ne hv_sum
  -- Step 5: Swap coordinates 8 and 9 of `b` to match `Chart b'` and apply `anisotropy_of_isotropic_extension`!
  let swap : Fin 10 → Fin 10 := fun j => if j = 8 then 9 else if j = 9 then 8 else j
  let b' : Fin 10 → K := fun j => b (swap j)
  have hb_ne : ∀ j : Fin 10, b j ≠ 0 := fun j h0 => by
    have h := hb_aniso (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have h1 := congrFun h j; simp at h1
  have hb'_ne : ∀ j : Fin 10, b' j ≠ 0 := fun j => hb_ne (swap j)
  have hb'_iso_Qw : ∃ y : Fin 10 → Qw, y ≠ 0 ∧ (∑ j, algebraMap K Qw (b' j) * y j ^ 2) = 0 := by
    obtain ⟨y, hy_ne, hy_sum⟩ := hb_iso_Qw
    refine ⟨fun j => y (swap j), ?_, ?_⟩
    · intro h0; apply hy_ne; funext j
      have hss : swap (swap j) = j := by fin_cases j <;> decide
      simpa [hss] using congrFun h0 (swap j)
    · have hswap_bij : Function.Bijective swap := by
        refine ⟨fun i j hij => ?_, fun j => ⟨swap j, by fin_cases j <;> decide⟩⟩
        have hi : swap (swap i) = i := by fin_cases i <;> decide
        have hj : swap (swap j) = j := by fin_cases j <;> decide
        rw [← hi, ← hj, hij]
      exact (Equiv.ofBijective swap hswap_bij).sum_comp (fun j => algebraMap K Qw (b j) * y j ^ 2) |>.trans hy_sum
  have haniso_chart : ∀ x : Fin 9 → Chart b',
      (∑ i, algebraMap K (Chart b') (a i) * x i ^ 2) = 0 → x = 0 :=
    anisotropy_of_isotropic_extension K Qw a b' hb'_ne haQw' hb'_iso_Qw
  -- Identify `Q` with `Chart b'` (since `b' 8 = b 9`, `b' 9 = b 8`, and `b' k = b k` for `k < 8`)!
  have hδ_eq : δ = radicand b' := by
    simp only [δ, radicand, b', swap]
    have h9 : (9 : Fin 10) ≠ 8 := by decide
    have hk : ∀ k : Fin 8, (k.castSucc.castSucc : Fin 10) ≠ 8 ∧ (k.castSucc.castSucc : Fin 10) ≠ 9 :=
      fun k => by fin_cases k <;> decide
    simp only [↓reduceIte, h9, map_inv₀]
    have hsum : (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) * (algebraMap R L (MvPolynomial.X k)) ^ 2) =
        ∑ k : Fin 8, algebraMap K L (b (if k.castSucc.castSucc = 8 then 9 else if k.castSucc.castSucc = 9 then 8 else k.castSucc.castSucc)) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [if_neg (hk k).1, if_neg (hk k).2]
    rw [hsum]
  let eQ : Q ≃+* Chart b' :=
    { toFun := fun z => ⟨z.re, z.im⟩
      invFun := fun z => ⟨z.re, z.im⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => by
        apply QuadraticAlgebra.ext
        · change (x * y).re = (⟨x.re, x.im⟩ * ⟨y.re, y.im⟩ : Chart b').re
          rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]; dsimp only
          exact congrArg (fun t => x.re * y.re + t * x.im * y.im) hδ_eq
        · change (x * y).im = (⟨x.re, x.im⟩ * ⟨y.re, y.im⟩ : Chart b').im
          rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul]
      map_add' := fun _ _ => by
        apply QuadraticAlgebra.ext <;> rfl }
  intro x hx
  have hx' : (∑ i : Fin 9, algebraMap K (Chart b') (a i) * (eQ (x i)) ^ 2) = 0 := by
    have h1 := congrArg eQ hx
    rw [map_sum, map_zero] at h1
    have hterm : ∀ i : Fin 9, eQ (algebraMap K Q (a i) * x i ^ 2) =
        algebraMap K (Chart b') (a i) * (eQ (x i)) ^ 2 := fun i => by
      rw [map_mul, map_pow]
      congr 1
    simp only [hterm] at h1
    exact h1
  have hz := haniso_chart (fun i => eQ (x i)) hx'
  funext i
  exact eQ.injective (by simpa using congrFun hz i)


theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.H1 := by
  intro hH1 hH2 hH3
  intro K _ _ a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  intro R p U V hUV hB
  classical
  have hb_ne : ∀ j : Fin 10, b j ≠ 0 := OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.anisotropic_ten_coeff_ne_zero b hb_aniso
  let L := FractionRing R
  let δ : L := - algebraMap K L (b 8)⁻¹ *
    (algebraMap K L (b 9) +
      ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  let Q := QuadraticAlgebra L δ 0
  have hQ : ∀ x : Fin 9 → Q, (∑ i, algebraMap K Q (a i) * x i ^ 2) = 0 → x = 0 :=
    chart_anisotropy hH1 hH2 hH3 K a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  have hC (c : K) : algebraMap R L (MvPolynomial.C c) = algebraMap K L c := rfl
  have hb8 : algebraMap K L (b 8) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb_ne 8)
  have hp : algebraMap R L p = -(algebraMap K L (b 8) * δ) := by
    simp only [δ, p, map_add, map_sum, map_mul, map_pow, hC, map_inv₀]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb8, neg_one_mul, neg_neg]
  have : NeZero (2 : L) := ⟨by
    have h2 : (2 : L) = algebraMap K L 2 := (map_ofNat (algebraMap K L) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (NeZero.ne (2 : K))⟩
  let x : Fin 9 → Q := fun i => ⟨algebraMap R L (U i), algebraMap R L (V i)⟩
  have hx : (∑ i, algebraMap K Q (a i) * x i ^ 2) = 0 := by
    have hsplit := (OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.split_form (fun i => algebraMap K L (a i)) δ x).mpr
    apply hsplit
    constructor
    · have h := congrArg (algebraMap R L) hUV
      simp only [map_mul, map_sum, map_pow, hC, hp] at h
      apply mul_left_cancel₀ hb8
      simp only [x, mul_add, mul_zero]
      linear_combination h
    · have h := congrArg (algebraMap R L) hB
      simp only [map_mul, map_sum, map_zero, hC] at h
      simpa only [x] using h
  have h0 := hQ x hx
  constructor
  · funext i
    have := congrArg QuadraticAlgebra.re (congrFun h0 i)
    exact IsFractionRing.injective R L (by simpa [x] using this)
  · funext i
    have := congrArg QuadraticAlgebra.im (congrFun h0 i)
    exact IsFractionRing.injective R L (by simpa [x] using this)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H1_R1
