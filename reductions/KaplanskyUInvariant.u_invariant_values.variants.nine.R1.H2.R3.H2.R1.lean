import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3
import Mathlib

/-!
# Reduction R1.H2.R3.H2.R1 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R3.H2`

The Gram-matrix obstruction of R1.H2.R3 says that the nine-form is not a Pfister neighbor over the
quadric chart `L(√δ)` of the ten-form. We reduce it to the three statements of reduction R2.H3.R2
(Izhboldin 2001, Theorem 7.3, Case 4): essentiality over `E = FractionRing (MvPolynomial (Fin 9) K)`
(`H1`), the generic hyperplane `w` not similar to `a` modulo `I^4` (`H2`, Lemma 7.9), and the
non-Pfister-neighbor property over the quadric of such a nine-form (`H3`, Case 3). The body is
reduction R2.H3.R2 verbatim; `main` turns a Gram matrix into a linear map with `form_of_gram` of
R1.H2.R3.
-/

-- Credit: @xdaybreakerx

/-!
# Reduction R2.H3.R2 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R2.H3`

The non-Pfister-neighbor half of Izhboldin's Theorem 7.3 for ten-dimensional forms, split exactly
as its proof in [Izhboldin 2001, §7, Case 4] and as reduction R2.H2.R1 splits the anisotropy half:
1. `H1`: essentiality of a 9-form persists over `E = FractionRing (MvPolynomial (Fin 9) K)`
   (the same statement as R2.H2.R1.H1).
2. `H2`: over `E`, an anisotropic 10-form `b` splits off an anisotropic 9-dimensional hyperplane
   `w` not similar to `a_E` modulo `I^4(E)` (Izhboldin 2001, Lemma 7.9; the same statement as
   R2.H2.R1.H2).
3. `H3`: the 9-dimensional case (Izhboldin 2001, Theorem 7.3, Case 3): an essential 9-form is not
   a Pfister neighbor over the quadric function field of an anisotropic 9-form `w` not similar to
   it modulo `I^4`.

Proved here: over `Q_w` the 10-form `b` is isotropic, so (Izhboldin's Lemma 7.1) the quadric of `b`
over `Q_w` is rational; a Pfister-neighbor representation over the quadric chart of `b` maps into
the chart of `b` over `Q_w` and specializes to one over `Q_w`. The anisotropy-side lemmas are those
of reduction R2.H2.R1; the rationality and specialization lemmas are those of reduction
R1.H2.R1.H2.R1; the Gram-matrix lemmas are adapted from reduction R1.H2.R3 (@Katsurado).
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H2_R1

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

/-- Izhboldin's 9-form theorem, Pfister-neighbor part (2001, Theorem 7.3, through Lemma 7.2 and
Corollary 6.6): an essential 9-form `a` is not a Pfister neighbor over the 9-form quadric function
field `Q_w` of any anisotropic 9-form `w` not similar to `a` modulo `I^4`. -/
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
      ∀ (c : Qw), c ≠ 0 → ∀ (u : Fin 4 → Qw), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → Qw) →ₗ[Qw] ((Fin 4 → Bool) → Qw)),
          ¬ ∀ x : Fin 9 → Qw,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, algebraMap E Qw (a i) * x i ^ 2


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

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H2_R1

namespace KaplanskyNineR1H2R3H2R1

namespace KaplanskyNineLocalRadicand

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

theorem radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    (w : Fin (n + 1) → K) (c d : K) (h0 : w 0 ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    let R := MvPolynomial (Fin (n + 1)) K
    let L := FractionRing R
    let δ : L := -((algebraMap K L d)⁻¹) *
      (algebraMap K L (c) +
        ∑ k : Fin (n + 1), algebraMap K L (w k) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin (n + 1)) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (-d⁻¹ * c) +
    ∑ k : Fin (n + 1), MvPolynomial.C (-d⁻¹ * w k) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = -((algebraMap K L d)⁻¹) *
      (algebraMap K L (c) +
        ∑ k : Fin (n + 1), algebraMap K L (w k) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg, map_inv₀]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let Rtail := MvPolynomial (Fin n) K
  let Etail := FractionRing Rtail
  have _ : NeZero (2 : Etail) := NeZero.nat_of_injective (n := 2) (algebraMap K Etail).injective
  let φ : R →+* Polynomial Etail :=
    (Polynomial.mapRingHom (algebraMap Rtail Etail)).comp (MvPolynomial.finSuccEquiv K n).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective Rtail Etail)).comp
      (MvPolynomial.finSuccEquiv K n).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let Ptail : Rtail := MvPolynomial.C (-d⁻¹ * c) +
    ∑ i : Fin n, MvPolynomial.C (-d⁻¹ * w i.succ) * MvPolynomial.X i ^ 2
  have hPtail_ne : Ptail ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin n → K)) h0
    simp only [Ptail, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd)) hc hev
  let u : Etail := algebraMap Rtail Etail Ptail
  let v : Etail := algebraMap K Etail (-d⁻¹ * w 0)
  have hu : u ≠ 0 := fun h => hPtail_ne (IsFractionRing.injective Rtail Etail (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd)) h0
      ((algebraMap K Etail).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K n) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K n).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K n) P =
      Polynomial.C Ptail + Polynomial.C (MvPolynomial.C (-d⁻¹ * w 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (-d⁻¹ * c) +
        (MvPolynomial.C (-d⁻¹ * w 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin n, MvPolynomial.C (-d⁻¹ * w i.succ) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
    rw [hsplit, map_add, map_add, hfin_C (-d⁻¹ * c), _root_.map_mul (MvPolynomial.finSuccEquiv K n) (MvPolynomial.C (-d⁻¹ * w 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (-d⁻¹ * w 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsumTail : (MvPolynomial.finSuccEquiv K n)
          (∑ i : Fin n, MvPolynomial.C (-d⁻¹ * w i.succ) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin n,
          MvPolynomial.C (-d⁻¹ * w i.succ) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsumTail]
    dsimp [Ptail]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (-d⁻¹ * w 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap Rtail Etail) ((MvPolynomial.finSuccEquiv K n) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq



end KaplanskyNineLocalRadicand

/- Detecting isotropy of a diagonal form over an affine quadric chart. -/

namespace KaplanskyNineBinarySubform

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

end KaplanskyNineBinarySubform
namespace KaplanskyNineFiniteField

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
  let f : ι → MvPolynomial ι F := fun i => C (a i) * X i ^ 2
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
theorem anisotropic_tenForm_chart_of_isotropic {F : Type*} [Field F] [NeZero (2 : F)]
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
  exact KaplanskyNineBinarySubform.anisotropic_tenForm_chart_of_isotropic a ha b hb hiso

end KaplanskyNineFiniteField
/- Affine chart comparison for the quadric preservation steps of Izhboldin's theorem. -/

namespace KaplanskyNineQuadricChart

/-- Identify a field generated by an algebraically independent tuple and a
quadratic root with the corresponding quadratic extension of a rational
function field. The field instance is available when the radicand is nonsquare. -/
theorem chartEquiv {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (t : ι → L) (ht : AlgebraicIndependent K t) (z : L)
    (δ : FractionRing (MvPolynomial ι K))
    (hz : z * z = IsFractionRing.liftAlgHom ht δ)
    (hgen : IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤)
    [Fact (∀ r : FractionRing (MvPolynomial ι K), r ^ 2 ≠ δ + 0 * r)] :
    Nonempty (QuadraticAlgebra (FractionRing (MvPolynomial ι K)) δ 0 ≃ₐ[K] L) := by
  refine ⟨?_⟩
  let R := MvPolynomial ι K
  let F := FractionRing R
  let Q := QuadraticAlgebra F δ 0
  let g : F →ₐ[K] L := IsFractionRing.liftAlgHom ht
  letI : Algebra F L := g.toRingHom.toAlgebra
  letI : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have hroot : z * z = δ • (1 : L) + (0 : F) • z := by
    rw [Algebra.smul_def, mul_one, zero_smul, add_zero]
    exact hz
  let f : Q →ₐ[K] L := (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L).restrictScalars K
  have ht_map (i : ι) :
      f (algebraMap F Q (algebraMap R F (MvPolynomial.X i))) = t i := by
    change (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L)
      (algebraMap F Q (algebraMap R F (MvPolynomial.X i))) = t i
    rw [AlgHom.commutes]
    change g (algebraMap R F (MvPolynomial.X i)) = t i
    exact (IsFractionRing.lift_algebraMap ht _).trans (MvPolynomial.aeval_X t i)
  have hz_map : f QuadraticAlgebra.omega = z := by
    change (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L) QuadraticAlgebra.omega = z
    simp [QuadraticAlgebra.lift, QuadraticAlgebra.omega]
  have htop : ⊤ ≤ f.fieldRange := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | rfl)
    · exact ⟨_, ht_map i⟩
    · exact ⟨_, hz_map⟩
  exact AlgEquiv.ofBijective f ⟨f.injective, fun w => htop (IntermediateField.mem_top : w ∈ ⊤)⟩

private theorem anisotropic_of_equiv {K E L ι : Type*} [Field K] [CommRing E] [CommRing L]
    [Algebra K E] [Algebra K L] [Fintype ι] (e : E ≃ₐ[K] L) (a : ι → K)
    (h : ∀ x : ι → E, (∑ i, algebraMap K E (a i) * x i ^ 2) = 0 → x = 0)
    (x : ι → L) (hx : (∑ i, algebraMap K L (a i) * x i ^ 2) = 0) : x = 0 := by
  have hs : (∑ i, algebraMap K E (a i) * (e.symm (x i)) ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, AlgEquiv.commutes, map_zero] using congrArg e.symm hx
  funext i
  have hi := congrFun (h _ hs) i
  simpa using congrArg e hi

/-- Anisotropy of a diagonal form transports across a base-field algebra equivalence. -/
theorem anisotropic_iff {K E L ι : Type*} [Field K] [CommRing E] [CommRing L]
    [Algebra K E] [Algebra K L] [Fintype ι] (e : E ≃ₐ[K] L) (a : ι → K) :
    (∀ x : ι → E, (∑ i, algebraMap K E (a i) * x i ^ 2) = 0 → x = 0) ↔
    (∀ x : ι → L, (∑ i, algebraMap K L (a i) * x i ^ 2) = 0 → x = 0) :=
  ⟨anisotropic_of_equiv e a, anisotropic_of_equiv e.symm a⟩

/-- A Pfister-neighbor witness over an equivalent field can be pulled back
by applying the inverse field map to its coefficients and linear map. -/
theorem noPfisterNeighbor_of_equiv {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] (e : E ≃ₐ[K] L) (a : Fin 9 → K)
    (h : ∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x : Fin 9 → E,
          (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, algebraMap K E (a i) * x i ^ 2) :
    ∀ (c : L), c ≠ 0 → ∀ (u : Fin 4 → L), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → L) →ₗ[L] ((Fin 4 → Bool) → L)),
        ¬ ∀ x : Fin 9 → L,
          (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, algebraMap K L (a i) * x i ^ 2 := by
  intro c hc u hu T hT
  let liftVector (x : Fin 9 → E) : Fin 9 → L := fun i => e (x i)
  let pull : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E) :=
    { toFun := fun x s => e.symm (T (liftVector x) s)
      map_add' := by
        intro x y
        have he : liftVector (x + y) = liftVector x + liftVector y := by
          ext i
          simp [liftVector]
        ext s
        simp [he, map_add, Pi.add_apply]
      map_smul' := by
        intro r x
        have he : liftVector (r • x) = e r • liftVector x := by
          ext i
          simp [liftVector, Pi.smul_apply, smul_eq_mul]
        ext s
        simp [he, Pi.smul_apply, smul_eq_mul] }
  have hc' : e.symm c ≠ 0 := by simpa using hc
  have hu' (j : Fin 4) : e.symm (u j) ≠ 0 := by simpa using hu j
  apply h (e.symm c) hc' (fun j => e.symm (u j)) hu' pull
  intro x
  apply e.injective
  have hcoeff (s : Fin 4 → Bool) (j : Fin 4) :
      e (if s j then e.symm (u j) else 1) = if s j then u j else 1 := by
    split <;> simp
  simpa only [map_sum, map_prod, map_mul, map_pow, AlgEquiv.commutes,
    hcoeff, AlgEquiv.apply_symm_apply, pull, LinearMap.coe_mk, AddHom.coe_mk, liftVector] using
    hT (liftVector x)

private theorem swapLast_apply_cast (i : Fin 8) :
    Equiv.swap (8 : Fin 10) 9 i.castSucc.castSucc = i.castSucc.castSucc := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have he := congrArg Fin.val h
    simp at he
    exact (Nat.ne_of_lt i.isLt) he
  · intro h
    have he := congrArg Fin.val h
    simp at he
    exact (Nat.ne_of_lt (i.isLt.trans (by decide : 8 < 9))) he

/-- The chart from the first reduction is the quadratic extension obtained by
solving for coordinate nine and setting coordinate eight to one. -/
theorem tenFormChartEquiv {K L : Type} [Field K] [NeZero (2 : K)]
    [Field L] [Algebra K L] (b : Fin 10 → K) (hb : ∀ i, b i ≠ 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent K t)
    (hz : (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤) :
    let R := MvPolynomial (Fin 8) K
    let F := FractionRing R
    let δ : F := -((algebraMap K F (b 9))⁻¹) *
      (algebraMap K F (b 8) +
        ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
          (algebraMap R F (MvPolynomial.X i)) ^ 2)
    Nonempty (QuadraticAlgebra F δ 0 ≃ₐ[K] L) := by
  dsimp only
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let δ : F := -((algebraMap K F (b 9))⁻¹) *
    (algebraMap K F (b 8) +
      ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
        (algebraMap R F (MvPolynomial.X i)) ^ 2)
  let σ := Equiv.swap (8 : Fin 10) 9
  let b' := b ∘ σ
  have h8 : b' 8 = b 9 := by simp [b', σ]
  have h9 : b' 9 = b 8 := by simp [b', σ]
  have hfirst (i : Fin 8) : b' i.castSucc.castSucc = b i.castSucc.castSucc := by
    exact congrArg b (swapLast_apply_cast i)
  letI : Fact (∀ r : F, r ^ 2 ≠ δ + 0 * r) := ⟨by
    simpa only [δ, h8, h9, hfirst, inv_neg, map_inv₀] using
      (KaplanskyNineLocalRadicand.quadric_radicand_not_sq
        b' (fun j => hb (σ j)))⟩
  let g : F →ₐ[K] L := IsFractionRing.liftAlgHom ht
  have hg (i : Fin 8) : g (algebraMap R F (MvPolynomial.X i)) = t i :=
    (IsFractionRing.lift_algebraMap ht _).trans (MvPolynomial.aeval_X t i)
  have hn : algebraMap K L (b 9) ≠ 0 := by simpa using hb 9
  have hgcoef : g (-((algebraMap K F (b 9))⁻¹)) = -((algebraMap K L (b 9))⁻¹) := by
    rw [map_neg, map_inv₀, g.commutes]
  have hroot : z * z = g δ := by
    simp only [δ, map_mul, hgcoef, AlgHom.commutes, map_add, map_sum, map_pow, hg]
    field_simp
    linear_combination hz
  exact chartEquiv t ht z δ hroot hgen


end KaplanskyNineQuadricChart
/- Projection from an isotropic point in the affine quadric chart. -/

namespace KaplanskyNineQuadricProjection

open scoped IntermediateField.algebraAdjoinAdjoin
open Set

/-- A field generated by as many elements as an algebraically independent
tuple of the same finite index type is the rational function field on those
generators. -/
theorem rationalEquivOfGenerators {F L J : Type*} [Field F] [Field L]
    [Algebra F L] [Finite J] (t r : J → L) (ht : AlgebraicIndependent F t)
    (hr : IntermediateField.adjoin F (range r) = ⊤) :
    Nonempty (FractionRing (MvPolynomial J F) ≃ₐ[F] L) := by
  let A := Algebra.adjoin F (range r)
  let M := IntermediateField.adjoin F (range r)
  have hm : ∀ x : L, x ∈ M := fun x => show x ∈ IntermediateField.adjoin F (range r) by
    rw [hr]; trivial
  have halg : Algebra.IsAlgebraic A L := by
    let f : M →ₐ[A] L := IsScalarTower.toAlgHom A M L
    constructor
    intro x
    exact (Algebra.IsAlgebraic.isAlgebraic (R := A) (⟨x, hm x⟩ : M)).algHom f
  letI : Algebra.IsAlgebraic A L := halg
  have hi : AlgebraicIndependent F r :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F r
      ht.lift_cardinalMk_le_trdeg).1
  let f : FractionRing (MvPolynomial J F) →ₐ[F] L := IsFractionRing.liftAlgHom hi
  refine ⟨AlgEquiv.ofBijective f ?_⟩
  refine ⟨f.injective, AlgHom.fieldRange_eq_top.mp ?_⟩
  apply top_unique
  rw [← hr, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine ⟨algebraMap (MvPolynomial J F) (FractionRing (MvPolynomial J F)) (MvPolynomial.X i), ?_⟩
  exact (IsFractionRing.lift_algebraMap hi _).trans (MvPolynomial.aeval_X r i)

/-- Projection along lines through a point `(p, s)` on the quadric.
The linear term of the restricted quadratic must be nonzero on the
generic line, which is equivalent to the tangent equation failing there. -/
theorem rationalEquivOfPoint {F L J : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype J] [NeZero (2 : L)]
    (a p : J → F) (c d s : F) (t : J → L) (z : L)
    (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (range t ∪ {z}) = ⊤)
    (hp : (∑ i, a i * p i ^ 2) + c + d * s ^ 2 = 0)
    (hq : (∑ i, algebraMap F L (a i) * t i ^ 2) +
      algebraMap F L c + algebraMap F L d * z ^ 2 = 0)
    (hz : z ≠ algebraMap F L s)
    (hT : (∑ i, algebraMap F L (a i * p i) * (t i - algebraMap F L (p i))) +
      algebraMap F L (d * s) * (z - algebraMap F L s) ≠ 0) :
    Nonempty (FractionRing (MvPolynomial J F) ≃ₐ[F] L) := by
  classical
  let m := algebraMap F L
  let w := z - m s
  have hw : w ≠ 0 := sub_ne_zero.mpr hz
  let r (i : J) := (t i - m (p i)) / w
  let A := (∑ i, m (a i) * r i ^ 2) + m d
  let B := (∑ i, m (a i * p i) * r i) + m (d * s)
  have hcoord (i : J) : t i = m (p i) + r i * w := by
    simp only [r, div_mul_cancel₀ _ hw, add_sub_cancel]
  have hzcoord : z = m s + w := by simp [w]
  have hB : B ≠ 0 := by
    intro hb
    apply hT
    have hsum : B * w = (∑ i, m (a i * p i) * (t i - m (p i))) +
        m (d * s) * (z - m s) := by
      simp only [B, add_mul, Finset.sum_mul, mul_assoc, r, div_mul_cancel₀ _ hw, w]
    rw [← hsum, hb, zero_mul]
  have hquad : w * (A * w + 2 * B) = 0 := by
    have hpoint : (∑ i, m (a i) * (m (p i)) ^ 2) + m c + m d * (m s) ^ 2 = 0 := by
      simpa only [map_sum, map_mul, map_add, map_pow, map_zero] using congrArg m hp
    have he (i : J) : m (a i) * t i ^ 2 =
        m (a i) * (m (p i)) ^ 2 +
          2 * (m (a i * p i) * r i) * w + (m (a i) * r i ^ 2) * w ^ 2 := by
      rw [hcoord i, map_mul]
      ring
    have hq' : (∑ i, m (a i) * t i ^ 2) + m c + m d * z ^ 2 = 0 := hq
    simp_rw [he] at hq'
    rw [hzcoord] at hq'
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hq'
    dsimp only [A, B]
    simp only [map_mul] at hq' ⊢
    linear_combination hq' - hpoint
  have hlinear := (mul_eq_zero.mp hquad).resolve_left hw
  have ha : A ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hlinear
    exact (mul_ne_zero (NeZero.ne (2 : L)) hB) hlinear
  have hwformula : w = -(2 * B) / A := by
    apply (eq_div_iff ha).mpr
    linear_combination hlinear
  let M := IntermediateField.adjoin F (range r)
  have hr (i : J) : r i ∈ M := IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  have hAM : A ∈ M := by
    apply M.add_mem _ (M.algebraMap_mem d)
    apply sum_mem
    intro i _
    rw [pow_two]
    exact M.mul_mem (M.algebraMap_mem (a i)) (M.mul_mem (hr i) (hr i))
  have hBM : B ∈ M := by
    apply M.add_mem _ (M.algebraMap_mem (d * s))
    apply sum_mem
    intro i _
    exact M.mul_mem (M.algebraMap_mem (a i * p i)) (hr i)
  have hwM : w ∈ M := by
    rw [hwformula]
    exact M.div_mem (M.neg_mem (M.mul_mem (M.natCast_mem 2) hBM)) hAM
  apply rationalEquivOfGenerators t r ht
  apply top_unique
  rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | rfl)
  · rw [hcoord i]
    exact M.add_mem (M.algebraMap_mem (p i)) (M.mul_mem (hr i) hwM)
  · rw [hzcoord]
    exact M.add_mem (M.algebraMap_mem s) hwM

/-- For a point with nonzero final coordinate, the tangent condition for
projection follows from the quadratic generator being outside the field
of the independent coordinates. -/
theorem rationalEquivOfPointOfOutside {F L J : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype J] [NeZero (2 : L)]
    (a p : J → F) (c d s : F) (t : J → L) (z : L)
    (ht : AlgebraicIndependent F t)
    (hgen : IntermediateField.adjoin F (range t ∪ {z}) = ⊤)
    (hp : (∑ i, a i * p i ^ 2) + c + d * s ^ 2 = 0)
    (hq : (∑ i, algebraMap F L (a i) * t i ^ 2) +
      algebraMap F L c + algebraMap F L d * z ^ 2 = 0)
    (hd : d ≠ 0) (hs : s ≠ 0)
    (hz : z ∉ IntermediateField.adjoin F (range t)) :
    Nonempty (FractionRing (MvPolynomial J F) ≃ₐ[F] L) := by
  let M := IntermediateField.adjoin F (range t)
  have hz' : z ≠ algebraMap F L s := fun h => hz (h ▸ M.algebraMap_mem s)
  apply rationalEquivOfPoint a p c d s t z ht hgen hp hq hz'
  intro h
  let m := algebraMap F L
  let D := ∑ i, m (a i * p i) * (t i - m (p i))
  have hD : D ∈ M := by
    apply sum_mem
    intro i _
    exact M.mul_mem (M.algebraMap_mem _) (M.sub_mem
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩) (M.algebraMap_mem _))
  have hds : m (d * s) ≠ 0 := by simpa [m] using m.injective.ne (mul_ne_zero hd hs)
  have hformula : z = m s - D / m (d * s) := by
    have he : m s - z = D / m (d * s) := by
      apply (eq_div_iff hds).mpr
      change D + m (d * s) * (z - m s) = 0 at h
      linear_combination -h
    rw [← he]
    ring
  exact hz (hformula ▸ M.sub_mem (M.algebraMap_mem s) (M.div_mem hD (M.algebraMap_mem _)))

end KaplanskyNineQuadricProjection
/- Specialization of finitely many coefficients in a rational function field. -/

namespace KaplanskyNineRationalSpecialization

open Function

universe u v

/-- Every finite tuple of rational functions over an infinite field belongs to
a localization admitting specialization back to the ground field. The point
can be chosen to preserve the nonzero coordinates of the tuple. -/
theorem exists_specialization {F : Type u} {J : Type v} {E I : Type*} [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] [Fintype I] (x : I → E) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra F A)
      (j : A →ₐ[F] E) (e : A →ₐ[F] F) (y : I → A),
      Function.Injective j ∧ (∀ i, j (y i) = x i) ∧ (∀ i, x i ≠ 0 → e (y i) ≠ 0) := by
  classical
  let R := MvPolynomial J F
  let S := nonZeroDivisors R
  let d := IsLocalization.commonDenom S Finset.univ x
  let n (i : I) := IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hn (i : I) : algebraMap R E (n i) = algebraMap R E (d : R) * x i := by
    simpa only [n, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hnz (i : I) (hi : x i ≠ 0) : n i ≠ 0 := by
    intro h
    have he := hn i
    rw [h, map_zero] at he
    exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) hi) he.symm
  let s := Finset.univ.filter fun i => x i ≠ 0
  let p := (d : R) * ∏ i ∈ s, n i
  have hp : p ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i hi =>
    hnz i (Finset.mem_filter.mp hi).2)
  obtain ⟨v, hv⟩ : ∃ v : J → F, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun v => by rw [map_zero]; exact h v)
  let g : R →ₐ[F] E := IsScalarTower.toAlgHom F R E
  let eval : R →ₐ[F] F := MvPolynomial.aeval v
  have heval : eval p ≠ 0 := hv
  have hev_d : eval (d : R) ≠ 0 := by
    intro h
    apply heval
    simp [p, h]
  have hev_n (i : I) (hi : x i ≠ 0) : eval (n i) ≠ 0 := by
    intro h
    apply heval
    rw [show p = (d : R) * ∏ j ∈ s, n j from rfl, map_mul, map_prod]
    exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h))
  let A := Localization.Away (d : R)
  let j : A →ₐ[F] E := IsLocalization.Away.liftAlgHom _ (f := g)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd))
  let e : A →ₐ[F] F := IsLocalization.Away.liftAlgHom _ (f := eval)
    (isUnit_iff_ne_zero.mpr hev_d)
  let u : Submonoid.powers (d : R) := ⟨d, ⟨1, pow_one _⟩⟩
  let y (i : I) : A := IsLocalization.mk' A (n i) u
  have hmul (i : I) : algebraMap R A (d : R) * y i = algebraMap R A (n i) := by
    change algebraMap R A (u : R) * IsLocalization.mk' A (n i) u = _
    exact IsLocalization.mk'_spec' A _ _
  have hje (p : R) : j (algebraMap R A p) = algebraMap R E p := by simp [j, g]
  have hee (p : R) : e (algebraMap R A p) = eval p := by simp [e]
  refine ⟨A, inferInstance, inferInstance, j, e, y, ?_, ?_, ?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : R)) j.toRingHom).mpr
    intro p q
    change _ ↔ j (algebraMap R A p) = j (algebraMap R A q)
    rw [hje, hje]
    constructor
    · intro h
      simpa only [hje] using congrArg j h
    · exact fun h => congrArg (algebraMap R A) (IsFractionRing.injective R E h)
  · intro i
    have h := congrArg j (hmul i)
    rw [map_mul, hje, hje, hn] at h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) h
  · intro i hi h
    have h' := congrArg e (hmul i)
    rw [map_mul, hee, hee, h, mul_zero] at h'
    exact hev_n i hi h'.symm

/-- A Pfister-neighbor witness over a rational function field specializes to
a witness over an infinite ground field. -/
theorem pfister_neighbor_of_rational {F E J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] (a : Fin 9 → F)
    (h : (∃ (c : E) (u : Fin 4 → E) (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → E,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap F E (a i) * x i ^ 2)) : (∃ (c : F) (u : Fin 4 → F) (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → F,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) := by
  classical
  obtain ⟨c, u, T, hc, hu, hT⟩ := h
  let I := Unit ⊕ (Fin 4 ⊕ ((Fin 4 → Bool) × Fin 9))
  let datum : I → E := fun i => i.elim (fun _ => c)
    (fun j => j.elim u (fun k => T (Pi.single k.2 1) k.1))
  obtain ⟨A, _, _, j, e, y, hinj, hy, hyne⟩ := exists_specialization (F := F) (J := J) datum
  let cA := y (.inl ())
  let uA (i : Fin 4) := y (.inr (.inl i))
  let tA (s : Fin 4 → Bool) (i : Fin 9) := y (.inr (.inr (s, i)))
  let T₀ : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F) :=
    ∑ i, (LinearMap.toSpanSingleton F _ (fun s => e (tA s i))).comp (LinearMap.proj i)
  have hmap (s : Fin 4 → Bool) (i : Fin 4) :
      j (if s i then uA i else 1) = if s i then u i else 1 := by
    split
    · exact hy (.inr (.inl i))
    · exact j.map_one
  refine ⟨e cA, fun i => e (uA i), T₀, hyne (.inl ()) hc,
    fun i => hyne (.inr (.inl i)) (hu i), fun x => ?_⟩
  have hx : (fun i => algebraMap F E (x i)) =
      ∑ i : Fin 9, algebraMap F E (x i) • (Pi.single i 1 : Fin 9 → E) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne (Ne.symm hl)]
  have heq :
      (∑ s : Fin 4 → Bool, (∏ i, if s i then uA i else 1) *
        (∑ i, algebraMap F A (x i) * tA s i) ^ 2) =
      cA * ∑ i, algebraMap F A (a i) * (algebraMap F A (x i)) ^ 2 := by
    apply hinj
    have h := hT (fun i => algebraMap F E (x i))
    have hT' (s : Fin 4 → Bool) :
        T (fun i => algebraMap F E (x i)) s =
          ∑ i, algebraMap F E (x i) * T (Pi.single i 1) s := by
      rw [hx, map_sum]
      simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hT'] at h
    simpa only [map_sum, map_prod, map_mul, map_pow, hmap, AlgHom.commutes,
      show j cA = c from hy (.inl ()),
      show ∀ s i, j (tA s i) = T (Pi.single i 1) s from fun s i => hy (.inr (.inr (s, i)))] using h
  have hT₀ (s : Fin 4 → Bool) : T₀ x s = ∑ i, x i * e (tA s i) := by
    simp [T₀, Pi.smul_apply, smul_eq_mul]
  have hj (s : Fin 4 → Bool) (i : Fin 4) :
      e (if s i then uA i else 1) = if s i then e (uA i) else 1 := by
    split <;> simp
  simpa only [map_sum, map_prod, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, hj, hT₀] using congrArg e heq

end KaplanskyNineRationalSpecialization
/- Pfister-neighbor descent for the chart of an isotropic ten-form. -/

namespace KaplanskyNinePfisterIsotropic

open Set KaplanskyNineRationalSpecialization

theorem rationalTenChart {F L : Type*} [Field F] [Field L] [Algebra F L]
    [NeZero (2 : F)] [Infinite F]
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent F t)
    (hz : (∑ i : Fin 8, algebraMap F L (b i.castSucc.castSucc) * t i ^ 2) +
      algebraMap F L (b 8) + algebraMap F L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin F (range t ∪ {z}) = ⊤) :
    Nonempty (FractionRing (MvPolynomial (Fin 8) F) ≃ₐ[F] L) := by
  let a (i : Fin 8) := b i.castSucc.castSucc
  let m := algebraMap F L
  let E := FractionRing (MvPolynomial (Fin 8) F)
  let f : E →ₐ[F] L := IsFractionRing.liftAlgHom ht
  have hvar (i : Fin 8) :
      f (algebraMap (MvPolynomial (Fin 8) F) E (MvPolynomial.X i)) = t i :=
    (IsFractionRing.lift_algebraMap ht _).trans (MvPolynomial.aeval_X t i)
  let δ : E := -((algebraMap F E (b 9))⁻¹) *
    (algebraMap F E (b 8) + ∑ i : Fin 8, algebraMap F E (a i) *
      (algebraMap (MvPolynomial (Fin 8) F) E (MvPolynomial.X i)) ^ 2)
  have sout : z ∉ IntermediateField.adjoin F (range t) := by
    intro h
    have hle : IntermediateField.adjoin F (range t) ≤ f.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hvar i⟩
    obtain ⟨r, hr⟩ := hle h
    have hf : f (r ^ 2) = f δ := by
      have hbn : m (b 9) ≠ 0 := by simpa [m] using m.injective.ne (hb 9)
      have hz' : z ^ 2 = -(m (b 9))⁻¹ *
          (m (b 8) + ∑ i : Fin 8, m (a i) * t i ^ 2) := by
        field_simp [hbn]
        linear_combination hz
      change f r = z at hr
      rw [map_pow, hr]
      have hcoef : f (-((algebraMap F E (b 9))⁻¹)) = -(m (b 9))⁻¹ := by
        rw [map_neg, map_inv₀, f.commutes]
      simpa only [δ, hcoef, map_pow, map_mul, f.commutes, map_add, map_sum, hvar, m]
        using hz'
    apply KaplanskyNineLocalRadicand.radicand_not_sq a (b 8) (b 9)
      (hb _) (hb 8) (hb 9) r
    simpa only [zero_mul, add_zero, δ] using f.injective hf
  let hpoint := KaplanskyNineBinarySubform.exists_isotropic_all_coordinates b hb hiso
  let x := Classical.choose hpoint
  have hx : ∀ i, x i ≠ 0 := (Classical.choose_spec hpoint).1
  have hq : (∑ i, b i * x i ^ 2) = 0 := (Classical.choose_spec hpoint).2
  let p (i : Fin 8) := x i.castSucc.castSucc / x 8
  let s := x 9 / x 8
  have hs : s ≠ 0 := div_ne_zero (hx 9) (hx 8)
  have hp : (∑ i, a i * p i ^ 2) + b 8 + b 9 * s ^ 2 = 0 := by
    have hnorm : (∑ i : Fin 10, b i * (x i / x 8) ^ 2) = 0 := by
      simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hq, zero_div]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hnorm
    have h := div_self (hx 8)
    simpa only [a, p, s, show (Fin.last 8).castSucc = (8 : Fin 10) from rfl,
      show Fin.last 9 = (9 : Fin 10) from rfl, h, one_pow, mul_one] using hnorm
  let : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) m.injective
  exact KaplanskyNineQuadricProjection.rationalEquivOfPointOfOutside
    a p (b 8) (b 9) s t z ht hgen hp hz (hb 9) hs sout

/-- If the ten-form is isotropic, a Pfister-neighbor witness on its
quadric chart specializes to the ground field. -/
theorem pfister_neighbor_of_isotropic_chart {F L : Type*} [Field F] [Field L] [Algebra F L]
    [NeZero (2 : F)]
    (a : Fin 9 → F)
    (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent F t)
    (hz : (∑ i : Fin 8, algebraMap F L (b i.castSucc.castSucc) * t i ^ 2) +
      algebraMap F L (b 8) + algebraMap F L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin F (range t ∪ {z}) = ⊤)
    (hpf : (∃ (c : L) (u : Fin 4 → L) (T : (Fin 9 → L) →ₗ[L] ((Fin 4 → Bool) → L)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → L,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap F L (a i) * x i ^ 2)) :
    (∃ (c : F) (u : Fin 4 → F) (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → F,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) := by
  let : Infinite F := KaplanskyNineFiniteField.infinite_of_anisotropic (by simp) a ha
  obtain ⟨e⟩ := rationalTenChart b hb hiso t z ht hz hgen
  apply pfister_neighbor_of_rational (J := Fin 8) (E := FractionRing (MvPolynomial (Fin 8) F))
  by_contra hn
  obtain ⟨c, u, T, hc, hu, hT⟩ := hpf
  exact KaplanskyNineQuadricChart.noPfisterNeighbor_of_equiv e a
    (fun c hc u hu T hT => hn ⟨c, u, T, hc, hu, hT⟩) c hc u hu T hT


/-- The same descent with the infinitude of the base field assumed directly. -/
theorem pfister_neighbor_of_isotropic_chart_inf {F L : Type*} [Field F] [Field L] [Algebra F L]
    [NeZero (2 : F)] [Infinite F]
    (a : Fin 9 → F)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent F t)
    (hz : (∑ i : Fin 8, algebraMap F L (b i.castSucc.castSucc) * t i ^ 2) +
      algebraMap F L (b 8) + algebraMap F L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin F (range t ∪ {z}) = ⊤)
    (hpf : (∃ (c : L) (u : Fin 4 → L) (T : (Fin 9 → L) →ₗ[L] ((Fin 4 → Bool) → L)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → L,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap F L (a i) * x i ^ 2)) :
    (∃ (c : F) (u : Fin 4 → F) (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → F,
        (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) := by
  obtain ⟨e⟩ := rationalTenChart b hb hiso t z ht hz hgen
  apply pfister_neighbor_of_rational (J := Fin 8) (E := FractionRing (MvPolynomial (Fin 8) F))
  by_contra hn
  obtain ⟨c, u, T, hc, hu, hT⟩ := hpf
  exact KaplanskyNineQuadricChart.noPfisterNeighbor_of_equiv e a
    (fun c hc u hu T hT => hn ⟨c, u, T, hc, hu, hT⟩) c hc u hu T hT

end KaplanskyNinePfisterIsotropic


namespace KaplanskyNinePfisterTransfer

theorem weighted_expand {F α : Type*} [Field F] [Fintype α] (b x y : α → F) :
    (∑ i, b i * (x i + y i) ^ 2) =
      (∑ i, b i * (x i) ^ 2) + (∑ i, b i * (y i) ^ 2) + 2 * ∑ i, b i * x i * y i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gram_entries {F ι σ : Type*} [Field F] [NeZero (2 : F)]
    [Fintype ι] [DecidableEq ι] [Fintype σ] (a : ι → F) (w : σ → F)
    (c : F) (T : (ι → F) →ₗ[F] (σ → F))
    (h : ∀ x, (∑ s, w s * (T x s) ^ 2) = c * ∑ i, a i * (x i) ^ 2)
    (j k : ι) :
    (∑ s, w s * T (Pi.single j 1) s * T (Pi.single k 1) s) = if j = k then c * a j else 0 := by
  have polar (x y : ι → F) : (∑ s, w s * T x s * T y s) = c * ∑ i, a i * x i * y i := by
    have g := h (x + y)
    simp only [map_add, Pi.add_apply] at g
    rw [weighted_expand w (T x) (T y), weighted_expand a x y] at g
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2 : F) * ((∑ s, w s * T x s * T y s) -
        c * ∑ i, a i * x i * y i) = 0 by linear_combination g - h x - h y)).resolve_left
      (NeZero.ne _)
  rw [polar]
  classical
  by_cases ej : j = k
  · subst k
    simp [Pi.single_apply, mul_ite, ite_mul]
  · simp [Pi.single_apply, mul_ite, ite_mul, ej, Ne.symm ej]

theorem form_of_gram {F ι σ : Type*} [CommRing F]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (a : ι → F) (w : σ → F) (c : F) (M : σ → ι → F)
    (h : ∀ j k, (∑ s, w s * M s j * M s k) = if j = k then c * a j else 0)
    (x : ι → F) :
    (∑ s, w s * (∑ j, M s j * x j) ^ 2) = c * ∑ j, a j * (x j) ^ 2 := by
  classical
  calc
    _ = ∑ s, ∑ j, ∑ k, w s * M s j * M s k * (x j * x k) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ k, (∑ s, w s * M s j * M s k) * (x j * x k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A Pfister-neighbor representation of a diagonal nine-form survives every
ring homomorphism out of a field of characteristic different from two. -/
theorem pfisterNeighbor_map {A B : Type*} [Field A] [NeZero (2 : A)] [CommRing B]
    (f : A →+* B) (a : Fin 9 → A) (c : A) (u : Fin 4 → A)
    (T : (Fin 9 → A) →ₗ[A] ((Fin 4 → Bool) → A))
    (hT : ∀ x : Fin 9 → A,
      (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i, a i * x i ^ 2) :
    ∃ T' : (Fin 9 → B) →ₗ[B] ((Fin 4 → Bool) → B), ∀ x : Fin 9 → B,
      (∑ s : Fin 4 → Bool, (∏ j, if s j then f (u j) else 1) * (T' x s) ^ 2) =
        f c * ∑ i, f (a i) * x i ^ 2 := by
  classical
  let w : (Fin 4 → Bool) → A := fun s => ∏ j, if s j then u j else 1
  have hg := gram_entries a w c T hT
  let M : (Fin 4 → Bool) → Fin 9 → B := fun s i => f (T (Pi.single i 1) s)
  let T' : (Fin 9 → B) →ₗ[B] ((Fin 4 → Bool) → B) :=
    { toFun := fun x s => ∑ j, M s j * x j
      map_add' := fun x y => by
        funext s
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  refine ⟨T', fun x => ?_⟩
  have hw (s : Fin 4 → Bool) : (∏ j, if s j then f (u j) else 1) = f (w s) := by
    simp only [w, map_prod, apply_ite f, map_one]
  have hgB (j k : Fin 9) :
      (∑ s, f (w s) * M s j * M s k) = if j = k then f c * f (a j) else 0 := by
    have := congrArg f (hg j k)
    simp only [map_sum, map_mul] at this
    rw [this]
    split_ifs <;> simp
  simp only [hw]
  exact form_of_gram (fun i => f (a i)) (fun s => f (w s)) (f c) M hgB x

/-- If a nine-form is not a Pfister neighbor over an infinite field `G` that
makes the ten-form isotropic, it is not a Pfister neighbor over the affine
quadric chart `Q` of the ten-form. -/
theorem noPfisterNeighbor_chart_of_isotropic_extension
    {K G : Type} [Field K] [NeZero (2 : K)] [Field G] [Algebra K G] [Infinite G]
    (a : Fin 9 → K) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (hnpG : ∀ c : G, c ≠ 0 → ∀ u : Fin 4 → G, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → G) →ₗ[G] ((Fin 4 → Bool) → G),
        ¬ ∀ x : Fin 9 → G, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap K G (a i) * x i ^ 2)
    (hbG : ∃ y : Fin 10 → G, y ≠ 0 ∧ (∑ j, algebraMap K G (b j) * y j ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q)),
        ¬ ∀ x : Fin 9 → Q,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2 := by
  intro R L δ Q c hc u hu T hT
  classical
  have h2G : (2 : G) ≠ 0 := by
    intro h
    apply NeZero.ne (2 : K)
    apply (algebraMap K G).injective
    simpa only [map_ofNat, map_zero] using h
  have : NeZero (2 : G) := ⟨h2G⟩
  -- the scalar-extended chart over `G`
  let bG : Fin 10 → G := fun j => algebraMap K G (b j)
  have hbG0 : ∀ j, bG j ≠ 0 := fun j =>
    (map_ne_zero_iff _ (algebraMap K G).injective).mpr (hb j)
  let RG := MvPolynomial (Fin 8) G
  let LG := FractionRing RG
  let δG : LG := - algebraMap G LG (bG 8)⁻¹ *
    (algebraMap G LG (bG 9) +
      ∑ k : Fin 8, algebraMap G LG (bG k.castSucc.castSucc) *
        (algebraMap RG LG (MvPolynomial.X k)) ^ 2)
  let QG := QuadraticAlgebra LG δG 0
  -- the map of rational function fields and of the charts
  let rmap : L →+* LG := IsFractionRing.map (j := MvPolynomial.map (σ := Fin 8) (algebraMap K G))
    (MvPolynomial.map_injective _ (algebraMap K G).injective)
  have rmap_poly (p : R) : rmap (algebraMap R L p) =
      algebraMap RG LG (MvPolynomial.map (algebraMap K G) p) :=
    IsLocalization.map_eq (M := nonZeroDivisors R) (T := nonZeroDivisors RG)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (MvPolynomial.map_injective _ (algebraMap K G).injective)) p
  have rmap_coeff (x : K) : rmap (algebraMap K L x) = algebraMap G LG (algebraMap K G x) := by
    simp only [IsScalarTower.algebraMap_apply K R L, IsScalarTower.algebraMap_apply G RG LG]
    exact (rmap_poly (MvPolynomial.C x)).trans (by rw [MvPolynomial.map_C]; rfl)
  have rmap_δ : rmap δ = δG := by
    simp [δ, δG, bG, rmap_coeff, rmap_poly]
  let qmap : Q →+* QG :=
    { toFun := fun x => ⟨rmap x.re, rmap x.im⟩
      map_zero' := by ext <;> simp
      map_one' := by
        apply QuadraticAlgebra.ext
        · exact map_one _
        · exact map_zero _
      map_add' := fun x y => by ext <;> simp [Q, QG, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
      map_mul' := fun x y => by
        ext <;> simp [Q, QG, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, rmap_δ] }
  have qmap_inj : Function.Injective qmap := by
    intro x y h
    apply QuadraticAlgebra.ext
    · exact rmap.injective (congrArg QuadraticAlgebra.re h)
    · exact rmap.injective (congrArg QuadraticAlgebra.im h)
  have qmap_coeff (x : K) : qmap (algebraMap K Q x) = algebraMap G QG (algebraMap K G x) := by
    rw [IsScalarTower.algebraMap_apply K L Q, IsScalarTower.algebraMap_apply G LG QG]
    apply QuadraticAlgebra.ext
    · exact rmap_coeff x
    · exact map_zero _
  -- push the representation to `QG`
  have : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.quadric_radicand_not_sq b hb⟩
  let hFQ : Field Q := inferInstance
  have h2Q : (2 : Q) ≠ 0 := by
    intro h
    apply NeZero.ne (2 : K)
    apply (algebraMap K Q).injective
    simpa only [map_ofNat, map_zero] using h
  have : NeZero (2 : Q) := ⟨h2Q⟩
  obtain ⟨T', hT'⟩ := pfisterNeighbor_map qmap (fun i => algebraMap K Q (a i)) c u T hT
  simp only [qmap_coeff] at hT'
  -- chart data for `QG` over `G` (last two coefficients swapped)
  let b' : Fin 10 → G := bG ∘ Equiv.swap (8 : Fin 10) 9
  have hb' : ∀ j, b' j ≠ 0 := fun j => hbG0 _
  have hiso' : ∃ y : Fin 10 → G, y ≠ 0 ∧ (∑ j, b' j * y j ^ 2) = 0 := by
    obtain ⟨y, hy, hyq⟩ := hbG
    refine ⟨y ∘ Equiv.swap (8 : Fin 10) 9, ?_, ?_⟩
    · intro h0
      apply hy
      funext j
      have := congrFun h0 (Equiv.swap (8 : Fin 10) 9 j)
      simpa using this
    · have := Equiv.sum_comp (Equiv.swap (8 : Fin 10) 9) (fun j => bG j * y j ^ 2)
      simpa [b', bG] using this.trans hyq
  let φ₀ : RG →ₐ[G] QG := (IsScalarTower.toAlgHom G LG QG).comp (IsScalarTower.toAlgHom G RG LG)
  have hφ₀ : Function.Injective φ₀ := by
    intro x y hxy
    have h1 : Function.Injective (algebraMap LG QG) := QuadraticAlgebra.algebraMap_injective
    exact IsFractionRing.injective RG LG (h1 hxy)
  let t : Fin 8 → QG := fun k => φ₀ (MvPolynomial.X k)
  let z : QG := ⟨0, 1⟩
  have ht : AlgebraicIndependent G t :=
    (MvPolynomial.algebraicIndependent_X (Fin 8) G).map' hφ₀
  have hz2 : z ^ 2 = algebraMap LG QG δG := by
    ext <;> simp [QG, z, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hdecomp (x : QG) : x = algebraMap LG QG x.re + algebraMap LG QG x.im * z := by
    ext <;> simp [QG, z, QuadraticAlgebra.algebraMap_eq]
  have hz : (∑ i : Fin 8, algebraMap G QG (b' i.castSucc.castSucc) * t i ^ 2) +
      algebraMap G QG (b' 8) + algebraMap G QG (b' 9) * z ^ 2 = 0 := by
    have hK (c : G) : algebraMap G QG c = algebraMap LG QG (algebraMap G LG c) :=
      IsScalarTower.algebraMap_apply G LG QG c
    have hb'8 : b' 8 = bG 9 := by simp [b']
    have hb'9 : b' 9 = bG 8 := by simp [b']
    have hb'c (i : Fin 8) : b' i.castSucc.castSucc = bG i.castSucc.castSucc := by
      simp only [b', Function.comp_apply]
      congr 1
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this; omega
    have hb8L : algebraMap G LG (bG 8) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap G LG).injective).mpr (hbG0 8)
    have key : (∑ i : Fin 8, algebraMap G LG (bG i.castSucc.castSucc) *
        (algebraMap RG LG (MvPolynomial.X i)) ^ 2) + algebraMap G LG (bG 9) +
        algebraMap G LG (bG 8) * δG = 0 := by
      simp only [δG, map_inv₀]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb8L]
      ring
    rw [hz2, hb'8, hb'9]
    simp only [hb'c, hK]
    have := congrArg (algebraMap LG QG) key
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at this
    exact this
  have : Fact (∀ r : LG, r ^ 2 ≠ δG + 0 * r) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.quadric_radicand_not_sq bG hbG0⟩
  let hFQG : Field QG := inferInstance
  have hgen : IntermediateField.adjoin G (Set.range t ∪ {z}) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    set S := IntermediateField.adjoin G (Set.range t ∪ {z})
    have hR (r : RG) : φ₀ r ∈ S := by
      induction r using MvPolynomial.induction_on with
      | C c =>
        have hc' : φ₀ (MvPolynomial.C c) = algebraMap G QG c := φ₀.commutes c
        rw [hc']
        exact S.algebraMap_mem c
      | add p q hp hq => simpa using S.add_mem hp hq
      | mul_X p i hp =>
        simpa using S.mul_mem hp (IntermediateField.subset_adjoin G _ (Or.inl ⟨i, rfl⟩))
    have hL (l : LG) : algebraMap LG QG l ∈ S := by
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := RG) l
      rw [map_div₀]
      exact S.div_mem (hR p) (hR q)
    have hz' : z ∈ S := IntermediateField.subset_adjoin G _ (Or.inr rfl)
    rw [hdecomp x]
    exact S.add_mem (hL _) (S.mul_mem (hL _) hz')
  obtain ⟨c₀, u₀, T₀, hc₀, hu₀, hT₀⟩ := KaplanskyNinePfisterIsotropic.pfister_neighbor_of_isotropic_chart_inf
    (fun i => algebraMap K G (a i)) b' hb' hiso' t z ht hz hgen
    ⟨qmap c, fun j => qmap (u j), T', (map_ne_zero_iff _ qmap_inj).mpr hc,
      fun j => (map_ne_zero_iff _ qmap_inj).mpr (hu j), hT'⟩
  exact hnpG c₀ hc₀ u₀ hu₀ T₀ hT₀

end KaplanskyNinePfisterTransfer

end KaplanskyNineR1H2R3H2R1

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H2_R1

/-- The parent statement of the copied reduction, proved from `H1`, `H2`, `H3`. -/
theorem chart_npn : H1 → H2 → H3 →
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
      ∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q)),
          ¬ ∀ x : Fin 9 → Q,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2 := by
  intro hH1 hH2 hH3
  intro K _ _ a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  -- Step 1: pass to `E = FractionRing (MvPolynomial (Fin 9) K)`, where `a_E` stays essential (`hH1`)
  -- and `b_E` splits off an anisotropic 9-form `w` not similar to `a_E` modulo `I^4` (`hH2`).
  let E := FractionRing (MvPolynomial (Fin 9) K)
  have : NeZero (2 : E) := ⟨by
    have h2 : (2 : E) = algebraMap K E 2 := (map_ofNat (algebraMap K E) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (NeZero.ne (2 : K))⟩
  obtain ⟨haE_aniso, haE_npn, haE_cl⟩ := hH1 K a ha_ne ha_aniso ha_npn ha_cl
  obtain ⟨c, w, T, hw_ne, hw_aniso, hT, hw_notI4⟩ := hH2 K a ha_ne ha_aniso ha_cl b hb_aniso
  have haE_ne : ∀ i : Fin 9, algebraMap K E (a i) ≠ 0 :=
    fun i => (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (ha_ne i)
  -- Step 2: by `hH3`, `a_E` is not a Pfister neighbor over the quadric function field `Qw` of `w`.
  let Rw := MvPolynomial (Fin 7) E
  let Lw := FractionRing Rw
  let δw : Lw := - (algebraMap E Lw (w 7))⁻¹ *
    (algebraMap E Lw (w 8) +
      ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
        (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
  let Qw := QuadraticAlgebra Lw δw 0
  have hnpQw := hH3 E (fun i => algebraMap K E (a i)) haE_ne haE_aniso haE_npn haE_cl w hw_ne
    hw_aniso hw_notI4
  -- Step 3: `Qw` is an infinite field extending `K`.
  have _ : Fact (∀ r : Lw, r ^ 2 ≠ δw + 0 * r) := ⟨not_isSquare_radicand_nine w hw_ne hw_aniso⟩
  let _ : Algebra K Qw := ((algebraMap E Qw).comp (algebraMap K E)).toAlgebra
  have hKQw : ∀ x : K, algebraMap K Qw x = algebraMap E Qw (algebraMap K E x) := fun _ => rfl
  have : Infinite E := Infinite.of_injective (algebraMap (MvPolynomial (Fin 9) K) E)
    (IsFractionRing.injective _ _)
  have : Infinite Qw := Infinite.of_injective (algebraMap E Qw) (algebraMap E Qw).injective
  have hnpQw' : ∀ c : Qw, c ≠ 0 → ∀ u : Fin 4 → Qw, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → Qw) →ₗ[Qw] ((Fin 4 → Bool) → Qw),
        ¬ ∀ x : Fin 9 → Qw, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap K Qw (a i) * x i ^ 2 := hnpQw
  -- Step 4: `w`, hence `b`, is isotropic over `Qw`.
  obtain ⟨v, hv_ne, hv_sum⟩ := quadric_nine_isotropic w hw_ne
  have hb_iso_Qw : ∃ y : Fin 10 → Qw, y ≠ 0 ∧ (∑ j, algebraMap K Qw (b j) * y j ^ 2) = 0 :=
    isotropic_of_hyperplane_isometry hKQw b c w T hT v hv_ne hv_sum
  have hb_ne : ∀ j : Fin 10, b j ≠ 0 :=
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.anisotropic_ten_coeff_ne_zero
      b hb_aniso
  -- Step 5: descend a Pfister-neighbor representation from the chart of `b` to `Qw`.
  exact KaplanskyNineR1H2R3H2R1.KaplanskyNinePfisterTransfer.noPfisterNeighbor_chart_of_isotropic_extension
    a b hb_ne hnpQw' hb_iso_Qw


theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.H2 := by
  intro hH1 hH2 hH3
  intro K _ _ a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  intro R L δ Q c hc u hu M hM
  classical
  have hb_ne : ∀ j : Fin 10, b j ≠ 0 := OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.anisotropic_ten_coeff_ne_zero b hb_aniso
  have hnp : ∀ c : Q, c ≠ 0 → ∀ u : Fin 4 → Q, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q),
        ¬ ∀ x : Fin 9 → Q, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap K Q (a i) * x i ^ 2 :=
    chart_npn hH1 hH2 hH3 K a ha_ne ha_aniso ha_npn ha_cl b hb_aniso
  have : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.quadric_radicand_not_sq b hb_ne⟩
  let hFQ : Field Q := inferInstance
  let T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q) :=
    { toFun := fun x s => ∑ j, M s j * x j
      map_add' := fun x y => by
        funext s
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  apply hnp c hc u hu T
  intro x
  exact OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3.form_of_gram (fun i => algebraMap K Q (a i))
    (fun s : Fin 4 → Bool => ∏ l : Fin 4, if s l then u l else 1) c M hM x

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3_H2_R1
