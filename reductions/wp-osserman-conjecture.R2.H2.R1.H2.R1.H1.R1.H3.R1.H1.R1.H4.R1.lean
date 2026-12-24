import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-
Dimension 8, at least four distinct tangent eigenvalues: some simple eigenvalue has a quadratic
eigenprojection (Nikolayevsky 2004).

Proved here:
* Cassels: a sum of seven squares of variables is not a sum of four squares of rational functions.
  So, if a sum of at most four squares of real polynomials in eight variables is divisible by the
  squared norm N, then each of the polynomials is divisible by N;
* every polynomial q of the Jacobi operator that has a root is a homogeneous polynomial matrix of
  degree 2 deg q on the unit sphere, so a combination of the eigenprojections with weights q(t)
  gives sums of squares divisible by N when deg q is less than the top degree D of the eigenvector
  fields;
* a choice of q that is nonnegative on the top-degree eigenvalues and leaves at most four squares.
  This excludes the top degree D at least 3 in all the cases except one;
* a linear eigenvector field gives the algebraic curvature tensor.

Remaining hypotheses:
* H1: a simple eigenprojection is the square of an odd polynomial field.
* H2: a double eigenprojection is the sum of the squares of two odd polynomial fields.
* H3: the exceptional case, seven simple eigenvalues with cubic eigenvector fields.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1

open scoped BigOperators

/-- A simple tangent eigenvalue whose eigenprojection is given on the unit sphere by a homogeneous
polynomial matrix: the eigenprojection is the square of an odd polynomial vector field. -/
def H1 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) (d : ℕ)
    (w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ)),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ l i, (w l i).IsHomogeneous (2 * d)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      let J := Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 1 ∧ J * W = t • W ∧
        ∀ v : Fin 8 → ℝ, ∑ i, u i * v i = 0 → J.mulVec v = t • v → W.mulVec v = v) →
    ∃ (s : ℕ) (P : Fin 8 → MvPolynomial (Fin 8) ℝ), Odd s ∧ (∀ i, (P i).IsHomogeneous s) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i))

/-- A rank-two tangent projection field on the unit sphere that is given by a homogeneous polynomial
matrix is the sum of the squares of two odd polynomial vector fields of the same degree. -/
def H2 : Prop :=
  ∀ (d : ℕ) (w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ)),
    (∀ l i, (w l i).IsHomogeneous (2 * d)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2) →
    ∃ (s : ℕ) (P Q : Fin 8 → MvPolynomial (Fin 8) ℝ), Odd s ∧ (∀ i, (P i).IsHomogeneous s) ∧
      (∀ i, (Q i).IsHomogeneous s) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i)) +
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (Q i)) (fun i => MvPolynomial.eval u (Q i))

/-- Seven simple tangent eigenvalues with cubic orthonormal eigenvector fields: one of the cubic
fields is divisible by the squared norm, that is, it is linear on the unit sphere. -/
def H3 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (t : Fin 7 → ℝ)
    (P : Fin 7 → Fin 8 → MvPolynomial (Fin 8) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    Function.Injective t →
    (∀ a i, (P a i).IsHomogeneous 3) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ a b, ∑ i, MvPolynomial.eval u (P a i) * MvPolynomial.eval u (P b i) = if a = b then 1 else 0) ∧
      (∀ a, ∑ i, u i * MvPolynomial.eval u (P a i) = 0) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        ∑ a, t a • Matrix.vecMulVec (fun i => MvPolynomial.eval u (P a i))
          (fun i => MvPolynomial.eval u (P a i))) →
    ∃ a, ∀ i, (∑ j, MvPolynomial.X j * MvPolynomial.X j) ∣ P a i

section Four

open Polynomial Finset

/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `FractionRing (MvPolynomial (Fin k) ℝ)` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → FractionRing (MvPolynomial (Fin k) ℝ))
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ))
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ)) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ)) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ)) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ)) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ)) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁

/-- Variable-adjunction step: if `c` is not a sum of `m` squares in an anisotropic field `K`
of characteristic zero, then `C c + X^2` is not a sum of `m + 1` squares in `K[X]`. -/
lemma not_sum_sq_poly_add_X_sq {K : Type*} [Field K] [CharZero K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} {c : K} (hc : ¬ ∃ f : Fin m → K, c = ∑ i, f i * f i) :
    ¬ ∃ p : Fin (m + 1) → K[X], Polynomial.C c + Polynomial.X ^ 2 = ∑ i, p i ^ 2 := by
  rintro ⟨p, hp⟩
  have hne : ∃ i, p i ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : (∑ i, p i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
    rw [hsum0] at hp
    have hcoeff2 := congr_arg (fun r : K[X] => r.coeff 2) hp
    simp [Polynomial.coeff_X_pow] at hcoeff2
  obtain ⟨_, hdeg⟩ := sum_sq_ne_zero_and_natDegree haniso p hne
  have hdeg_lhs : (Polynomial.C c + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
    have hCdeg : (Polynomial.C c : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
      simp [Polynomial.natDegree_C]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg,
      Polynomial.natDegree_X_pow]
  rw [← hp, hdeg_lhs] at hdeg
  have hdeg_le : ∀ i, (p i).natDegree ≤ 1 := fun i => by
    have hi : (p i).natDegree ≤ Finset.univ.sup (fun j => (p j).natDegree) :=
      Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
    omega
  have hp0_lin : p 0 = Polynomial.C ((p 0).coeff 1) * Polynomial.X +
      Polynomial.C ((p 0).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_le 0; omega)]
      simp
  set a : K := (p 0).coeff 1
  set b : K := (p 0).coeff 0
  have heval0 : ∃ t : K, ((p 0).eval t) ^ 2 = t ^ 2 := by
    by_cases ha : a = 1
    · refine ⟨-b / 2, ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, ha]
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    · refine ⟨b / (1 - a), ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1a : (1 - a : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      field_simp [h1a]
      ring
  obtain ⟨t, ht⟩ := heval0
  have hev : c + t ^ 2 = ((p 0).eval t) ^ 2 + ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    have := congr_arg (Polynomial.eval t) hp
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at this
    rw [Fin.sum_univ_succ] at this
    exact this
  rw [ht] at hev
  apply hc
  refine ⟨fun i => (p i.succ).eval t, ?_⟩
  have hcancel : c = ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    linear_combination hev
  simpa [sq] using hcancel


/-- The sum of k squares of variables is not a sum of fewer squares of rational functions. -/
theorem few : ∀ k m : ℕ, m < k → ¬ ∃ f : Fin m → FractionRing (MvPolynomial (Fin k) ℝ),
      algebraMap (MvPolynomial (Fin k) ℝ) (FractionRing (MvPolynomial (Fin k) ℝ))
        (∑ i, MvPolynomial.X i * MvPolynomial.X i) = ∑ i, f i * f i
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | k + 1, 0, _ => by
    rintro ⟨f, hf⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
    have h0 := IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ)
      (FractionRing (MvPolynomial (Fin (k + 1)) ℝ)) (hf.trans (map_zero _).symm)
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) h0
    simp at h1
    exact absurd h1 (by positivity)
  | k + 1, m + 1, hmk => by
    rintro hsum
    have ih := few k m (by omega)
    set K := FractionRing (MvPolynomial (Fin k) ℝ)
    set ιK : MvPolynomial (Fin k) ℝ →+* K :=
      algebraMap (MvPolynomial (Fin k) ℝ) K
    set ιKX : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
    let e := MvPolynomial.finSuccEquiv ℝ k
    let φPoly : MvPolynomial (Fin (k + 1)) ℝ →+* K[X] :=
      (Polynomial.mapRingHom ιK).comp e.toAlgHom.toRingHom
    have hφPoly_inj : Function.Injective φPoly := by
      have hιK_inj : Function.Injective ιK :=
        IsFractionRing.injective (MvPolynomial (Fin k) ℝ) K
      exact (Polynomial.map_injective ιK hιK_inj).comp e.injective
    let φ : MvPolynomial (Fin (k + 1)) ℝ →+* FractionRing K[X] := ιKX.comp φPoly
    have hφ_inj : Function.Injective φ :=
      (IsFractionRing.injective K[X] (FractionRing K[X])).comp hφPoly_inj
    let Φ : FractionRing (MvPolynomial (Fin (k + 1)) ℝ) →+* FractionRing K[X] :=
      IsFractionRing.lift hφ_inj
    set c : K := ιK (∑ i : Fin k, MvPolynomial.X i * MvPolynomial.X i)
    have himg : φPoly (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i) =
        Polynomial.C c + Polynomial.X ^ 2 := by
      have hX0 : φPoly (MvPolynomial.X 0) = Polynomial.X := by
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_zero]
      have hXs : ∀ i : Fin k, φPoly (MvPolynomial.X i.succ) = Polynomial.C (ιK (MvPolynomial.X i)) := by
        intro i
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_succ]
      rw [Fin.sum_univ_succ, map_add, map_mul, hX0, map_sum]
      have hsum_eq : ∑ i : Fin k, φPoly (MvPolynomial.X i.succ * MvPolynomial.X i.succ) =
          Polynomial.C (ιK (∑ i : Fin k, MvPolynomial.X i * MvPolynomial.X i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hXs i, ← map_mul, ← map_mul]
      rw [hsum_eq]
      simp only [c]
      ring
    obtain ⟨g, hg⟩ := hsum
    have hΦg : ιKX (Polynomial.C c + Polynomial.X ^ 2) = ∑ i : Fin (m + 1), (Φ (g i)) ^ 2 := by
      have := congr_arg Φ hg
      rw [IsFractionRing.lift_algebraMap] at this
      have t : φ (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i) =
          ιKX (φPoly (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)) := rfl
      rw [t, himg, map_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, sq]
    obtain ⟨q, p, hq, hspec⟩ := clear_denom (fun i => Φ (g i))
    have hpoly_eq : (Polynomial.C c + Polynomial.X ^ 2) * q ^ 2 = ∑ i : Fin (m + 1), p i ^ 2 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      rw [map_mul, map_pow, map_sum, hΦg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_comm, mul_pow]
    have hpoly_sum := cassels_lemma (anisotropic_mvRatFunc k)
      (Polynomial.C c + Polynomial.X ^ 2) q.natDegree q p hq le_rfl hpoly_eq
    exact not_sum_sq_poly_add_X_sq (anisotropic_mvRatFunc k) ih hpoly_sum

/-- Polynomial form for seven variables and three or four squares. -/
lemma few7 {h : MvPolynomial (Fin 7) ℝ} (hh : h ≠ 0) (q : Fin 4 → MvPolynomial (Fin 7) ℝ) :
    h ^ 2 * (∑ i, MvPolynomial.X i * MvPolynomial.X i) ≠ ∑ i, q i ^ 2 := by
  intro he
  set ι := algebraMap (MvPolynomial (Fin 7) ℝ) (FractionRing (MvPolynomial (Fin 7) ℝ)) with hι
  have h0 : ι h ≠ 0 := fun h1 => hh (IsFractionRing.injective (MvPolynomial (Fin 7) ℝ)
    (FractionRing (MvPolynomial (Fin 7) ℝ)) (h1.trans (map_zero _).symm))
  refine few 7 4 (by norm_num) ⟨fun i => (ι h)⁻¹ * ι (q i), ?_⟩
  have h2 := congrArg ι he
  rw [map_mul, map_pow, map_sum (g := ι) (f := fun i => q i ^ 2)] at h2
  have h3 : ∑ i, (ι h)⁻¹ * ι (q i) * ((ι h)⁻¹ * ι (q i)) = ((ι h)⁻¹) ^ 2 * ∑ i, ι (q i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow]; ring
  rw [h3, ← hι, ← h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]

end Four

section Four1
open Polynomial Finset
/-- The squared norm as a polynomial in the first variable. -/
lemma fsN (d : MvPolynomial (Fin 7) ℝ) (hd : d = ∑ i, MvPolynomial.X i * MvPolynomial.X i) :
    MvPolynomial.finSuccEquiv ℝ 7 (∑ i, MvPolynomial.X i * MvPolynomial.X i) =
      Polynomial.X ^ 2 + Polynomial.C d := by
  rw [Fin.sum_univ_succ, map_add, map_mul, MvPolynomial.finSuccEquiv_X_zero, map_sum, hd, map_sum, sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.finSuccEquiv_X_succ, map_mul]

/-- Four real polynomials in eight variables: if the sum of the squares is divisible by the squared
norm, then each of them is. -/
lemma four4 (p : Fin 4 → MvPolynomial (Fin 8) ℝ)
    (h : (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ ∑ i, p i ^ 2) (i : Fin 4) :
    (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ p i := by
  obtain ⟨e, he⟩ : ∃ e, e = MvPolynomial.finSuccEquiv ℝ 7 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial (Fin 7) ℝ, d = ∑ i, MvPolynomial.X i * MvPolynomial.X i :=
    ⟨_, rfl⟩
  have hN := fsN d hd
  rw [← he] at hN
  have hm : (Polynomial.X ^ 2 + Polynomial.C d).Monic := by monicity!
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C d).natDegree = 2 := by compute_degree!
  have hrep : ∀ j, ∃ (a b : MvPolynomial (Fin 7) ℝ) (g : Polynomial (MvPolynomial (Fin 7) ℝ)),
      e (p j) = Polynomial.C a + Polynomial.C b * Polynomial.X + (Polynomial.X ^ 2 + Polynomial.C d) * g := by
    intro j
    have h1 := Polynomial.modByMonic_add_div (e (p j)) (Polynomial.X ^ 2 + Polynomial.C d)
    have h2 : (e (p j) %ₘ (Polynomial.X ^ 2 + Polynomial.C d)).natDegree < 2 := by
      have := Polynomial.natDegree_modByMonic_lt (e (p j)) hm (by
        intro h1
        rw [h1] at hdeg
        simp at hdeg)
      rwa [hdeg] at this
    refine ⟨(e (p j) %ₘ (Polynomial.X ^ 2 + Polynomial.C d)).coeff 0,
      (e (p j) %ₘ (Polynomial.X ^ 2 + Polynomial.C d)).coeff 1, e (p j) /ₘ (Polynomial.X ^ 2 + Polynomial.C d), ?_⟩
    conv_lhs => rw [← h1]
    congr 1
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : (e (p j) %ₘ
      (Polynomial.X ^ 2 + Polynomial.C d)).natDegree ≤ 1)]
    simp [add_comm]
  choose a b g hg using hrep
  have hdvd : (Polynomial.X ^ 2 + Polynomial.C d) ∣
      Polynomial.C (∑ j, a j ^ 2 - d * ∑ j, b j ^ 2) + Polynomial.C (2 * ∑ j, a j * b j) * Polynomial.X := by
    have h1 := map_dvd e h
    rw [hN, map_sum] at h1
    have h2 : ∑ j, e (p j ^ 2) = Polynomial.C (∑ j, a j ^ 2 - d * ∑ j, b j ^ 2) +
        Polynomial.C (2 * ∑ j, a j * b j) * Polynomial.X + (Polynomial.X ^ 2 + Polynomial.C d) *
        (∑ j, (Polynomial.C (b j) ^ 2 + 2 * (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) * g j +
          (Polynomial.X ^ 2 + Polynomial.C d) * g j ^ 2)) := by
      simp only [map_pow, hg, Fin.sum_univ_four, map_sub, map_mul, map_add, map_ofNat]
      ring
    rw [h2] at h1
    exact (dvd_add_left (dvd_mul_right _ _)).1 h1
  have hz : Polynomial.C (∑ j, a j ^ 2 - d * ∑ j, b j ^ 2) +
      Polynomial.C (2 * ∑ j, a j * b j) * Polynomial.X = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd ?_
    rw [hdeg]
    refine lt_of_le_of_lt ?_ (by norm_num : 1 < 2)
    compute_degree
  have z0 := congrArg (fun r => Polynomial.coeff r 0) hz
  have z1 := congrArg (fun r => Polynomial.coeff r 1) hz
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero,
    Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_zero] at z0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_zero, Polynomial.coeff_C_succ, zero_add] at z1
  have z1' : ∑ j, a j * b j = 0 := by
    rcases mul_eq_zero.1 z1 with h | h
    · exact absurd h (by norm_num)
    · exact h
  have hB : ∑ j, b j ^ 2 = 0 := by
    by_contra hB
    refine few7 hB ![a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3,
      a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2, a 0 * b 2 - a 2 * b 0 + a 3 * b 1 - a 1 * b 3,
      a 0 * b 3 - a 3 * b 0 + a 1 * b 2 - a 2 * b 1] ?_
    rw [← hd]
    simp only [Fin.sum_univ_four] at z0 ⊢
    simp only [Matrix.cons_val]
    linear_combination -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) * z0
  have hA : ∑ j, a j ^ 2 = 0 := by rw [hB] at z0; simpa using z0
  have ha := anisotropic_mvPoly 7 a hA i
  have hb := anisotropic_mvPoly 7 b hB i
  have h5 := hg i
  rw [ha, hb] at h5
  refine (map_dvd_iff e).1 ?_
  rw [hN, h5]
  exact ⟨g i, by simp⟩

/-- The same for a finite family of at most four polynomials. -/
lemma four {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.card ≤ 4) (p : ι → MvPolynomial (Fin 8) ℝ)
    (h : (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ ∑ i ∈ S, p i ^ 2) {i : ι} (hi : i ∈ S) :
    (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ p i := by
  let f : Fin 4 → MvPolynomial (Fin 8) ℝ := fun j =>
    if hj : j.1 < S.card then p (S.equivFin.symm ⟨j.1, hj⟩) else 0
  have hf : ∑ j, f j ^ 2 = ∑ i ∈ S, p i ^ 2 := by
    rw [← Finset.sum_coe_sort S, ← S.equivFin.symm.sum_comp]
    have h1 := Fin.sum_univ_eq_sum_range (fun j => if hj : j < S.card then
      p (S.equivFin.symm ⟨j, hj⟩) ^ 2 else 0) 4
    have h2 := Fin.sum_univ_eq_sum_range (fun j => if hj : j < S.card then
      p (S.equivFin.symm ⟨j, hj⟩) ^ 2 else 0) S.card
    have h3 : ∑ j : Fin 4, f j ^ 2 = ∑ j ∈ Finset.range 4, (if hj : j < S.card then
      p (S.equivFin.symm ⟨j, hj⟩) ^ 2 else 0) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f]
      split_ifs <;> simp
    rw [h3, ← Finset.sum_subset (Finset.range_subset_range.2 hS), ← h2]
    · exact Finset.sum_congr rfl fun j _ => by simp
    · intro j _ hj
      rw [dif_neg (by simpa using hj)]
  have h1 := four4 f (hf ▸ h) ⟨(S.equivFin ⟨i, hi⟩).1, lt_of_lt_of_le (S.equivFin ⟨i, hi⟩).2 hS⟩
  simpa [f] using h1

end Four1

section Tools
open MvPolynomial

lemma eval_scale {P : MvPolynomial (Fin 8) ℝ} {n : ℕ} (h : P.IsHomogeneous n) (t : ℝ)
    (x : Fin 8 → ℝ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma sph {x : Fin 8 → ℝ} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ u : Fin 8 → ℝ,
    ∑ i, u i * u i = 1 ∧ x = fun i => r * u i := by
  have hp : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hr := Real.sqrt_pos.2 hp
  refine ⟨_, hr, fun i => (√(∑ i, x i * x i))⁻¹ * x i, ?_, ?_⟩
  · have : ∀ i, (√(∑ i, x i * x i))⁻¹ * x i * ((√(∑ i, x i * x i))⁻¹ * x i) =
        (√(∑ i, x i * x i) * √(∑ i, x i * x i))⁻¹ * (x i * x i) := fun i => by
      rw [mul_inv]; ring
    simp only [this, ← Finset.mul_sum, Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  · funext i
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- Two homogeneous polynomials of the same degree that agree on the unit sphere are equal. -/
lemma hom_ext {f g : MvPolynomial (Fin 8) ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) :
    f = g := by
  have h1 : X 0 * f = X 0 * g := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨r, -, u, hu, rfl⟩ := sph hx
      rw [eval_scale hf, eval_scale hg, h u hu]
  exact mul_left_cancel₀ (X_ne_zero 0) h1

lemma N_hom : (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => (isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ j)

lemma N_eval (u : Fin 8 → ℝ) : eval u (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) = ∑ i, u i * u i := by
  simp

/-- The quotient of a homogeneous polynomial by the squared norm is homogeneous. -/
lemma div_hom {s : ℕ} {P : MvPolynomial (Fin 8) ℝ} (hP : P.IsHomogeneous (s + 2))
    (h : (∑ i, X i * X i) ∣ P) :
    ∃ P' : MvPolynomial (Fin 8) ℝ, P'.IsHomogeneous s ∧ P = (∑ i, X i * X i) * P' := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨homogeneousComponent s Q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h1 : homogeneousComponent (s + 2) P = P := by
    rw [homogeneousComponent_of_mem hP, if_pos rfl]
  have h2 : Q = ∑ k ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent k Q :=
    (sum_homogeneousComponent Q).symm
  have h3 : homogeneousComponent (s + 2) ((∑ i, X i * X i) * Q) =
      ∑ k ∈ Finset.range (Q.totalDegree + 1), if k = s then (∑ i, X i * X i) * homogeneousComponent k Q
        else 0 := by
    conv_lhs => rw [h2, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [homogeneousComponent_of_mem (N_hom.mul (homogeneousComponent_isHomogeneous k Q))]
    by_cases hk : k = s
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
  rw [← h1, hQ, h3, Finset.sum_ite_eq']
  split_ifs with h4
  · rfl
  · rw [homogeneousComponent_eq_zero s Q (by simpa using h4), mul_zero]

variable {σ : Finset ℝ} {E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
  {A : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ} {a : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ)}

/-- Products of shifted Jacobi operators as homogeneous polynomial matrices. -/
lemma shifted (ha : ∀ l i, (a l i).IsHomogeneous 2) (hA : ∀ u, A u = Matrix.of fun l i => eval u (a l i))
    (hu0 : ∀ u, (A u).mulVec u = 0)
    (hE : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (∀ t ∈ σ, A u * E t u = t • E t u) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) (l : List ℝ) :
    ∃ w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ), (∀ p i, (w p i).IsHomogeneous (2 * l.length)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun p i => eval u (w p i)) =
        ∑ t ∈ σ, (l.map fun s => t - s).prod • E t u +
          (l.map fun s => 0 - s).prod • Matrix.vecMulVec u u := by
  induction l with
  | nil =>
    refine ⟨fun p i => if p = i then 1 else 0, fun p i => ?_, fun u hu => ?_⟩
    · dsimp only
      split_ifs
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
    · simp only [List.map_nil, List.prod_nil, one_smul, (hE u hu).2, sub_add_cancel]
      ext p i
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs <;> simp
  | cons s l ih =>
    obtain ⟨w, hw, hwE⟩ := ih
    refine ⟨fun p i => ∑ r, a p r * w r i - C s * (∑ i, X i * X i) * w p i, fun p i => ?_, fun u hu => ?_⟩
    · have e : 2 * (s :: l).length = 2 + 2 * l.length := by simp; ring
      rw [e]
      refine IsHomogeneous.sub (IsHomogeneous.sum _ _ _ fun r _ => (ha p r).mul (hw r i)) ?_
      exact (N_hom.C_mul s).mul (hw p i)
    · have h1 : (Matrix.of fun p i => eval u (∑ r, a p r * w r i - C s * (∑ i, X i * X i) * w p i)) =
          A u * (Matrix.of fun p i => eval u (w p i)) - s • (Matrix.of fun p i => eval u (w p i)) := by
        ext p i
        simp only [Matrix.of_apply, map_sub, map_mul, N_eval, hu, eval_C, mul_one, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hA]
        rw [map_sum]
        simp only [map_mul]
      have h2 : A u * Matrix.vecMulVec u u = 0 := by
        rw [Matrix.mul_vecMulVec, hu0]
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [h1, hwE u hu, Matrix.mul_add, Matrix.mul_smul, h2, smul_zero, add_zero, Finset.mul_sum, smul_add,
        Finset.smul_sum, ← sub_sub, ← Finset.sum_sub_distrib, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Matrix.mul_smul, (hE u hu).1 t ht, List.map_cons, List.prod_cons]
        module
      · rw [List.map_cons, List.prod_cons]
        module

/-- Combinations of the eigenprojections as homogeneous polynomial matrices. -/
lemma specpoly (ha : ∀ l i, (a l i).IsHomogeneous 2) (hA : ∀ u, A u = Matrix.of fun l i => eval u (a l i))
    (hu0 : ∀ u, (A u).mulVec u = 0)
    (hE : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (∀ t ∈ σ, A u * E t u = t • E t u) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) (l : List ℝ) (hl : l ≠ []) :
    ∃ w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ), (∀ p i, (w p i).IsHomogeneous (2 * l.length)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun p i => eval u (w p i)) =
        ∑ t ∈ σ, (l.map fun s => t - s).prod • E t u := by
  obtain ⟨w, hw, hwE⟩ := shifted ha hA hu0 hE l
  refine ⟨fun p i => w p i - C (l.map fun s => 0 - s).prod * ((∑ i, X i * X i) ^ (l.length - 1) *
    (X p * X i)), fun p i => ?_, fun u hu => ?_⟩
  · refine (hw p i).sub (IsHomogeneous.C_mul ?_ _)
    have h1 := (N_hom.pow (l.length - 1)).mul ((isHomogeneous_X ℝ p).mul (isHomogeneous_X ℝ i))
    have h2 := List.length_pos_iff.2 hl
    rwa [show 2 * (l.length - 1) + (1 + 1) = 2 * l.length by omega] at h1
  · ext p i
    have h1 := congrFun (congrFun (hwE u hu) p) i
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at h1 ⊢
    simp only [map_sub, map_mul, map_pow, N_eval, hu, one_pow, eval_C, eval_X, one_mul, h1]
    ring

end Tools

section Comb

lemma adj (T : Finset ℝ) {b : ℝ} (h : (T.erase b).Nonempty) :
    ∃ c ∈ T, c ≠ b ∧ ∀ t ∈ T, 0 ≤ (t - b) * (t - c) := by
  by_cases h1 : (T.filter fun t => b < t).Nonempty
  · refine ⟨(T.filter fun t => b < t).min' h1, ?_, ?_, fun t ht => ?_⟩
    · exact (Finset.mem_filter.1 (Finset.min'_mem _ h1)).1
    · exact (Finset.mem_filter.1 (Finset.min'_mem _ h1)).2.ne'
    · have h2 := (Finset.mem_filter.1 (Finset.min'_mem _ h1)).2
      rcases le_or_gt t b with h3 | h3
      · nlinarith
      · have h4 := Finset.min'_le _ t (Finset.mem_filter.2 ⟨ht, h3⟩)
        nlinarith
  · have h5 : ∀ t ∈ T, t ≤ b := fun t ht => by
      by_contra h6
      exact h1 ⟨t, Finset.mem_filter.2 ⟨ht, not_le.1 h6⟩⟩
    refine ⟨(T.erase b).max' h, ?_, ?_, fun t ht => ?_⟩
    · exact (Finset.mem_erase.1 (Finset.max'_mem _ h)).2
    · exact (Finset.mem_erase.1 (Finset.max'_mem _ h)).1
    · by_cases h3 : t = b
      · rw [h3, sub_self, zero_mul]
      · have h4 := Finset.le_max' _ t (Finset.mem_erase.2 ⟨h3, ht⟩)
        nlinarith [h5 t ht]

/-- A quadratic factor that is nonnegative on T and leaves total multiplicity at most four. -/
lemma kill (T : Finset ℝ) (m : ℝ → ℕ) (h1 : ∀ t ∈ T, 1 ≤ m t) (h2 : ∀ t ∈ T, m t ≤ 2)
    (h7 : ∑ t ∈ T, m t ≤ 7) (hne : T.Nonempty) (hc : T.card ≤ 6) :
    ∃ x y : ℝ, (∀ t ∈ T, 0 ≤ (t - x) * (t - y)) ∧ (∃ t ∈ T, (t - x) * (t - y) ≠ 0) ∧
      ∑ t ∈ T with (t - x) * (t - y) ≠ 0, m t ≤ 4 := by
  by_cases h4 : ∑ t ∈ T, m t ≤ 4
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset T
    refine ⟨x, x, fun t _ => mul_self_nonneg _, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hne
      exact ⟨t, ht, mul_self_ne_zero.2 (sub_ne_zero.2 fun h => hx (h ▸ ht))⟩
    · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h4
  push Not at h4
  have hc3 : 3 ≤ T.card := by
    have : ∑ t ∈ T, m t ≤ ∑ t ∈ T, 2 := Finset.sum_le_sum h2
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  -- the chosen point
  obtain ⟨b, hb, hbm⟩ : ∃ b ∈ T, ∑ t ∈ T, m t ≤ 5 + m b := by
    by_cases hd : ∃ b ∈ T, m b = 2
    · obtain ⟨b, hb, hb2⟩ := hd
      exact ⟨b, hb, by omega⟩
    · push Not at hd
      have : ∑ t ∈ T, m t = T.card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun t ht => by have := h1 t ht; have := h2 t ht; have := hd t ht; omega
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, hb, by have := h1 b hb; omega⟩
  obtain ⟨c, hcT, hcb, hpos⟩ := adj T (b := b) (by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb]; omega)
  have hsub : (T.filter fun t => (t - b) * (t - c) ≠ 0) = (T.erase b).erase c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    tauto
  refine ⟨b, c, hpos, ?_, ?_⟩
  · have : ((T.erase b).erase c).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hcb, hcT⟩),
        Finset.card_erase_of_mem hb]; omega
    obtain ⟨t, ht⟩ := this
    rw [← hsub, Finset.mem_filter] at ht
    exact ⟨t, ht⟩
  · rw [hsub]
    have e1 := Finset.add_sum_erase T m hb
    have e2 := Finset.add_sum_erase (T.erase b) m (Finset.mem_erase.2 ⟨hcb, hcT⟩)
    have := h1 c hcT
    omega

end Comb

section Glue
open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
  (cliffTensor_skew1 cliffTensor_bianchi cliffTensor_jacobi)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
  (jac_self jac_symm)
open MvPolynomial (eval X C)

/-- A matrix whose linear vector field is orthogonal to every unit vector is skew-symmetric. -/
lemma skew_of_unit_orth {A : Matrix (Fin 8) (Fin 8) ℝ}
    (hA : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → ∑ i, u i * A.mulVec u i = 0) :
    A.transpose = -A := by
  have hall : ∀ x : Fin 8 → ℝ, ∑ i, x i * A.mulVec x i = 0 := by
    intro x
    by_cases h0 : ∑ i, x i * x i = 0
    · have hx0 : ∀ i, x i = 0 := fun i =>
        mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun j _ => mul_self_nonneg (x j)).1 h0 i (Finset.mem_univ i))
      have hxeq : x = 0 := funext hx0
      subst hxeq
      simp
    · have hpos : 0 < ∑ i, x i * x i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm h0)
      set q := ∑ i, x i * x i with hq
      set r := (Real.sqrt q)⁻¹ with hr
      have hr0 : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      have hrsq : r * r = q⁻¹ := by
        rw [hr, ← mul_inv, Real.mul_self_sqrt hpos.le]
      have hu : ∑ i, (r • x) i * (r • x) i = 1 := by
        have : ∀ i, (r • x) i * (r • x) i = q⁻¹ * (x i * x i) := fun i => by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← hrsq]; ring
        simp only [this, ← Finset.mul_sum, ← hq]
        exact inv_mul_cancel₀ hpos.ne'
      have h1 := hA (r • x) hu
      have : ∀ i, (r • x) i * A.mulVec (r • x) i = q⁻¹ * (x i * A.mulVec x i) := fun i => by
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← hrsq]; ring
      simp only [this, ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hpos.ne')
  have hentry : ∀ a : Fin 8, A a a = 0 := by
    intro a
    let ea : Fin 8 → ℝ := Pi.single a 1
    have h := hall ea
    have hmv : A.mulVec ea = fun i => A i a := by
      funext i
      simp [ea]
    rw [hmv] at h
    simpa [ea, Pi.single_apply] using h
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij; linarith [hentry i]
  · let ei : Fin 8 → ℝ := Pi.single i 1
    let ej : Fin 8 → ℝ := Pi.single j 1
    have h := hall (ei + ej)
    have hmv : ∀ k, A.mulVec (ei + ej) k = A k i + A k j := by
      intro k
      rw [Matrix.mulVec_add]
      simp [ei, ej]
    simp only [hmv, Pi.add_apply] at h
    have hsum :
        (∑ k : Fin 8, (ei k + ej k) * (A k i + A k j)) =
          (A i i + A i j) + (A j i + A j j) := by
      simp only [ei, ej, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum, hentry i, hentry j] at h
    linarith

/-- Two linear vector fields whose rank-one squares add up to a tangent projection matrix on S^7
are realized as the Jacobi operator of an algebraic curvature tensor. -/
lemma curv_of_two_linear {A B : Matrix (Fin 8) (Fin 8) ℝ}
    {Q : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
    (hQ : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      Q u = Matrix.vecMulVec (A.mulVec u) (A.mulVec u) +
        Matrix.vecMulVec (B.mulVec u) (B.mulVec u))
    (hQu : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) :
    ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ((∀ i j k l, S i j k l = -S j i k l) ∧
        (∀ i j k l, S i j k l = -S i j l k) ∧
        (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = Q u := by
  have horth : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      ∑ i, u i * A.mulVec u i = 0 ∧ ∑ i, u i * B.mulVec u i = 0 := by
    intro u hu
    have h0 : ∑ i, u i * (Q u).mulVec u i = 0 := by simp [hQu u hu]
    rw [hQ u hu, Matrix.add_mulVec] at h0
    have hvm : ∀ v : Fin 8 → ℝ, ∀ i,
        (Matrix.vecMulVec v v).mulVec u i = (∑ j, v j * u j) * v i := by
      intro v i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      ring
    have hexp :
        ∑ i, u i * ((Matrix.vecMulVec (A.mulVec u) (A.mulVec u)).mulVec u +
          (Matrix.vecMulVec (B.mulVec u) (B.mulVec u)).mulVec u) i =
          (∑ i, u i * A.mulVec u i) ^ 2 + (∑ i, u i * B.mulVec u i) ^ 2 := by
      simp only [Pi.add_apply, hvm, mul_add, Finset.sum_add_distrib]
      have c1 : ∑ i, u i * ((∑ j, A.mulVec u j * u j) * A.mulVec u i) =
          (∑ i, u i * A.mulVec u i) ^ 2 := by
        have eq1 : ∑ j, A.mulVec u j * u j = ∑ j, u j * A.mulVec u j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [eq1]
        have eq2 : ∀ i, u i * ((∑ j, u j * A.mulVec u j) * A.mulVec u i) =
            (∑ j, u j * A.mulVec u j) * (u i * A.mulVec u i) := fun _ => by ring
        simp only [eq2, ← Finset.mul_sum, sq]
      have c2 : ∑ i, u i * ((∑ j, B.mulVec u j * u j) * B.mulVec u i) =
          (∑ i, u i * B.mulVec u i) ^ 2 := by
        have eq1 : ∑ j, B.mulVec u j * u j = ∑ j, u j * B.mulVec u j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [eq1]
        have eq2 : ∀ i, u i * ((∑ j, u j * B.mulVec u j) * B.mulVec u i) =
            (∑ j, u j * B.mulVec u j) * (u i * B.mulVec u i) := fun _ => by ring
        simp only [eq2, ← Finset.mul_sum, sq]
      rw [c1, c2]
    rw [hexp] at h0
    exact ⟨by nlinarith [sq_nonneg (∑ i, u i * A.mulVec u i),
      sq_nonneg (∑ i, u i * B.mulVec u i)],
      by nlinarith [sq_nonneg (∑ i, u i * A.mulVec u i),
      sq_nonneg (∑ i, u i * B.mulVec u i)]⟩
  have hAt : A.transpose = -A := skew_of_unit_orth fun u hu => (horth u hu).1
  have hBt : B.transpose = -B := skew_of_unit_orth fun u hu => (horth u hu).2
  let J : Fin 2 → Matrix (Fin 8) (Fin 8) ℝ := ![A, B]
  let c : Fin 2 → ℝ := fun _ => 1 / 3
  have hJt : ∀ s, (J s).transpose = -J s := by
    intro s; fin_cases s
    · exact hAt
    · exact hBt
  obtain ⟨CT, hCT⟩ : ∃ CT : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ∀ i j k l, CT i j k l =
      (0 : ℝ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s : Fin 2, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  refine ⟨CT, ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · exact cliffTensor_skew1 0 c J hCT hJt
  · intro i j k l
    have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
      have := congrFun (congrFun (hJt s) x) y
      simpa using this
    rw [hCT i j k l, hCT i j l k]
    simp only [zero_mul, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hs s l k]
    ring
  · exact cliffTensor_bianchi 0 c J hCT hJt
  · rw [hQ u hu]
    ext l i
    have hj := cliffTensor_jacobi 0 c J hCT hJt hu l i
    rw [Matrix.of_apply, hj]
    simp [J, c, Fin.sum_univ_two]


lemma deg_one {d : Fin 8 →₀ ℕ} (h : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
  rw [Finsupp.degree_eq_sum] at h
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at h
  have h1 := Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)
  have h2 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by
    have : d j + ∑ i ∈ Finset.univ.erase j, d i = 1 := h1.trans h
    omega
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same]
    have : d i + ∑ i ∈ Finset.univ.erase i, d i = 1 := h1.trans h
    omega
  · rw [Finsupp.single_eq_of_ne hij]
    exact Finset.sum_eq_zero_iff.1 h2 i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)

/-- A field of rank-one projections given by linear polynomials comes from a curvature tensor. -/
lemma one_lin {Q : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ} {P : Fin 8 → MvPolynomial (Fin 8) ℝ}
    (hP : ∀ i, (P i).IsHomogeneous 1)
    (hQ : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      Q u = Matrix.vecMulVec (fun i => eval u (P i)) (fun i => eval u (P i)))
    (hQu : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) :
    ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ((∀ i j k l, S i j k l = -S j i k l) ∧
        (∀ i j k l, S i j k l = -S i j l k) ∧
        (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = Q u := by
  have hl : ∀ i, ∃ c : Fin 8 → ℝ, ∀ u, eval u (P i) = ∑ j, c j * u j := by
    intro i
    refine ⟨fun j => (P i).coeff (Finsupp.single j 1), fun u => ?_⟩
    have h1 : P i = ∑ j, C ((P i).coeff (Finsupp.single j 1)) * X j := by
      ext d
      by_cases hd : ∃ j, d = Finsupp.single j 1
      · obtain ⟨j, rfl⟩ := hd
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
        · simp [MvPolynomial.coeff_X]
        · intro k _ hk
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero]
          intro h
          exact hk ((Finsupp.single_left_inj one_ne_zero).1 h)
        · simp
      · have hd1 : d.degree ≠ 1 := fun h => hd (deg_one h)
        rw [(hP i).coeff_eq_zero hd1, MvPolynomial.coeff_sum]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg, mul_zero]
        exact fun h => hd ⟨j, h.symm⟩
    conv_lhs => rw [h1]
    simp
  choose c hc using hl
  refine curv_of_two_linear (A := Matrix.of c) (B := 0) (fun u hu => ?_) hQu
  rw [hQ u hu]
  have : (Matrix.of c).mulVec u = fun i => eval u (P i) := by
    funext i; rw [hc]; rfl
  rw [this]
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- A representation by odd polynomial fields of least degree. -/
lemma light {Q : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ} {two : Prop} (s : ℕ) :
    Odd s → ∀ P : Fin 2 → Fin 8 → MvPolynomial (Fin 8) ℝ, (∀ j i, (P j i).IsHomogeneous s) →
      (two → ∀ i, P 1 i = 0) →
      (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Q u =
        ∑ j, Matrix.vecMulVec (fun i => eval u (P j i)) (fun i => eval u (P j i))) →
    ∃ s, Odd s ∧ ∃ P : Fin 2 → Fin 8 → MvPolynomial (Fin 8) ℝ, (∀ j i, (P j i).IsHomogeneous s) ∧
      (two → ∀ i, P 1 i = 0) ∧
      (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Q u =
        ∑ j, Matrix.vecMulVec (fun i => eval u (P j i)) (fun i => eval u (P j i))) ∧
      (s = 1 ∨ ∃ j i, ¬ (∑ i, X i * X i) ∣ P j i) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs P hP h1 hQ
    by_cases h : s = 1 ∨ ∃ j i, ¬ (∑ i, X i * X i) ∣ P j i
    · exact ⟨s, hs, P, hP, h1, hQ, h⟩
    · push Not at h
      obtain ⟨k, hk⟩ := hs
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
      choose P' hP' hPP using fun j i => div_hom (hP j i) (h.2 j i)
      refine ih r (by omega) ⟨k - 1, by omega⟩ P' hP' (fun ht i => ?_) (fun u hu => ?_)
      · have h2 := h1 ht i
        rw [hPP] at h2
        refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
        have h4 := congrArg (eval fun _ => (1 : ℝ)) h3
        rw [N_eval] at h4
        norm_num at h4
      · rw [hQ u hu]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (fun i => eval u (P j i)) = fun i => eval u (P' j i) := by
          funext i; rw [hPP, map_mul, N_eval, hu, one_mul]
        rw [this]

/-- The divisibility engine: a nonnegative combination of eigenprojections of low degree cannot
involve at most four squares of top degree. -/
lemma engine {σ L : Finset ℝ} {m dg : ℝ → ℕ} {D n : ℕ} {E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
    {P : ℝ → Fin 2 → Fin 8 → MvPolynomial (Fin 8) ℝ} {c : ℝ → ℝ}
    {w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ)}
    (hL : L ⊆ σ) (hhom : ∀ t ∈ L, ∀ j i, (P t j i).IsHomogeneous (dg t)) (hle : ∀ t ∈ L, dg t ≤ D)
    (hE : ∀ t ∈ L, ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → E t u =
        ∑ j, Matrix.vecMulVec (fun i => eval u (P t j i)) (fun i => eval u (P t j i)))
    (hm : ∀ t ∈ L, m t = 1 ∨ m t = 2) (h1 : ∀ t ∈ L, m t = 1 → ∀ i, P t 1 i = 0)
    (hnd : ∀ t ∈ L, dg t = D → ∃ j i, ¬ (∑ i, X i * X i) ∣ P t j i) (hn : n < D)
    (hw : ∀ p i, (w p i).IsHomogeneous (2 * n))
    (hwE : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun p i => eval u (w p i)) =
        ∑ t ∈ σ, c t • E t u)
    (hz : ∀ t ∈ σ, t ∉ L → c t = 0) (hpos : ∀ t ∈ L, dg t = D → 0 ≤ c t)
    (hex : ∃ t ∈ L, dg t = D ∧ c t ≠ 0) (h4 : ∑ t ∈ L with (dg t = D ∧ c t ≠ 0), m t ≤ 4) : False := by
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 8) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  have hNh : N.IsHomogeneous 2 := hN ▸ N_hom
  have hNe : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → eval u N = 1 := fun u hu => by rw [hN, N_eval, hu]
  have key : ∀ i, ∑ t ∈ L, C (c t) * (N ^ (D - dg t) * ∑ j, P t j i * P t j i) = N ^ (D - n) * w i i := by
    intro i
    refine hom_ext (n := 2 * D) ?_ ?_ fun u hu => ?_
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => MvPolynomial.IsHomogeneous.C_mul ?_ _
      have := (hNh.pow (D - dg t)).mul (MvPolynomial.IsHomogeneous.sum Finset.univ
        (fun j => P t j i * P t j i) _ fun j _ => (hhom t ht j i).mul (hhom t ht j i))
      have h5 := hle t ht
      rwa [show 2 * (D - dg t) + (dg t + dg t) = 2 * D by omega] at this
    · have := (hNh.pow (D - n)).mul (hw i i)
      rwa [show 2 * (D - n) + 2 * n = 2 * D by omega] at this
    · have h5 := congrFun (congrFun (hwE u hu) i) i
      rw [Matrix.of_apply, ← Finset.sum_subset hL (fun t ht hn => by rw [hz t ht hn, zero_smul]),
        Matrix.sum_apply] at h5
      rw [map_mul, map_pow, hNe u hu, one_pow, one_mul, h5, map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [map_mul, map_mul, map_pow, hNe u hu, one_pow, one_mul, MvPolynomial.eval_C, map_sum, Matrix.smul_apply,
        hE t ht u hu, Matrix.sum_apply, smul_eq_mul]
      simp only [map_mul, Matrix.vecMulVec_apply]
  classical
  let L' := L.filter fun t => dg t = D ∧ c t ≠ 0
  let S : Finset (ℝ × Fin 2) := (L' ×ˢ Finset.univ).filter fun q => q.2 = 0 ∨ m q.1 = 2
  have hS : S.card ≤ 4 := by
    refine le_trans (le_of_eq ?_) h4
    simp only [S]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Fin.sum_univ_two]
    rcases hm t (Finset.mem_filter.1 ht).1 with h | h <;> simp [h]
  have hdiv : ∀ i, N ∣ ∑ q ∈ S, (C (√(c q.1)) * P q.1 q.2 i) ^ 2 := by
    intro i
    have e1 : ∑ q ∈ S, (C (√(c q.1)) * P q.1 q.2 i) ^ 2 =
        ∑ t ∈ L', C (c t) * ∑ j, P t j i * P t j i := by
      simp only [S]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨htL, htD, -⟩ := Finset.mem_filter.1 ht
      have hsq : C (√(c t)) * C (√(c t)) = (C (c t) : MvPolynomial (Fin 8) ℝ) := by
        rw [← C.map_mul, Real.mul_self_sqrt (hpos t htL htD)]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      rcases hm t htL with h | h
      · simp only [h, h1 t htL h i]
        simp
        linear_combination (P t 0 i) ^ 2 * hsq
      · simp only [h]
        simp
        linear_combination ((P t 0 i) ^ 2 + (P t 1 i) ^ 2) * hsq
    have e2 := Finset.sum_filter_add_sum_filter_not L (fun t => dg t = D ∧ c t ≠ 0)
      (fun t => C (c t) * (N ^ (D - dg t) * ∑ j, P t j i * P t j i))
    rw [key i] at e2
    have e3 : ∑ t ∈ L.filter (fun t => dg t = D ∧ c t ≠ 0), C (c t) * (N ^ (D - dg t) * ∑ j, P t j i * P t j i) =
        ∑ t ∈ L', C (c t) * ∑ j, P t j i * P t j i :=
      Finset.sum_congr rfl fun t ht => by
        rw [(Finset.mem_filter.1 ht).2.1, Nat.sub_self, pow_zero, one_mul]
    rw [e1, ← e3]
    have e4 : N ∣ ∑ t ∈ L.filter (fun t => ¬ (dg t = D ∧ c t ≠ 0)),
        C (c t) * (N ^ (D - dg t) * ∑ j, P t j i * P t j i) := by
      refine Finset.dvd_sum fun t ht => ?_
      obtain ⟨htL, htn⟩ := Finset.mem_filter.1 ht
      by_cases hc0 : c t = 0
      · rw [hc0, C.map_zero, zero_mul]; exact dvd_zero _
      · have h5 := hle t htL
        have h6 : dg t ≠ D := fun h => htn ⟨h, hc0⟩
        exact ((dvd_pow_self N (show D - dg t ≠ 0 by omega)).mul_right _).mul_left _
    refine (dvd_add_left e4).1 ?_
    rw [e2]
    exact (dvd_pow_self N (show D - n ≠ 0 by omega)).mul_right _
  obtain ⟨t, htL, htD, htc⟩ := hex
  obtain ⟨j, i, hji⟩ := hnd t htL htD
  rw [← hN] at hji
  have hmem : (t, j) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨htL, htD, htc⟩, Finset.mem_univ _⟩, ?_⟩
    rcases hm t htL with h | h
    · refine Or.inl ?_
      by_contra hj
      have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      exact hji (by rw [hj1, h1 t htL h i]; exact dvd_zero _)
    · exact Or.inr h
  have h6 := four S hS (fun q => C (√(c q.1)) * P q.1 q.2 i) (hN ▸ hdiv i) hmem
  rw [← hN] at h6
  have hcp : 0 < √(c t) := Real.sqrt_pos.2 (lt_of_le_of_ne (hpos t htL htD) htc.symm)
  refine hji ?_
  have h7 : P t j i = C ((√(c t))⁻¹) * (C (√(c t)) * P t j i) := by
    rw [← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hcp.ne', C.map_one, one_mul]
  rw [h7]
  exact h6.mul_left _

end Glue

section Main
open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1 (jac_self jac_symm)

theorem main : H1 → H2 → H3 →
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro hS hB h7 R σ m E hR hm hD hc
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) →
      Matrix (Fin 8) (Fin 8) ℝ, ∀ S u, Jac S u =
        Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  by_contra hcon
  have hsum7 : ∑ t ∈ σ, m t = 7 := by
    let u0 : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0
    have hu0 : ∑ i, u0 i * u0 i = 1 := by simp [u0]
    obtain ⟨hE, _, htot⟩ := hD u0 hu0
    have htr := congrArg Matrix.trace htot
    rw [Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at htr
    have hu0_tr : (Matrix.vecMulVec u0 u0).trace = 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, hu0]
    have hlhs : ∑ t ∈ σ, (E t u0).trace = ∑ t ∈ σ, (m t : ℝ) :=
      Finset.sum_congr rfl fun t ht => (hE t ht).2.2.1
    rw [hlhs, hu0_tr] at htr
    norm_num at htr
    exact_mod_cast htr
  -- tangency
  have hEu : ∀ t ∈ σ, ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (E t u).mulVec u = 0 := by
    intro t ht u hu
    obtain ⟨hE, hO, htot⟩ := hD u hu
    have h1 : E t u * (1 - Matrix.vecMulVec u u) = E t u := by
      rw [← htot, Finset.mul_sum, Finset.sum_eq_single t (fun s hs hst => hO t ht s hs hst.symm)
        (fun h => absurd ht h), (hE t ht).2.1]
    have h2 : (1 - Matrix.vecMulVec u u).mulVec u = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.zero_apply, mul_assoc,
        ← Finset.mul_sum, hu, mul_one, sub_self]
    rw [← h1, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  -- polynomial matrices
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ), ∀ l i, a l i =
      ∑ j : Fin 8, ∑ k : Fin 8, MvPolynomial.C (R i j k l) * MvPolynomial.X j * MvPolynomial.X k :=
    ⟨_, fun _ _ => rfl⟩
  have hah : ∀ l i, (a l i).IsHomogeneous 2 := by
    intro l i
    rw [ha]
    refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => MvPolynomial.IsHomogeneous.sum _ _ 2 fun k _ => ?_
    exact (MvPolynomial.isHomogeneous_C_mul_X (R i j k l) j).mul (MvPolynomial.isHomogeneous_X ℝ k)
  have haE : ∀ u, Jac R u = Matrix.of fun l i => MvPolynomial.eval u (a l i) := by
    intro u
    ext l i
    rw [hJ, Matrix.of_apply, Matrix.of_apply, ha]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hspec := fun (l : List ℝ) (hl : l ≠ []) => specpoly (σ := σ) (E := E) hah haE (jac_self hJ hR)
    (fun u hu => ⟨fun t ht => by rw [hJ]; exact ((hD u hu).1 t ht).2.2.2, (hD u hu).2.2⟩) l hl
  have hproj : ∀ t ∈ σ, ∃ w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ),
      (∀ p i, (w p i).IsHomogeneous (2 * (σ.erase t).card)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun p i => MvPolynomial.eval u (w p i)) = E t u := by
    intro t ht
    have hne : (σ.erase t).toList ≠ [] := by
      rw [ne_eq, Finset.toList_eq_nil, ← ne_eq, ← Finset.nonempty_iff_ne_empty, ← Finset.card_pos,
        Finset.card_erase_of_mem ht]
      omega
    obtain ⟨w, hw, hwE⟩ := hspec _ hne
    rw [Finset.length_toList] at hw
    set c := ((σ.erase t).toList.map fun s => t - s).prod with hcd
    have hc0 : c ≠ 0 := by
      rw [hcd]
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨s, hs, h0⟩ := List.mem_map.1 h
      rw [Finset.mem_toList] at hs
      exact (Finset.mem_erase.1 hs).1 (sub_eq_zero.1 h0).symm
    refine ⟨fun p i => MvPolynomial.C c⁻¹ * w p i, fun p i => (hw p i).C_mul _, fun u hu => ?_⟩
    have h1 : (Matrix.of fun p i => MvPolynomial.eval u (MvPolynomial.C c⁻¹ * w p i)) =
        c⁻¹ • (Matrix.of fun p i => MvPolynomial.eval u (w p i)) := by
      ext p i; simp
    rw [h1, hwE u hu, Finset.sum_eq_single t (fun s hs hst => ?_) (fun h => absurd ht h), ← hcd, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
    have : ((σ.erase t).toList.map fun r => s - r).prod = 0 := by
      rw [List.prod_eq_zero_iff, List.mem_map]
      exact ⟨s, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hst, hs⟩), sub_self s⟩
    rw [this, zero_smul]
  -- representation by polynomial fields
  have hrep : ∀ t ∈ σ, m t ≤ 2 → ∃ s, Odd s ∧ ∃ P : Fin 2 → Fin 8 → MvPolynomial (Fin 8) ℝ,
      (∀ j i, (P j i).IsHomogeneous s) ∧ (m t = 1 → ∀ i, P 1 i = 0) ∧
      (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → E t u =
        ∑ j, Matrix.vecMulVec (fun i => MvPolynomial.eval u (P j i)) (fun i => MvPolynomial.eval u (P j i))) ∧
      (s = 1 ∨ ∃ j i, ¬ (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ P j i) := by
    intro t ht hmt
    obtain ⟨w, hw, hwE⟩ := hproj t ht
    have h1 := hm t ht
    rcases (by omega : m t = 1 ∨ m t = 2) with h | h
    · obtain ⟨s, P, hs, hP, hPE⟩ := hS R t _ w hR hw (fun u hu => by
        obtain ⟨hE, hO, htot⟩ := hD u hu
        obtain ⟨e1, e2, e3, e4⟩ := hE t ht
        dsimp only
        rw [hwE u hu]
        refine ⟨e1, e2, hEu t ht u hu, by rw [e3, h]; norm_num, e4, fun v huv hv => ?_⟩
        rw [← hJ] at hv
        have h2 : ∀ s ∈ σ, s ≠ t → (E s u).mulVec v = 0 := by
          intro s hs hst
          have h3 : E s u * Jac R u = s • E s u := by
            have := congrArg Matrix.transpose (hE s hs).2.2.2
            rwa [Matrix.transpose_mul, Matrix.transpose_smul, (hE s hs).1, ← hJ, jac_symm hJ hR u] at this
          have h4 := congrArg (E s u).mulVec hv
          rw [Matrix.mulVec_mulVec, h3, Matrix.smul_mulVec, Matrix.mulVec_smul] at h4
          have h5 : (s - t) • (E s u).mulVec v = 0 := by rw [sub_smul, h4, sub_self]
          exact (smul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hst)
        have h6 : (1 - Matrix.vecMulVec u u).mulVec v = v := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          funext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply, mul_assoc,
            ← Finset.mul_sum, huv, mul_zero, sub_zero]
        rw [← htot, Matrix.sum_mulVec, Finset.sum_eq_single t h2 (fun h => absurd ht h)] at h6
        exact h6)
      refine light s hs (fun j => if j = 0 then P else 0) (fun j i => ?_) (fun _ i => by simp) (fun u hu => ?_)
      · split_ifs
        · exact hP i
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← hwE u hu, hPE u hu, Fin.sum_univ_two]
        ext i j
        simp [Matrix.vecMulVec_apply]
    · obtain ⟨s, P, Q, hs, hP, hQ, hPE⟩ := hB _ w hw (fun u hu => by
        obtain ⟨hE, hO, htot⟩ := hD u hu
        obtain ⟨e1, e2, e3, e4⟩ := hE t ht
        dsimp only
        rw [hwE u hu]
        exact ⟨e1, e2, hEu t ht u hu, by rw [e3, h]; norm_num⟩)
      refine light s hs ![P, Q] (fun j i => ?_) (fun h1 => by omega) (fun u hu => ?_)
      · fin_cases j
        · exact hP i
        · exact hQ i
      · rw [← hwE u hu, hPE u hu, Fin.sum_univ_two]
        rfl
  obtain ⟨L, hLd⟩ : ∃ L, L = σ.filter fun t => m t ≤ 2 := ⟨_, rfl⟩
  have hL : L ⊆ σ := hLd ▸ Finset.filter_subset _ _
  have hL2 : ∀ t ∈ L, m t ≤ 2 := fun t ht => by rw [hLd] at ht; exact (Finset.mem_filter.1 ht).2
  have hrep' : ∀ t, ∃ (s : ℕ) (P : Fin 2 → Fin 8 → MvPolynomial (Fin 8) ℝ), t ∈ L → Odd s ∧
      (∀ j i, (P j i).IsHomogeneous s) ∧ (m t = 1 → ∀ i, P 1 i = 0) ∧
      (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → E t u =
        ∑ j, Matrix.vecMulVec (fun i => MvPolynomial.eval u (P j i)) (fun i => MvPolynomial.eval u (P j i))) ∧
      (s = 1 ∨ ∃ j i, ¬ (∑ i, MvPolynomial.X i * MvPolynomial.X i) ∣ P j i) := by
    intro t
    by_cases ht : t ∈ L
    · obtain ⟨s, h1, P, h2⟩ := hrep t (hL ht) (hL2 t ht)
      exact ⟨s, P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose dg P hP using hrep'
  -- simple eigenvalues have degree at least three
  have hdeg3 : ∀ t ∈ σ, m t = 1 → 3 ≤ dg t := by
    intro t ht h1
    have htL : t ∈ L := by rw [hLd]; exact Finset.mem_filter.2 ⟨ht, by omega⟩
    obtain ⟨⟨k, hk⟩, p2, p3, p4, -⟩ := hP t htL
    by_contra h3
    have hd1 : dg t = 1 := by omega
    refine hcon ⟨t, ht, h1, ?_⟩
    refine one_lin (P := P t 0) (fun i => by have := p2 0 i; rwa [hd1] at this) (fun u hu => ?_) (hEu t ht)
    rw [p4 u hu, Fin.sum_univ_two]
    ext i j
    simp [Matrix.vecMulVec_apply, p3 h1]
  obtain ⟨t0, ht0, hmt0⟩ : ∃ t ∈ σ, m t = 1 := by
    by_contra h
    push Not at h
    have : ∑ t ∈ σ, 2 ≤ ∑ t ∈ σ, m t := Finset.sum_le_sum fun t ht => by
      have := hm t ht; have := h t ht; omega
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  have ht0L : t0 ∈ L := by rw [hLd]; exact Finset.mem_filter.2 ⟨ht0, by omega⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = L.sup dg := ⟨_, rfl⟩
  have hle : ∀ t ∈ L, dg t ≤ D := fun t ht => hDd ▸ Finset.le_sup ht
  have hD3 : 3 ≤ D := (hdeg3 t0 ht0 hmt0).trans (hle t0 ht0L)
  obtain ⟨T, hTd⟩ : ∃ T, T = L.filter fun t => dg t = D := ⟨_, rfl⟩
  have hTL : T ⊆ L := hTd ▸ Finset.filter_subset _ _
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_sup L ⟨t0, ht0L⟩ dg
    exact ⟨t, by rw [hTd]; exact Finset.mem_filter.2 ⟨ht, by rw [hDd, h]⟩⟩
  -- the engine applied to a list of roots
  have run : ∀ l : List ℝ, l ≠ [] → l.length < D →
      (∀ t ∈ σ, t ∉ L → (l.map fun s => t - s).prod = 0) → (∀ t ∈ T, 0 ≤ (l.map fun s => t - s).prod) →
      (∃ t ∈ T, (l.map fun s => t - s).prod ≠ 0) →
      ∑ t ∈ T with (l.map fun s => t - s).prod ≠ 0, m t ≤ 4 → False := by
    intro l hl hlen hz hpos hex h4
    obtain ⟨w, hw, hwE⟩ := hspec l hl
    refine engine (σ := σ) (L := L) (m := m) (dg := dg) (D := D) (n := l.length) (E := E) (P := P)
      (c := fun t => (l.map fun s => t - s).prod) (w := w) hL (fun t ht => (hP t ht).2.1) hle
      (fun t ht => (hP t ht).2.2.2.1) (fun t ht => ?_) (fun t ht => (hP t ht).2.2.1) (fun t ht hdt => ?_)
      hlen hw hwE hz (fun t ht hdt => hpos t (by rw [hTd]; exact Finset.mem_filter.2 ⟨ht, hdt⟩)) ?_ ?_
    · have := hm t (hL ht); have := hL2 t ht; omega
    · exact ((hP t ht).2.2.2.2).resolve_left (by omega)
    · obtain ⟨t, ht, h⟩ := hex
      rw [hTd] at ht
      exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2, h⟩
    · rw [hTd, Finset.filter_filter] at h4
      exact h4
  have hTσ := hTL.trans hL
  have hTsum : ∑ t ∈ T, m t ≤ 7 := hsum7 ▸ Finset.sum_le_sum_of_subset hTσ
  by_cases hbig : ∃ b ∈ σ, b ∉ L
  · -- one eigenvalue of multiplicity at least three
    obtain ⟨b, hb, hbL⟩ := hbig
    have hb3 : 3 ≤ m b := by
      by_contra h
      exact hbL (by rw [hLd]; exact Finset.mem_filter.2 ⟨hb, by omega⟩)
    have huniq : ∀ t ∈ σ, t ∉ L → t = b := by
      intro t ht htL
      by_contra htb
      have ht3 : 3 ≤ m t := by
        by_contra h
        exact htL (by rw [hLd]; exact Finset.mem_filter.2 ⟨ht, by omega⟩)
      have e1 := Finset.add_sum_erase σ m hb
      have e2 := Finset.add_sum_erase (σ.erase b) m (Finset.mem_erase.2 ⟨htb, ht⟩)
      have e3 : ∑ t ∈ (σ.erase b).erase t, 1 ≤ ∑ t ∈ (σ.erase b).erase t, m t :=
        Finset.sum_le_sum fun s hs => hm s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨htb, ht⟩), Finset.card_erase_of_mem hb] at e3
      omega
    refine run [b, b] (by simp) (by simpa using by omega) (fun t ht htL => ?_) (fun t _ => ?_) ?_ ?_
    · rw [huniq t ht htL]; simp
    · simpa using mul_self_nonneg (t - b)
    · obtain ⟨t, ht⟩ := hTne
      refine ⟨t, ht, ?_⟩
      have : t - b ≠ 0 := sub_ne_zero.2 fun h => hbL (h ▸ hTL ht)
      simpa using this
    · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      have e1 := Finset.add_sum_erase σ m hb
      have e2 : ∑ t ∈ T, m t ≤ ∑ t ∈ σ.erase b, m t := Finset.sum_le_sum_of_subset fun t ht =>
        Finset.mem_erase.2 ⟨fun h => hbL (h ▸ hTL ht), hTσ ht⟩
      omega
  push Not at hbig
  have hTm1 : ∀ t ∈ T, 1 ≤ m t := fun t ht => hm t (hTσ ht)
  by_cases hc6 : T.card ≤ 6
  · obtain ⟨x, y, k1, k2, k3⟩ := kill T m hTm1 (fun t ht => hL2 t (hTL ht)) hTsum hTne hc6
    refine run [x, y] (by simp) (by simpa using by omega) (fun t ht htL => absurd (hbig t ht) htL)
      (fun t ht => by simpa using k1 t ht) (by simpa using k2) (by simpa using k3)
  -- seven simple eigenvalues
  have hTcard : ∑ t ∈ T, 1 ≤ ∑ t ∈ T, m t := Finset.sum_le_sum hTm1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hTcard
  have hc7 : T.card = 7 := by omega
  have hall1 : ∀ t ∈ T, m t = 1 := by
    intro t ht
    have e1 := Finset.add_sum_erase T m ht
    have e2 : ∑ s ∈ T.erase t, 1 ≤ ∑ s ∈ T.erase t, m s :=
      Finset.sum_le_sum fun s hs => hTm1 s (Finset.mem_of_mem_erase hs)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ht] at e2
    have := hTm1 t ht
    omega
  have hTeq : T = σ := by
    by_contra hne
    obtain ⟨s, hs, hsT⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hTσ, hne⟩)
    have e1 : ∑ t ∈ insert s T, m t ≤ ∑ t ∈ σ, m t :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hs hTσ)
    rw [Finset.sum_insert hsT] at e1
    have := hm s hs
    omega
  by_cases hD4 : 5 ≤ D
  · obtain ⟨b, hb⟩ := hTne
    obtain ⟨c, hcT, hcb, hpos⟩ := adj T (b := b) (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb]; omega)
    have hcard : ((T.erase b).erase c).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hcb, hcT⟩), Finset.card_erase_of_mem hb]; omega
    obtain ⟨b', hb'⟩ : ((T.erase b).erase c).Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨c', hc'T, hcb', hpos'⟩ := adj ((T.erase b).erase c) (b := b') (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb']; omega)
    have hprod : ∀ t, ([b, c, b', c'].map fun s => t - s).prod =
        ((t - b) * (t - c)) * ((t - b') * (t - c')) := fun t => by simp; ring
    have hsub : (T.filter fun t => ([b, c, b', c'].map fun s => t - s).prod ≠ 0) =
        (((T.erase b).erase c).erase b').erase c' := by
      ext t
      simp only [hprod, Finset.mem_filter, Finset.mem_erase, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
      tauto
    have hcard2 : ((((T.erase b).erase c).erase b').erase c').card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hcb', hc'T⟩), Finset.card_erase_of_mem hb']; omega
    refine run [b, c, b', c'] (by simp) (by simpa using by omega) (fun t ht htL => absurd (hbig t ht) htL)
      (fun t ht => ?_) ?_ ?_
    · rw [hprod]
      by_cases h1 : t = b
      · rw [h1]; simp
      by_cases h2 : t = c
      · rw [h2]; simp
      exact mul_nonneg (hpos t ht) (hpos' t (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, ht⟩⟩))
    · obtain ⟨t, ht⟩ : ((((T.erase b).erase c).erase b').erase c').Nonempty := by
        rw [← Finset.card_pos]; omega
      rw [← hsub, Finset.mem_filter] at ht
      exact ⟨t, ht⟩
    · rw [hsub, Finset.sum_congr rfl (fun t ht => hall1 t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)))) : ∀ t ∈ _, m t = 1), Finset.sum_const, hcard2]
      norm_num
  · have hTD : ∀ t ∈ T, dg t = 3 := by
      intro t ht
      have h1 : dg t = D := by rw [hTd] at ht; exact (Finset.mem_filter.1 ht).2
      obtain ⟨k, hk⟩ := (hP t (hTL ht)).1
      omega
    let e := T.equivFinOfCardEq hc7
    have hmem : ∀ a, (e.symm a : ℝ) ∈ T := fun a => (e.symm a).2
    have hE1 : ∀ t ∈ T, ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → E t u =
        Matrix.vecMulVec (fun i => MvPolynomial.eval u (P t 0 i)) (fun i => MvPolynomial.eval u (P t 0 i)) := by
      intro t ht u hu
      rw [(hP t (hTL ht)).2.2.2.1 u hu, Fin.sum_univ_two]
      ext i j
      simp [Matrix.vecMulVec_apply, (hP t (hTL ht)).2.2.1 (hall1 t ht)]
    obtain ⟨b, hb⟩ : ∃ b, ∀ i, (∑ j, MvPolynomial.X j * MvPolynomial.X j) ∣ P (e.symm b : ℝ) 0 i := by
      refine h7 R (fun a => (e.symm a : ℝ)) (fun a => P (e.symm a : ℝ) 0) hR
        (fun a b h => e.symm.injective (Subtype.ext h))
        (fun a i => by
          have h1 := (hP _ (hTL (hmem a))).2.1 0 i
          rwa [hTD _ (hmem a)] at h1) (fun u hu => ?_)
      obtain ⟨hE, hO, htot⟩ := hD u hu
      have hnorm : ∀ t ∈ T, ∑ i, MvPolynomial.eval u (P t 0 i) * MvPolynomial.eval u (P t 0 i) = 1 := by
        intro t ht
        have h1 := (hE t (hTσ ht)).2.2.1
        rw [hE1 t ht u hu, hall1 t ht] at h1
        simpa [Matrix.trace, Matrix.vecMulVec_apply] using h1
      refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
      · split_ifs with hab
        · rw [hab]; exact hnorm _ (hmem b)
        · have hne : (e.symm a : ℝ) ≠ (e.symm b : ℝ) := fun h => hab (e.symm.injective (Subtype.ext h))
          have h1 := hO _ (hTσ (hmem a)) _ (hTσ (hmem b)) hne
          rw [hE1 _ (hmem a) u hu, hE1 _ (hmem b) u hu] at h1
          set p := fun i => MvPolynomial.eval u (P (e.symm a : ℝ) 0 i) with hp
          set q := fun i => MvPolynomial.eval u (P (e.symm b : ℝ) 0 i) with hq
          have h2 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => (M.mulVec q)) h1
          simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at h2
          have h3 : ∀ x y : Fin 8 → ℝ, (Matrix.vecMulVec x x).mulVec y = (∑ i, x i * y i) • x := by
            intro x y
            funext i
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          have hqq : ∑ i, q i * q i = 1 := hnorm _ (hmem b)
          rw [h3 q q, hqq, one_smul, h3] at h2
          have hp0 : p ≠ 0 := by
            intro h0
            have h4 : ∑ i, p i * p i = 1 := hnorm _ (hmem a)
            rw [h0] at h4
            simp at h4
          exact (smul_eq_zero.1 h2).resolve_right hp0
      · have h1 := hEu _ (hTσ (hmem a)) u hu
        rw [hE1 _ (hmem a) u hu] at h1
        have h2 := congrArg (fun v : Fin 8 → ℝ => ∑ i, MvPolynomial.eval u (P (e.symm a : ℝ) 0 i) * v i) h1
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero] at h2
        simp only [← mul_assoc, ← Finset.sum_mul] at h2
        rw [hnorm _ (hmem a), one_mul] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · rw [← hJ]
        have h1 : Jac R u = ∑ t ∈ T, t • E t u := by
          have h2 : Jac R u * (1 - Matrix.vecMulVec u u) = Jac R u := by
            have h3 : Jac R u * Matrix.vecMulVec u u = 0 := by
              rw [Matrix.mul_vecMulVec, jac_self hJ hR u]
              ext i j; simp [Matrix.vecMulVec_apply]
            rw [Matrix.mul_sub, h3, Matrix.mul_one, sub_zero]
          rw [← h2, ← htot, Finset.mul_sum, hTeq]
          exact Finset.sum_congr rfl fun t ht => by rw [hJ]; exact (hE t ht).2.2.2
        rw [h1, ← Finset.sum_coe_sort T, ← e.symm.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [hE1 _ (hmem a) u hu]
    obtain ⟨j, i, hji⟩ := ((hP _ (hTL (hmem b))).2.2.2.2).resolve_left (by rw [hTD _ (hmem b)]; norm_num)
    by_cases hj : j = 0
    · exact hji (hj ▸ hb i)
    · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      exact hji (by rw [hj1, (hP _ (hTL (hmem b))).2.2.1 (hall1 _ (hmem b)) i]; exact dvd_zero _)

end Main

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
