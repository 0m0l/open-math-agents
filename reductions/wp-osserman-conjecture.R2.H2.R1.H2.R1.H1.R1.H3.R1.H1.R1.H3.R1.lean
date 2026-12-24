import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-
Dimension 8, three tangent eigenvalues with no simple one (multiplicities 2, 2, 3): at least one
eigenprojection is the Jacobi operator of an algebraic curvature tensor (Nikolayevsky 2004,
Lemma 2(2)).

Proved here:
* multiplicity classification: three eigenvalues of multiplicity at least 2 summing to 7 have
  multiplicities 2, 2, and 3;
* shifting the curvature tensor R by the multiplicity-3 eigenvalue times the constant-curvature
  tensor produces an algebraic curvature tensor whose Jacobi operator has only the two rank-2
  eigenvalues on the unit sphere, so the quartic matrix polynomial W(x) gives the first rank-2
  eigenprojection on the unit sphere and has homogeneous degree-4 polynomial entries;
* from two linear fields whose rank-one squares add up to W(u) on the unit sphere, orthogonality to
  u forces skew-symmetry of both matrices, and their Clifford curvature combination reconstructs an
  algebraic curvature tensor S with Jacobi operator E(t1, u).

Remaining hypotheses:
* H1: topological splitting over RP^7 of a continuous even rank-2 tangent projection field on S^7
  into two continuous odd orthonormal unit sections (Levine 1963 and parity of tangent fields).
* H2: Stone-Weierstrass odd polynomial approximation, homogenization on S^7, and polynomial
  Gram-Schmidt orthogonalization inside the image of W.
* H3: UFD polynomial descent for a homogeneous degree-4 rank-2 tangent projection matrix spanned on
  S^7 by two odd homogeneous polynomial vector fields into two linear spanning fields.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1

open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
  (cliffTensor_skew1 cliffTensor_bianchi cliffTensor_jacobi)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
  (jac_self kt_curv kt_jac jac_comb curv_comb mul_tan)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1 (exists_kt)

/-- A continuous even rank-two orthogonal tangent projection field on the unit sphere in R^8 admits
two continuous odd orthonormal unit sections. -/
def H1 : Prop :=
  ∀ Q : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → Q (-u) = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).trace = 2) →
    ∃ s₁ s₂ : (Fin 8 → ℝ) → (Fin 8 → ℝ),
      ContinuousOn s₁ {u | ∑ i, u i * u i = 1} ∧
      ContinuousOn s₂ {u | ∑ i, u i * u i = 1} ∧
      (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧
      (∀ u, ∑ i, u i * u i = 1 →
        ∑ i, s₁ u i * s₁ u i = 1 ∧
        ∑ i, s₂ u i * s₂ u i = 1 ∧
        ∑ i, s₁ u i * s₂ u i = 0 ∧
        (Q u).mulVec (s₁ u) = s₁ u ∧
        (Q u).mulVec (s₂ u) = s₂ u)

/-- Two continuous odd orthonormal sections of a homogeneous degree-4 projection matrix on S^7 can
be approximated and projected into two orthogonal nowhere-vanishing odd homogeneous polynomial
vector fields of the same odd degree lying in the image of the projection on S^7. -/
def H2 : Prop :=
  ∀ (w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ))
    (s₁ s₂ : (Fin 8 → ℝ) → (Fin 8 → ℝ)),
    (∀ l i, (w l i).IsHomogeneous 4) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W) →
    ContinuousOn s₁ {u | ∑ i, u i * u i = 1} →
    ContinuousOn s₂ {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) →
    (∀ u, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      ∑ i, s₁ u i * s₁ u i = 1 ∧
      ∑ i, s₂ u i * s₂ u i = 1 ∧
      ∑ i, s₁ u i * s₂ u i = 0 ∧
      W.mulVec (s₁ u) = s₁ u ∧
      W.mulVec (s₂ u) = s₂ u) →
    ∃ (d : ℕ) (P₁ P₂ : Fin 8 → MvPolynomial (Fin 8) ℝ),
      Odd d ∧
      (∀ i, (P₁ i).IsHomogeneous d) ∧
      (∀ i, (P₂ i).IsHomogeneous d) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
        let p₁ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
        let p₂ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
        0 < ∑ i, p₁ i * p₁ i ∧
        0 < ∑ i, p₂ i * p₂ i ∧
        ∑ i, p₁ i * p₂ i = 0 ∧
        W.mulVec p₁ = p₁ ∧
        W.mulVec p₂ = p₂

/-- A homogeneous degree-4 rank-two symmetric tangent projection matrix on R^8 whose image on S^7
is spanned by two orthogonal odd homogeneous polynomial vector fields splits on S^7 as the sum of
two rank-one squares of linear vector fields. -/
def H3 : Prop :=
  ∀ (w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ))
    (d : ℕ) (P₁ P₂ : Fin 8 → MvPolynomial (Fin 8) ℝ),
    (∀ l i, (w l i).IsHomogeneous 4) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2) →
    Odd d →
    (∀ i, (P₁ i).IsHomogeneous d) →
    (∀ i, (P₂ i).IsHomogeneous d) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      let p₁ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
      let p₂ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
      0 < ∑ i, p₁ i * p₁ i ∧
      0 < ∑ i, p₂ i * p₂ i ∧
      ∑ i, p₁ i * p₂ i = 0 ∧
      W.mulVec p₁ = p₁ ∧
      W.mulVec p₂ = p₂) →
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ,
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (A.mulVec u) (A.mulVec u) +
            Matrix.vecMulVec (B.mulVec u) (B.mulVec u)

/-- Three distinct eigenvalues of multiplicity at least 2 summing to 7 have multiplicities
2, 2, and 3. -/
lemma mult_two_two_three {σ : Finset ℝ} {m : ℝ → ℕ}
    (hc : σ.card = 3) (hm2 : ∀ t ∈ σ, 2 ≤ m t) (hsum : ∑ t ∈ σ, (m t : ℝ) = 7) :
    ∃ t₁ t₂ t₀ : ℝ, t₁ ≠ t₂ ∧ t₁ ≠ t₀ ∧ t₂ ≠ t₀ ∧
      σ = {t₁, t₂, t₀} ∧ m t₁ = 2 ∧ m t₂ = 2 ∧ m t₀ = 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
  have hyz_mem : x ∉ ({y, z} : Finset ℝ) := by simp [hxy, hxz]
  have hsum_nat : m x + m y + m z = 7 := by
    rw [Finset.sum_insert hyz_mem, Finset.sum_pair hyz] at hsum
    have : ((m x + m y + m z : ℕ) : ℝ) = 7 := by push_cast; linarith
    exact_mod_cast this
  have hx : 2 ≤ m x := hm2 x (by simp)
  have hy : 2 ≤ m y := hm2 y (by simp)
  have hz : 2 ≤ m z := hm2 z (by simp)
  have hcases :
      (m x = 2 ∧ m y = 2 ∧ m z = 3) ∨
      (m x = 2 ∧ m z = 2 ∧ m y = 3) ∨
      (m y = 2 ∧ m z = 2 ∧ m x = 3) := by omega
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨x, y, z, hxy, hxz, hyz, rfl, h1, h2, h3⟩
  · refine ⟨x, z, y, hxz, hxy, hyz.symm, ?_, h1, h2, h3⟩
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨y, z, x, hyz, hxy.symm, hxz.symm, ?_, h1, h2, h3⟩
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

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

theorem main : H1 → H2 → H3 →
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro hH1 hH2 hH3 R σ m E hR _ hD hc hm2
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) →
      Matrix (Fin 8) (Fin 8) ℝ, ∀ S u, Jac S u =
        Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  -- trace sum at e_0 gives ∑ t ∈ σ, m t = 7
  have hsum7 : ∑ t ∈ σ, (m t : ℝ) = 7 := by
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
    exact htr
  obtain ⟨t₁, t₂, t₀, ht12, ht10, ht20, hσ, hm_t1, _, _⟩ := mult_two_two_three hc hm2 hsum7
  have ht1_mem : t₁ ∈ σ := by rw [hσ]; simp
  have ht2_mem : t₂ ∈ σ := by rw [hσ]; simp
  have ht0_mem : t₀ ∈ σ := by rw [hσ]; simp
  -- shift R by t₀ * KT
  obtain ⟨KT, hK⟩ := exists_kt
  obtain ⟨R', hR'_def⟩ : ∃ R' : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∀ i j k l, R' i j k l = 1 * (R i j k l - t₀ * KT i j k l) := ⟨_, fun _ _ _ _ => rfl⟩
  have hR' : (∀ i j k l, R' i j k l = -R' j i k l) ∧
      (∀ i j k l, R' i j k l = -R' i j l k) ∧
      (∀ i j k l, R' i j k l + R' j k i l + R' k i j l = 0) :=
    curv_comb hR (kt_curv hK) 1 t₀ hR'_def
  set a := t₁ - t₀
  set b := t₂ - t₀
  have ha : a ≠ 0 := sub_ne_zero.2 ht10
  have hab : a - b ≠ 0 := by
    have : a - b = t₁ - t₂ := by ring
    rw [this]; exact sub_ne_zero.2 ht12
  have hab_mul : a * (a - b) ≠ 0 := mul_ne_zero ha hab
  -- construct the homogeneous degree-4 polynomial matrix w
  let mP : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ := fun l i =>
    ∑ j : Fin 8, ∑ k : Fin 8,
      MvPolynomial.C (R' i j k l) * MvPolynomial.X j * MvPolynomial.X k
  let nP : MvPolynomial (Fin 8) ℝ :=
    ∑ j : Fin 8, MvPolynomial.X j * MvPolynomial.X j
  obtain ⟨w, hw⟩ : ∃ w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ),
      ∀ l i, w l i = MvPolynomial.C ((a * (a - b))⁻¹) *
        ((∑ r : Fin 8, mP l r * mP r i) - MvPolynomial.C b * nP * mP l i) :=
    ⟨_, fun _ _ => rfl⟩
  have hmP_hom : ∀ l i, (mP l i).IsHomogeneous 2 := by
    intro l i
    refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun k _ => ?_
    exact (MvPolynomial.isHomogeneous_C_mul_X (R' i j k l) j).mul
      (MvPolynomial.isHomogeneous_X ℝ k)
  have hnP_hom : nP.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => ?_
    exact (MvPolynomial.isHomogeneous_X ℝ j).mul (MvPolynomial.isHomogeneous_X ℝ j)
  have hw_hom : ∀ l i, (w l i).IsHomogeneous 4 := by
    intro l i
    rw [hw l i]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    refine MvPolynomial.IsHomogeneous.sub ?_ ?_
    · refine MvPolynomial.IsHomogeneous.sum _ _ 4 fun r _ => ?_
      exact (hmP_hom l r).mul (hmP_hom r i)
    · have hbn : (MvPolynomial.C b * nP).IsHomogeneous 2 :=
        hnP_hom.C_mul b
      exact hbn.mul (hmP_hom l i)
  let W : (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ :=
    fun x => Matrix.of fun l i => MvPolynomial.eval x (w l i)
  have hmP_eval : ∀ x l i, MvPolynomial.eval x (mP l i) = Jac R' x l i := by
    intro x l i
    rw [hJ, Matrix.of_apply]
    simp only [mP, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hnP_eval : ∀ x, MvPolynomial.eval x nP = ∑ j, x j * x j := by
    intro x
    simp [nP, map_sum, map_mul]
  -- W(-x) = W(x) and Continuity of W
  have hW_even : ∀ x, W (-x) = W x := by
    intro x
    ext l i
    have em : ∀ p q, MvPolynomial.eval (-x) (mP p q) = MvPolynomial.eval x (mP p q) := by
      intro p q
      simp only [mP, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.neg_apply]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have en : MvPolynomial.eval (-x) nP = MvPolynomial.eval x nP := by
      simp only [hnP_eval, Pi.neg_apply, neg_mul_neg]
    simp only [W, Matrix.of_apply, hw, map_mul, map_sub, map_sum, MvPolynomial.eval_C, em, en]
  have hW_cont : Continuous W := by
    refine continuous_matrix fun l i => ?_
    have hexpr : (fun x => W x l i) = fun x => ((a * (a - b))⁻¹) *
        ((∑ r : Fin 8, Jac R' x l r * Jac R' x r i) -
          b * (∑ j : Fin 8, x j * x j) * Jac R' x l i) := by
      funext x
      simp only [W, Matrix.of_apply, hw, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
        hmP_eval, hnP_eval]
    rw [hexpr]
    simp only [hJ, Matrix.of_apply]
    fun_prop
  -- On the unit sphere, W u = E t₁ u
  have hW_eq_E : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → W u = E t₁ u := by
    intro u hu
    obtain ⟨hE, horth, htot⟩ := hD u hu
    have hsum3 : ∑ t ∈ σ, E t u = E t₁ u + E t₂ u + E t₀ u := by
      have h1 : t₁ ∉ ({t₂, t₀} : Finset ℝ) := by simp [ht12, ht10]
      rw [hσ, Finset.sum_insert h1, Finset.sum_pair ht20, add_assoc]
    rw [hsum3] at htot
    have hJR : Jac R u = t₁ • E t₁ u + t₂ • E t₂ u + t₀ • E t₀ u := by
      conv_lhs => rw [← mul_tan (jac_self hJ hR u), ← htot]
      rw [Matrix.mul_add, Matrix.mul_add, hJ R u, (hE t₁ ht1_mem).2.2.2,
        (hE t₂ ht2_mem).2.2.2, (hE t₀ ht0_mem).2.2.2]
    have hJR' : Jac R' u = a • E t₁ u + b • E t₂ u := by
      have heq : R' = fun i j k l => 1 * (R i j k l - t₀ * KT i j k l) :=
        funext fun i => funext fun j => funext fun k => funext fun l => hR'_def i j k l
      rw [heq, jac_comb hJ, one_smul, kt_jac hJ hK hu, ← htot, hJR]
      dsimp only [a, b]
      module
    have hquad : ((a * (a - b))⁻¹) • (Jac R' u * Jac R' u - b • Jac R' u) = E t₁ u := by
      have e11 := (hE t₁ ht1_mem).2.1
      have e22 := (hE t₂ ht2_mem).2.1
      have e12 := horth t₁ ht1_mem t₂ ht2_mem ht12
      have e21 := horth t₂ ht2_mem t₁ ht1_mem ht12.symm
      have hsq : Jac R' u * Jac R' u - b • Jac R' u = (a * (a - b)) • E t₁ u := by
        rw [hJR']
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          e11, e22, e12, e21, smul_zero, add_zero, zero_add]
        module
      rw [hsq, smul_smul, inv_mul_cancel₀ hab_mul, one_smul]
    rw [← hquad]
    ext l i
    simp only [W, Matrix.of_apply, hw, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
      hmP_eval, hnP_eval, hu, mul_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      smul_eq_mul]
  have hW_u0 : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (W u).mulVec u = 0 := by
    intro u hu
    have hw_mat : W u = ((a * (a - b))⁻¹) • (Jac R' u * Jac R' u - b • Jac R' u) := by
      ext l i
      simp only [W, Matrix.of_apply, hw, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
        hmP_eval, hnP_eval, hu, mul_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        smul_eq_mul]
    rw [hw_mat, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, jac_self hJ hR' u]
    simp
  have hW_props : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (W u).transpose = W u ∧ W u * W u = W u ∧ (W u).mulVec u = 0 ∧ (W u).trace = 2 := by
    intro u hu
    obtain ⟨hE, _, _⟩ := hD u hu
    have h1 := hE t₁ ht1_mem
    refine ⟨?_, ?_, hW_u0 u hu, ?_⟩
    · rw [hW_eq_E u hu]; exact h1.1
    · rw [hW_eq_E u hu]; exact h1.2.1
    · rw [hW_eq_E u hu, h1.2.2.1, hm_t1]; norm_num
  obtain ⟨s₁, s₂, hs1c, hs2c, hs_odd, hs_sec⟩ :=
    hH1 W hW_cont.continuousOn (fun u _ => hW_even u)
      (fun u hu => (hW_props u hu).1)
      (fun u hu => (hW_props u hu).2.1)
      (fun u hu => (hW_props u hu).2.2.1)
      (fun u hu => (hW_props u hu).2.2.2)
  obtain ⟨d, P₁, P₂, hd_odd, hP1_hom, hP2_hom, hP_props⟩ :=
    hH2 w s₁ s₂ hw_hom (fun u hu => ⟨(hW_props u hu).1, (hW_props u hu).2.1⟩)
      hs1c hs2c hs_odd hs_sec
  obtain ⟨A, B, hAB⟩ :=
    hH3 w d P₁ P₂ hw_hom hW_props hd_odd hP1_hom hP2_hom hP_props
  obtain ⟨S, hS_curv, hS_jac⟩ := curv_of_two_linear hAB hW_u0
  refine ⟨t₁, ht1_mem, S, hS_curv, fun u hu => ?_⟩
  rw [hS_jac u hu]
  exact hW_eq_E u hu

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
