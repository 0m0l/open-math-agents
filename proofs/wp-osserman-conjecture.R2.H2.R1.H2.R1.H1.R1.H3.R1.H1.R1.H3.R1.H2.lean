import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-
Proof of H2: Stone-Weierstrass polynomial approximation on the compact unit sphere S^7 in R^8,
odd-degree homogenization via powers of the squared Euclidean norm polynomial, projection onto the
image of the degree-4 projection matrix W, and polynomial Gram-Schmidt orthogonalization.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

open scoped BigOperators

/-- The unit sphere in R^8 is compact. -/
lemma isCompact_unitSphere : IsCompact {u : Fin 8 → ℝ | ∑ i, u i * u i = 1} := by
  have hClosed : IsClosed {u : Fin 8 → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin 8 → ℝ) 1).of_isClosed_subset hClosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have hle : u i * u i ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  have habs : |u i| * |u i| ≤ 1 := by
    rw [abs_mul_abs_self]
    exact hle
  nlinarith [abs_nonneg (u i)]

/-- Stone-Weierstrass polynomial approximation of a continuous real-valued function on S^7. -/
lemma exists_poly_approx {f : (Fin 8 → ℝ) → ℝ}
    (hf : ContinuousOn f {u : Fin 8 → ℝ | ∑ i, u i * u i = 1}) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 8) ℝ,
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → |MvPolynomial.eval u p - f u| < ε := by
  let U := {u : Fin 8 → ℝ // ∑ i, u i * u i = 1}
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitSphere
  let coord : Fin 8 → C(U, ℝ) :=
    fun i => ⟨fun u => u.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let ev : MvPolynomial (Fin 8) ℝ →ₐ[ℝ] C(U, ℝ) := MvPolynomial.aeval coord
  have hev : ∀ (p : MvPolynomial (Fin 8) ℝ) (u : U), ev p u = MvPolynomial.eval u.1 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro u
      simp [ev, Algebra.algebraMap_eq_smul_one]
    | add p q hp hq =>
      intro u
      simp [map_add, hp u, hq u]
    | mul_X p i hp =>
      intro u
      simp [map_mul, hp u, ev, coord]
  have hsep : ev.range.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := Function.ne_iff.mp hval
    refine ⟨_, ⟨ev (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [hev] using hi
  have hfc : Continuous (fun u : U => f u.1) := hf.domRestrict
  obtain ⟨⟨g, ⟨p, rfl⟩⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      ev.range hsep (fun u : U => f u.1) hfc ε hε
  refine ⟨p, fun u hu => ?_⟩
  simpa [hev, Real.norm_eq_abs] using hg ⟨u, hu⟩

/-- Evaluating a homogeneous polynomial of degree m at -x multiplies its value by (-1)^m. -/
lemma eval_neg_of_isHomogeneous {m : ℕ} {φ : MvPolynomial (Fin 8) ℝ}
    (hφ : φ.IsHomogeneous m) (x : Fin 8 → ℝ) :
    MvPolynomial.eval (-x) φ = (-1 : ℝ) ^ m * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : m = ∑ i ∈ d.support, d i := hφ.degree_eq_sum_deg_support hd
  have hprod : (∏ i ∈ d.support, (-x i) ^ d i) =
      (-1 : ℝ) ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, x i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, neg_one_mul]
  change φ.coeff d * ∏ i ∈ d.support, (-x i) ^ d i = _
  rw [hprod, ← hdeg]
  ring

/-- Splitting a sum over `Finset.range (2 * n)` into even and odd indices. -/
lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m =
      (∑ k ∈ Finset.range n, f (2 * k)) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

/-- The squared Euclidean norm polynomial on R^8. -/
noncomputable def normSqPoly : MvPolynomial (Fin 8) ℝ :=
  ∑ j : Fin 8, MvPolynomial.X j * MvPolynomial.X j

lemma normSqPoly_isHomogeneous : normSqPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (MvPolynomial.isHomogeneous_X ℝ j).mul (MvPolynomial.isHomogeneous_X ℝ j)

lemma eval_normSqPoly {u : Fin 8 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u normSqPoly = 1 := by
  unfold normSqPoly
  simp [map_sum, hu]

/-- Odd homogenization of a polynomial p to homogeneous degree `2 * N + 1`. -/
noncomputable def oddHomog (N : ℕ) (p : MvPolynomial (Fin 8) ℝ) : MvPolynomial (Fin 8) ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.homogeneousComponent (2 * k + 1) p * normSqPoly ^ (N - k)

lemma oddHomog_isHomogeneous (N : ℕ) (p : MvPolynomial (Fin 8) ℝ) :
    (oddHomog N p).IsHomogeneous (2 * N + 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.homogeneousComponent (2 * k + 1) p).IsHomogeneous (2 * k + 1) :=
    MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p
  have h2 : (normSqPoly ^ (N - k)).IsHomogeneous (2 * (N - k)) :=
    normSqPoly_isHomogeneous.pow (N - k)
  have hdeg : (2 * k + 1) + 2 * (N - k) = 2 * N + 1 := by omega
  rw [← hdeg]
  exact h1.mul h2

lemma eval_oddHomog_on_sphere {N : ℕ} {p : MvPolynomial (Fin 8) ℝ}
    (hp : p.totalDegree ≤ N) {u : Fin 8 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u (oddHomog N p) =
      (MvPolynomial.eval u p - MvPolynomial.eval (-u) p) / 2 := by
  have hdecomp : ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p = p := by
    have hsub : ∑ m ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent m p =
        ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm1 hm2 => ?_
      rw [Finset.mem_range] at hm1 hm2
      exact MvPolynomial.homogeneousComponent_eq_zero m p (by omega)
    rw [← hsub, MvPolynomial.sum_homogeneousComponent p]
  have hev_pos : MvPolynomial.eval u p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) +
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
  have hev_neg : MvPolynomial.eval (-u) p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) -
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
    have h_even : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k) p) =
        ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k) p) u,
        pow_mul]
      norm_num
    have h_odd : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k + 1) p) =
        - ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p) u,
        pow_add, pow_mul]
      norm_num
    rw [h_even, h_odd, sub_eq_add_neg]
  have hodd_sum : MvPolynomial.eval u (oddHomog N p) =
      ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
    unfold oddHomog
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, eval_normSqPoly hu, one_pow, mul_one]
  rw [hodd_sum, hev_pos, hev_neg]
  ring

/-- An orthogonal projection matrix does not increase the squared Euclidean norm. -/
lemma proj_norm_sq_le {W : Matrix (Fin 8) (Fin 8) ℝ}
    (hWt : W.transpose = W) (hW2 : W * W = W) (δ : Fin 8 → ℝ) :
    ∑ i, (W.mulVec δ i) * (W.mulVec δ i) ≤ ∑ i, δ i * δ i := by
  have hdot : δ ⬝ᵥ W.mulVec δ = W.mulVec δ ⬝ᵥ W.mulVec δ := by
    conv_lhs => rw [← hW2, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt]
  have hdot' : ∑ i, δ i * W.mulVec δ i = ∑ i, W.mulVec δ i * W.mulVec δ i := hdot
  have hnonneg : 0 ≤ ∑ i : Fin 8, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : ∑ i : Fin 8, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
      (∑ i, δ i * δ i) - 2 * (∑ i, δ i * W.mulVec δ i) +
        ∑ i, W.mulVec δ i * W.mulVec δ i := by
    have hpt : ∀ i : Fin 8, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
        (δ i * δ i - 2 * (δ i * W.mulVec δ i)) + W.mulVec δ i * W.mulVec δ i := fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Elementary sum-of-squares bounds on perturbed orthonormal vectors. -/
lemma approx_orthonormal_bounds {r₁ r₂ s₁ s₂ : Fin 8 → ℝ}
    (hs1 : ∑ i, s₁ i * s₁ i = 1) (hs2 : ∑ i, s₂ i * s₂ i = 1)
    (hs12 : ∑ i, s₁ i * s₂ i = 0)
    (he1 : ∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i) < 1 / 100)
    (he2 : ∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i) < 1 / 100) :
    (49 : ℝ) / 100 ≤ ∑ i, r₁ i * r₁ i ∧
    (49 : ℝ) / 100 ≤ ∑ i, r₂ i * r₂ i ∧
    -(43 : ℝ) / 200 < ∑ i, r₁ i * r₂ i ∧
    ∑ i, r₁ i * r₂ i < 43 / 200 := by
  have hsq1 : 0 ≤ ∑ i : Fin 8, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid1 : ∑ i : Fin 8, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
      2 * (∑ i, r₁ i * r₁ i) + 2 * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) -
        ∑ i, s₁ i * s₁ i := by
    have hpt : ∀ i : Fin 8, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
        (2 * (r₁ i * r₁ i) + 2 * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) - s₁ i * s₁ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq2 : 0 ≤ ∑ i : Fin 8, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid2 : ∑ i : Fin 8, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
      2 * (∑ i, r₂ i * r₂ i) + 2 * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) -
        ∑ i, s₂ i * s₂ i := by
    have hpt : ∀ i : Fin 8, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
        (2 * (r₂ i * r₂ i) + 2 * ((r₂ i - s₂ i) * (r₂ i - s₂ i))) - s₂ i * s₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_cross : 0 ≤ ∑ i : Fin 8,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 - 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 - 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) - (r₂ i - s₂ i))
      linarith
  have hid_pos : ∑ i : Fin 8,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) =
      ((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) +
       ∑ i, s₁ i * s₂ i) - ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 8,
        (s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) + s₁ i * s₂ i) - r₁ i * r₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hneg_cross : 0 ≤ ∑ i : Fin 8,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 + 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 + 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) + (r₂ i - s₂ i))
      linarith
  have hid_neg : ∑ i : Fin 8,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) =
      (((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i))) -
       ∑ i, s₁ i * s₂ i) + ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 8,
        (s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) - s₁ i * s₂ i) + r₁ i * r₂ i :=
      fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2

open scoped BigOperators in
open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2 in
theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro w s₁ s₂ hw hWproj hs₁ hs₂ hodd horth
  have h1_ex : ∀ i : Fin 8, ∃ p : MvPolynomial (Fin 8) ℝ,
      ∀ u : Fin 8 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₁ u i| < 1 / 32 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₁) (by norm_num)
  have h2_ex : ∀ i : Fin 8, ∃ p : MvPolynomial (Fin 8) ℝ,
      ∀ u : Fin 8 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₂ u i| < 1 / 32 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₂) (by norm_num)
  choose p₁_raw hp₁_raw using h1_ex
  choose p₂_raw hp₂_raw using h2_ex
  let N : ℕ := (∑ i : Fin 8, (p₁_raw i).totalDegree) + ∑ i : Fin 8, (p₂_raw i).totalDegree
  have hdeg1 : ∀ i : Fin 8, (p₁_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₁_raw i).totalDegree ≤ ∑ j : Fin 8, (p₁_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 8 => (p₁_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hdeg2 : ∀ i : Fin 8, (p₂_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₂_raw i).totalDegree ≤ ∑ j : Fin 8, (p₂_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 8 => (p₂_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let S₁ : Fin 8 → MvPolynomial (Fin 8) ℝ := fun i => oddHomog N (p₁_raw i)
  let S₂ : Fin 8 → MvPolynomial (Fin 8) ℝ := fun i => oddHomog N (p₂_raw i)
  let K : ℕ := 4 + (2 * N + 1)
  let R₁ : Fin 8 → MvPolynomial (Fin 8) ℝ := fun l => ∑ j : Fin 8, w l j * S₁ j
  let R₂ : Fin 8 → MvPolynomial (Fin 8) ℝ := fun l => ∑ j : Fin 8, w l j * S₂ j
  have hR1_hom : ∀ l : Fin 8, (R₁ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₁_raw j))
  have hR2_hom : ∀ l : Fin 8, (R₂ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₂_raw j))
  let d : ℕ := (K + K) + K
  let P₁ : Fin 8 → MvPolynomial (Fin 8) ℝ :=
    fun i => (∑ j : Fin 8, R₂ j * R₂ j) * R₁ i - (∑ j : Fin 8, R₁ j * R₂ j) * R₂ i
  let P₂ : Fin 8 → MvPolynomial (Fin 8) ℝ :=
    fun i => (∑ j : Fin 8, R₂ j * R₂ j) * R₂ i
  have hd_odd : Odd d := ⟨3 * N + 7, by dsimp [d, K]; omega⟩
  have hsum22_hom : (∑ j : Fin 8, R₂ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR2_hom j).mul (hR2_hom j)
  have hsum12_hom : (∑ j : Fin 8, R₁ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR1_hom j).mul (hR2_hom j)
  have hP1_hom : ∀ i : Fin 8, (P₁ i).IsHomogeneous d := fun i =>
    (hsum22_hom.mul (hR1_hom i)).sub (hsum12_hom.mul (hR2_hom i))
  have hP2_hom : ∀ i : Fin 8, (P₂ i).IsHomogeneous d := fun i =>
    hsum22_hom.mul (hR2_hom i)
  refine ⟨d, P₁, P₂, hd_odd, hP1_hom, hP2_hom, ?_⟩
  intro u hu
  set W : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun l i => MvPolynomial.eval u (w l i)
  obtain ⟨hWt, hW2⟩ := hWproj u hu
  have hWt' : W.transpose = W := hWt
  have hW2' : W * W = W := hW2
  obtain ⟨hs1_norm, hs2_norm, hs12_orth, hWs1, hWs2⟩ := horth u hu
  have hnegu : ∑ i : Fin 8, (-u) i * (-u) i = 1 := by
    simpa using hu
  let q₁ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (S₁ i)
  let q₂ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (S₂ i)
  have hq1_bound : ∀ i : Fin 8, |q₁ i - s₁ u i| < 1 / 32 := by
    intro i
    have hpos := hp₁_raw i u hu
    have hneg := hp₁_raw i (-u) hnegu
    have hodd1 : s₁ (-u) i = -s₁ u i := by
      rw [(hodd u hu).1]
      rfl
    rw [hodd1] at hneg
    have hev : q₁ i = (MvPolynomial.eval u (p₁_raw i) - MvPolynomial.eval (-u) (p₁_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg1 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq2_bound : ∀ i : Fin 8, |q₂ i - s₂ u i| < 1 / 32 := by
    intro i
    have hpos := hp₂_raw i u hu
    have hneg := hp₂_raw i (-u) hnegu
    have hodd2 : s₂ (-u) i = -s₂ u i := by
      rw [(hodd u hu).2]
      rfl
    rw [hodd2] at hneg
    have hev : q₂ i = (MvPolynomial.eval u (p₂_raw i) - MvPolynomial.eval (-u) (p₂_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg2 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq1_sq : ∑ i : Fin 8, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 8, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) <
        ∑ _i : Fin 8, ((1 : ℝ) / 32) * (1 / 32) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq1_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 8, ((1 : ℝ) / 32) * (1 / 32)) = 1 / 128 := by norm_num
    linarith
  have hq2_sq : ∑ i : Fin 8, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 8, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) <
        ∑ _i : Fin 8, ((1 : ℝ) / 32) * (1 / 32) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq2_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 8, ((1 : ℝ) / 32) * (1 / 32)) = 1 / 128 := by norm_num
    linarith
  let r₁ : Fin 8 → ℝ := fun l => MvPolynomial.eval u (R₁ l)
  let r₂ : Fin 8 → ℝ := fun l => MvPolynomial.eval u (R₂ l)
  have hr1_eq : r₁ = W.mulVec q₁ := by
    ext l
    simp [r₁, R₁, q₁, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hr2_eq : r₂ = W.mulVec q₂ := by
    ext l
    simp [r₂, R₂, q₂, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hWr1 : W.mulVec r₁ = r₁ := by
    rw [hr1_eq, Matrix.mulVec_mulVec, hW2]
  have hWr2 : W.mulVec r₂ = r₂ := by
    rw [hr2_eq, Matrix.mulVec_mulVec, hW2]
  have hr1_diff : r₁ - s₁ u = W.mulVec (q₁ - s₁ u) := by
    rw [hr1_eq, Matrix.mulVec_sub, hWs1]
  have hr2_diff : r₂ - s₂ u = W.mulVec (q₂ - s₂ u) := by
    rw [hr2_eq, Matrix.mulVec_sub, hWs2]
  have hr1_sq : ∑ i : Fin 8, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 8, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i ≤
        ∑ i : Fin 8, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) :=
      proj_norm_sq_le hWt' hW2' (q₁ - s₁ u)
    have heq : ∑ i : Fin 8, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) =
        ∑ i : Fin 8, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₁ i - s₁ u i = W.mulVec (q₁ - s₁ u) i := congrFun hr1_diff i
      rw [hi]
    linarith
  have hr2_sq : ∑ i : Fin 8, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 8, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i ≤
        ∑ i : Fin 8, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) :=
      proj_norm_sq_le hWt' hW2' (q₂ - s₂ u)
    have heq : ∑ i : Fin 8, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) =
        ∑ i : Fin 8, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₂ i - s₂ u i = W.mulVec (q₂ - s₂ u) i := congrFun hr2_diff i
      rw [hi]
    linarith
  obtain ⟨hα, hβ, hγ1, hγ2⟩ :=
    approx_orthonormal_bounds hs1_norm hs2_norm hs12_orth hr1_sq hr2_sq
  let α : ℝ := ∑ j : Fin 8, r₁ j * r₁ j
  let β : ℝ := ∑ j : Fin 8, r₂ j * r₂ j
  let γ : ℝ := ∑ j : Fin 8, r₁ j * r₂ j
  let p₁ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
  let p₂ : Fin 8 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
  have hp1_val : ∀ i : Fin 8, p₁ i = β * r₁ i - γ * r₂ i := by
    intro i
    simp [p₁, P₁, β, γ, r₁, r₂, map_sub, map_mul, map_sum]
  have hp2_val : ∀ i : Fin 8, p₂ i = β * r₂ i := by
    intro i
    simp [p₂, P₂, β, r₂, map_mul, map_sum]
  have hp1_norm : ∑ i : Fin 8, p₁ i * p₁ i = β * (α * β - γ * γ) := by
    have hpt : ∀ i : Fin 8, p₁ i * p₁ i =
        (β * β * (r₁ i * r₁ i) - 2 * β * γ * (r₁ i * r₂ i)) + γ * γ * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i]
      ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β * α - 2 * β * γ * γ) + γ * γ * β = β * (α * β - γ * γ)
    ring
  have hp2_norm : ∑ i : Fin 8, p₂ i * p₂ i = β * β * β := by
    have hpt : ∀ i : Fin 8, p₂ i * p₂ i = (β * β) * (r₂ i * r₂ i) := by
      intro i
      rw [hp2_val i]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (β * β) * β = β * β * β
    ring
  have hp12_orth : ∑ i : Fin 8, p₁ i * p₂ i = 0 := by
    have hpt : ∀ i : Fin 8, p₁ i * p₂ i =
        (β * β) * (r₁ i * r₂ i) - (β * γ) * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i, hp2_val i]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β) * γ - (β * γ) * β = 0
    ring
  have hp1_vec : p₁ = β • r₁ - γ • r₂ := by
    ext i
    exact hp1_val i
  have hp2_vec : p₂ = β • r₂ := by
    ext i
    exact hp2_val i
  have hWp1 : W.mulVec p₁ = p₁ := by
    rw [hp1_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hWr1, hWr2]
  have hWp2 : W.mulVec p₂ = p₂ := by
    rw [hp2_vec, Matrix.mulVec_smul, hWr2]
  change 0 < ∑ i, p₁ i * p₁ i ∧ 0 < ∑ i, p₂ i * p₂ i ∧
    ∑ i, p₁ i * p₂ i = 0 ∧ W.mulVec p₁ = p₁ ∧ W.mulVec p₂ = p₂
  have hα' : (49 : ℝ) / 100 ≤ α := hα
  have hβ' : (49 : ℝ) / 100 ≤ β := hβ
  have hγ1' : -(43 : ℝ) / 200 < γ := hγ1
  have hγ2' : γ < 43 / 200 := hγ2
  have hβ_pos : 0 < β := by linarith
  have hdet_pos : 0 < α * β - γ * γ := by nlinarith
  refine ⟨?_, ?_, hp12_orth, hWp1, hWp2⟩
  · rw [hp1_norm]
    exact mul_pos hβ_pos hdet_pos
  · rw [hp2_norm]
    exact mul_pos (mul_pos hβ_pos hβ_pos) hβ_pos
