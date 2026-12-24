import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-
Dimension 16, Jacobi operators of constant rank nu at most 5 after a scalar tangent part is subtracted:
the curvature tensor has a Clifford structure (Nikolayevsky, math/0204258, Proposition 1).
Steps: linear factorization J(u) = M(u) L M(u)^T for 3 nu < 16, a constant eigenspace for
(nu + 1)^2 < 64, reconstruction of anticommuting complex structures, polarization.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.A

open scoped BigOperators

section Helpers

variable {n : ℕ}

def normSq (u : Fin n → ℝ) : ℝ := ∑ i, u i * u i

lemma normSq_nonneg (u : Fin n → ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma eq_zero_of_normSq_zero {u : Fin n → ℝ} (h : normSq u = 0) : u = 0 := by
  funext i
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).1 h i
      (Finset.mem_univ i))

lemma normSq_smul (r : ℝ) (u : Fin n → ℝ) : normSq (fun i => r * u i) = (r * r) * normSq u := by
  unfold normSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma normSq_add_smul (x u : Fin n → ℝ) (t : ℝ) :
    normSq (fun i => x i + t * u i) =
      normSq x + 2 * t * dotProduct u x + t ^ 2 * normSq u := by
  unfold normSq dotProduct
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cubic_coeffs_zero {c0 c1 c2 c3 : ℝ}
    (h : ∀ t : ℝ, c0 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 = 0) :
    c1 = 0 ∧ c2 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  exact ⟨by linarith, by linarith⟩

lemma quartic_coeffs_zero {c0 c1 c2 c3 c4 : ℝ}
    (h : ∀ t : ℝ, c0 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma vecMulVec_mulVec (x y u : Fin n → ℝ) :
    (Matrix.vecMulVec x y).mulVec u = (dotProduct y u) • x := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

lemma mul_vecMulVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) (a b : Fin n) :
    (A * Matrix.vecMulVec x y) a b = A.mulVec x a * y b := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, ← Finset.sum_mul,
    ← mul_assoc]

lemma vecMulVec_mul_symm_apply {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (x y : Fin n → ℝ) (a b : Fin n) :
    (Matrix.vecMulVec x y * A) a b = x a * A.mulVec y b := by
  have hs : ∀ k, A k b = A b k := fun k => by
    have := congrFun (congrFun hA b) k
    simpa using this
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, hs, mul_assoc,
    ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Orthogonal diagonalization of a real symmetric matrix. -/
lemma spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), V.transpose * V = 1 ∧ V * V.transpose = 1 ∧
      A = V * Matrix.diagonal d * V.transpose := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hs : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_star_mul_self _
  · rw [← hs]; exact Unitary.coe_mul_star_self _
  · rw [← hs]
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

/-- A symmetric idempotent matrix of trace 1 is the outer product of a unit vector. -/
lemma proj_rank1 {P : Matrix (Fin n) (Fin n) ℝ} (h1 : P.transpose = P) (h2 : P * P = P)
    (h3 : P.trace = 1) : ∃ w : Fin n → ℝ, normSq w = 1 ∧ P = Matrix.vecMulVec w w := by
  obtain ⟨V, d, hv1, hv2, hPd⟩ := spec h1
  have hd_idem : Matrix.diagonal (fun i => d i * d i) = Matrix.diagonal d := by
    have eq1 : V.transpose * (P * P) * V = V.transpose * P * V := by rw [h2]
    have lhs : V.transpose * ((V * Matrix.diagonal d * V.transpose) *
        (V * Matrix.diagonal d * V.transpose)) * V =
        Matrix.diagonal (fun i => d i * d i) := by
      have : (V * Matrix.diagonal d * V.transpose) * (V * Matrix.diagonal d * V.transpose) =
          V * (Matrix.diagonal d * ((V.transpose * V) * Matrix.diagonal d)) * V.transpose := by
        simp only [Matrix.mul_assoc]
      rw [this, hv1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      have e2 : V.transpose * (V * Matrix.diagonal (fun i => d i * d i) * V.transpose) * V =
          (V.transpose * V) * Matrix.diagonal (fun i => d i * d i) * (V.transpose * V) := by
        simp only [Matrix.mul_assoc]
      rw [e2, hv1, Matrix.one_mul, Matrix.mul_one]
    have rhs : V.transpose * (V * Matrix.diagonal d * V.transpose) * V = Matrix.diagonal d := by
      have : V.transpose * (V * Matrix.diagonal d * V.transpose) * V =
          (V.transpose * V) * Matrix.diagonal d * (V.transpose * V) := by
        simp only [Matrix.mul_assoc]
      rw [this, hv1, Matrix.one_mul, Matrix.mul_one]
    conv_lhs at eq1 => rw [hPd]
    rw [lhs] at eq1
    conv_rhs at eq1 => rw [hPd]
    rw [rhs] at eq1
    exact eq1
  have hd01 : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i
    have hi : d i * d i = d i := by
      have := congrFun (congrFun hd_idem i) i
      simpa using this
    have : d i * (d i - 1) = 0 := by linear_combination hi
    rcases mul_eq_zero.1 this with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1')
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
    rcases hd01 i with h | h <;> linarith
  have hd_sum : ∑ i, d i = 1 := by
    have : P.trace = (Matrix.diagonal d).trace := by
      rw [hPd, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hv1, Matrix.mul_one]
    rw [← h3, this, Matrix.trace_diagonal]
  have hex : ∃ k : Fin n, d k = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ i, d i = 0 := fun i => (hd01 i).resolve_right (hno i)
    simp [hall0] at hd_sum
  obtain ⟨k, hdk⟩ := hex
  have hother : ∀ i, i ≠ k → d i = 0 := by
    intro i hik
    have hsub : ({k, i} : Finset (Fin n)) ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hd_nonneg j)
    rw [hd_sum, Finset.sum_pair (Ne.symm hik), hdk] at hle
    have := hd_nonneg i
    linarith
  let w : Fin n → ℝ := fun a => V a k
  refine ⟨w, ?_, ?_⟩
  · have := congrFun (congrFun hv1 k) k
    simpa [normSq, w, Matrix.mul_apply] using this
  · rw [hPd]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vecMulVec_apply, w]
    have : ∀ i, V a i * d i * V b i = if i = k then V a k * V b k else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; rw [hdk, if_pos rfl]; ring
      · rw [hother i hik, if_neg hik]; ring
    simp [this]

end Helpers

section SingleFamily

variable {n : ℕ}

/-- Extension of symmetric bilinear rank-1 tangent projection properties to all of R^n. -/
lemma bil_basic {G : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ x y, G x y = G y x)
    (b2 : ∀ (r : ℝ) x y, G (fun i => r * x i) y = r • G x y)
    (b3 : ∀ x y z, G (fun i => x i + y i) z = G x z + G y z) :
    (∀ (r : ℝ) x y, G x (fun i => r * y i) = r • G x y) ∧
    (∀ x y z, G x (fun i => y i + z i) = G x y + G x z) ∧
    (∀ (r : ℝ) u, G (fun i => r * u i) (fun i => r * u i) = (r * r) • G u u) ∧
    (∀ x u (t : ℝ), G (fun i => x i + t * u i) (fun i => x i + t * u i) =
      G x x + (2 * t) • G u x + (t ^ 2) • G u u) := by
  have r_smul : ∀ (r : ℝ) x y, G x (fun i => r * y i) = r • G x y := fun r x y => by
    rw [b1, b2, b1]
  have r_add : ∀ x y z, G x (fun i => y i + z i) = G x y + G x z := fun x y z => by
    rw [b1, b3, b1 y x, b1 z x]
  refine ⟨r_smul, r_add, ?_, ?_⟩
  · intro r u
    rw [b2, r_smul, smul_smul]
  · intro x u t
    rw [b3, r_add, r_add, b2, r_smul, r_smul, b2, b1 x u]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma bil_all {G : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ x y, G x y = G y x)
    (b2 : ∀ (r : ℝ) x y, G (fun i => r * x i) y = r • G x y)
    (b3 : ∀ x y z, G (fun i => x i + y i) z = G x z + G y z)
    (b4 : ∀ u, normSq u = 1 → (G u u).transpose = G u u)
    (b5 : ∀ u, normSq u = 1 → G u u * G u u = G u u)
    (b6 : ∀ u, normSq u = 1 → (G u u).mulVec u = 0)
    (b7 : ∀ u, normSq u = 1 → (G u u).trace = 1) :
    (∀ x y, (G x y).transpose = G x y) ∧
    (∀ u, G u u * G u u = (normSq u) • G u u) ∧
    (∀ u, (G u u).mulVec u = 0) ∧
    (∀ u, (G u u).trace = normSq u) ∧
    (∀ u, ∃ z : Fin n → ℝ, normSq z = normSq u ∧ G u u = Matrix.vecMulVec z z) := by
  have bb := bil_basic b1 b2 b3
  have hG0 : G 0 0 = 0 := by
    have := bb.2.2.1 0 0
    have h0 : (fun i : Fin n => (0 : ℝ) * (0 : Fin n → ℝ) i) = 0 := by funext i; simp
    rw [h0, zero_mul, zero_smul] at this
    exact this
  have h_diag : ∀ u, (G u u).transpose = G u u ∧ G u u * G u u = (normSq u) • G u u ∧
      (G u u).mulVec u = 0 ∧ (G u u).trace = normSq u ∧
      (∃ z : Fin n → ℝ, normSq z = normSq u ∧ G u u = Matrix.vecMulVec z z) := by
    intro u
    by_cases hz : normSq u = 0
    · have hu0 := eq_zero_of_normSq_zero hz
      subst hu0
      refine ⟨by rw [hG0, Matrix.transpose_zero], by rw [hG0, hz]; simp,
        by rw [hG0]; simp, by rw [hG0, hz, Matrix.trace_zero],
        ⟨0, rfl, by rw [hG0]; ext a b; simp [Matrix.vecMulVec_apply]⟩⟩
    · have hp : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hz)
      set q := normSq u with hq
      set r := Real.sqrt q with hr
      have hrr : r * r = q := Real.mul_self_sqrt hp.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      let u1 : Fin n → ℝ := fun i => r⁻¹ * u i
      have hu1 : normSq u1 = 1 := by
        rw [normSq_smul, ← mul_inv, hrr, ← hq, inv_mul_cancel₀ hp.ne']
      have hu_eq : u = fun i => r * u1 i := by
        funext i; dsimp only [u1]; rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
      have hGu : G u u = q • G u1 u1 := by
        conv_lhs => rw [hu_eq]
        rw [bb.2.2.1 r u1, hrr]
      obtain ⟨w, hw1, hGw⟩ := proj_rank1 (b4 u1 hu1) (b5 u1 hu1) (b7 u1 hu1)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hGu, Matrix.transpose_smul, b4 u1 hu1]
      · rw [hGu, Matrix.smul_mul, Matrix.mul_smul, b5 u1 hu1, smul_smul]
      · rw [hGu, Matrix.smul_mulVec]
        have : (G u1 u1).mulVec u = r • (G u1 u1).mulVec u1 := by
          conv_lhs => rw [hu_eq]
          change (G u1 u1).mulVec (r • u1) = r • (G u1 u1).mulVec u1
          rw [Matrix.mulVec_smul]
        rw [this, b6 u1 hu1, smul_zero, smul_zero]
      · rw [hGu, Matrix.trace_smul, b7 u1 hu1, smul_eq_mul, mul_one]
      · refine ⟨fun i => r * w i, ?_, ?_⟩
        · rw [normSq_smul, hrr, hw1, mul_one]
        · rw [hGu, hGw]
          ext a b
          simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ← hrr]
          ring
  refine ⟨?_, fun u => (h_diag u).2.1, fun u => (h_diag u).2.2.1, fun u => (h_diag u).2.2.2.1,
    fun u => (h_diag u).2.2.2.2⟩
  intro x y
  have hxy := (h_diag (fun i => x i + (1 : ℝ) * y i)).1
  have hx := (h_diag x).1
  have hy := (h_diag y).1
  have exp := bb.2.2.2 x y 1
  simp only [one_pow, one_smul, mul_one] at exp hxy
  rw [exp, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, hx, hy, b1 y x] at hxy
  have h2 : (2 : ℝ) • (G x y).transpose = (2 : ℝ) • G x y := by
    ext a b
    have := congrFun (congrFun hxy a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linarith
  exact smul_right_injective _ (two_ne_zero' ℝ) h2

/-- Line expansion identities at a unit base pair (x, w) with G x x = w w^T. -/
lemma pair_identities {G : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ x y, G x y = G y x)
    (b2 : ∀ (r : ℝ) x y, G (fun i => r * x i) y = r • G x y)
    (b3 : ∀ x y z, G (fun i => x i + y i) z = G x z + G y z)
    (hGtr : ∀ x y, (G x y).transpose = G x y)
    (hGsq : ∀ u, G u u * G u u = (normSq u) • G u u)
    (hGann : ∀ u, (G u u).mulVec u = 0)
    {x w : Fin n → ℝ} (hx : normSq x = 1) (hw : normSq w = 1)
    (hGx : G x x = Matrix.vecMulVec w w) (u : Fin n → ℝ) :
    let v : Fin n → ℝ := fun a => 2 * (G u x).mulVec w a - dotProduct u x * w a
    dotProduct w x = 0 ∧
    dotProduct w v = dotProduct u x ∧
    (2 : ℝ) • G u x = Matrix.vecMulVec v w + Matrix.vecMulVec w v ∧
    dotProduct v x = -dotProduct u w ∧
    (G u u).mulVec x = -(dotProduct w u) • v - (dotProduct v u) • w ∧
    (Matrix.vecMulVec w w * G u u + G u u * Matrix.vecMulVec w w +
      (4 : ℝ) • (G u x * G u x) =
        G u u + (4 * dotProduct u x) • G u x + (normSq u) • Matrix.vecMulVec w w) ∧
    (G u u * G u x + G u x * G u u =
      (dotProduct u x) • G u u + (normSq u) • G u x) := by
  intro v
  have bb := bil_basic b1 b2 b3
  have hw_dot : dotProduct w w = 1 := hw
  have hwx : dotProduct w x = 0 := by
    have h0 := hGann x
    rw [hGx, vecMulVec_mulVec] at h0
    have := congrArg (dotProduct w) h0
    simp only [dotProduct_smul, dotProduct_zero, smul_eq_mul, hw_dot, mul_one] at this
    exact this
  let F0 := Matrix.vecMulVec w w
  let B := G u x
  let Fu := G u u
  let α := dotProduct u x
  let N := normSq u
  have h_quartic :
      (F0 * B + B * F0 = B + α • F0) ∧
      (F0 * Fu + Fu * F0 + (4 : ℝ) • (B * B) = Fu + (4 * α) • B + N • F0) ∧
      (Fu * B + B * Fu = α • Fu + N • B) := by
    have entry : ∀ a b,
        (2 * ((F0 * B + B * F0) a b - (B + α • F0) a b) = 0) ∧
        ((F0 * Fu + Fu * F0 + (4 : ℝ) • (B * B)) a b -
          (Fu + (4 * α) • B + N • F0) a b = 0) ∧
        (2 * ((Fu * B + B * Fu) a b - (α • Fu + N • B) a b) = 0) := by
      intro a b
      refine quartic_coeffs_zero (c0 := (F0 * F0) a b - F0 a b)
        (c4 := (Fu * Fu) a b - (N • Fu) a b) (fun t => ?_)
      have hsq_t := congrFun (congrFun (hGsq (fun i => x i + t * u i)) a) b
      rw [bb.2.2.2 x u t, normSq_add_smul, hx, hGx] at hsq_t
      have eq0 : ((F0 + (2 * t) • B + (t ^ 2) • Fu) *
          (F0 + (2 * t) • B + (t ^ 2) • Fu)) a b -
          ((1 + 2 * t * α + t ^ 2 * N) • (F0 + (2 * t) • B + (t ^ 2) • Fu)) a b = 0 :=
        sub_eq_zero.2 hsq_t
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at eq0 ⊢
      linarith
    refine ⟨?_, ?_, ?_⟩
    · ext a b; have := (entry a b).1; linarith
    · ext a b; have := (entry a b).2.1; linarith
    · ext a b; have := (entry a b).2.2; linarith
  have h_cubic :
      (F0.mulVec u + (2 : ℝ) • B.mulVec x = 0) ∧
      ((2 : ℝ) • B.mulVec u + Fu.mulVec x = 0) := by
    have entry : ∀ a,
        ((F0.mulVec u + (2 : ℝ) • B.mulVec x) a = 0) ∧
        (((2 : ℝ) • B.mulVec u + Fu.mulVec x) a = 0) := by
      intro a
      refine cubic_coeffs_zero (c0 := (F0.mulVec x) a) (c3 := (Fu.mulVec u) a) (fun t => ?_)
      have hann_t := congrFun (hGann (fun i => x i + t * u i)) a
      rw [bb.2.2.2 x u t, hGx] at hann_t
      change ((F0 + (2 * t) • B + (t ^ 2) • Fu).mulVec (x + t • u)) a = 0 at hann_t
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hann_t ⊢
      linarith
    refine ⟨funext fun a => (entry a).1, funext fun a => (entry a).2⟩
  -- Entrywise expansion of F0 * B + B * F0 = B + α • F0
  have hBtr : B.transpose = B := hGtr u x
  have hBw_eq : ∀ a b, w a * B.mulVec w b + B.mulVec w a * w b = B a b + α * (w a * w b) := by
    intro a b
    have h1 := congrFun (congrFun h_quartic.1 a) b
    dsimp only [F0] at h1
    rw [Matrix.add_apply, vecMulVec_mul_symm_apply hBtr, mul_vecMulVec_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at h1
    exact h1
  have h_wBw : dotProduct w (B.mulVec w) = α := by
    have hvec : ∀ a, w a * dotProduct w (B.mulVec w) + B.mulVec w a = B.mulVec w a + α * w a := by
      intro a
      have hsum : ∑ b, (w a * B.mulVec w b + B.mulVec w a * w b) * w b =
          ∑ b, (B a b + α * (w a * w b)) * w b :=
        Finset.sum_congr rfl fun b _ => by rw [hBw_eq a b]
      have lhs_s : ∑ b, (w a * B.mulVec w b + B.mulVec w a * w b) * w b =
          w a * dotProduct w (B.mulVec w) + B.mulVec w a * normSq w := by
        unfold dotProduct normSq
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      have rhs_s : ∑ b, (B a b + α * (w a * w b)) * w b =
          B.mulVec w a + α * w a * normSq w := by
        unfold Matrix.mulVec dotProduct normSq
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [lhs_s, rhs_s, hw, mul_one, mul_one] at hsum
      exact hsum
    have hsum2 : ∑ a, w a * (w a * dotProduct w (B.mulVec w)) = ∑ a, w a * (α * w a) :=
      Finset.sum_congr rfl fun a _ => by
        have hwa : w a * dotProduct w (B.mulVec w) = α * w a := by linarith [hvec a]
        linear_combination w a * hwa
    have e1 : ∑ a, w a * (w a * dotProduct w (B.mulVec w)) =
        normSq w * dotProduct w (B.mulVec w) := by
      unfold normSq; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ a, w a * (α * w a) = normSq w * α := by
      unfold normSq; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, hw, one_mul, one_mul] at hsum2
    exact hsum2
  have h_wv : dotProduct w v = α := by
    change ∑ a, w a * (2 * B.mulVec w a - α * w a) = α
    have : ∑ a, w a * (2 * B.mulVec w a - α * w a) =
        2 * dotProduct w (B.mulVec w) - α * normSq w := by
      unfold dotProduct normSq
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, h_wBw, hw]
    ring
  have h_2B : (2 : ℝ) • B = Matrix.vecMulVec v w + Matrix.vecMulVec w v := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul, v]
    linarith [hBw_eq a b]
  have h_2B_mulVec : ∀ y : Fin n → ℝ,
      (2 : ℝ) • B.mulVec y = (dotProduct w y) • v + (dotProduct v y) • w := by
    intro y
    have : ((2 : ℝ) • B).mulVec y = (Matrix.vecMulVec v w + Matrix.vecMulVec w v).mulVec y := by
      rw [h_2B]
    rwa [Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec] at this
  have h_vx : dotProduct v x = -dotProduct u w := by
    have hc1 := h_cubic.1
    rw [h_2B_mulVec x, hwx, zero_smul, zero_add] at hc1
    change (Matrix.vecMulVec w w).mulVec u + (dotProduct v x) • w = 0 at hc1
    rw [vecMulVec_mulVec] at hc1
    have := congrArg (dotProduct w) hc1
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul, hw_dot,
      mul_one, dotProduct_comm w u] at this
    linarith
  have h_Fux : Fu.mulVec x = -(dotProduct w u) • v - (dotProduct v u) • w := by
    have hc2 := h_cubic.2
    rw [h_2B_mulVec u] at hc2
    funext a
    have := congrFun hc2 a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at this ⊢
    linarith
  exact ⟨hwx, h_wv, h_2B, h_vx, h_Fux, h_quartic.2.1, h_quartic.2.2⟩

/-- Full reconstruction of a single orthogonal complex structure J from one quadratic rank-1
tangent projection family G. -/
lemma single_family (hn : 2 ≤ n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ x y, G x y = G y x)
    (b2 : ∀ (r : ℝ) x y, G (fun i => r * x i) y = r • G x y)
    (b3 : ∀ x y z, G (fun i => x i + y i) z = G x z + G y z)
    (b4 : ∀ u, normSq u = 1 → (G u u).transpose = G u u)
    (b5 : ∀ u, normSq u = 1 → G u u * G u u = G u u)
    (b6 : ∀ u, normSq u = 1 → (G u u).mulVec u = 0)
    (b7 : ∀ u, normSq u = 1 → (G u u).trace = 1) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J.transpose = -J ∧
      J * J = -1 ∧
      ∀ u, G u u = Matrix.vecMulVec (J.mulVec u) (J.mulVec u) := by
  obtain ⟨hGtr, hGsq, hGann, hGtrace, hGrank1⟩ := bil_all b1 b2 b3 b4 b5 b6 b7
  let e0 : Fin n → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
  have he0 : normSq e0 = 1 := by simp [normSq, e0]
  obtain ⟨w0, hw0, hGe0⟩ := hGrank1 e0
  rw [he0] at hw0
  let v : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun u a => 2 * (G u e0).mulVec w0 a - dotProduct u e0 * w0 a
  have pi0 := fun u => pair_identities b1 b2 b3 hGtr hGsq hGann he0 hw0 hGe0 u
  -- Helper: 4 * (G u e0 * G u e0) in terms of v u and w0
  have h_4B2 : ∀ u a b,
      ((4 : ℝ) • (G u e0 * G u e0)) a b =
        (dotProduct u e0) * ((2 : ℝ) • G u e0) a b +
          v u a * v u b + normSq (v u) * (w0 a * w0 b) := by
    intro u a b
    have h2B : (2 : ℝ) • G u e0 = Matrix.vecMulVec (v u) w0 + Matrix.vecMulVec w0 (v u) :=
      (pi0 u).2.2.1
    have hwv : dotProduct w0 (v u) = dotProduct u e0 := (pi0 u).2.1
    have hprod : ((2 : ℝ) • G u e0) * ((2 : ℝ) • G u e0) = (4 : ℝ) • (G u e0 * G u e0) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [← hprod, h2B]
    have hexp : ((Matrix.vecMulVec (v u) w0 + Matrix.vecMulVec w0 (v u)) *
        (Matrix.vecMulVec (v u) w0 + Matrix.vecMulVec w0 (v u))) a b =
        (dotProduct w0 (v u)) * (v u a * w0 b + w0 a * v u b) +
        (normSq w0) * (v u a * v u b) +
        (normSq (v u)) * (w0 a * w0 b) := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
      unfold dotProduct normSq
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hw0, hwv]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
    ring
  -- Step 1: evaluate at u = w0 to get G w0 w0 = (-e0)(-e0)^T
  have hGw0 : G w0 w0 = Matrix.vecMulVec (fun i => -e0 i) (fun i => -e0 i) := by
    have hα0 : dotProduct w0 e0 = 0 := (pi0 w0).1
    have hF0_Gw0 : Matrix.vecMulVec w0 w0 * G w0 w0 = 0 ∧ G w0 w0 * Matrix.vecMulVec w0 w0 = 0 := by
      constructor
      · ext a b
        rw [vecMulVec_mul_symm_apply (hGtr w0 w0), hGann w0]
        simp
      · ext a b
        rw [mul_vecMulVec_apply, hGann w0]
        simp
    have ht2 := (pi0 w0).2.2.2.2.2.1
    rw [hF0_Gw0.1, hF0_Gw0.2, zero_add, zero_add, hα0, mul_zero, zero_smul, add_zero, hw0,
      one_smul] at ht2
    have hGw0_ab : ∀ a b, G w0 w0 a b =
        v w0 a * v w0 b + (normSq (v w0) - 1) * (w0 a * w0 b) := by
      intro a b
      have h1 := congrFun (congrFun ht2 a) b
      have h2 := h_4B2 w0 a b
      rw [hα0, zero_mul, zero_add] at h2
      rw [Matrix.add_apply, Matrix.vecMulVec_apply] at h1
      linarith
    have hwv0 : dotProduct w0 (v w0) = 0 := by
      have h : dotProduct w0 (v w0) = dotProduct w0 e0 := (pi0 w0).2.1
      exact h.trans hα0
    have hnv1 : normSq (v w0) = 1 := by
      have hsum : ∑ a, ∑ b, w0 a * G w0 w0 a b * w0 b =
          ∑ a, ∑ b, w0 a * (v w0 a * v w0 b + (normSq (v w0) - 1) * (w0 a * w0 b)) * w0 b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hGw0_ab a b]
      have lhs0 : ∑ a, ∑ b, w0 a * G w0 w0 a b * w0 b = 0 := by
        have : ∀ a, ∑ b, w0 a * G w0 w0 a b * w0 b = w0 a * (G w0 w0).mulVec w0 a := by
          intro a
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        simp [this, hGann w0]
      have rhs_val : ∑ a, ∑ b,
          w0 a * (v w0 a * v w0 b + (normSq (v w0) - 1) * (w0 a * w0 b)) * w0 b =
          (dotProduct w0 (v w0)) ^ 2 + (normSq (v w0) - 1) * (normSq w0) ^ 2 := by
        unfold dotProduct normSq
        simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [lhs0, rhs_val, hwv0, hw0] at hsum
      linarith
    have hv_eq : v w0 = fun i => -e0 i := by
      have hve0 : dotProduct (v w0) e0 = -1 := by
        have := (pi0 w0).2.2.2.1
        have hww : dotProduct w0 w0 = 1 := hw0
        linarith
      have hdiff0 : normSq (fun i => v w0 i + (1 : ℝ) * e0 i) = 0 := by
        rw [normSq_add_smul, hnv1, he0, dotProduct_comm e0 (v w0), hve0]
        ring
      have hzero := eq_zero_of_normSq_zero hdiff0
      funext i
      have := congrFun hzero i
      simp at this
      linarith
    ext a b
    rw [hGw0_ab a b, hnv1, hv_eq]
    simp [Matrix.vecMulVec_apply]
  -- Step 2: prove G u u = vecMulVec (v u) (v u) for every u in R^n
  have hG_eq : ∀ u, G u u = Matrix.vecMulVec (v u) (v u) := by
    intro u
    obtain ⟨z, hnz, hGz⟩ := hGrank1 u
    let α := dotProduct u e0
    let β := dotProduct w0 z
    let N := normSq u
    let vp : Fin n → ℝ := fun a => v u a - α * w0 a
    let zp : Fin n → ℝ := fun a => z a - β * w0 a
    have hw_vp : dotProduct w0 vp = 0 := by
      have hwv : dotProduct w0 (v u) = α := (pi0 u).2.1
      have : dotProduct w0 vp = dotProduct w0 (v u) - α * normSq w0 := by
        unfold dotProduct normSq vp
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hwv, hw0]; ring
    have hw_zp : dotProduct w0 zp = 0 := by
      have : dotProduct w0 zp = dotProduct w0 z - β * normSq w0 := by
        unfold dotProduct normSq zp
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hw0]; dsimp only [β]; ring
    have hnv_split : normSq (v u) = normSq vp + α ^ 2 := by
      have : v u = fun a => vp a + α * w0 a := by funext a; dsimp only [vp]; ring
      rw [this, normSq_add_smul, hw_vp, hw0]
      ring
    have hnz_split : N = normSq zp + β ^ 2 := by
      have : z = fun a => zp a + β * w0 a := by funext a; dsimp only [zp]; ring
      have hz2 : normSq z = normSq zp + β ^ 2 := by
        conv_lhs => rw [this]
        rw [normSq_add_smul, hw_zp, hw0]
        ring
      dsimp only [N]
      linarith
    -- Extract zp a * zp b = vp a * vp b + (normSq vp - normSq zp) * w0 a * w0 b from t^2
    have h_perp_ab : ∀ a b,
        zp a * zp b = vp a * vp b + (normSq vp - normSq zp) * (w0 a * w0 b) := by
      intro a b
      have ht2 := congrFun (congrFun (pi0 u).2.2.2.2.2.1 a) b
      have h4 := h_4B2 u a b
      have hF0Fu : (Matrix.vecMulVec w0 w0 * G u u) a b = β * (w0 a * z b) := by
        rw [vecMulVec_mul_symm_apply (hGtr u u), hGz, vecMulVec_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct_comm z w0]
        dsimp only [β]; ring
      have hFuF0 : (G u u * Matrix.vecMulVec w0 w0) a b = β * (z a * w0 b) := by
        rw [mul_vecMulVec_apply, hGz, vecMulVec_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct_comm z w0]
        dsimp only [β]; ring
      have h2B_mat : (2 : ℝ) • G u e0 = Matrix.vecMulVec (v u) w0 + Matrix.vecMulVec w0 (v u) :=
        (pi0 u).2.2.1
      have h2Bab := congrFun (congrFun h2B_mat a) b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        at ht2 h4 h2Bab
      have hGuu : G u u a b = z a * z b := by rw [hGz, Matrix.vecMulVec_apply]
      rw [hF0Fu, hFuF0, hGuu] at ht2
      have hnv_eq' : normSq (v u) = normSq vp + (dotProduct u e0) ^ 2 := hnv_split
      have hnz_eq' : normSq u = normSq zp + β ^ 2 := hnz_split
      rw [hnv_eq'] at h4
      rw [hnz_eq'] at ht2
      change (z a - β * w0 a) * (z b - β * w0 b) =
        (v u a - dotProduct u e0 * w0 a) * (v u b - dotProduct u e0 * w0 b) +
          (normSq vp - normSq zp) * (w0 a * w0 b)
      linear_combination -ht2 + h4 - (dotProduct u e0) * h2Bab
    have hnv_eq_nz : normSq zp = normSq vp := by
      have hsum : ∑ a, ∑ b, w0 a * (zp a * zp b) * w0 b =
          ∑ a, ∑ b, w0 a * (vp a * vp b + (normSq vp - normSq zp) * (w0 a * w0 b)) * w0 b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h_perp_ab a b]
      have lhs_s : ∑ a, ∑ b, w0 a * (zp a * zp b) * w0 b = (dotProduct w0 zp) ^ 2 := by
        unfold dotProduct; simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have rhs_s : ∑ a, ∑ b,
          w0 a * (vp a * vp b + (normSq vp - normSq zp) * (w0 a * w0 b)) * w0 b =
          (dotProduct w0 vp) ^ 2 + (normSq vp - normSq zp) * (normSq w0) ^ 2 := by
        unfold dotProduct normSq
        simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [lhs_s, rhs_s, hw_zp, hw_vp, hw0] at hsum
      linarith
    have hzp_vp : ∀ a b, zp a * zp b = vp a * vp b := fun a b => by
      rw [h_perp_ab a b, hnv_eq_nz]; ring
    by_cases hvp0 : normSq vp = 0
    · -- Degenerate case vp = 0: use the second base pair (w0, -e0)
      have hzp0 : normSq zp = 0 := by rw [hnv_eq_nz, hvp0]
      have hvp_z := eq_zero_of_normSq_zero hvp0
      have hzp_z := eq_zero_of_normSq_zero hzp0
      have hv_col : ∀ a, v u a = α * w0 a := fun a => by
        have := congrFun hvp_z a; dsimp only [vp, Pi.zero_apply] at this; linarith
      have hz_col : ∀ a, z a = β * w0 a := fun a => by
        have := congrFun hzp_z a; dsimp only [zp, Pi.zero_apply] at this; linarith
      have hN_beta : N = β ^ 2 := by rw [hnz_split, hzp0, zero_add]
      have hne0 : normSq (fun i => -e0 i) = 1 := by
        have : (fun i => -e0 i) = fun i => (-1 : ℝ) * e0 i := by funext i; ring
        rw [this, normSq_smul, he0]; ring
      have pi_w0 := pair_identities b1 b2 b3 hGtr hGsq hGann hw0 hne0 hGw0 u
      let v' : Fin n → ℝ :=
        fun a => 2 * (G u w0).mulVec (fun i => -e0 i) a - dotProduct u w0 * (-e0 a)
      have hv'w0 : dotProduct v' w0 = α := by
        have h1 : dotProduct v' w0 = -dotProduct u (fun i => -e0 i) := pi_w0.2.2.2.1
        have h2 : -dotProduct u (fun i => -e0 i) = dotProduct u e0 := by
          unfold dotProduct
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]
      have hGuu_w0 := pi_w0.2.2.2.2.1
      have lhs_dot : dotProduct w0 ((G u u).mulVec w0) = N := by
        rw [hGz, vecMulVec_mulVec]
        have hzw : dotProduct z w0 = β := dotProduct_comm z w0
        have hwz : dotProduct w0 z = β := rfl
        simp only [dotProduct_smul, smul_eq_mul, hzw, hwz, hN_beta, sq]
      have rhs_dot : dotProduct w0
          (-(dotProduct (fun i => -e0 i) u) • v' -
            (dotProduct v' u) • (fun i => -e0 i)) = α ^ 2 := by
        have h_ne0_u : dotProduct (fun i => -e0 i) u = -α := by
          dsimp only [α]
          unfold dotProduct
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hw0_ne0 : dotProduct w0 (fun i => -e0 i) = 0 := by
          have h0 : dotProduct w0 e0 = 0 := (pi0 w0).1
          have : dotProduct w0 (fun i => -e0 i) = -dotProduct w0 e0 := by
            unfold dotProduct
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, h0, neg_zero]
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
          h_ne0_u, hw0_ne0, mul_zero, sub_zero, dotProduct_comm w0 v', hv'w0]
        ring
      have hN_alpha : N = α ^ 2 := by
        rw [← lhs_dot, hGuu_w0]
        exact rhs_dot
      have hbeta_alpha : β ^ 2 = α ^ 2 := by linarith
      ext a b
      rw [hGz]
      simp only [Matrix.vecMulVec_apply, hz_col, hv_col]
      linear_combination (w0 a * w0 b) * hbeta_alpha
    · -- Nondegenerate case normSq vp != 0: use t^3 equation contracted with w0
      set nv := normSq vp with hnv_def
      let eps := dotProduct zp vp / nv
      have h_zp_dot : ∀ a, zp a * dotProduct zp vp = vp a * nv := by
        intro a
        have : ∑ b, (zp a * zp b) * vp b = ∑ b, (vp a * vp b) * vp b :=
          Finset.sum_congr rfl fun b _ => by rw [hzp_vp a b]
        have e1 : ∑ b, (zp a * zp b) * vp b = zp a * dotProduct zp vp := by
          unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        have e2 : ∑ b, (vp a * vp b) * vp b = vp a * nv := by
          rw [hnv_def]; unfold normSq; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [← e1, this, e2]
      have h_dot_sq : (dotProduct zp vp) ^ 2 = nv ^ 2 := by
        have : ∑ a, vp a * (zp a * dotProduct zp vp) = ∑ a, vp a * (vp a * nv) :=
          Finset.sum_congr rfl fun a _ => by rw [h_zp_dot a]
        have e1 : ∑ a, vp a * (zp a * dotProduct zp vp) =
            dotProduct vp zp * dotProduct zp vp := by
          unfold dotProduct; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        have e2 : ∑ a, vp a * (vp a * nv) = nv * nv := by
          rw [hnv_def]; unfold normSq; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [e1, dotProduct_comm vp zp, e2] at this
        linarith
      have heps_sq : eps * eps = 1 := by
        dsimp only [eps]
        rw [div_mul_div_comm, ← sq, h_dot_sq, sq]
        exact div_self (mul_ne_zero hvp0 hvp0)
      have hzp_eq : ∀ a, zp a = eps * vp a := by
        intro a
        have h1 : zp a * (eps * nv) = vp a * nv := by
          have : eps * nv = dotProduct zp vp := div_mul_cancel₀ _ hvp0
          rw [this, h_zp_dot a]
        have h2 : zp a * eps = vp a := mul_right_cancel₀ hvp0 (by linarith)
        calc zp a = (zp a * eps) * eps := by rw [mul_assoc, heps_sq, mul_one]
          _ = vp a * eps := by rw [h2]
          _ = eps * vp a := mul_comm _ _
      have hz_form : ∀ a, z a = eps * vp a + β * w0 a := fun a => by
        have : z a = zp a + β * w0 a := by dsimp only [zp]; ring
        rw [this, hzp_eq a]
      have hv_form : ∀ a, v u a = vp a + α * w0 a := fun a => by dsimp only [vp]; ring
      -- Contract 2 * (t^3 equation) on (w0, w0)
      obtain ⟨B2, hB2_def⟩ : ∃ B2 : Matrix (Fin n) (Fin n) ℝ, B2 = (2 : ℝ) • G u e0 := ⟨_, rfl⟩
      have ht3 : G u u * B2 + B2 * G u u = (2 * α) • G u u + N • B2 := by
        rw [hB2_def]
        ext a b
        have h := congrFun (congrFun (pi0 u).2.2.2.2.2.2 a) b
        dsimp only [α, N]
        simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          smul_eq_mul] at h ⊢
        linarith
      have h_vz : dotProduct (v u) z = eps * nv + α * β := by
        have : dotProduct (v u) z =
            eps * normSq vp + β * dotProduct vp w0 + α * eps * dotProduct w0 vp +
              α * β * normSq w0 := by
          unfold dotProduct normSq
          simp only [hz_form, hv_form, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, dotProduct_comm vp w0, hw_vp, hw0, ← hnv_def]
        ring
      have h_zv : dotProduct z (v u) = eps * nv + α * β := by rw [dotProduct_comm, h_vz]
      have h2B : B2 = Matrix.vecMulVec (v u) w0 + Matrix.vecMulVec w0 (v u) := by
        rw [hB2_def]; exact (pi0 u).2.2.1
      have hw0_2B_w0 : B2.mulVec w0 = v u + α • w0 := by
        rw [h2B, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
        have hww : dotProduct w0 w0 = 1 := hw0
        have hvw : dotProduct (v u) w0 = α := by rw [dotProduct_comm]; exact (pi0 u).2.1
        rw [hww, one_smul, hvw]
      have hw0_Fu_w0 : (G u u).mulVec w0 = β • z := by
        rw [hGz, vecMulVec_mulVec]
        have hzw : dotProduct z w0 = β := dotProduct_comm z w0
        rw [hzw]
      have h_contract : dotProduct w0 ((G u u).mulVec (B2.mulVec w0)) +
          dotProduct w0 (B2.mulVec ((G u u).mulVec w0)) =
          (2 * α) * dotProduct w0 ((G u u).mulVec w0) +
          N * dotProduct w0 (B2.mulVec w0) := by
        have hc := congrArg (fun M => dotProduct w0 (M.mulVec w0)) ht3
        simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul] at hc
        exact hc
      rw [hw0_2B_w0, hw0_Fu_w0] at h_contract
      have term1 : dotProduct w0 ((G u u).mulVec (v u + α • w0)) =
          β * (eps * nv + 2 * α * β) := by
        rw [hGz, Matrix.mulVec_add, Matrix.mulVec_smul, vecMulVec_mulVec, vecMulVec_mulVec]
        have hzw : dotProduct z w0 = β := dotProduct_comm z w0
        have hwz : dotProduct w0 z = β := rfl
        rw [h_zv, hzw]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hwz]
        ring
      have term2 : dotProduct w0 (B2.mulVec (β • z)) =
          β * (eps * nv + 2 * α * β) := by
        rw [Matrix.mulVec_smul, h2B, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
        have hwz : dotProduct w0 z = β := rfl
        have hww : dotProduct w0 w0 = 1 := hw0
        have hwv : dotProduct w0 (v u) = α := (pi0 u).2.1
        rw [hwz, h_vz]
        simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, hwv, hww]
        ring
      have term3 : dotProduct w0 (β • z) = β ^ 2 := by
        have hwz : dotProduct w0 z = β := rfl
        simp only [dotProduct_smul, smul_eq_mul, hwz, sq]
      have term4 : dotProduct w0 (v u + α • w0) = 2 * α := by
        have hwv : dotProduct w0 (v u) = α := (pi0 u).2.1
        have hww : dotProduct w0 w0 = 1 := hw0
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hwv, hww]
        ring
      rw [term1, term2, term3, term4] at h_contract
      have hN_nv : N = nv + β ^ 2 := by rw [hnz_split, hnv_eq_nz, hnv_def]
      rw [hN_nv] at h_contract
      have h_lin : nv * (β * eps - α) = 0 := by linarith
      have hbe : β * eps = α := sub_eq_zero.1 ((mul_eq_zero.1 h_lin).resolve_left hvp0)
      have hbeta_eq : β = eps * α := by
        calc β = (β * eps) * eps := by rw [mul_assoc, heps_sq, mul_one]
          _ = α * eps := by rw [hbe]
          _ = eps * α := mul_comm _ _
      ext a b
      rw [hGz]
      simp only [Matrix.vecMulVec_apply, hz_form, hv_form, hbeta_eq]
      linear_combination (vp a * vp b + α * (vp a * w0 b + w0 a * vp b) +
        α ^ 2 * (w0 a * w0 b)) * heps_sq
  -- Step 3: represent the linear map v as matrix J and prove J^T = -J and J^2 = -1
  let eb : Fin n → Fin n → ℝ := fun j i => if i = j then 1 else 0
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j => v (eb j) a
  have hv_smul : ∀ (r : ℝ) x, v (fun i => r * x i) = r • v x := by
    intro r x; funext a
    dsimp only [v, Pi.smul_apply, smul_eq_mul]
    rw [b2 r x e0, Matrix.smul_mulVec]
    have hdot : dotProduct (fun i => r * x i) e0 = r * dotProduct x e0 := by
      unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hv_add : ∀ x y, v (fun i => x i + y i) = v x + v y := by
    intro x y; funext a
    dsimp only [v, Pi.add_apply]
    have hdot : dotProduct (fun i => x i + y i) e0 = dotProduct x e0 + dotProduct y e0 := by
      unfold dotProduct; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [b3 x y e0, Matrix.add_mulVec, hdot]
    simp only [Pi.add_apply]; ring
  have hv_sum : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ),
      v (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, v (f j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : (fun i : Fin n => (0 : ℝ)) = fun i => (0 : ℝ) * e0 i := by funext i; simp
      simp only [Finset.sum_empty]
      rw [h0, hv_smul 0 e0, zero_smul]
    | cons j s hjs ih =>
      simp only [Finset.sum_cons]
      rw [hv_add, ih]
  have hJ_mulVec : ∀ u, J.mulVec u = v u := by
    intro u
    have hu_sum : u = fun i => ∑ j : Fin n, u j * eb j i := by
      funext i; simp [eb]
    conv_rhs => rw [hu_sum]
    rw [hv_sum Finset.univ (fun j i => u j * eb j i)]
    funext a
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Finset.sum_apply, hv_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hGJ : ∀ u, G u u = Matrix.vecMulVec (J.mulVec u) (J.mulVec u) := fun u => by
    rw [hJ_mulVec, hG_eq]
  -- <J u, u> = 0 for all u
  have hJ_skew_quad : ∀ u, dotProduct (J.mulVec u) u = 0 := by
    intro u
    have hann := hGann u
    rw [hGJ u, vecMulVec_mulVec] at hann
    by_cases hJu : J.mulVec u = 0
    · simp [hJu]
    · have hex : ∃ a, J.mulVec u a ≠ 0 := by
        by_contra hall; push Not at hall; exact hJu (funext hall)
      obtain ⟨a, ha⟩ := hex
      have := congrFun hann a
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right ha
  have hJ_tr : J.transpose = -J := by
    ext i j
    have h1 := hJ_skew_quad (fun k => eb i k + eb j k)
    have h2 := hJ_skew_quad (eb i)
    have h3 := hJ_skew_quad (eb j)
    have he : J.mulVec (fun k => eb i k + eb j k) = J.mulVec (eb i) + J.mulVec (eb j) :=
      Matrix.mulVec_add J (eb i) (eb j)
    have heb : ∀ p a, J.mulVec (eb p) a = J a p := fun p a => by
      simp [Matrix.mulVec, dotProduct, eb]
    rw [he] at h1
    change ∑ a, (J.mulVec (eb i) a + J.mulVec (eb j) a) * (eb i a + eb j a) = 0 at h1
    change ∑ a, J.mulVec (eb i) a * eb i a = 0 at h2
    change ∑ a, J.mulVec (eb j) a * eb j a = 0 at h3
    simp only [heb, add_mul, mul_add, Finset.sum_add_distrib] at h1
    have s_ii : ∑ a, J a i * eb i a = J i i := by simp [eb]
    have s_ij : ∑ a, J a i * eb j a = J j i := by simp [eb]
    have s_ji : ∑ a, J a j * eb i a = J i j := by simp [eb]
    have s_jj : ∑ a, J a j * eb j a = J j j := by simp [eb]
    simp only [heb] at h2 h3
    rw [s_ii] at h1 h2
    rw [s_jj] at h1 h3
    rw [s_ij, s_ji] at h1
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  -- |J u|^2 = |u|^2 for all u, so J^T * J = 1 and J * J = -1
  have hJ_norm : ∀ u, dotProduct (J.mulVec u) (J.mulVec u) = dotProduct u u := by
    intro u
    have ht := hGtrace u
    rw [hGJ u] at ht
    have htr_vec : (Matrix.vecMulVec (J.mulVec u) (J.mulVec u)).trace =
        dotProduct (J.mulVec u) (J.mulVec u) := by
      simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
    rw [htr_vec] at ht
    exact ht
  have hJtJ : J.transpose * J = 1 := by
    ext i j
    have h1 := hJ_norm (fun k => eb i k + eb j k)
    have h2 := hJ_norm (eb i)
    have h3 := hJ_norm (eb j)
    have he : J.mulVec (fun k => eb i k + eb j k) = J.mulVec (eb i) + J.mulVec (eb j) :=
      Matrix.mulVec_add J (eb i) (eb j)
    have heb : ∀ p a, J.mulVec (eb p) a = J a p := fun p a => by
      simp [Matrix.mulVec, dotProduct, eb]
    rw [he] at h1
    have lhs_exp : dotProduct (J.mulVec (eb i) + J.mulVec (eb j))
        (J.mulVec (eb i) + J.mulVec (eb j)) =
        dotProduct (J.mulVec (eb i)) (J.mulVec (eb i)) +
        dotProduct (J.mulVec (eb j)) (J.mulVec (eb j)) +
        2 * ∑ a, J a i * J a j := by
      unfold dotProduct
      simp only [Pi.add_apply, heb, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have rhs_exp : dotProduct (fun k => eb i k + eb j k) (fun k => eb i k + eb j k) =
        dotProduct (eb i) (eb i) + dotProduct (eb j) (eb j) +
        2 * (if i = j then (1 : ℝ) else 0) := by
      unfold dotProduct
      have : ∑ a, eb i a * eb j a = if i = j then (1 : ℝ) else 0 := by
        by_cases hij : i = j
        · subst hij; simp [eb]
        · have : j ≠ i := Ne.symm hij; simp [eb, hij, this]
      have eqs : ∑ a, (eb i a + eb j a) * (eb i a + eb j a) =
          ∑ a, eb i a * eb i a + ∑ a, eb j a * eb j a + 2 * ∑ a, eb i a * eb j a := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [eqs, this]
    rw [lhs_exp, rhs_exp, h2, h3] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    linarith
  have hJ2 : J * J = -1 := by
    rw [hJ_tr, Matrix.neg_mul] at hJtJ
    exact neg_eq_iff_eq_neg.1 hJtJ
  exact ⟨J, hJ_tr, hJ2, hGJ⟩

end SingleFamily

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.A

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.A in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.hurwitz :
  ∀ (n m : ℕ), 2 ≤ n →
    ∀ (B : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    (∀ s x y, B s x y = B s y x) →
    (∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y) →
    (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) →
    (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) →
    ∃ J : Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ s u, ∑ i, u i * u i = 1 →
        B s u u = Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro n m hn B b1 b2 b3 b4 b5 b6 b7 b8
  have h_each : ∀ s : Fin m, ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J.transpose = -J ∧ J * J = -1 ∧
      ∀ u, B s u u = Matrix.vecMulVec (J.mulVec u) (J.mulVec u) :=
    fun s => single_family hn (b1 s) (b2 s) (b3 s) (b4 s) (b5 s) (b6 s) (b7 s)
  choose J hJ_tr hJ_sq hJB using h_each
  refine ⟨J, hJ_tr, hJ_sq, ?_, fun s u _ => hJB s u⟩
  intro s t hst
  -- Orthogonality <J s u, J t u> = 0 for all unit u, hence all u in R^n
  have h_orth_unit : ∀ u : Fin n → ℝ, normSq u = 1 →
      dotProduct ((J s).mulVec u) ((J t).mulVec u) = 0 := by
    intro u hu
    have h0 := b8 s t u hst hu
    rw [hJB s u, hJB t u] at h0
    have hJs_norm : normSq ((J s).mulVec u) = 1 := by
      have ht := b7 s u hu
      rw [hJB s u] at ht
      simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, normSq] using ht
    have hJt_norm : normSq ((J t).mulVec u) = 1 := by
      have ht := b7 t u hu
      rw [hJB t u] at ht
      simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, normSq] using ht
    have hex_a : ∃ a, (J s).mulVec u a ≠ 0 := by
      by_contra hall; push Not at hall
      have : normSq ((J s).mulVec u) = 0 := by simp [normSq, hall]
      linarith
    have hex_b : ∃ b, (J t).mulVec u b ≠ 0 := by
      by_contra hall; push Not at hall
      have : normSq ((J t).mulVec u) = 0 := by simp [normSq, hall]
      linarith
    obtain ⟨a, ha⟩ := hex_a
    obtain ⟨b, hb⟩ := hex_b
    have hab := congrFun (congrFun h0 a) b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at hab
    have hfac : ∑ k, (J s).mulVec u a * (J s).mulVec u k *
        ((J t).mulVec u k * (J t).mulVec u b) =
        ((J s).mulVec u a * (J t).mulVec u b) *
          dotProduct ((J s).mulVec u) ((J t).mulVec u) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac] at hab
    exact (mul_eq_zero.1 hab).resolve_left (mul_ne_zero ha hb)
  have h_orth_all : ∀ u : Fin n → ℝ,
      dotProduct ((J s).mulVec u) ((J t).mulVec u) = 0 := by
    intro u
    by_cases hz : normSq u = 0
    · rw [eq_zero_of_normSq_zero hz]; simp
    · have hp : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hz)
      set r := Real.sqrt (normSq u)
      have hrr : r * r = normSq u := Real.mul_self_sqrt hp.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      let u1 : Fin n → ℝ := fun i => r⁻¹ * u i
      have hu1 : normSq u1 = 1 := by
        rw [normSq_smul, ← mul_inv, hrr, inv_mul_cancel₀ hp.ne']
      have hu_eq : u = r • u1 := by
        funext i; dsimp only [u1, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
      rw [hu_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        h_orth_unit u1 hu1]
      simp
  let eb : Fin n → Fin n → ℝ := fun j i => if i = j then 1 else 0
  have heb : ∀ (M : Matrix (Fin n) (Fin n) ℝ) p a, M.mulVec (eb p) a = M a p := fun M p a => by
    simp [Matrix.mulVec, dotProduct, eb]
  have hsum_zero : (J s).transpose * J t + (J t).transpose * J s = 0 := by
    ext i j
    have h1 := h_orth_all (eb i + eb j)
    have h2 := h_orth_all (eb i)
    have h3 := h_orth_all (eb j)
    rw [Matrix.mulVec_add, Matrix.mulVec_add] at h1
    have hexp : dotProduct ((J s).mulVec (eb i) + (J s).mulVec (eb j))
        ((J t).mulVec (eb i) + (J t).mulVec (eb j)) =
        dotProduct ((J s).mulVec (eb i)) ((J t).mulVec (eb i)) +
        dotProduct ((J s).mulVec (eb j)) ((J t).mulVec (eb j)) +
        ∑ a, (J s a i * J t a j + J s a j * J t a i) := by
      unfold dotProduct
      simp only [Pi.add_apply, heb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp, h2, h3] at h1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      ← Finset.sum_add_distrib]
    have hcomm : ∑ a, (J s a i * J t a j + J t a i * J s a j) =
        ∑ a, (J s a i * J t a j + J s a j * J t a i) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hcomm]
    linarith
  rw [hJ_tr s, hJ_tr t, Matrix.neg_mul, Matrix.neg_mul] at hsum_zero
  ext i j
  have := congrFun (congrFun hsum_zero i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at this ⊢
  linarith


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B
open Matrix Topology Filter

/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_range {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℝ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℝ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℝ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lower {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℝ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℝ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

/-- For a symmetric matrix the range is orthogonal to the kernel. -/
lemma sym_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

section Pencil
variable {n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)

lemma pencil_expand (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) (t : ℝ) :
    T (X + t • Y) (X + t • Y) = T X X + (2 * t) • T X Y + (t * t) • T Y Y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y X]
  module

lemma pencil_cont (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) :
    Continuous fun t : ℝ => T (X + t • Y) (X + t • Y) := by
  simp only [pencil_expand T hs]
  fun_prop

lemma line_ne {X Y : Fin n → ℝ} (hX : X ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • Y ≠ 0 := by
  have : Continuous fun t : ℝ => X + t • Y := by fun_prop
  exact this.continuousAt.eventually_ne (by simpa using hX)

/-- First order: the derivative maps the kernel to the range. -/
lemma first_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ) :
    ∃ x, (T X X).mulVec x = (T X Y).mulVec w := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (2 : ℝ) • (T X Y).mulVec w + t • (T Y Y).mulVec w) (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • w, ?_⟩
      rw [pencil_expand T hs, add_mulVec, add_mulVec, mulVec_smul, hw, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_smul, smul_zero, zero_add, smul_smul, smul_smul]
      congr 2 <;> field_simp)
  refine ⟨(1 / 2 : ℝ) • x, ?_⟩
  simp only [zero_smul, add_zero] at hx
  rw [mulVec_smul, hx, smul_smul]
  norm_num

/-- Second order: the Schur complement of a pencil of constant rank vanishes on the kernel. -/
lemma second_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w z : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ)
    (hz : (T X X).mulVec z = (2 : ℝ) • (T X Y).mulVec w) :
    ∃ x, (T X X).mulVec x = (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z - t • (T Y Y).mulVec z)
    (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨(t⁻¹ * t⁻¹) • (w - t • z), ?_⟩
      rw [pencil_expand T hs, mulVec_smul, add_mulVec, add_mulVec]
      simp only [mulVec_sub, mulVec_smul, smul_mulVec, hw, hz]
      match_scalars <;> field_simp <;> ring)
  exact ⟨x, by simpa using hx⟩

/-- A positive semidefinite pencil of constant rank with large source has a constant kernel. -/
lemma const_kernel (hs : ∀ u v, T u v = T v u) (ht : ∀ u, (T u u).transpose = T u u)
    (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    (hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w) (hn : (p - r + 1) * r < n)
    {X X' : Fin n → ℝ} (hX : X ≠ 0) (hX' : X' ≠ 0) {w : Fin p → ℝ}
    (hw : (T X' X').mulVec w = 0) : (T X X).mulVec w = 0 := by
  -- the zero set of the form at a kernel vector
  have key : ∀ {Z : Fin n → ℝ} (_ : Z ≠ 0) {v : Fin p → ℝ} (_ : (T Z Z).mulVec v = 0)
      (Y : Fin n → ℝ), (T Z Y).mulVec v = 0 → (T Y Y).mulVec v = 0 := by
    intro Z hZ v hv Y hY
    obtain ⟨x, hx⟩ := second_order T hs r hr hZ hv Y (z := 0) (by simp [hY])
    have h0 : (T Y Y).mulVec v ⬝ᵥ v = 0 := by
      have : (T Y Y).mulVec v = (T Z Z).mulVec x := by simp [hx]
      rw [this, sym_dot (ht Z), hv, dotProduct_zero]
    have hP : (T Y Y).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
      · have := hpos Y x
        rw [dotProduct_comm] at this
        simpa using this
    exact (hP.dotProduct_mulVec_zero_iff v).1 (by
      rw [dotProduct_comm] at h0
      simpa using h0)
  have hker : ∀ Z, Z ≠ 0 → Module.finrank ℝ (LinearMap.ker (T Z Z).mulVecLin) = p - r := by
    intro Z hZ
    have h1 := LinearMap.finrank_range_add_finrank_ker (T Z Z).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T Z Z).mulVecLin) = r := hr Z hZ
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (T X X).mulVecLin) (hker X hX)
  have hb : ∀ i, (T X X).mulVec (b i : Fin p → ℝ) = 0 := fun i => LinearMap.mem_ker.1 (b i).2
  let g : ∀ (Z : Fin n → ℝ) (v : Fin p → ℝ), (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ) := fun Z v =>
    { toFun := fun Y => (T Z Y).mulVec v
      map_add' := fun a c => by simp [add_mulVec]
      map_smul' := fun a c => by simp [smul_mulVec] }
  have hg : ∀ Z, Z ≠ 0 → ∀ v, (T Z Z).mulVec v = 0 → ∀ Y,
      g Z v Y ∈ LinearMap.range (T Z Z).mulVecLin := by
    intro Z hZ v hv Y
    obtain ⟨x, hx⟩ := first_order T hs r hr hZ hv Y
    exact ⟨x, hx⟩
  let G : (Fin n → ℝ) →ₗ[ℝ] (Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin :=
    (LinearMap.pi fun i => (g X (b i)).codRestrict _ (hg X hX _ (hb i))).prod
      ((g X' w).codRestrict _ (hg X' hX' _ hw))
  have hlt : Module.finrank ℝ ((Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = r := hr X hX
    have h2 : Module.finrank ℝ (LinearMap.range (T X' X').mulVecLin) = r := hr X' hX'
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have hGY : G Y = 0 := hY
  have h1 : ∀ i, (T Y Y).mulVec (b i : Fin p → ℝ) = 0 := by
    intro i
    refine key hX (hb i) Y ?_
    have := congrFun (congrArg Prod.fst hGY) i
    exact congrArg Subtype.val this
  have h2 : (T Y Y).mulVec w = 0 := by
    refine key hX' hw Y ?_
    have := congrArg Prod.snd hGY
    exact congrArg Subtype.val this
  have hle : LinearMap.ker (T X X).mulVecLin ≤ LinearMap.ker (T Y Y).mulVecLin := by
    intro v hv
    have := b.sum_repr ⟨v, hv⟩
    have h3 : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin p → ℝ) := by
      have h4 := congrArg Subtype.val this
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h4.symm
    rw [LinearMap.mem_ker, h3]
    simp [mulVec_smul, h1, map_sum]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hker X hX, hker Y hY0])
  have : w ∈ LinearMap.ker (T Y Y).mulVecLin := h2
  rw [← heq] at this
  exact this

end Pencil
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B
open Matrix Topology Filter

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)


/-- A matrix of full column rank is injective. -/
lemma inj_of_rank {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : p ≤ A.rank) {v : Fin p → ℝ}
    (hv : A.mulVec v = 0) : v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have : v ∈ LinearMap.ker A.mulVecLin := hv
  rwa [h3, Submodule.mem_bot] at this

lemma left_inv {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : ∀ v, A.mulVec v = 0 → v = 0) :
    ∃ E : Matrix (Fin p) (Fin n) ℝ, E * A = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
  rw [← this]
  congr 1
  exact (LinearMap.toMatrix'_toLin' A).symm

lemma det_of_rank {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (h : p ≤ A.rank) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (inj_of_rank h hv0)

lemma nullity_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (1 - B * A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (1 - A * B).mulVecLin) := by
  have hm : ∀ v, v ∈ LinearMap.ker (1 - B * A).mulVecLin → v = B.mulVec (A.mulVec v) := by
    intro v hv
    have : (1 - B * A).mulVec v = 0 := hv
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_zero.1 this
  let f : LinearMap.ker (1 - B * A).mulVecLin →ₗ[ℝ] LinearMap.ker (1 - A * B).mulVecLin :=
    (A.mulVecLin.comp (Submodule.subtype _)).codRestrict _ (by
      intro v
      have h := hm v.1 v.2
      show (1 - A * B).mulVec (A.mulVec v.1) = 0
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, sub_self])
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro v w hvw
  have h : A.mulVec v.1 = A.mulVec w.1 := congrArg Subtype.val hvw
  apply Subtype.ext
  rw [hm v.1 v.2, hm w.1 w.2, h]

lemma rank_swap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    (1 - B * A).rank + n = (1 - A * B).rank + p := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - B * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - A * B).mulVecLin
  have h3 : Module.finrank ℝ (LinearMap.range (1 - B * A).mulVecLin) = (1 - B * A).rank := rfl
  have h4 : Module.finrank ℝ (LinearMap.range (1 - A * B).mulVecLin) = (1 - A * B).rank := rfl
  rw [h3, Module.finrank_fin_fun] at h1
  rw [h4, Module.finrank_fin_fun] at h2
  have := nullity_le A B
  have := nullity_le B A
  omega

lemma herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.transpose = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma rank_smul' {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin p) ℝ) (d : ℝ), (d • B).rank ≤ B.rank := by
    intro B d
    have : d • B = (d • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 _ _) ?_
  have := h1 (c • A) c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Symmetric matrices with the same characteristic polynomial have eigenspaces of equal size. -/
lemma rank_shift {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : A.charpoly = B.charpoly) (c : ℝ) :
    (1 - c • A).rank = (1 - c • B).rank := by
  by_cases hc : c = 0
  · simp [hc]
  have e : ∀ C : Matrix (Fin n) (Fin n) ℝ, (1 - c • C).rank = (C - c⁻¹ • 1).rank := by
    intro C
    have : 1 - c • C = (-c) • (C - c⁻¹ • 1) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]
      module
    rw [this, rank_smul' _ (neg_ne_zero.2 hc)]
  rw [e, e]
  have s : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.transpose = C →
      (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    intro C hC
    apply herm
    rw [transpose_sub, transpose_smul, transpose_one, hC]
  have hp : (A - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      (B - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly := by
    have k : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : ℝ),
        (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.eval x =
          C.charpoly.eval (x + c⁻¹) := by
      intro C x
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
        ring
      · simp [Matrix.scalar_apply, hij]
    exact Polynomial.funext fun x => by rw [k, k, h]
  rw [(s A hA).rank_eq_card_non_zero_eigs, (s B hB).rank_eq_card_non_zero_eigs]
  simp only [((s A hA).eigenvalues_eq_eigenvalues_iff (s B hB)).2 hp]

/-- Orthonormal eigenvectors of a symmetric matrix. -/
lemma spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (x : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧ (∀ i, A.mulVec (x i) = e i • x i) ∧
      (∀ v : Fin n → ℝ, v = ∑ i, (x i ⬝ᵥ v) • x i) ∧
      A.rank = Fintype.card {i // e i ≠ 0} := by
  have h := herm hA
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp, h.eigenvalues, ?_, ?_, ?_,
    h.rank_eq_card_non_zero_eigs⟩
  · intro i j
    have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  · intro i
    exact h.mulVec_eigenvectorBasis i
  · intro v
    have := h.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) this
    rw [map_sum] at h2
    simp only [map_smul] at h2
    refine Eq.trans h2.symm ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [h.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp

lemma eig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    A.charpoly.eval c = 0 ↔ ∃ x, x ≠ 0 ∧ A.mulVec x = c • x := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have : ∀ v, (Matrix.scalar (Fin n) c).mulVec v = c • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, this, sub_eq_zero, eq_comm]

/-- The form of a symmetric matrix dominates a multiple of the form of its square. -/
lemma dom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (m : ℝ)
    (h : ∀ e, e ≠ 0 → (∃ x, x ≠ 0 ∧ A.mulVec x = e • x) → m ≤ e⁻¹) (y : Fin n → ℝ) :
    m * (A.mulVec y ⬝ᵥ A.mulVec y) ≤ A.mulVec y ⬝ᵥ y := by
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec hA
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have hc : ∀ i, x i ⬝ᵥ A.mulVec y = e i * (x i ⬝ᵥ y) := by
    intro i
    rw [← sym_dot hA, h2, smul_dotProduct, smul_eq_mul]
  rw [par (A.mulVec y) (A.mulVec y), par (A.mulVec y) y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc]
  by_cases h0 : e i = 0
  · simp [h0]
  · have h4 := h (e i) h0 ⟨x i, hx i, h2 i⟩
    have h5 : 0 ≤ (e i * (x i ⬝ᵥ y)) ^ 2 := sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (e i)⁻¹ * (e i * (x i ⬝ᵥ y)) ^ 2 = e i * (x i ⬝ᵥ y) * (x i ⬝ᵥ y) := by
      field_simp
    nlinarith

lemma skew_of {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, J.mulVec u ⬝ᵥ u = 0) :
    J.transpose = -J := by
  have hq : ∀ u v, J.mulVec u ⬝ᵥ v + J.mulVec v ⬝ᵥ u = 0 := by
    intro u v
    have := h (u + v)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h v] at this
    linarith
  ext i j
  have := hq (Pi.single i 1) (Pi.single j 1)
  simp at this
  simp only [transpose_apply, Matrix.neg_apply]
  linarith

lemma normalize {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ∃ (r : ℝ) (v : Fin n → ℝ), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The matrix with columns M_s u. -/
def mm {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i s => (M s).mulVec u i

lemma mm_eq {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin n → ℝ) : (∑ s, ∑ t, L s t • vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
      mm M u * L * (mm M u).transpose := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply, mm, of_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma mm_smul {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) :
    mm M (r • u) = r • mm M u := by
  ext i s
  simp [mm, mulVec_smul]

lemma mm_add {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mm M (u + v) = mm M u + mm M v := by
  ext i s
  simp [mm, mulVec_add]

lemma mm_mulVec {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (w : Fin p → ℝ) : (mm M u).mulVec w = (∑ s, w s • M s).mulVec u := by
  ext i
  rw [sum_mulVec]
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mm,
    of_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B
open Matrix Topology Filter

/-- Two symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : ∀ y, A.mulVec y ⬝ᵥ y = B.mulVec y ⬝ᵥ y) : A = B := by
  have h1 : (A - B).transpose = -(A - B) := skew_of fun y => by
    rw [sub_mulVec, sub_dotProduct, h, sub_self]
  rw [transpose_sub, hA, hB] at h1
  have h2 : (2 : ℝ) • (A - B) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    simp
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Three matrices of small rank have a common kernel vector. -/
lemma common {n ν : ℕ} (hn : 3 * ν < n) {A B C : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) (hC : C.rank = ν) :
    ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 ∧ C.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod
    ((B.mulVecLin.rangeRestrict).prod C.mulVecLin.rangeRestrict)
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin ×
      LinearMap.range C.mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    have h3 : Module.finrank ℝ (LinearMap.range C.mulVecLin) = ν := hC
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg (fun z => z.2.1) h),
    congrArg Subtype.val (congrArg (fun z => z.2.2) h)⟩

section Curv
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)
include hs ht hp hr

/-- Duality for the kernel. -/
lemma dual {X v : Fin n → ℝ} (hX : X ≠ 0) (hv : (T X X).mulVec v = 0) :
    (T v v).mulVec X = 0 := by
  obtain ⟨x, hx⟩ := first_order T hs ν hr hX hv ((T v v).mulVec X)
  refine dotProduct_self_eq_zero.1 ?_
  rw [← hp X ((T v v).mulVec X) v v, ← hx, sym_dot (ht X X), hv, dotProduct_zero]

/-- On the kernel of the Jacobi operator at w there is a linear factorization. -/
lemma local_factor {w : Fin n → ℝ} (hw : w ≠ 0) :
    ∃ (D : Matrix (Fin ν) (Fin ν) ℝ) (m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ)
      (x : Fin ν → Fin n → ℝ), D.transpose = D ∧ IsUnit D.det ∧
      (∀ u i s, m u i s = (T u (x s)).mulVec w i) ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := spec (ht w w)
  rw [hr w hw] at h4
  let σ : Fin ν ≃ {i // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h4])
  let m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ :=
    { toFun := fun u => Matrix.of fun i s => (T u (x (σ s))).mulVec w i
      map_add' := fun a b => by
        ext i s
        simp [add_mulVec]
      map_smul' := fun r a => by
        ext i s
        simp [smul_mulVec] }
  have hD : ∀ s, 4 / e (σ s) ≠ 0 := fun s => div_ne_zero (by norm_num) (σ s).2
  refine ⟨diagonal fun s => 4 / e (σ s), m, fun s => x (σ s), diagonal_transpose _, ?_,
    fun u i s => rfl, ?_⟩
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun s _ => hD s
  intro u u' hu hu'
  have hcol : ∀ v y s, (m v).transpose.mulVec y s = x (σ s) ⬝ᵥ (T w y).mulVec v := by
    intro v y s
    rw [dotProduct_comm, hp w y v (x (σ s))]
    simp only [mulVec, dotProduct, transpose_apply]
    rfl
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have key : ∀ y, (T u u').mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) := by
    intro y
    obtain ⟨z, hz⟩ := first_order T hs ν hr hw hu y
    obtain ⟨z', hz'⟩ := first_order T hs ν hr hw hu' y
    obtain ⟨q, hq⟩ := second_order T hs ν hr hw hu y (z := (2 : ℝ) • z) (by rw [mulVec_smul, hz])
    have h5 : (T w w).mulVec q ⬝ᵥ u' = 0 := by rw [sym_dot (ht w w), hu', dotProduct_zero]
    rw [hq, sub_dotProduct, mulVec_smul, smul_smul, smul_dotProduct, sym_dot (ht w y), smul_eq_mul,
      hp y y u u', par z] at h5
    have h6 : ∀ v z, (T w w).mulVec z = (T w y).mulVec v → ∀ i,
        x i ⬝ᵥ (T w y).mulVec v = e i * (x i ⬝ᵥ z) := by
      intro v z hz i
      rw [← hz, ← sym_dot (ht w w), h2, smul_dotProduct, smul_eq_mul]
    have h7 : ∑ i, (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u') =
        ∑ s, (x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u') := by
      rw [Equiv.sum_comp σ (fun i : {i // e i ≠ 0} => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u'))]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => e i ≠ 0) (by simp)
        (fun i => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u')), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : e i = 0
      · rw [h6 u' z' hz' i, h0]
        simp
      · simp [h0]
    rw [h7] at h5
    have h8 : ∀ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) =
        2 * 2 * ((x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u')) := by
      intro s
      have h0 : e (σ s) ≠ 0 := (σ s).2
      rw [hcol, hcol, h6 u z hz (σ s)]
      field_simp
      ring
    simp only [h8, ← Finset.mul_sum]
    linarith
  have hform : ∀ a b y, (m a * (diagonal fun s => 4 / e (σ s)) * (m b).transpose).mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m a).transpose.mulVec y s * (m b).transpose.mulVec y s) := by
    intro a b y
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mulVec_diagonal]
    ring
  refine eq_of_quad ?_ ?_ fun y => ?_
  · rw [transpose_smul, ht]
  · simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
    rw [add_comm]
  · rw [smul_mulVec, smul_dotProduct, key, add_mulVec, add_dotProduct, hform, hform, smul_eq_mul,
      two_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

end Curv
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B
open Matrix Topology Filter

section Glue
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)

/-- A symmetric factorization of full rank: both factors are injective. -/
lemma fac_inj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (h : A = m * D * m.transpose) :
    ∃ E : Matrix (Fin ν) (Fin n) ℝ, E * m = 1 := by
  refine left_inv fun v hv => inj_of_rank ?_ hv
  refine hA.symm.le.trans ?_
  rw [h, Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left _ _

lemma fac_ker {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det) (h : A = m * D * m.transpose)
    {b : Fin n → ℝ} (hb : A.mulVec b = 0) : m.transpose.mulVec b = 0 := by
  obtain ⟨E, hE⟩ := fac_inj hA h
  have h1 : (D⁻¹ * (E * A)).mulVec b = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_zero, mulVec_zero]
  rwa [h, Matrix.mul_assoc m, ← Matrix.mul_assoc E, hE, Matrix.one_mul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hD] at h1

/-- The second factor is unique once the first one is fixed. -/
lemma uniq {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) (hB : B.rank = ν)
    (hAB : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ A.mulVec a = 0 ∧ B.mulVec b = 0)
    {C m1 m2 : Matrix (Fin n) (Fin ν) ℝ} {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : A = C * D * C.transpose) (h1 : B = m1 * D * m1.transpose)
    (h2 : B = m2 * D * m2.transpose)
    (h : C * D * m1.transpose + m1 * D * C.transpose =
      C * D * m2.transpose + m2 * D * C.transpose) : m1 = m2 := by
  have h3 : (m1 - m2) * D * C.transpose = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨a, b, rfl, ha, hb⟩ := hAB v
    have e1 := fac_ker hA hD h0 ha
    have e2 := fac_ker hB hD h1 hb
    have e3 := fac_ker hB hD h2 hb
    have e4 := congrArg (fun K => K.mulVec b) h
    simp only [add_mulVec, ← mulVec_mulVec, e2, e3, mulVec_zero, zero_add] at e4
    simp only [toLin'_apply, map_zero, LinearMap.zero_apply, mulVec_add, ← mulVec_mulVec, e1,
      mulVec_zero, zero_add, sub_mulVec, e4, sub_self]
  obtain ⟨E, hE⟩ := fac_inj hA h0
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have h4 : (m1 - m2) * D * C.transpose * E.transpose * D⁻¹ = 0 := by
    rw [h3, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_right _ _ hD] at h4
  exact sub_eq_zero.1 h4

include hs ht hp hr

/-- The local factorization with a prescribed value at X. -/
lemma local_norm {X : Fin n → ℝ} (hX : X ≠ 0) {C : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : T X X = C * D * C.transpose) {w : Fin n → ℝ} (hw : w ≠ 0)
    (hwX : (T w w).mulVec X = 0) :
    ∃ m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ, m X = C ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨D1, m, x, hD1, hD1', -, hm⟩ := local_factor T hs ht hp hr hw
  have h1 : T X X = m X * D1 * (m X).transpose := by
    have := hm X X hwX hwX
    rw [← two_smul ℝ] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  obtain ⟨E, hE⟩ := fac_inj (hr X hX) h0
  obtain ⟨E1, hE1⟩ := fac_inj (hr X hX) h1
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have hE1' : (m X).transpose * E1.transpose = 1 := by rw [← transpose_mul, hE1, transpose_one]
  obtain ⟨G, hG⟩ : ∃ G, G = D1 * (m X).transpose * E.transpose * D⁻¹ := ⟨_, rfl⟩
  have hC : m X * G = C := by
    have : m X * G = (m X * D1 * (m X).transpose) * E.transpose * D⁻¹ := by
      rw [hG]
      simp only [Matrix.mul_assoc]
    rw [this, ← h1, h0, Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_right _ _ hD]
  have hGD : G * D * G.transpose = D1 := by
    have h2 : m X * (G * D * G.transpose) * (m X).transpose = m X * D1 * (m X).transpose := by
      rw [← h1, h0, ← hC, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h3 : ∀ K : Matrix (Fin ν) (Fin ν) ℝ,
        E1 * (m X * K * (m X).transpose) * E1.transpose = K := by
      intro K
      rw [Matrix.mul_assoc (m X), ← Matrix.mul_assoc E1, hE1, Matrix.one_mul, Matrix.mul_assoc K,
        hE1', Matrix.mul_one]
    rw [← h3 (G * D * G.transpose), h2, h3]
  refine ⟨{ toFun := fun u => m u * G
            map_add' := fun a b => by rw [map_add, Matrix.add_mul]
            map_smul' := fun r a => by rw [map_smul, Matrix.smul_mul, RingHom.id_apply] }, hC, ?_⟩
  intro u u' hu hu'
  have e : ∀ a b, m a * G * D * (m b * G).transpose = m a * D1 * (m b).transpose := by
    intro a b
    rw [← hGD, transpose_mul]
    simp only [Matrix.mul_assoc]
  show _ = m u * G * D * (m u' * G).transpose + m u' * G * D * (m u * G).transpose
  rw [e, e, hm u u' hu hu']

/-- The points whose kernel is transversal to the kernel at X span the space. -/
lemma good_span (hn : 3 * ν < n) {X : Fin n → ℝ} (hX : X ≠ 0) :
    ⊤ ≤ Submodule.span ℝ {Y : Fin n → ℝ | Y ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧
      (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0} := by
  -- a matrix whose range is the kernel at X
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℝ, (∀ v, (T X X).mulVec (Q.mulVec v) = 0) ∧
      ∀ v, (T X X).mulVec v = 0 → Q.mulVec v = v := by
    obtain ⟨w, hw, hw1, -, -⟩ := common hn (hr X hX) (hr X hX) (hr X hX)
    have hwX := dual T hs ht hp hr hX hw1
    obtain ⟨D, m, x, hD, hD', -, hm⟩ := local_factor T hs ht hp hr hw
    have h1 : T X X = m X * D * (m X).transpose := by
      have := hm X X hwX hwX
      rw [← two_smul ℝ] at this
      exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
    obtain ⟨E, hE⟩ := fac_inj (hr X hX) h1
    have hE' : (m X).transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
    refine ⟨1 - E.transpose * (m X).transpose, fun v => ?_, fun v hv => ?_⟩
    · have : T X X * (1 - E.transpose * (m X).transpose) = 0 := by
        rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (m X * D),
          ← Matrix.mul_assoc _ E.transpose, hE', Matrix.one_mul, sub_self]
      rw [mulVec_mulVec, this, zero_mulVec]
    · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, fac_ker (hr X hX) hD' h1 hv, mulVec_zero,
        sub_zero]
  obtain ⟨Y0, hY0, hmax⟩ : ∃ Y0 : Fin n → ℝ, Y0 ≠ 0 ∧ ∀ Y, Y ≠ 0 →
      (T Y Y * Q).rank ≤ (T Y0 Y0 * Q).rank := by
    classical
    have hex : ∃ k, ∃ Y : Fin n → ℝ, Y ≠ 0 ∧ n - (T Y Y * Q).rank = k := ⟨_, X, hX, rfl⟩
    obtain ⟨Y0, h1, h2⟩ := Nat.find_spec hex
    refine ⟨Y0, h1, fun Y hY => ?_⟩
    have h3 := Nat.find_min' hex ⟨Y, hY, rfl⟩
    have h4 : (T Y Y * Q).rank ≤ n := by simpa using Matrix.rank_le_width (T Y Y * Q)
    omega
  have good : ∀ Y : Fin n → ℝ, Y ≠ 0 → (T Y0 Y0 * Q).rank ≤ (T Y Y * Q).rank →
      ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0 := by
    intro Y hY hYm v
    obtain ⟨w, hw, hwX, hwY, -⟩ := common hn (hr X hX) (hr Y hY) (hr Y hY)
    have hYw := dual T hs ht hp hr hY hwY
    obtain ⟨D, m, x, hD, hD', hmx, hm⟩ := local_factor T hs ht hp hr hw
    have h1 : T Y Y = m Y * D * (m Y).transpose := by
      have := hm Y Y hYw hYw
      rw [← two_smul ℝ] at this
      exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
    have h2 : ∀ Z, ∃ b, (T Y Y * Q).mulVec b = (T Y Z).mulVec w := by
      intro Z
      obtain ⟨b, hb⟩ := lim_range (fun t => T (Y + t • Z) (Y + t • Z) * Q)
        (fun t => (2 : ℝ) • (T Y Z).mulVec w + t • (T Z Z).mulVec w)
        ((pencil_cont T hs Y Z).matrix_mul continuous_const) (by fun_prop) (by
          filter_upwards [(line_ne (Y := Z) hY).filter_mono nhdsWithin_le_nhds] with t ht
          simp only [zero_smul, add_zero]
          exact (hmax _ ht).trans hYm) (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t ≠ 0 := ht
          refine ⟨t⁻¹ • w, ?_⟩
          rw [← mulVec_mulVec, mulVec_smul, hQ2 w hwX, pencil_expand T hs, add_mulVec, add_mulVec,
            mulVec_smul, hwY, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul, smul_zero,
            zero_add, smul_smul, smul_smul]
          congr 2 <;> field_simp)
      refine ⟨(1 / 2 : ℝ) • b, ?_⟩
      simp only [zero_smul, add_zero] at hb
      rw [mulVec_smul, hb, smul_smul]
      norm_num
    choose g hg using h2
    let c := (D * (m Y).transpose).mulVec v
    let b0 := ∑ s, c s • g (x s)
    have h3 : (T Y Y).mulVec v = (T Y Y).mulVec (Q.mulVec b0) := by
      rw [mulVec_mulVec]
      simp only [b0]
      rw [mulVec_sum]
      simp only [mulVec_smul, hg]
      conv_lhs => rw [h1, Matrix.mul_assoc, ← mulVec_mulVec]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hmx]
      show ∑ s, m Y i s * c s = ∑ s, c s * m Y i s
      exact Finset.sum_congr rfl fun s _ => mul_comm (m Y i s) (c s)
    exact ⟨Q.mulVec b0, v - Q.mulVec b0, by abel, hQ1 _, by rw [mulVec_sub, h3, sub_self]⟩
  intro Z _
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ Y0 + t • Z ≠ 0 ∧
      (T Y0 Y0 * Q).rank ≤ (T (Y0 + t • Z) (Y0 + t • Z) * Q).rank := by
    have h1 := rank_lower (fun t => T (Y0 + t • Z) (Y0 + t • Z) * Q)
      ((pencil_cont T hs Y0 Z).matrix_mul continuous_const)
    simp only [zero_smul, add_zero] at h1
    filter_upwards [self_mem_nhdsWithin, (line_ne (Y := Z) hY0).filter_mono nhdsWithin_le_nhds,
      h1.filter_mono nhdsWithin_le_nhds] with t a b c
    exact ⟨a, b, c⟩
  obtain ⟨t, ht0, h1, h2⟩ := hev.exists
  have e : Z = t⁻¹ • ((Y0 + t • Z) - Y0) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨h1, good _ h1 h2⟩) (Submodule.subset_span ⟨hY0, good _ hY0 le_rfl⟩))

/-- Global linear factorization. -/
theorem global (hn : 3 * ν < n) :
    ∃ (D : Matrix (Fin ν) (Fin ν) ℝ) (m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ),
      D.transpose = D ∧ IsUnit D.det ∧ ∀ u, T u u = m u * D * (m u).transpose := by
  obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ, X ≠ 0 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp at this⟩
  have half : ∀ (A B : Matrix (Fin n) (Fin n) ℝ), (2 : ℝ) • A = B + B → A = B := by
    intro A B h
    rw [← two_smul ℝ] at h
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h
  obtain ⟨D, C, hD, hD', h0⟩ : ∃ (D : Matrix (Fin ν) (Fin ν) ℝ) (C : Matrix (Fin n) (Fin ν) ℝ),
      D.transpose = D ∧ IsUnit D.det ∧ T X X = C * D * C.transpose := by
    obtain ⟨w, hw, hw1, -, -⟩ := common hn (hr X hX) (hr X hX) (hr X hX)
    have hwX := dual T hs ht hp hr hX hw1
    obtain ⟨D, m, x, hD, hD', -, hm⟩ := local_factor T hs ht hp hr hw
    exact ⟨D, m X, hD, hD', half _ _ (hm X X hwX hwX)⟩
  let b := Module.Basis.ofSpan (good_span T hs ht hp hr hn hX)
  have hb : ∀ i, b i ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ a c, v = a + c ∧
      (T X X).mulVec a = 0 ∧ (T (b i) (b i)).mulVec c = 0 := fun i =>
    Module.Basis.ofSpan_subset (good_span T hs ht hp hr hn hX) ⟨i, rfl⟩
  have hex : ∀ i, ∃ M : Matrix (Fin n) (Fin ν) ℝ, T (b i) (b i) = M * D * M.transpose ∧
      (2 : ℝ) • T X (b i) = C * D * M.transpose + M * D * C.transpose := by
    intro i
    obtain ⟨w, hw, hw1, hw2, -⟩ := common hn (hr X hX) (hr _ (hb i).1) (hr X hX)
    have k1 := dual T hs ht hp hr hX hw1
    have k2 := dual T hs ht hp hr (hb i).1 hw2
    obtain ⟨m, hm1, hm2⟩ := local_norm T hs ht hp hr hX hD' h0 hw k1
    refine ⟨m (b i), half _ _ (hm2 _ _ k2 k2), ?_⟩
    rw [hm2 _ _ k1 k2, hm1]
  choose M hM1 hM2 using hex
  have hpair : ∀ i j, (2 : ℝ) • T (b i) (b j) =
      M i * D * (M j).transpose + M j * D * (M i).transpose := by
    intro i j
    obtain ⟨w, hw, hw1, hw2, hw3⟩ := common hn (hr X hX) (hr _ (hb i).1) (hr _ (hb j).1)
    have k1 := dual T hs ht hp hr hX hw1
    have k2 := dual T hs ht hp hr (hb i).1 hw2
    have k3 := dual T hs ht hp hr (hb j).1 hw3
    obtain ⟨m, hm1, hm2⟩ := local_norm T hs ht hp hr hX hD' h0 hw k1
    have u : ∀ i, (T w w).mulVec (b i) = 0 → m (b i) = M i := by
      intro i k
      refine uniq (hr X hX) (hr _ (hb i).1) (hb i).2 hD' h0 (half _ _ (hm2 _ _ k k)) (hM1 i) ?_
      have := hm2 _ _ k1 k
      rw [hm1] at this
      rw [← this, hM2]
    rw [hm2 _ _ k2 k3, u i k2, u j k3]
  let m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ := b.constr ℝ M
  have hm : ∀ i, m (b i) = M i := fun i => b.constr_basis ℝ M i
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mk₂ ℝ (fun u v => m u * D * (m v).transpose + m v * D * (m u).transpose)
      (fun a a' c => by
        simp only [map_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel)
      (fun r a c => by
        simp only [map_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add])
      (fun a c c' => by
        simp only [map_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel)
      (fun r a c => by
        simp only [map_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add])
  have hF : (2 : ℝ) • T = F := by
    refine LinearMap.ext_basis b b fun i j => ?_
    show (2 : ℝ) • T (b i) (b j) = m (b i) * D * (m (b j)).transpose +
      m (b j) * D * (m (b i)).transpose
    rw [hm, hm, hpair]
  refine ⟨D, m, hD, hD', fun u => half _ _ ?_⟩
  have := LinearMap.congr_fun (LinearMap.congr_fun hF u) u
  exact this

end Glue
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B
open Matrix

/-- Pair symmetry. -/
lemma pair_symm' {α : Type} {R : α → α → α → α → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : α) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 l i j k]

lemma sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, ∑ l, f i j k l := by
  have h1 : ∀ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, f i j k l := by
    intro l
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := fun i k => f i _ k l)]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The polarized Jacobi operator. -/
lemma polar {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ u v l i,
      T u v l i = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => Matrix.of fun l i =>
    ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l) ?_ ?_ ?_ ?_, fun _ _ _ _ => rfl⟩
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B Matrix in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.factorization :
  ∀ n ν : ℕ, 3 * ν + 1 ≤ n → ∀ R : Fin n → Fin n → Fin n → Fin n → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).rank = ν) →
    ∃ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      L.transpose = L ∧ IsUnit L.det ∧ ∀ u : Fin n → ℝ,
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
          ∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u) := by
  intro n ν hn R h1 h2 h3 hrk
  have h4 := pair_symm' h1 h2 h3
  obtain ⟨T, hT⟩ := polar R
  have hTu : ∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    intro u
    ext l i
    rw [hT, of_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hs : ∀ u v, T u v = T v u := by
    intro u v
    ext l i
    rw [hT, hT]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ht : ∀ u v, (T u v).transpose = T u v := by
    intro u v
    ext l i
    rw [transpose_apply, hT, hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : R l k j i = R i j k l := by rw [h4 l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]
    ring
  have hdot : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
      (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l * x i * y l := by
    intro u v x y
    simp only [mulVec, dotProduct, hT, Finset.sum_mul]
  have hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
    intro u v x y
    have e : ∀ u v x y : Fin n → ℝ, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
        (1 / 2 : ℝ) * (u j * v k * x i * y l) * (R i j k l + R i k j l) := by
      intro u v x y
      rw [hdot]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have : ∀ g : Fin n → Fin n → ℝ, ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k *
          x i * y l = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k * x i * y l) * (g j k + g k j) := by
        intro g
        have a1 : ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (v k * u j) * g k j * x i * y l := Finset.sum_comm
        have a2 : ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k) * g j k * x i * y l +
              ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [a2, a1]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      exact this fun j k => R i j k l
    rw [e, e, sum4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have a1 : R j i l k = R i j k l := by rw [h1 j i l k, h2 i j l k, neg_neg]
    have a2 : R j l i k = R i k j l := h4 j l i k
    rw [a1, a2]
    ring
  have hr : ∀ u, u ≠ 0 → (T u u).rank = ν := by
    intro u hu
    obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
    have : T (r • v) (r • v) = (r * r) • T v v := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [this, rank_smul' _ (mul_ne_zero hr hr), hTu]
    exact hrk v hv
  obtain ⟨D, m, hD, hD', hm⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.B.global T hs ht hp hr (by omega)
  refine ⟨D, fun s => Matrix.of fun i j => m (Pi.single j 1) i s, hD, hD', fun u => ?_⟩
  rw [mm_eq, ← hTu, hm]
  have : mm (fun s => Matrix.of fun i j => m (Pi.single j 1) i s) u = m u := by
    ext i s
    have h5 : u = ∑ j, u j • (Pi.single j 1 : Fin n → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h5]
    rw [map_sum, Matrix.sum_apply]
    simp only [mm, mulVec, dotProduct, of_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this]


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C
open Matrix Topology Filter

/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_range {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℝ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℝ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℝ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lower {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℝ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℝ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

/-- For a symmetric matrix the range is orthogonal to the kernel. -/
lemma sym_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

section Pencil
variable {n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)

lemma pencil_expand (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) (t : ℝ) :
    T (X + t • Y) (X + t • Y) = T X X + (2 * t) • T X Y + (t * t) • T Y Y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y X]
  module

lemma pencil_cont (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) :
    Continuous fun t : ℝ => T (X + t • Y) (X + t • Y) := by
  simp only [pencil_expand T hs]
  fun_prop

lemma line_ne {X Y : Fin n → ℝ} (hX : X ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • Y ≠ 0 := by
  have : Continuous fun t : ℝ => X + t • Y := by fun_prop
  exact this.continuousAt.eventually_ne (by simpa using hX)

/-- First order: the derivative maps the kernel to the range. -/
lemma first_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ) :
    ∃ x, (T X X).mulVec x = (T X Y).mulVec w := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (2 : ℝ) • (T X Y).mulVec w + t • (T Y Y).mulVec w) (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • w, ?_⟩
      rw [pencil_expand T hs, add_mulVec, add_mulVec, mulVec_smul, hw, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_smul, smul_zero, zero_add, smul_smul, smul_smul]
      congr 2 <;> field_simp)
  refine ⟨(1 / 2 : ℝ) • x, ?_⟩
  simp only [zero_smul, add_zero] at hx
  rw [mulVec_smul, hx, smul_smul]
  norm_num

/-- Second order: the Schur complement of a pencil of constant rank vanishes on the kernel. -/
lemma second_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w z : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ)
    (hz : (T X X).mulVec z = (2 : ℝ) • (T X Y).mulVec w) :
    ∃ x, (T X X).mulVec x = (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z - t • (T Y Y).mulVec z)
    (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨(t⁻¹ * t⁻¹) • (w - t • z), ?_⟩
      rw [pencil_expand T hs, mulVec_smul, add_mulVec, add_mulVec]
      simp only [mulVec_sub, mulVec_smul, smul_mulVec, hw, hz]
      match_scalars <;> field_simp <;> ring)
  exact ⟨x, by simpa using hx⟩

/-- A positive semidefinite pencil of constant rank with large source has a constant kernel. -/
lemma const_kernel (hs : ∀ u v, T u v = T v u) (ht : ∀ u, (T u u).transpose = T u u)
    (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    (hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w) (hn : (p - r + 1) * r < n)
    {X X' : Fin n → ℝ} (hX : X ≠ 0) (hX' : X' ≠ 0) {w : Fin p → ℝ}
    (hw : (T X' X').mulVec w = 0) : (T X X).mulVec w = 0 := by
  -- the zero set of the form at a kernel vector
  have key : ∀ {Z : Fin n → ℝ} (_ : Z ≠ 0) {v : Fin p → ℝ} (_ : (T Z Z).mulVec v = 0)
      (Y : Fin n → ℝ), (T Z Y).mulVec v = 0 → (T Y Y).mulVec v = 0 := by
    intro Z hZ v hv Y hY
    obtain ⟨x, hx⟩ := second_order T hs r hr hZ hv Y (z := 0) (by simp [hY])
    have h0 : (T Y Y).mulVec v ⬝ᵥ v = 0 := by
      have : (T Y Y).mulVec v = (T Z Z).mulVec x := by simp [hx]
      rw [this, sym_dot (ht Z), hv, dotProduct_zero]
    have hP : (T Y Y).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
      · have := hpos Y x
        rw [dotProduct_comm] at this
        simpa using this
    exact (hP.dotProduct_mulVec_zero_iff v).1 (by
      rw [dotProduct_comm] at h0
      simpa using h0)
  have hker : ∀ Z, Z ≠ 0 → Module.finrank ℝ (LinearMap.ker (T Z Z).mulVecLin) = p - r := by
    intro Z hZ
    have h1 := LinearMap.finrank_range_add_finrank_ker (T Z Z).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T Z Z).mulVecLin) = r := hr Z hZ
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (T X X).mulVecLin) (hker X hX)
  have hb : ∀ i, (T X X).mulVec (b i : Fin p → ℝ) = 0 := fun i => LinearMap.mem_ker.1 (b i).2
  let g : ∀ (Z : Fin n → ℝ) (v : Fin p → ℝ), (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ) := fun Z v =>
    { toFun := fun Y => (T Z Y).mulVec v
      map_add' := fun a c => by simp [add_mulVec]
      map_smul' := fun a c => by simp [smul_mulVec] }
  have hg : ∀ Z, Z ≠ 0 → ∀ v, (T Z Z).mulVec v = 0 → ∀ Y,
      g Z v Y ∈ LinearMap.range (T Z Z).mulVecLin := by
    intro Z hZ v hv Y
    obtain ⟨x, hx⟩ := first_order T hs r hr hZ hv Y
    exact ⟨x, hx⟩
  let G : (Fin n → ℝ) →ₗ[ℝ] (Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin :=
    (LinearMap.pi fun i => (g X (b i)).codRestrict _ (hg X hX _ (hb i))).prod
      ((g X' w).codRestrict _ (hg X' hX' _ hw))
  have hlt : Module.finrank ℝ ((Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = r := hr X hX
    have h2 : Module.finrank ℝ (LinearMap.range (T X' X').mulVecLin) = r := hr X' hX'
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have hGY : G Y = 0 := hY
  have h1 : ∀ i, (T Y Y).mulVec (b i : Fin p → ℝ) = 0 := by
    intro i
    refine key hX (hb i) Y ?_
    have := congrFun (congrArg Prod.fst hGY) i
    exact congrArg Subtype.val this
  have h2 : (T Y Y).mulVec w = 0 := by
    refine key hX' hw Y ?_
    have := congrArg Prod.snd hGY
    exact congrArg Subtype.val this
  have hle : LinearMap.ker (T X X).mulVecLin ≤ LinearMap.ker (T Y Y).mulVecLin := by
    intro v hv
    have := b.sum_repr ⟨v, hv⟩
    have h3 : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin p → ℝ) := by
      have h4 := congrArg Subtype.val this
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h4.symm
    rw [LinearMap.mem_ker, h3]
    simp [mulVec_smul, h1, map_sum]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hker X hX, hker Y hY0])
  have : w ∈ LinearMap.ker (T Y Y).mulVecLin := h2
  rw [← heq] at this
  exact this

end Pencil
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C
open Matrix Topology Filter

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)


/-- A matrix of full column rank is injective. -/
lemma inj_of_rank {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : p ≤ A.rank) {v : Fin p → ℝ}
    (hv : A.mulVec v = 0) : v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have : v ∈ LinearMap.ker A.mulVecLin := hv
  rwa [h3, Submodule.mem_bot] at this

lemma left_inv {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : ∀ v, A.mulVec v = 0 → v = 0) :
    ∃ E : Matrix (Fin p) (Fin n) ℝ, E * A = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
  rw [← this]
  congr 1
  exact (LinearMap.toMatrix'_toLin' A).symm

lemma det_of_rank {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (h : p ≤ A.rank) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (inj_of_rank h hv0)

lemma nullity_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (1 - B * A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (1 - A * B).mulVecLin) := by
  have hm : ∀ v, v ∈ LinearMap.ker (1 - B * A).mulVecLin → v = B.mulVec (A.mulVec v) := by
    intro v hv
    have : (1 - B * A).mulVec v = 0 := hv
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_zero.1 this
  let f : LinearMap.ker (1 - B * A).mulVecLin →ₗ[ℝ] LinearMap.ker (1 - A * B).mulVecLin :=
    (A.mulVecLin.comp (Submodule.subtype _)).codRestrict _ (by
      intro v
      have h := hm v.1 v.2
      show (1 - A * B).mulVec (A.mulVec v.1) = 0
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, sub_self])
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro v w hvw
  have h : A.mulVec v.1 = A.mulVec w.1 := congrArg Subtype.val hvw
  apply Subtype.ext
  rw [hm v.1 v.2, hm w.1 w.2, h]

lemma rank_swap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    (1 - B * A).rank + n = (1 - A * B).rank + p := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - B * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - A * B).mulVecLin
  have h3 : Module.finrank ℝ (LinearMap.range (1 - B * A).mulVecLin) = (1 - B * A).rank := rfl
  have h4 : Module.finrank ℝ (LinearMap.range (1 - A * B).mulVecLin) = (1 - A * B).rank := rfl
  rw [h3, Module.finrank_fin_fun] at h1
  rw [h4, Module.finrank_fin_fun] at h2
  have := nullity_le A B
  have := nullity_le B A
  omega

lemma herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.transpose = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma rank_smul' {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin p) ℝ) (d : ℝ), (d • B).rank ≤ B.rank := by
    intro B d
    have : d • B = (d • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 _ _) ?_
  have := h1 (c • A) c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Symmetric matrices with the same characteristic polynomial have eigenspaces of equal size. -/
lemma rank_shift {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : A.charpoly = B.charpoly) (c : ℝ) :
    (1 - c • A).rank = (1 - c • B).rank := by
  by_cases hc : c = 0
  · simp [hc]
  have e : ∀ C : Matrix (Fin n) (Fin n) ℝ, (1 - c • C).rank = (C - c⁻¹ • 1).rank := by
    intro C
    have : 1 - c • C = (-c) • (C - c⁻¹ • 1) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]
      module
    rw [this, rank_smul' _ (neg_ne_zero.2 hc)]
  rw [e, e]
  have s : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.transpose = C →
      (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    intro C hC
    apply herm
    rw [transpose_sub, transpose_smul, transpose_one, hC]
  have hp : (A - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      (B - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly := by
    have k : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : ℝ),
        (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.eval x =
          C.charpoly.eval (x + c⁻¹) := by
      intro C x
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
        ring
      · simp [Matrix.scalar_apply, hij]
    exact Polynomial.funext fun x => by rw [k, k, h]
  rw [(s A hA).rank_eq_card_non_zero_eigs, (s B hB).rank_eq_card_non_zero_eigs]
  simp only [((s A hA).eigenvalues_eq_eigenvalues_iff (s B hB)).2 hp]

/-- Orthonormal eigenvectors of a symmetric matrix. -/
lemma spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (x : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧ (∀ i, A.mulVec (x i) = e i • x i) ∧
      (∀ v : Fin n → ℝ, v = ∑ i, (x i ⬝ᵥ v) • x i) ∧
      A.rank = Fintype.card {i // e i ≠ 0} := by
  have h := herm hA
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp, h.eigenvalues, ?_, ?_, ?_,
    h.rank_eq_card_non_zero_eigs⟩
  · intro i j
    have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  · intro i
    exact h.mulVec_eigenvectorBasis i
  · intro v
    have := h.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) this
    rw [map_sum] at h2
    simp only [map_smul] at h2
    refine Eq.trans h2.symm ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [h.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp

lemma eig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    A.charpoly.eval c = 0 ↔ ∃ x, x ≠ 0 ∧ A.mulVec x = c • x := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have : ∀ v, (Matrix.scalar (Fin n) c).mulVec v = c • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, this, sub_eq_zero, eq_comm]

/-- The form of a symmetric matrix dominates a multiple of the form of its square. -/
lemma dom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (m : ℝ)
    (h : ∀ e, e ≠ 0 → (∃ x, x ≠ 0 ∧ A.mulVec x = e • x) → m ≤ e⁻¹) (y : Fin n → ℝ) :
    m * (A.mulVec y ⬝ᵥ A.mulVec y) ≤ A.mulVec y ⬝ᵥ y := by
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec hA
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have hc : ∀ i, x i ⬝ᵥ A.mulVec y = e i * (x i ⬝ᵥ y) := by
    intro i
    rw [← sym_dot hA, h2, smul_dotProduct, smul_eq_mul]
  rw [par (A.mulVec y) (A.mulVec y), par (A.mulVec y) y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc]
  by_cases h0 : e i = 0
  · simp [h0]
  · have h4 := h (e i) h0 ⟨x i, hx i, h2 i⟩
    have h5 : 0 ≤ (e i * (x i ⬝ᵥ y)) ^ 2 := sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (e i)⁻¹ * (e i * (x i ⬝ᵥ y)) ^ 2 = e i * (x i ⬝ᵥ y) * (x i ⬝ᵥ y) := by
      field_simp
    nlinarith

lemma skew_of {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, J.mulVec u ⬝ᵥ u = 0) :
    J.transpose = -J := by
  have hq : ∀ u v, J.mulVec u ⬝ᵥ v + J.mulVec v ⬝ᵥ u = 0 := by
    intro u v
    have := h (u + v)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h v] at this
    linarith
  ext i j
  have := hq (Pi.single i 1) (Pi.single j 1)
  simp at this
  simp only [transpose_apply, Matrix.neg_apply]
  linarith

lemma normalize {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ∃ (r : ℝ) (v : Fin n → ℝ), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The matrix with columns M_s u. -/
def mm {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i s => (M s).mulVec u i

lemma mm_eq {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin n → ℝ) : (∑ s, ∑ t, L s t • vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
      mm M u * L * (mm M u).transpose := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply, mm, of_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma mm_smul {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) :
    mm M (r • u) = r • mm M u := by
  ext i s
  simp [mm, mulVec_smul]

lemma mm_add {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mm M (u + v) = mm M u + mm M v := by
  ext i s
  simp [mm, mulVec_add]

lemma mm_mulVec {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (w : Fin p → ℝ) : (mm M u).mulVec w = (∑ s, w s • M s).mulVec u := by
  ext i
  rw [sum_mulVec]
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mm,
    of_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C
open Matrix Topology Filter

/-- The symmetric bilinear pencil |u|^2 N - m M(u)^T M(u). -/
lemma pencil_exists {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) (m : ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ, ∀ u v,
      T u v = (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u) := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u)) ?_ ?_ ?_ ?_,
      fun u v => rfl⟩
  · intro a b c
    simp only [mm_add, add_dotProduct, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, smul_dotProduct, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module
  · intro a b c
    simp only [mm_add, dotProduct_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, dotProduct_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module

/-- One vector of the eigenspace of an extremal eigenvalue does not depend on the point. -/
lemma peel {n p : ℕ} (hp : 0 < p) (hn0 : 0 < n) (hn : (p + 1) ^ 2 < 4 * n)
    (L : Matrix (Fin p) (Fin p) ℝ) (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ)
    (hL : L.transpose = L)
    (hrk : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = p)
    (hP : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) :
    ∃ (l : ℝ) (w : Fin p → ℝ), l ≠ 0 ∧ l * (w ⬝ᵥ L⁻¹.mulVec w) = 1 ∧
      ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w := by
  have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
      mm M u * L * (mm M u).transpose := by
    intro u
    rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
  have hLd : IsUnit L.det := by
    refine det_of_rank ((hrk e he).symm.le.trans ?_)
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hNs : L⁻¹.transpose = L⁻¹ := by rw [transpose_nonsing_inv, hL]
  have hmr : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → p ≤ (mm M u).rank := by
    intro u hu
    refine (hrk u hu).symm.le.trans ?_
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  -- the extremal eigenvalue
  obtain ⟨l, hl0, hlP, hlm⟩ : ∃ l : ℝ, l ≠ 0 ∧ P.eval l = 0 ∧
      ∀ e, e ≠ 0 → P.eval e = 0 → l⁻¹ ≤ e⁻¹ := by
    have hPm : P ≠ 0 := by
      rw [← hP e he]
      exact (Matrix.charpoly_monic _).ne_zero
    obtain ⟨x, ev, h1, h2, h3, h4⟩ := spec (ksym e)
    rw [hrk e he] at h4
    have : Nonempty {i // ev i ≠ 0} := Fintype.card_pos_iff.1 (h4 ▸ hp)
    obtain ⟨i, hi⟩ := this
    have hroot : P.eval (ev i) = 0 := by
      rw [← hP e he]
      refine (eig_iff _ _).2 ⟨x i, ?_, h2 i⟩
      intro h0
      have := h1 i i
      simp [h0] at this
    obtain ⟨l, hl, hmin⟩ := (P.roots.toFinset.filter (· ≠ 0)).exists_min_image (fun e => e⁻¹)
      ⟨ev i, by simp [hPm, hroot, hi]⟩
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPm,
      Polynomial.IsRoot.def] at hl hmin
    exact ⟨l, hl.2, hl.1, fun e he he' => hmin e ⟨he', he⟩⟩
  obtain ⟨T, hT⟩ := pencil_exists M L⁻¹ l⁻¹
  have hTu : ∀ u, T u u = (u ⬝ᵥ u) • L⁻¹ - l⁻¹ • ((mm M u).transpose * mm M u) := by
    intro u
    rw [hT]
    module
  have hTsm : ∀ (r : ℝ) u, T (r • u) (r • u) = (r * r) • T u u := by
    intro r u
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hT1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank = (T e e).rank := by
    have h5 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank + n =
        (1 - l⁻¹ • (mm M u * L * (mm M u).transpose)).rank + p := by
      intro u hu
      have h6 : T u u = L⁻¹ * (1 - (l⁻¹ • (L * (mm M u).transpose)) * mm M u) := by
        rw [hTu, hu, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc L, Matrix.nonsing_inv_mul_cancel_left _ _ hLd]
      rw [h6, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hLd),
        rank_swap, Matrix.mul_smul, Matrix.mul_assoc]
    intro u hu
    have h7 := h5 u hu
    have h8 := h5 e he
    rw [rank_shift (ksym u) (ksym e) ((hP u hu).trans (hP e he).symm)] at h7
    omega
  have hTr : ∀ u : Fin n → ℝ, u ≠ 0 → (T u u).rank = (T e e).rank := by
    intro u hu
    obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
    rw [hTsm, rank_smul' _ (mul_ne_zero hr hr), hT1 v hv]
  have hrp : (T e e).rank ≤ p := by
    simpa using Matrix.rank_le_width (T e e)
  have hpos1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u hu w
    obtain ⟨E, hE⟩ := left_inv (fun v hv => inj_of_rank (hmr u hu) hv)
    have hE' : (mm M u).transpose * E.transpose = 1 := by
      rw [← transpose_mul, hE, transpose_one]
    obtain ⟨y, hy⟩ : ∃ y, (mm M u).transpose.mulVec y = L⁻¹.mulVec w :=
      ⟨E.transpose.mulVec (L⁻¹.mulVec w), by rw [mulVec_mulVec, hE', one_mulVec]⟩
    have hw : w = L.mulVec ((mm M u).transpose.mulVec y) := by
      rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hK : (mm M u * L * (mm M u).transpose).mulVec y = (mm M u).mulVec w := by
      rw [hw, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hd := dom (ksym u) l⁻¹ (fun e he hx => hlm e he (by
      rw [← hP u hu]
      exact (eig_iff _ _).2 hx)) y
    rw [hK] at hd
    rw [hTu, hu, one_smul, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, ← mulVec_mulVec,
      smul_eq_mul]
    have a1 : (mm M u).transpose.mulVec ((mm M u).mulVec w) ⬝ᵥ w =
        (mm M u).mulVec w ⬝ᵥ (mm M u).mulVec w := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have a2 : L⁻¹.mulVec w ⬝ᵥ w = (mm M u).mulVec w ⬝ᵥ y := by
      rw [← hy, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
    rw [a1, a2]
    linarith
  have hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u w
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
      rw [hTsm, smul_mulVec, smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (mul_self_nonneg r) (hpos1 v hv w)
  -- a kernel vector at e
  obtain ⟨x, hx0, hx⟩ := (eig_iff (mm M e * L * (mm M e).transpose) l).1 (by rw [hP e he]; exact hlP)
  let w0 : Fin p → ℝ := l⁻¹ • L.mulVec ((mm M e).transpose.mulVec x)
  have hw0 : (mm M e).mulVec w0 = x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, hx, smul_smul,
      inv_mul_cancel₀ hl0, one_smul]
  have hNw0 : L⁻¹.mulVec w0 = l⁻¹ • (mm M e).transpose.mulVec x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hLd, one_mulVec]
  have hker : (T e e).mulVec w0 = 0 := by
    rw [hTu, he, one_smul, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hw0, hNw0, sub_self]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hall : ∀ u : Fin n → ℝ, (T u u).mulVec w0 = 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · refine const_kernel T ?_ ?_ (T e e).rank hTr hpos ?_ hu he0 hker
      · intro u v
        rw [hT, hT, dotProduct_comm, add_comm]
      · intro u
        rw [hTu, transpose_sub, transpose_smul, transpose_smul, transpose_mul, transpose_transpose,
          hNs]
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hrp
        generalize (T e e).rank = r at *
        subst ha
        rw [Nat.add_sub_cancel_left]
        zify at hn ⊢
        nlinarith [sq_nonneg ((a : ℤ) + 1 - r)]
  have hall' : ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w0) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w0 := by
    intro u
    have := hall u
    rw [hTu, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, sub_eq_zero] at this
    rw [mul_smul, this, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hk : l * (w0 ⬝ᵥ L⁻¹.mulVec w0) = x ⬝ᵥ x := by
    have h1 := hall' e
    rw [he, mul_one] at h1
    rw [← smul_eq_mul, ← dotProduct_smul, ← h1, dotProduct_mulVec, vecMul_transpose, hw0]
  have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun h => hx0 (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨l, (Real.sqrt (x ⬝ᵥ x))⁻¹ • w0, hl0, ?_, ?_⟩
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, mul_assoc l, ← mul_inv, Real.mul_self_sqrt hxp.le, mul_comm l, mul_assoc, hk,
      inv_mul_cancel₀ hxp.ne']
  · intro u
    rw [mulVec_smul, mulVec_smul, hall' u, mulVec_smul L⁻¹ _ w0, smul_comm]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C
open Matrix Topology Filter

lemma rank_add_le' {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A basis of a hyperplane as a matrix with a left inverse. -/
lemma hyper {ν : ℕ} {q : Fin (ν + 1) → ℝ} (hq : q ≠ 0) :
    ∃ (B : Matrix (Fin (ν + 1)) (Fin ν) ℝ) (C : Matrix (Fin ν) (Fin (ν + 1)) ℝ),
      C * B = 1 ∧ (∀ v, B.mulVec v ⬝ᵥ q = 0) ∧ ∀ w, w ⬝ᵥ q = 0 → B.mulVec (C.mulVec w) = w := by
  let f : (Fin (ν + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ q
      map_add' := fun a b => add_dotProduct a b q
      map_smul' := fun r a => by simp }
  have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
    have : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      refine LinearMap.surjective ?_
      intro h0
      have : f q = 0 := by rw [h0]; rfl
      exact hq (dotProduct_self_eq_zero.1 this)
    rw [this, finrank_top, Module.finrank_self]
  have hk : Module.finrank ℝ (LinearMap.ker f) = ν := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hr, Module.finrank_fin_fun] at this
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hk
  let B : Matrix (Fin (ν + 1)) (Fin ν) ℝ := Matrix.of fun s j => (b j : Fin (ν + 1) → ℝ) s
  have hB : ∀ v, B.mulVec v = ((∑ j, v j • b j : LinearMap.ker f) : Fin (ν + 1) → ℝ) := by
    intro v
    ext s
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      B, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨C, hC⟩ := left_inv (A := B) (fun v hv => by
    rw [hB] at hv
    have h1 : (∑ j, v j • b j : LinearMap.ker f) = 0 := Subtype.ext hv
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h1 j)
  refine ⟨B, C, hC, ?_, ?_⟩
  · intro v
    rw [hB]
    exact (∑ j, v j • b j : LinearMap.ker f).2
  · intro w hw
    have h2 : B.mulVec (b.repr ⟨w, hw⟩) = w := by
      rw [hB]
      have := b.sum_repr ⟨w, hw⟩
      exact congrArg Subtype.val this
    obtain ⟨v, hv⟩ : ∃ v, B.mulVec v = w := ⟨_, h2⟩
    rw [← hv, mulVec_mulVec v C B, hC, one_mulVec]

theorem factor {n : ℕ} (hn0 : 0 < n) : ∀ ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = ν) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then u ⬝ᵥ u else 0) ∧
      (∀ s, ∃ C : Fin ν → ℝ, ∀ u, (J s).mulVec u = (mm M u).mulVec C) ∧
      ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → mm M u * L * (mm M u).transpose =
          ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro ν
  induction ν with
  | zero =>
    intro _ L M P _ _ _ _
    refine ⟨Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, ?_⟩
    intro u _
    ext i j
    simp [mul_apply]
  | succ ν ih =>
    intro hn L M P hL hrk hP hu0
    obtain ⟨l, w, hl0, hw, hall⟩ := peel (Nat.succ_pos ν) hn0 hn L M P hL hrk hP
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
    have hLd : IsUnit L.det := by
      refine det_of_rank ((hrk e he).symm.le.trans ?_)
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    obtain ⟨q, hq⟩ : ∃ q, q = L⁻¹.mulVec w := ⟨_, rfl⟩
    rw [← hq] at hw
    simp only [← hq] at hall
    have hLq : L.mulVec q = w := by
      rw [hq, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hw
    obtain ⟨B, C, hCB, hB, hBC⟩ := hyper hq0
    obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = ∑ s, w s • M s := ⟨_, rfl⟩
    have hJm : ∀ u, J0.mulVec u = (mm M u).mulVec w := fun u => by rw [hJ0, mm_mulVec]
    have hJn : ∀ u, J0.mulVec u ⬝ᵥ J0.mulVec u = u ⬝ᵥ u := by
      intro u
      rw [hJm, dotProduct_mulVec, ← mulVec_transpose, hall, smul_dotProduct, dotProduct_comm q,
        smul_eq_mul]
      linear_combination (u ⬝ᵥ u) * hw
    have hKJ : ∀ u, (mm M u * L * (mm M u).transpose).mulVec (J0.mulVec u) =
        (l * (u ⬝ᵥ u)) • J0.mulVec u := by
      intro u
      rw [hJm, ← mulVec_mulVec, hall, ← mulVec_mulVec, mulVec_smul, hLq, mulVec_smul]
    have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
        mm M u * L * (mm M u).transpose := by
      intro u
      rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
    have hJu1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → J0.mulVec u ⬝ᵥ u = 0 := by
      intro u hu
      have h1 := sym_dot (ksym u) (J0.mulVec u) u
      rw [hu0 u hu, dotProduct_zero, hKJ, hu, mul_one, smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl0
    have hJu : ∀ u : Fin n → ℝ, J0.mulVec u ⬝ᵥ u = 0 := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
        simp [mulVec_smul, hJu1 v hv]
    -- the complementary block
    obtain ⟨L2, hL2⟩ : ∃ L2, L2 = L - l • vecMulVec w w := ⟨_, rfl⟩
    have hL2s : L2.transpose = L2 := by
      rw [hL2, transpose_sub, transpose_smul, transpose_vecMulVec, hL]
    have hL2q : L2.mulVec q = 0 := by
      rw [hL2, sub_mulVec, hLq, smul_mulVec, vecMulVec_mulVec]
      have : l • MulOpposite.op (w ⬝ᵥ q) • w = (l * (w ⬝ᵥ q)) • w := by
        rw [op_smul_eq_smul, smul_smul]
      rw [this, hw, one_smul, sub_self]
    have hBCL : B * (C * L2) = L2 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hBC _ (by rw [sym_dot hL2s, hL2q, dotProduct_zero])
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = C * L2 * C.transpose := ⟨_, rfl⟩
    have hL1s : L1.transpose = L1 := by
      rw [hL1, transpose_mul, transpose_mul, transpose_transpose, hL2s, Matrix.mul_assoc]
    have hL21 : B * L1 * B.transpose = L2 := by
      have h1 : (L2 * C.transpose) * B.transpose = L2 := by
        have := congrArg transpose hBCL
        rwa [transpose_mul, transpose_mul, hL2s] at this
      calc B * L1 * B.transpose = (B * (C * L2)) * C.transpose * B.transpose := by
            rw [hL1]
            simp only [Matrix.mul_assoc]
        _ = L2 := by rw [hBCL, h1]
    let M' : Fin ν → Matrix (Fin n) (Fin n) ℝ := fun j => ∑ s, B s j • M s
    have hM' : ∀ u, mm M' u = mm M u * B := by
      intro u
      ext i j
      have := congrFun (mm_mulVec M u (fun s => B s j)) i
      simp only [mm, of_apply, M']
      rw [← this]
      rfl
    have hK' : ∀ u, mm M' u * L1 * (mm M' u).transpose = mm M u * L * (mm M u).transpose -
        l • vecMulVec (J0.mulVec u) (J0.mulVec u) := by
      intro u
      have h1 : mm M' u * L1 * (mm M' u).transpose = mm M u * L2 * (mm M u).transpose := by
        rw [hM', transpose_mul, ← hL21]
        simp only [Matrix.mul_assoc]
      rw [h1, hL2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMul_transpose, hJm]
    have hdef : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ x, x ≠ l →
        (mm M' u * L1 * (mm M' u).transpose).charpoly.eval x * (x - l) = P.eval x * x := by
      intro u hu x hx
      have h1 := deflate_eval (mm M u * L * (mm M u).transpose) (J0.mulVec u)
        ((hJn u).trans hu) l l (by rw [hKJ, hu, mul_one]) x hx
      rw [hK', h1, hP u hu, sub_add_cancel]
    obtain ⟨c, J, h1, h2, h3, h4⟩ := ih (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hn) L1 M'
      (mm M' e * L1 * (mm M' e).transpose).charpoly hL1s (fun u hu => by
        refine le_antisymm ?_ ?_
        · refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
          simpa using Matrix.rank_le_width L1
        · have h5 : mm M u * L * (mm M u).transpose = mm M' u * L1 * (mm M' u).transpose +
              vecMulVec (l • J0.mulVec u) (J0.mulVec u) := by
            rw [hK', smul_vecMulVec]
            abel
          have h6 := hrk u hu
          rw [h5] at h6
          have h7 := rank_add_le' (mm M' u * L1 * (mm M' u).transpose)
            (vecMulVec (l • J0.mulVec u) (J0.mulVec u))
          have h8 := Matrix.rank_vecMulVec_le (l • J0.mulVec u) (J0.mulVec u)
          omega) (fun u hu => by
        refine poly_eq_of_ne l fun x hx => ?_
        exact mul_right_cancel₀ (sub_ne_zero.2 hx) ((hdef u hu x hx).trans (hdef e he x hx).symm))
      (fun u hu => by
        rw [hK', sub_mulVec, hu0 u hu, smul_mulVec, vecMulVec_mulVec, hJu]
        simp)
    have hcross : ∀ s u, J0.mulVec u ⬝ᵥ (J s).mulVec u = 0 := by
      intro s u
      obtain ⟨D, hD⟩ := h3 s
      rw [hD, hM', ← mulVec_mulVec, hJm, dotProduct_mulVec, ← mulVec_transpose, hall,
        smul_dotProduct, dotProduct_comm q, hB, smul_zero]
    refine ⟨Fin.cons l c, Fin.cons J0 J, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun s => ?_)
      · exact skew_of hJu
      · exact h1 s
    · intro s t u
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
      · simpa using hJn u
      · simpa [(Fin.succ_ne_zero t).symm] using hcross t u
      · rw [dotProduct_comm]
        simpa [Fin.succ_ne_zero s] using hcross s u
      · simpa using h2 s t u
    · refine Fin.cases ?_ (fun s => ?_)
      · exact ⟨w, hJm⟩
      · obtain ⟨D, hD⟩ := h3 s
        exact ⟨B.mulVec D, fun u => by rw [Fin.cons_succ, hD, hM', mulVec_mulVec]⟩
    · intro u hu
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h4 u hu, hK']
      abel

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.C in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.diagonal :
  ∀ n ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L → IsUnit L.det →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).rank = ν) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).charpoly = P) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), ∑ i, (J s).mulVec u i * (J t).mulVec u i =
        if s = t then ∑ i, u i * u i else 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
          ∑ s, c s • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro n ν hν L M P hL _ hrk hP hu
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hν
    · exact h
  simp only [mm_eq] at hrk hP hu ⊢
  obtain ⟨c, J, h1, h2, -, h3⟩ := factor hn0 ν hν L M P hL hrk hP hu
  exact ⟨c, J, h1, h2, h3⟩

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4

section Alg
variable {n : ℕ}

/-- Pair symmetry of an algebraic curvature tensor. -/
lemma pair_symm {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin n) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

/-- An algebraic curvature tensor whose Jacobi operator vanishes on the unit sphere is zero. -/
lemma zero_of_jacobi_zero {D : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, D i j k l = -D j i k l)
    (h3 : ∀ i j k l, D i j k l + D j k i l + D k i j l = 0)
    (h0 : ∀ u : Fin n → ℝ, ∑ a, u a * u a = 1 → ∀ i l, ∑ j, ∑ k, u j * u k * D i j k l = 0)
    (i j k l : Fin n) : D i j k l = 0 := by
  have hv : ∀ v : Fin n → ℝ, ∀ i l, ∑ a, ∑ b, v a * v b * D i a b l = 0 := by
    intro v i l
    by_cases hz : ∑ a, v a * v a = 0
    · have hv0 : ∀ a, v a = 0 := fun a => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg (v a)).1 hz a
          (Finset.mem_univ a))
      simp [hv0]
    · have hp : 0 < ∑ a, v a * v a :=
        lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)) (Ne.symm hz)
      set q := ∑ a, v a * v a with hq
      have hs : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hp.le]
      have e1 : ∀ a b, ((Real.sqrt q)⁻¹ * v a) * ((Real.sqrt q)⁻¹ * v b) = q⁻¹ * (v a * v b) := by
        intro a b
        rw [← hs]
        ring
      have h := h0 (fun a => (Real.sqrt q)⁻¹ * v a) (by
        simp only [e1, ← Finset.mul_sum, ← hq]
        exact inv_mul_cancel₀ hp.ne') i l
      simp only [e1, mul_assoc q⁻¹, ← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hp.ne')
  have hp : ∀ i a b l, D i a b l + D i b a l = 0 := by
    intro i a b l
    have e1 := hv (fun x => (if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) i l
    have e2 := hv (fun x => if x = a then (1 : ℝ) else 0) i l
    have e3 := hv (fun x => if x = b then (1 : ℝ) else 0) i l
    have s1 : ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0) +
        (if x = b then 1 else 0) * (if y = a then 1 else 0)) * D i x y l =
        ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) *
          ((if y = a then 1 else 0) + (if y = b then 1 else 0)) * D i x y l -
        ∑ x, ∑ y, (if x = a then (1 : ℝ) else 0) * (if y = a then 1 else 0) * D i x y l -
        ∑ x, ∑ y, (if x = b then (1 : ℝ) else 0) * (if y = b then 1 else 0) * D i x y l := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have s2 : ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0) +
        (if x = b then 1 else 0) * (if y = a then 1 else 0)) * D i x y l =
        D i a b l + D i b a l := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
        mul_zero]
      simp
    rw [← s2, s1, e1, e2, e3]
    ring
  linarith [hp i j k l, hp j i k l, h3 i j k l, h1 k i j l, h1 j i k l]

lemma cliffTensor_skew1 {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) (i j k l : Fin n) :
    CT i j k l = -CT j i k l := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  rw [hCT i j k l, hCT j i k l]
  have hsum : ∑ s, c s * (J s j l * J s i k - J s i l * J s j k - 2 * (J s j i * J s k l)) =
      -∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hs s i j]
    ring
  linarith

lemma cliffTensor_bianchi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) (i j k l : Fin n) :
    CT i j k l + CT j k i l + CT k i j l = 0 := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  have h0 : ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
    ((if j = l then 1 else 0) * (if k = i then 1 else 0) -
      (if k = l then 1 else 0) * (if j = i then 1 else 0)) +
    ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if i = l then 1 else 0) * (if k = j then 1 else 0)) = 0 := by
    have e1 : (if k = i then (1 : ℝ) else 0) = if i = k then 1 else 0 := by simp [eq_comm]
    have e2 : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
    have e3 : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := by simp [eq_comm]
    rw [e1, e2, e3]
    ring
  have hsum : ∑ s, (c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) +
      c s * (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l)) +
      c s * (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hs s i k, hs s i j, hs s j k]
    ring
  rw [hCT i j k l, hCT j k i l, hCT k i j l]
  have hsum' : (∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) +
      (∑ s, c s * (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l))) +
      (∑ s, c s * (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact hsum
  linear_combination a * h0 + hsum'

lemma cliffTensor_jacobi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) {u : Fin n → ℝ} (hu : ∑ x, u x * u x = 1) (l i : Fin n) :
    ∑ j, ∑ k, u j * u k * CT i j k l =
      (a • (1 - Matrix.vecMulVec u u) +
        ∑ s, (3 * c s) • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) l i := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  have hsc : ∑ j, ∑ k, u j * u k * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) =
      (if l = i then 1 else 0) - u l * u i := by
    have e0 : (if i = l then (1 : ℝ) else 0) = if l = i then 1 else 0 := by simp [eq_comm]
    rw [e0]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have t1 : ∑ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        if l = i then 1 else 0 := by
      have : ∀ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          (if l = i then 1 else 0) * (u j * u j) := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        split_ifs <;> ring
      simp only [this, ← Finset.mul_sum, hu, mul_one]
    have t2 : ∑ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
        u l * u i := by
      have : ∀ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
          if j = l then u j * u i else 0 := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [t1, t2]
  have hJs : ∀ s, ∑ j, ∑ k, u j * u k *
      (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      3 * ((J s).mulVec u l * (J s).mulVec u i) := by
    intro s
    have q1 : ∑ j, ∑ k, u j * u k * J s j k = 0 := by
      have eqneg : ∑ j, ∑ k, u j * u k * J s j k = -∑ j, ∑ k, u j * u k * J s j k := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s j k]
        ring
      linarith
    have q2 : ∑ j, ∑ k, u j * u k * (J s j l * J s i k) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s j l * J s i k) =
          (-J s l j * u j) * ∑ k, J s i k * u k := by
        intro j
        rw [Finset.mul_sum, hs s l j]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    have q3 : ∑ j, ∑ k, u j * u k * (J s i j * J s k l) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s i j * J s k l) =
          (J s i j * u j) * ∑ k, (-J s l k * u k) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s l k]
        ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      ring
    have split_s : ∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        J s i l * (∑ j, ∑ k, u j * u k * J s j k) -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) -
        2 * (∑ j, ∑ k, u j * u k * (J s i j * J s k l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [split_s, q1, q2, q3]
    ring
  simp only [hCT]
  have lhs_eq : ∑ j, ∑ k, u j * u k *
      (a * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
      a * (∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0))) +
      ∑ s, c s * (∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
  rw [lhs_eq, hsc]
  simp only [hJs, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- H1 together with a Jacobi decomposition into quadratic rank-1 tangent projections gives a
Clifford structure on the curvature tensor R. -/
lemma clifford_of_bilinear (hn : 2 ≤ n)
    {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    {m : ℕ} {a : ℝ} {c : Fin m → ℝ}
    {B : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ s x y, B s x y = B s y x)
    (b2 : ∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y)
    (b3 : ∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z)
    (b4 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u)
    (b5 : ∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u)
    (b6 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0)
    (b7 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1)
    (b8 : ∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0)
    (hM : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        a • (1 - Matrix.vecMulVec u u) + ∑ s, (3 * c s) • B s u u) :
    ∃ (m' : ℕ) (a' : ℝ) (c' : Fin m' → ℝ) (J : Fin m' → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a' * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c' s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJB⟩ := hurwitz n m hn B b1 b2 b3 b4 b5 b6 b7 b8
  refine ⟨m, a, c, J, hJ1, hJ2, hJ3, fun i j k l => ?_⟩
  let CT : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q r s =>
    a * ((if p = s then 1 else 0) * (if q = r then 1 else 0) -
      (if q = s then 1 else 0) * (if p = r then 1 else 0)) +
    ∑ t, c t * (J t p s * J t q r - J t q s * J t p r - 2 * (J t p q * J t r s))
  have hCT : ∀ p q r s, CT p q r s =
      a * ((if p = s then 1 else 0) * (if q = r then 1 else 0) -
        (if q = s then 1 else 0) * (if p = r then 1 else 0)) +
      ∑ t, c t * (J t p s * J t q r - J t q s * J t p r - 2 * (J t p q * J t r s)) :=
    fun _ _ _ _ => rfl
  have hD0 : R i j k l - CT i j k l = 0 := by
    refine zero_of_jacobi_zero (D := fun p q r s => R p q r s - CT p q r s)
      (fun p q r s => by linarith [h1 p q r s, cliffTensor_skew1 a c J hCT hJ1 p q r s])
      (fun p q r s => by linarith [h3 p q r s, cliffTensor_bianchi a c J hCT hJ1 p q r s])
      (fun u hu p s => ?_) i j k l
    simp only [mul_sub, Finset.sum_sub_distrib]
    have eR : ∑ q, ∑ r, u q * u r * R p q r s =
        (Matrix.of fun l' i' => ∑ q, ∑ r, u q * u r * R i' q r l') s p := rfl
    rw [eR, hM u hu, cliffTensor_jacobi a c J hCT hJ1 hu s p]
    have hsum_eq : ∑ t, (3 * c t) • B t u u =
        ∑ t, (3 * c t) • Matrix.vecMulVec ((J t).mulVec u) ((J t).mulVec u) :=
      Finset.sum_congr rfl fun t _ => by rw [hJB t u hu]
    rw [hsum_eq, sub_self]
  exact sub_eq_zero.1 hD0

end Alg

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)

/-- Subtraction of the scalar tangent part keeps the characteristic polynomial constant. -/
lemma shift_charpoly {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hA : A.mulVec u = 0)
    (hB : B.mulVec v = 0) (h : A.charpoly = B.charpoly) (a : ℝ) :
    (A - a • (1 - Matrix.vecMulVec u u)).charpoly =
      (B - a • (1 - Matrix.vecMulVec v v)).charpoly := by
  have e : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (x : ℝ),
      (C - a • (1 - Matrix.vecMulVec w w)).charpoly.eval x =
        (C - (-a) • Matrix.vecMulVec w w).charpoly.eval (x + a) := by
    intro C w x
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
      ring
    · simp [Matrix.scalar_apply, hij]
  refine poly_eq_of_ne (-a) fun x hx => ?_
  have hx0 : x + a ≠ 0 := fun h0 => hx (by linarith)
  rw [e, e]
  have h1 := deflate_eval A u hu 0 (-a) (by rw [hA, zero_smul]) (x + a) hx0
  have h2 := deflate_eval B v hv 0 (-a) (by rw [hB, zero_smul]) (x + a) hx0
  rw [h, ← h2] at h1
  exact mul_right_cancel₀ (by simpa using hx0) h1

/-- The Jacobi operator of a curvature tensor kills its own direction. -/
lemma jac_self {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin n → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Finset.sum_mul]
  have hs : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i =
      -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [h1 j i k l]
    ring
  linarith

theorem clifford_of_rank {n ν : ℕ} (hν1 : 3 * ν + 1 ≤ n) (hν2 : (ν + 1) ^ 2 < 4 * n) (hn : 2 ≤ n)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ) (a : ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P)
    (hrk : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
          a • (1 - Matrix.vecMulVec u u)).rank = ν) :
    ∃ (m' : ℕ) (a' : ℝ) (c' : Fin m' → ℝ) (J : Fin m' → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a' * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c' s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  obtain ⟨R', hR'⟩ : ∃ R' : Fin n → Fin n → Fin n → Fin n → ℝ, ∀ i j k l, R' i j k l =
      R i j k l - a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) := ⟨_, fun _ _ _ _ => rfl⟩
  have hJ : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R' i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
          a • (1 - Matrix.vecMulVec u u) := by
    intro u hu
    ext l i
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hR', mul_sub, Finset.sum_sub_distrib]
    congr 1
    have e1 : ∑ j, ∑ k, u j * u k * (a * ((if i = l then (1 : ℝ) else 0) *
        (if j = k then 1 else 0))) = a * (if l = i then 1 else 0) := by
      have : ∀ j k, u j * u k * (a * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
          if j = k then a * (if l = i then 1 else 0) * (u j * u k) else 0 := by
        intro j k
        simp only [eq_comm (a := i) (b := l)]
        split_ifs <;> ring
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hu, mul_one]
    have e2 : ∑ j, ∑ k, u j * u k * (a * ((if j = l then (1 : ℝ) else 0) *
        (if i = k then 1 else 0))) = a * (u l * u i) := by
      have : ∀ j k, u j * u k * (a * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0))) =
          if i = k then (if j = l then a * (u j * u k) else 0) else 0 := by
        intro j k
        split_ifs <;> ring
      simp only [this, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e1, e2]
  have r1 : ∀ i j k l, R' i j k l = -R' j i k l := by
    intro i j k l
    rw [hR', hR', h1 i j k l]
    ring
  have r2 : ∀ i j k l, R' i j k l = -R' i j l k := by
    intro i j k l
    rw [hR', hR', h2 i j k l]
    ring
  have r3 : ∀ i j k l, R' i j k l + R' j k i l + R' k i j l = 0 := by
    intro i j k l
    rw [hR', hR', hR']
    have := h3 i j k l
    simp only [eq_comm (a := k) (b := i), eq_comm (a := k) (b := j), eq_comm (a := j) (b := i)]
    linear_combination this
  obtain ⟨L, M, hL, hL', hLM⟩ := factorization n ν (by omega) R' r1 r2 r3
    (fun u hu => by rw [hJ u hu]; exact hrk u hu)
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by simp [Pi.single_apply]⟩
  obtain ⟨c, J, hJ1, hJ2, hJ3⟩ := diagonal n ν hν2 L M
    ((Matrix.of fun l i => ∑ j, ∑ k, e j * e k * R i j k l) -
          a • (1 - Matrix.vecMulVec e e)).charpoly hL hL'
    (fun u hu => by rw [← hLM, hJ u hu]; exact hrk u hu)
    (fun u hu => by
      rw [← hLM, hJ u hu]
      exact shift_charpoly _ _ u e hu he (jac_self h1 u) (jac_self h1 e)
        ((hP u hu).trans (hP e he).symm) a)
    (fun u _ => by rw [← hLM]; exact jac_self r1 u)
  have hB : ∀ s (u : Fin n → ℝ), (1 / 2 : ℝ) • (Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) +
      Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) =
        Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    intro s u
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hdot : ∀ s t (u : Fin n → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u =
      if s = t then ∑ i, u i * u i else 0 := hJ2
  refine clifford_of_bilinear (m := ν) (a := a) (c := fun s => c s / 3) (by omega) h1 h3 (B := fun s x y => (1 / 2 : ℝ) •
    (Matrix.vecMulVec ((J s).mulVec x) ((J s).mulVec y) +
      Matrix.vecMulVec ((J s).mulVec y) ((J s).mulVec x))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s x y
    rw [add_comm]
  · intro s r x y
    have : (fun i => r * x i) = r • x := rfl
    simp only [this, Matrix.mulVec_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    rw [← smul_add, smul_comm]
  · intro s x y z
    have : (fun i => x i + y i) = x + y := rfl
    simp only [this, Matrix.mulVec_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add]
    module
  · intro s u _
    simp only [hB, Matrix.transpose_vecMulVec]
  · intro s u hu
    simp only [hB]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, if_pos rfl, hu, one_smul]
  · intro s u _
    simp only [hB]
    rw [Matrix.vecMulVec_mulVec]
    have : (J s).mulVec u ⬝ᵥ u = 0 := by
      have h5 : (J s).mulVec u ⬝ᵥ u = -((J s).mulVec u ⬝ᵥ u) := by
        conv_lhs => rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ1 s,
          Matrix.neg_mulVec, neg_dotProduct]
      linarith
    rw [this]
    simp
  · intro s u hu
    simp only [hB]
    rw [Matrix.trace_vecMulVec, hdot, if_pos rfl, hu]
  · intro s t u hst _
    simp only [hB]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, if_neg hst, zero_smul, Matrix.vecMulVec_zero]
  · intro u hu
    simp only [hB]
    have := hJ u hu
    rw [hLM, hJ3 u hu] at this
    have h3c : ∀ s, 3 * (c s / 3) = c s := fun s => by ring
    simp only [h3c]
    rw [this]
    abel

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.H4 := by
  intro R P a ν h1 h2 h3 hP hν hrk
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H4.clifford_of_rank (by omega) (by nlinarith) (by norm_num) R P a h1 h2 h3 hP hrk
