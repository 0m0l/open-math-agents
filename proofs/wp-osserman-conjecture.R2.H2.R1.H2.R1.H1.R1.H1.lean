import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Quadratic Hurwitz-Clifford reconstruction: pairwise orthogonal symmetric bilinear rank-1 tangent
projections on R^n (n >= 2) are realized by anticommuting skew-symmetric orthogonal complex
structures.

For each projection family G = B s, scaling extends the unit-sphere projection identities to all of
R^n: G u u is symmetric, (G u u)^2 = |u|^2 G u u, (G u u) u = 0, trace(G u u) = |u|^2, and
G u u = z z^T for some vector z with |z| = |u|. Expanding these polynomial identities along lines
x + t u at a reference unit vector e_0 with G e_0 e_0 = w_0 w_0^T shows that the linear map
v(u) = 2 (G u e_0) w_0 - <u, e_0> w_0 satisfies 2 G u e_0 = v(u) w_0^T + w_0 v(u)^T and
G u u = v(u) v(u)^T for every u in R^n. Polarizing <v(u), u> = 0, |v(u)|^2 = |u|^2, and
<v_s(u), v_t(u)> = 0 gives J_s^T = -J_s, J_s^2 = -1, and J_s J_t = -(J_t J_s).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H1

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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H1

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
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
