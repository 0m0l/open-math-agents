import OMAStatements.S_mo_164209
import Mathlib

/-!
Proof of mo-164209 (Motzkin-Taussky for Hermitian pencils), Kato-Liouville route with Lagrange
spectral idempotents. The main step is `hermitian_motzkin_taussky` (if every `A + u B` is
diagonalizable then `A B = B A`), assembled from fifteen lemmas; `OMA.solution` follows from it.

Route. Put `T u = A + u B` (every `T u` diagonalizable by hypothesis) and let `g u` be the sum,
over the distinct eigenvalues `μ` of `T u`, of `tr (P_μ B P_μ B)`, where `P_μ` is the Lagrange
spectral idempotent. Let `m` be the largest number of distinct eigenvalues. The set `E` where
`T u` has fewer than `m` distinct eigenvalues is the zero set of a nonzero polynomial (the
determinant of the `m × m` Hankel matrix of traces of powers), so `E` is finite, also when the
discriminant of the characteristic polynomial vanishes identically. Off `E` the distinct
eigenvalues are `m` holomorphic branches (minimal polynomial with holomorphic coefficients from
the Hankel system, then the implicit function theorem), and over every ball that avoids `E` they
are global branches (the spectral curve is a covering map over the complement of `E`, and a ball
is simply connected). On such a ball `g = ∑ e_k (φ_k')^2`, so `g` is holomorphic off `E`.
Bauer-Fike at the diagonalizable point `T u0` plus the Cauchy estimate on a ball of radius
comparable to `|u - u0|` bound every `φ_k'`, so `g` is bounded near every point, and the pencil
`B + s A` gives `g u → tr (B^2)` at infinity. Removable singularities plus Liouville give
`g = tr (B^2)` off `E`. At a real `t` the idempotents are orthogonal projections, so
`tr (B^2) - g t` is a sum of squared Frobenius norms of the off-diagonal blocks `P_ν B P_μ`;
they all vanish, `B` commutes with `T t`, and `A B = B A`.

Groups: G1 spectral algebra, G2 holomorphic branches and topology, G3 analysis and the real axis.
Lemmas are listed in dependency order, so a proof may use every lemma above it.
-/

namespace OMA.P_mo_164209
open OMA.S_mo_164209 Matrix

variable {n : ℕ}

/-! Basic lemmas -/

/-- A Hermitian matrix is diagonalizable (spectral theorem). -/
lemma isDiagonalizable_of_isHermitian {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    IsDiagonalizable M := by
  classical
  set U : Matrix (Fin n) (Fin n) ℂ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  refine ⟨star U, RCLike.ofReal ∘ hM.eigenvalues, ⟨⟨star U, U, hU1, hU2⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hU1]
  calc star U * M * U
      = star U * (U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U) * U := by
        rw [← hspec]
    _ = (star U * U) * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * (star U * U) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
        rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- The conjugate transpose of a diagonalizable matrix is diagonalizable. -/
lemma isDiagonalizable_conjTranspose {M : Matrix (Fin n) (Fin n) ℂ} (h : IsDiagonalizable M) :
    IsDiagonalizable Mᴴ := by
  obtain ⟨P, d, hP, hPd⟩ := h
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have h3 : (P⁻¹)ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h4 : Pᴴ * (P⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h2, conjTranspose_one]
  refine ⟨(P⁻¹)ᴴ, star d, ⟨⟨(P⁻¹)ᴴ, Pᴴ, h3, h4⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv h3]
  have h5 := congrArg conjTranspose hPd
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose] at h5
  rw [Matrix.mul_assoc]
  exact h5

/-- Bauer-Fike, entrywise: if `P * M * P⁻¹ = diagonal d`
and `(M + E) x = μ x` with `x ≠ 0`, then `μ` is within the `i`-th absolute row sum of
`P * E * P⁻¹` of some `d i`. Proof: `y = P x`, an index `i` maximizing `‖y i‖`, coordinate `i`. -/
theorem bauer_fike_entry {P M : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hM : P * M * P⁻¹ = diagonal d) (E : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ} {x : Fin n → ℂ}
    (hx : x ≠ 0) (hμ : (M + E) *ᵥ x = μ • x) :
    ∃ i, ‖μ - d i‖ ≤ ∑ j, ‖(P * E * P⁻¹) i j‖ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hne : Nonempty (Fin n) := by
    by_contra h
    apply hx
    funext j
    exact absurd ⟨j⟩ h
  set y : Fin n → ℂ := P *ᵥ x with hy
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx
    have h3 : P⁻¹ *ᵥ y = x := by rw [hy, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [← h3, h0, Matrix.mulVec_zero]
  set F : Matrix (Fin n) (Fin n) ℂ := P * E * P⁻¹ with hF
  have e1 : P * M = diagonal d * P := by
    calc P * M = P * M * (P⁻¹ * P) := by rw [h2, Matrix.mul_one]
      _ = (P * M * P⁻¹) * P := by simp only [Matrix.mul_assoc]
      _ = diagonal d * P := by rw [hM]
  have e2 : P * E = F * P := by
    calc P * E = P * E * (P⁻¹ * P) := by rw [h2, Matrix.mul_one]
      _ = F * P := by simp only [hF, Matrix.mul_assoc]
  have hkey : diagonal d *ᵥ y + F *ᵥ y = μ • y := by
    have h4 := congrArg (fun v => P *ᵥ v) hμ
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec] at h4
    rw [e1, e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h4
    exact h4
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => ‖y j‖)
  have hyi : 0 < ‖y i‖ := by
    by_contra hneg
    apply hy0
    funext j
    have h5 : ‖y j‖ ≤ 0 := le_trans (hi j) (not_lt.1 hneg)
    simpa using h5
  have hcoord : (μ - d i) * y i = ∑ j, F i j * y j := by
    have h6 := congrFun hkey i
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h6
    rw [Matrix.mulVec, dotProduct] at h6
    linear_combination (-1 : ℂ) * h6
  refine ⟨i, ?_⟩
  have hb : ‖μ - d i‖ * ‖y i‖ ≤ (∑ j, ‖F i j‖) * ‖y i‖ := by
    rw [← norm_mul, hcoord, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)
  exact le_of_mul_le_mul_right hb hyi

/-- The pencil as one matrix over `ℂ[X]`, evaluated at `u`. Plain
`simp` loops on this goal, so the proof uses `simp only`. -/
lemma pencil_eval (A B : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).map
      (Polynomial.evalRingHom u) = A + u • B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]

/-! Definitions -/

/-- The distinct eigenvalues of `M` (roots of the characteristic polynomial). -/
noncomputable def spec (M : Matrix (Fin n) (Fin n) ℂ) : Finset ℂ := M.charpoly.roots.toFinset

/-- Lagrange basis polynomial at the node `μ` for the node set `S`. -/
noncomputable def lagr (S : Finset ℂ) (μ : ℂ) : Polynomial ℂ :=
  ∏ ν ∈ S.erase μ, (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν))

/-- Spectral idempotent of `M` at `μ`: the Lagrange polynomial of `spec M` at `μ`, evaluated at
`M`. For diagonalizable `M` and `μ ∈ spec M` it is the projection onto the `μ`-eigenspace along
the other eigenspaces (orthogonal when `M` is Hermitian). -/
noncomputable def specProj (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Polynomial.aeval M (lagr (spec M) μ)

/-- The pinching trace `∑_μ tr (P_μ X P_μ X)` of `X` for the spectral idempotents of `M`. -/
noncomputable def pinchTrace (M X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ μ ∈ spec M, (specProj M μ * X * specProj M μ * X).trace

/-- The global function of the route: `g u = pinchTrace (A + u B) B`. -/
noncomputable def gfun (A B : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) : ℂ := pinchTrace (A + u • B) B

/-- The `m × m` Hankel matrix of traces of powers, `H i j = tr (M ^ (i + j))`. -/
noncomputable def hankel (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (M ^ (i.val + j.val)).trace

/-- `φ : Fin m → ℂ → ℂ` lists, holomorphically on `U`, the `m` distinct eigenvalues of `A + u B`
(pointwise injective and onto `spec (A + u • B)`). -/
def LocBr (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (U : Set ℂ) (φ : Fin m → ℂ → ℂ) : Prop :=
  (∀ k, DifferentiableOn ℂ (φ k) U) ∧
    ∀ u ∈ U, Function.Injective (fun k => φ k u) ∧ ∀ z, z ∈ spec (A + u • B) ↔ ∃ k, φ k u = z

/-- `E` is a good exceptional set: finite, and on every ball avoiding it the distinct eigenvalues
of the pencil are given by `m` global holomorphic branches (one `m` for all balls). -/
def GoodExc (A B : Matrix (Fin n) (Fin n) ℂ) (E : Set ℂ) : Prop :=
  E.Finite ∧ ∃ m : ℕ, ∀ (c : ℂ) (r : ℝ), Metric.ball c r ⊆ Eᶜ →
    ∃ φ : Fin m → ℂ → ℂ, LocBr A B m (Metric.ball c r) φ

/-- The spectral curve `{(u, z) | z is an eigenvalue of A + u B}` in `ℂ × ℂ`. -/
def specCurve (A B : Matrix (Fin n) (Fin n) ℂ) : Set (ℂ × ℂ) := {p | p.2 ∈ spec (A + p.1 • B)}

/-! The fifteen lemmas of the route, in dependency order -/

/-- Membership in `spec` means having an eigenvector. -/
lemma r1p3_mem_spec_iff {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} :
    z ∈ spec M ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  have hsc : ∀ v : Fin n → ℂ, Matrix.scalar (Fin n) z *ᵥ v = z • v := by
    intro v
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  unfold spec
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero,
    Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at h
    exact h.symm
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, hsc, h, sub_self]

lemma r1p3_smul_mem_spec {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (c : ℂ) (hz : z ∈ spec M) :
    c * z ∈ spec (c • M) := by
  obtain ⟨v, hv, h⟩ := r1p3_mem_spec_iff.1 hz
  refine r1p3_mem_spec_iff.2 ⟨v, hv, ?_⟩
  rw [Matrix.smul_mulVec, h, smul_smul]

lemma r1p3_diag_mem_spec {M : Matrix (Fin n) (Fin n) ℂ} {P : Matrix (Fin n) (Fin n) ℂ}
    {d : Fin n → ℂ} (hP : IsUnit P) (hPd : P * M * P⁻¹ = diagonal d) (i : Fin n) :
    d i ∈ spec M := by
  have hc : M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (d j)) := by
    rw [← Matrix.charpoly_diagonal, ← hPd]
    have := Matrix.charpoly_units_conj hP.unit M
    rw [IsUnit.unit_spec] at this
    exact this.symm
  unfold spec
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero,
    Polynomial.IsRoot.def, hc, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- (G3.a, Bauer-Fike in spectrum form.) Write `P M0 P⁻¹ = diagonal d` and take
`K = ∑ i, ∑ j, ‖(P M1 P⁻¹) i j‖`. An eigenvalue `z` of `M0 + w M1` has an eigenvector
(`Matrix.exists_mulVec_eq_zero_iff` on `z - (M0 + w M1)`), so `bauer_fike_entry` with
`E = w • M1` gives `‖z - d i‖ ≤ K ‖w‖`, and `d i ∈ spec M0` because the charpoly of `M0` is
`∏ (X - d i)` (`Matrix.charpoly_units_conj`, `Matrix.charpoly_diagonal`). -/
lemma bauer_fike (M0 M1 : Matrix (Fin n) (Fin n) ℂ) (h0 : IsDiagonalizable M0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w z : ℂ, z ∈ spec (M0 + w • M1) → ∃ μ ∈ spec M0, ‖z - μ‖ ≤ K * ‖w‖ := by
  classical
  obtain ⟨P, d, hP, hPd⟩ := h0
  refine ⟨∑ i, ∑ j, ‖(P * M1 * P⁻¹) i j‖, by positivity, ?_⟩
  intro w z hz
  obtain ⟨v, hv, hMv⟩ := r1p3_mem_spec_iff.1 hz
  obtain ⟨i, hi⟩ := bauer_fike_entry hP hPd (w • M1) hv hMv
  refine ⟨d i, r1p3_diag_mem_spec hP hPd i, ?_⟩
  calc ‖z - d i‖ ≤ ∑ j, ‖(P * (w • M1) * P⁻¹) i j‖ := hi
    _ = ‖w‖ * ∑ j, ‖(P * M1 * P⁻¹) i j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ‖w‖ * ∑ i, ∑ j, ‖(P * M1 * P⁻¹) i j‖ := by
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun i => ∑ j, ‖(P * M1 * P⁻¹) i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖(P * M1 * P⁻¹) i j‖) * ‖w‖ := mul_comm _ _

/-- Conjugation commutes with powers. -/
lemma r1p1_conj_pow {P Q N : Matrix (Fin n) (Fin n) ℂ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (k : ℕ) : (Q * N * P) ^ k = Q * N ^ k * P := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hQP]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc Q * N ^ k * P * (Q * N * P) = Q * N ^ k * (P * Q) * N * P := by
          simp only [Matrix.mul_assoc]
      _ = Q * (N ^ k * N) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Conjugation commutes with polynomial evaluation. -/
lemma r1p1_aeval_conj {P Q N : Matrix (Fin n) (Fin n) ℂ} (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (p : Polynomial ℂ) : Polynomial.aeval (Q * N * P) p = Q * Polynomial.aeval N p * P := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r1p1_conj_pow hQP hPQ, Matrix.mul_smul, Matrix.smul_mul]

/-- Polynomial evaluation at a diagonal matrix. -/
lemma r1p1_aeval_diagonal (d : Fin n → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (diagonal d) p = diagonal (fun i => p.eval (d i)) := by
  rw [Polynomial.aeval_eq_sum_range]
  ext i j
  simp only [Matrix.diagonal_pow, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.eval_eq_sum_range]
  · simp [hij]

/-- The Lagrange polynomial takes the value `1` at its node and `0` at the other nodes. -/
lemma r1p1_lagr_eval {S : Finset ℂ} {μ x : ℂ} (hx : x ∈ S) :
    (lagr S μ).eval x = if x = μ then 1 else 0 := by
  unfold lagr
  rw [Polynomial.eval_prod]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun ν hν => ?_
    have hne : x - ν ≠ 0 := sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hν))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ hne
  · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, hx⟩) ?_
    simp

/-- The spectrum of a diagonalized matrix is the set of diagonal entries. -/
lemma r1p1_spec_eq {M P : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hPd : P * M * P⁻¹ = diagonal d) : spec M = Finset.univ.image d := by
  classical
  have hc : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
    rw [← Matrix.charpoly_diagonal, ← hPd]
    have h := Matrix.charpoly_units_conj hP.unit M
    rw [IsUnit.unit_spec] at h
    exact h.symm
  unfold spec
  rw [hc]
  ext z
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.monic_prod_X_sub_C d _).ne_zero,
    Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_image]
  simp [sub_eq_zero, eq_comm]

/-- Conjugated form of the spectral idempotents. -/
lemma r1p1_specProj_conj {M P : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hPd : P * M * P⁻¹ = diagonal d) {μ : ℂ} :
    specProj M μ = P⁻¹ * diagonal (fun i => if d i = μ then (1 : ℂ) else 0) * P := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hMe : M = P⁻¹ * diagonal d * P := by
    rw [← hPd]
    calc M = (P⁻¹ * P) * M * (P⁻¹ * P) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * M * P⁻¹) * P := by simp only [Matrix.mul_assoc]
  have hS := r1p1_spec_eq hP hPd
  have e1 : specProj M μ = Polynomial.aeval (P⁻¹ * diagonal d * P) (lagr (spec M) μ) := by
    unfold specProj
    rw [← hMe]
  have hf : (fun i => (lagr (spec M) μ).eval (d i)) = fun i => if d i = μ then (1 : ℂ) else 0 := by
    funext i
    exact r1p1_lagr_eval (hS ▸ Finset.mem_image_of_mem d (Finset.mem_univ i))
  rw [e1, r1p1_aeval_conj h2 h1, r1p1_aeval_diagonal, hf]

/-- (G1.a, spectral idempotents of a diagonalizable matrix.) If
`P M P⁻¹ = diagonal d` then `spec M` is the image of `d` (`Matrix.charpoly_units_conj`,
`Matrix.charpoly_diagonal`), and since `lagr S μ` takes the value `1` at `μ` and `0` at the other
points of `S`, `P (specProj M μ) P⁻¹ = diagonal (fun i => if d i = μ then 1 else 0)`. All four
claims follow by conjugating back; the trace is the number of `i` with `d i = μ`. -/
lemma specProj_spec {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsDiagonalizable M) :
    (∑ μ ∈ spec M, specProj M μ = 1) ∧
    (∀ μ ∈ spec M, M * specProj M μ = μ • specProj M μ) ∧
    (∀ μ ∈ spec M, ∀ ν ∈ spec M,
      specProj M μ * specProj M ν = if μ = ν then specProj M μ else 0) ∧
    (∀ μ ∈ spec M, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (specProj M μ).trace = k) := by
  classical
  obtain ⟨P, d, hP, hPd⟩ := hM
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hMe : M = P⁻¹ * diagonal d * P := by
    rw [← hPd]
    calc M = (P⁻¹ * P) * M * (P⁻¹ * P) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * M * P⁻¹) * P := by simp only [Matrix.mul_assoc]
  have hS := r1p1_spec_eq hP hPd
  have hQ := fun μ => r1p1_specProj_conj (μ := μ) hP hPd
  have hmulc : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (P⁻¹ * X * P) * (P⁻¹ * Y * P) = P⁻¹ * (X * Y) * P := by
    intro X Y
    calc (P⁻¹ * X * P) * (P⁻¹ * Y * P) = P⁻¹ * X * (P * P⁻¹) * Y * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (X * Y) * P := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : ∑ μ ∈ spec M, diagonal (fun i => if d i = μ then (1 : ℂ) else 0) = 1 := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [Finset.sum_ite_eq]
        rw [if_pos]
        rw [hS]
        exact Finset.mem_image_of_mem d (Finset.mem_univ i)
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, Finset.sum_const_zero]
    calc ∑ μ ∈ spec M, specProj M μ
        = ∑ μ ∈ spec M, P⁻¹ * diagonal (fun i => if d i = μ then (1 : ℂ) else 0) * P :=
          Finset.sum_congr rfl fun μ _ => hQ μ
      _ = P⁻¹ * (∑ μ ∈ spec M, diagonal (fun i => if d i = μ then (1 : ℂ) else 0)) * P := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 1 := by rw [hsum, Matrix.mul_one, h2]
  · intro μ _
    rw [hQ μ]
    conv_lhs => rw [hMe]
    rw [hmulc, Matrix.diagonal_mul_diagonal]
    have : (fun i => d i * if d i = μ then (1 : ℂ) else 0) =
        μ • (fun i => if d i = μ then (1 : ℂ) else 0) := by
      funext i
      by_cases h : d i = μ <;> simp [h]
    rw [this, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  · intro μ _ ν _
    rw [hQ μ, hQ ν, hmulc, Matrix.diagonal_mul_diagonal]
    split_ifs with hμν
    · subst hμν
      have : (fun i => (if d i = μ then (1 : ℂ) else 0) * if d i = μ then (1 : ℂ) else 0) =
          fun i => if d i = μ then (1 : ℂ) else 0 := by
        funext i
        by_cases h : d i = μ <;> simp [h]
      rw [this]
    · have : (fun i => (if d i = μ then (1 : ℂ) else 0) * if d i = ν then (1 : ℂ) else 0) =
          fun _ => 0 := by
        funext i
        by_cases h : d i = μ
        · simp [h, hμν]
        · simp [h]
      rw [this, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro μ hμ
    refine ⟨(Finset.univ.filter fun i => d i = μ).card, ?_, ?_, ?_⟩
    · rw [hS, Finset.mem_image] at hμ
      obtain ⟨i, _, hi⟩ := hμ
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    · calc (Finset.univ.filter fun i => d i = μ).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    · rw [hQ μ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
        Matrix.trace_diagonal]
      rw [Finset.sum_boole]

/-- Undo the diagonalization. -/
lemma r1p1_eq_conj {M P : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hPd : P * M * P⁻¹ = diagonal d) : M = P⁻¹ * diagonal d * P := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  rw [← hPd]
  calc M = (P⁻¹ * P) * M * (P⁻¹ * P) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * M * P⁻¹) * P := by simp only [Matrix.mul_assoc]

/-- Traces of powers of a diagonalized matrix are power sums of the diagonal entries. -/
lemma r1p1_trace_pow {M P : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hPd : P * M * P⁻¹ = diagonal d) (k : ℕ) : (M ^ k).trace = ∑ l, d l ^ k := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  rw [r1p1_eq_conj hP hPd, r1p1_conj_pow h2 h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1,
    Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- A polynomial vanishing at every diagonal entry kills the matrix. -/
lemma r1p1_aeval_eq_zero {M P : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hP : IsUnit P)
    (hPd : P * M * P⁻¹ = diagonal d) {q : Polynomial ℂ} (hq : ∀ i, q.eval (d i) = 0) :
    Polynomial.aeval M q = 0 := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  rw [r1p1_eq_conj hP hPd, r1p1_aeval_conj h2 h1, r1p1_aeval_diagonal]
  have : (fun i => q.eval (d i)) = fun _ => 0 := funext hq
  rw [this, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The Lagrange polynomial of `S` at `μ ∈ S` has degree less than `card S`. -/
lemma r1p1_lagr_natDegree {S : Finset ℂ} {μ : ℂ} (hμ : μ ∈ S) :
    (lagr S μ).natDegree < S.card := by
  have h1 : (lagr S μ).natDegree ≤ (S.erase μ).card := by
    unfold lagr
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun ν _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_sub_C]
  rw [Finset.card_erase_of_mem hμ] at h1
  have : 0 < S.card := Finset.card_pos.2 ⟨μ, hμ⟩
  omega

/-- (G1.b, Hankel criterion.) For diagonalizable `M` with `r = card (spec M) ≤ m`.
If `r < m`, the coefficients of `q = ∏_{μ ∈ spec M} (X - μ)` (degree `r < m`, coefficient `r` is
`1`) form a nonzero kernel vector of `hankel M m`, because row `i` gives `tr (M^i q(M)) = 0` and
`q(M) = 0`. If `r = m` and `hankel M m * c = 0`, then `p = ∑ c_j X^j` has `tr (s(M) p(M)) = 0` for
every `s` of degree `< m`; with `s = lagr (spec M) μ` this is `p(μ) tr (P_μ) = 0`, so `p` vanishes
at the `m` points of `spec M`, so `p = 0` and `c = 0`. -/
lemma hankel_det_eq_zero_iff {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsDiagonalizable M) {m : ℕ}
    (hm : (spec M).card ≤ m) : (hankel M m).det = 0 ↔ (spec M).card < m := by
  classical
  obtain ⟨P, d, hP, hPd⟩ := hM
  have hS := r1p1_spec_eq hP hPd
  have htr := r1p1_trace_pow hP hPd
  have hdS : ∀ l, d l ∈ spec M := fun l => hS ▸ Finset.mem_image_of_mem d (Finset.mem_univ l)
  have hHv : ∀ (c : Fin m → ℂ) (i : Fin m), (hankel M m *ᵥ c) i =
      ∑ l, d l ^ (i : ℕ) * ∑ j : Fin m, c j * d l ^ (j : ℕ) := by
    intro c i
    simp only [Matrix.mulVec, dotProduct, hankel, Matrix.of_apply, htr]
    simp only [Finset.sum_mul, Finset.mul_sum, pow_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · intro hdet
    by_contra hlt
    have hcard : (spec M).card = m := le_antisymm hm (not_lt.1 hlt)
    obtain ⟨c, hc0, hHc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    set p : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) with hp
    have hpe : ∀ x, p.eval x = ∑ j : Fin m, c j * x ^ (j : ℕ) := by
      intro x
      simp [hp, Polynomial.eval_finsetSum]
    have hroot : ∀ μ ∈ spec M, p.eval μ = 0 := by
      intro μ hμ
      set s := lagr (spec M) μ with hs
      have hsdeg : s.natDegree < m := hcard ▸ r1p1_lagr_natDegree hμ
      have hse : ∀ x, s.eval x = ∑ i : Fin m, s.coeff i * x ^ (i : ℕ) := by
        intro x
        rw [Polynomial.eval_eq_sum_range' hsdeg,
          ← Fin.sum_univ_eq_sum_range (fun i => s.coeff i * x ^ i) m]
      have key : ∑ i : Fin m, s.coeff i * (hankel M m *ᵥ c) i =
          ∑ l, s.eval (d l) * p.eval (d l) := by
        simp only [hHv, hse, hpe, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have h0 : ∑ l, s.eval (d l) * p.eval (d l) = 0 := by
        rw [← key, hHc]
        simp
      have h1 : ∑ l, s.eval (d l) * p.eval (d l) =
          ∑ l ∈ Finset.univ.filter (fun l => d l = μ), p.eval μ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hs, r1p1_lagr_eval (hdS l)]
        split_ifs with h
        · rw [h, one_mul]
        · rw [zero_mul]
      rw [h1, Finset.sum_const, nsmul_eq_mul] at h0
      have hpos : 0 < (Finset.univ.filter fun l => d l = μ).card := by
        rw [hS, Finset.mem_image] at hμ
        obtain ⟨i, _, hi⟩ := hμ
        exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hpos.ne')
    have hp0 : p = 0 := by
      by_contra hpne
      have hdeg : p.natDegree < m := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hpne]
        exact Polynomial.degree_sum_fin_lt c
      exact hpne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (spec M) hroot
        (hcard ▸ hdeg))
    apply hc0
    funext j
    have hcj : p.coeff j = c j := by
      simp [hp, Fin.val_inj]
    rw [← hcj, hp0, Polynomial.coeff_zero]
    rfl
  · intro hlt
    set q : Polynomial ℂ := ∏ μ ∈ spec M, (Polynomial.X - Polynomial.C μ) with hq
    have hqm : q.Monic := Polynomial.monic_prod_X_sub_C (fun μ => μ) _
    have hqdeg : q.natDegree = (spec M).card :=
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card _ (fun μ => μ)
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => q.coeff j, ?_, ?_⟩
    · intro hc
      have h := congrFun hc ⟨(spec M).card, hlt⟩
      simp only [Pi.zero_apply] at h
      rw [← hqdeg, hqm.coeff_natDegree] at h
      exact one_ne_zero h
    · funext i
      rw [hHv]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : ∑ j : Fin m, q.coeff j * d l ^ (j : ℕ) = q.eval (d l) := by
        rw [Polynomial.eval_eq_sum_range' (hqdeg ▸ hlt),
          ← Fin.sum_univ_eq_sum_range (fun j => q.coeff j * d l ^ j) m]
      rw [this, hq, Polynomial.eval_prod, Finset.prod_eq_zero (hdS l) (by simp), mul_zero]

/-- The pencil as one matrix of polynomials in `u`. -/
noncomputable def r1p1_pp (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C

/-- The Hankel matrix of the pencil, with polynomial entries. -/
noncomputable def r1p1_hp (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
  Matrix.of fun i j => ((r1p1_pp A B) ^ (i.val + j.val)).trace

/-- Evaluating the polynomial trace of a power of the pencil. -/
lemma r1p1_trace_pow_eval (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (u : ℂ) :
    (((r1p1_pp A B) ^ k).trace).eval u = ((A + u • B) ^ k).trace := by
  unfold r1p1_pp
  rw [← pencil_eval A B u, ← Matrix.map_pow]
  simp only [Matrix.trace, Matrix.diag, Polynomial.eval_finsetSum, Matrix.map_apply,
    Polynomial.coe_evalRingHom]

/-- Evaluating the polynomial Hankel matrix. -/
lemma r1p1_hp_eval (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (u : ℂ) :
    (r1p1_hp A B m).map (Polynomial.eval u) = hankel (A + u • B) m := by
  ext i j
  simp only [Matrix.map_apply, r1p1_hp, Matrix.of_apply, hankel]
  exact r1p1_trace_pow_eval A B _ u

/-- Evaluating the polynomial Hankel determinant. -/
lemma r1p1_hp_det_eval (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (u : ℂ) :
    ((r1p1_hp A B m).det).eval u = (hankel (A + u • B) m).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    Polynomial.coe_evalRingHom, r1p1_hp_eval]

/-- The number of distinct eigenvalues of a diagonalizable matrix is at most `n`. -/
lemma r1p1_card_spec_le {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsDiagonalizable M) :
    (spec M).card ≤ n := by
  classical
  obtain ⟨P, d, hP, hPd⟩ := hM
  rw [r1p1_spec_eq hP hPd]
  exact Finset.card_image_le.trans (by simp)

/-- (G1.c, finite exceptional set.) Take `m` the largest value of
`card (spec (A + u • B))` (at most `n`) and `u*` where it is attained. The function
`u ↦ det (hankel (A + u • B) m)` is the evaluation of one polynomial (build the Hankel matrix over
`ℂ[X]` from `A.map C + X • B.map C`, then `RingHom.map_det`, `Matrix.trace` of a mapped matrix
and `pencil_eval`). It is nonzero at `u*` and vanishes on the set below by
`hankel_det_eq_zero_iff`, so that set lies in the finite root set of a nonzero polynomial
(`Polynomial.finite_setOfPred_isRoot`). -/
lemma finite_exceptional {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ u : ℂ, IsDiagonalizable (A + u • B)) :
    ∃ m : ℕ, (∀ u : ℂ, (spec (A + u • B)).card ≤ m) ∧
      {u : ℂ | (spec (A + u • B)).card < m}.Finite := by
  classical
  have hle : ∀ u : ℂ, (spec (A + u • B)).card ≤ n := fun u => r1p1_card_spec_le (h u)
  set m := Nat.findGreatest (fun k => ∃ u : ℂ, (spec (A + u • B)).card = k) n with hmdef
  have hm : ∀ u : ℂ, (spec (A + u • B)).card ≤ m := fun u => Nat.le_findGreatest (hle u) ⟨u, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u : ℂ, (spec (A + u • B)).card = m :=
    Nat.findGreatest_spec (P := fun k => ∃ u : ℂ, (spec (A + u • B)).card = k) (hle 0) ⟨0, rfl⟩
  refine ⟨m, hm, ?_⟩
  have hD0 : (r1p1_hp A B m).det ≠ 0 := by
    intro h0
    have h1 : (hankel (A + u0 • B) m).det = 0 := by
      rw [← r1p1_hp_det_eval, h0, Polynomial.eval_zero]
    rw [hankel_det_eq_zero_iff (h u0) (hm u0), hu0] at h1
    exact lt_irrefl m h1
  refine (Polynomial.finite_setOfPred_isRoot hD0).subset fun u hu => ?_
  show Polynomial.IsRoot (r1p1_hp A B m).det u
  rw [Polynomial.IsRoot, r1p1_hp_det_eval]
  exact (hankel_det_eq_zero_iff (h u) (hm u)).2 hu

/-! Helpers for roots_holomorphic -/

open Polynomial Filter Topology in
lemma r1p2_monic {m : ℕ} (a : Fin m → ℂ) :
    (X ^ m + ∑ j : Fin m, C (a j) * X ^ (j : ℕ) : ℂ[X]).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

open Polynomial Filter Topology in
lemma r1p2_natDegree {m : ℕ} (a : Fin m → ℂ) :
    (X ^ m + ∑ j : Fin m, C (a j) * X ^ (j : ℕ) : ℂ[X]).natDegree = m := by
  rw [natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow m
  · rw [degree_X_pow]; exact degree_sum_fin_lt a

open Polynomial Filter Topology in
lemma r1p2_eval {m : ℕ} (a : Fin m → ℂ) (z : ℂ) :
    (X ^ m + ∑ j : Fin m, C (a j) * X ^ (j : ℕ) : ℂ[X]).eval z =
      z ^ m + ∑ j : Fin m, a j * z ^ (j : ℕ) := by
  simp [eval_finsetSum]

open Polynomial Filter Topology in
lemma r1p2_eq_prod {p : ℂ[X]} {m : ℕ} (hp : p.Monic) (hd : p.natDegree = m) (ψ : Fin m → ℂ)
    (hinj : Function.Injective ψ) (hroot : ∀ k, p.eval (ψ k) = 0) :
    p = ∏ k : Fin m, (X - C (ψ k)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnd : (Finset.univ.val.map ψ).Nodup := Multiset.Nodup.map hinj Finset.univ.nodup
  have hle : Finset.univ.val.map ψ ≤ p.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    exact (mem_roots hp0).2 (hroot k)
  have heq : Finset.univ.val.map ψ = p.roots := by
    apply Multiset.eq_of_le_of_card_le hle
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hd]
    exact card_roots' p
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [← heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hd]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard]
  rw [← heq, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

open Polynomial Filter Topology in
lemma r1p2_root_enum {p : ℂ[X]} {m : ℕ} (hd : p.natDegree = m) (hsep : p.Separable) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ ∀ k, p.eval (z k) = 0 := by
  classical
  have hnd : p.roots.Nodup := nodup_roots hsep
  have hcard : p.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hd]
  have hp0 : p ≠ 0 := hsep.ne_zero
  let e : Fin m ≃ p.roots.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun k => (e k : ℂ), ?_, ?_⟩
  · intro k l h
    exact e.injective (Subtype.ext h)
  · intro k
    have h1 := (e k).2
    rw [Multiset.mem_toFinset, mem_roots hp0] at h1
    exact h1

open Polynomial Filter Topology in
lemma r1p2_isInvertible {L : ℂ →L[ℂ] ℂ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (L 1) h), ?_⟩
  apply ContinuousLinearMap.ext_ring
  simp [ContinuousLinearEquiv.unitsEquivAut_apply]

open Polynomial Filter Topology in
lemma r1p2_roots_holo {m : ℕ} {c : Fin m → ℂ → ℂ} {u1 : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ j, DifferentiableOn ℂ (c j) (Metric.ball u1 ρ))
    (hsep : (Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c j u1) * Polynomial.X ^ (j : ℕ) :
      Polynomial ℂ).Separable) :
    ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (φ k) (Metric.ball u1 ε)) ∧
      ∀ u ∈ Metric.ball u1 ε, Function.Injective (fun k => φ k u) ∧
        (Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c j u) * Polynomial.X ^ (j : ℕ) :
          Polynomial ℂ) = ∏ k : Fin m, (Polynomial.X - Polynomial.C (φ k u)) := by
  classical
  let F : ℂ × ℂ → ℂ := fun q => q.2 ^ m + ∑ j : Fin m, c j q.1 * q.2 ^ (j : ℕ)
  have hFeval : ∀ u w, F (u, w) =
      (X ^ m + ∑ j : Fin m, C (c j u) * X ^ (j : ℕ) : ℂ[X]).eval w := by
    intro u w
    rw [r1p2_eval]
  obtain ⟨z, hzinj, hzroot⟩ := r1p2_root_enum (r1p2_natDegree _) hsep
  have hball : Metric.ball u1 ρ ∈ 𝓝 u1 := Metric.ball_mem_nhds u1 hρ
  have hcd : ∀ w : ℂ, ContDiffAt ℂ 1 F (u1, w) := by
    intro w
    have hcj : ∀ j, ContDiffAt ℂ 1 (fun q : ℂ × ℂ => c j q.1) (u1, w) := by
      intro j
      have h1 : ContDiffAt ℂ 1 (c j) u1 :=
        ((hc j).contDiffOn Metric.isOpen_ball).contDiffAt hball
      exact h1.comp (u1, w) contDiffAt_fst
    apply ContDiffAt.add (contDiffAt_snd.pow m)
    apply ContDiffAt.sum
    intro j _
    exact (hcj j).mul (contDiffAt_snd.pow _)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hinv : ∀ k, (fderiv ℂ F (u1, z k) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    intro k
    apply r1p2_isInvertible
    have hdiff : DifferentiableAt ℂ F (u1, z k) := (hcd (z k)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun w => F (u1, w))
        (fderiv ℂ F (u1, z k) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) (z k) :=
      hdiff.hasFDerivAt.comp (z k) (hasFDerivAt_prodMk_right u1 (z k))
    have hfun : (fun w => F (u1, w)) =
        fun w => (X ^ m + ∑ j : Fin m, C (c j u1) * X ^ (j : ℕ) : ℂ[X]).eval w :=
      funext fun w => hFeval u1 w
    have h2 : HasDerivAt (fun w => F (u1, w))
        ((X ^ m + ∑ j : Fin m, C (c j u1) * X ^ (j : ℕ) : ℂ[X]).derivative.eval (z k)) (z k) := by
      rw [hfun]
      exact Polynomial.hasDerivAt _ _
    rw [h1.hasDerivAt.unique h2]
    exact hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (hzroot k)
  let φ : Fin m → ℂ → ℂ := fun k => (hcd (z k)).implicitFunction pn (hinv k)
  have hφ1 : ∀ k, φ k u1 = z k := fun k =>
    (hcd (z k)).implicitFunction_apply_self pn (hinv k)
  have hφF : ∀ k, ∀ᶠ u in 𝓝 u1, F (u, φ k u) = 0 := by
    intro k
    have h1 := (hcd (z k)).eventually_apply_implicitFunction pn (hinv k)
    filter_upwards [h1] with u hu
    rw [hu, hFeval]
    exact hzroot k
  have hφcd : ∀ k, ContDiffAt ℂ 1 (φ k) u1 := fun k =>
    (hcd (z k)).contDiffAt_implicitFunction pn (hinv k)
  have hφev : ∀ k, ∀ᶠ u in 𝓝 u1, ContDiffAt ℂ 1 (φ k) u := fun k =>
    (hφcd k).eventually (by simp)
  have hφne : ∀ k l, k ≠ l → ∀ᶠ u in 𝓝 u1, φ k u ≠ φ l u := by
    intro k l hkl
    have hcont : ContinuousAt (fun u => φ k u - φ l u) u1 :=
      (hφcd k).continuousAt.sub (hφcd l).continuousAt
    have hne : φ k u1 - φ l u1 ≠ 0 := by
      rw [hφ1, hφ1]
      exact sub_ne_zero.2 (fun h => hkl (hzinj h))
    filter_upwards [hcont.eventually_ne hne] with u hu
    exact sub_ne_zero.1 hu
  have hall : ∀ᶠ u in 𝓝 u1, (∀ k, F (u, φ k u) = 0) ∧ (∀ k, ContDiffAt ℂ 1 (φ k) u) ∧
      (∀ k l, k ≠ l → φ k u ≠ φ l u) := by
    refine (Filter.eventually_all.2 hφF).and ((Filter.eventually_all.2 hφev).and ?_)
    refine Filter.eventually_all.2 (fun k => Filter.eventually_all.2 (fun l => ?_))
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall (fun u h => absurd hkl h)
    · filter_upwards [hφne k l hkl] with u hu _ using hu
  obtain ⟨ε, hε, hεsub⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨ε, hε, φ, ?_, ?_⟩
  · intro k u hu
    exact (((hεsub u hu).2.1 k).differentiableAt one_ne_zero).differentiableWithinAt
  · intro u hu
    obtain ⟨h1, -, h3⟩ := hεsub u hu
    have hinj : Function.Injective (fun k => φ k u) := by
      intro k l hkl
      by_contra hne
      exact h3 k l hne hkl
    refine ⟨hinj, ?_⟩
    exact r1p2_eq_prod (r1p2_monic _) (r1p2_natDegree _) _ hinj
      (fun k => by rw [← hFeval]; exact h1 k)

/-- (G2.a, simple roots move holomorphically.) `F u z = z^m + ∑ c_j(u) z^j` with
`c_j` holomorphic near `u1`. As `F u1` is separable it has `m` distinct roots `z_k`, each with
`∂_z F (u1, z_k) ≠ 0`. The bivariate implicit function theorem (`implicitFunctionOfBivariate`,
`eventually_apply_eq_iff_implicitFunctionOfBivariate`, `hasStrictFDerivAt_implicitFunctionOfBivariate`,
applied at every point near `u1` and glued by uniqueness) gives holomorphic `φ_k` with
`F u (φ_k u) = 0`, `φ_k u1 = z_k`. Near `u1` the `φ_k u` stay distinct, and a monic polynomial of
degree `m` with `m` distinct roots is the product of the linear factors. -/
lemma roots_holomorphic {m : ℕ} {c : Fin m → ℂ → ℂ} {u1 : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ j, DifferentiableOn ℂ (c j) (Metric.ball u1 ρ))
    (hsep : (Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c j u1) * Polynomial.X ^ (j : ℕ) :
      Polynomial ℂ).Separable) :
    ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (φ k) (Metric.ball u1 ε)) ∧
      ∀ u ∈ Metric.ball u1 ε, Function.Injective (fun k => φ k u) ∧
        (Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c j u) * Polynomial.X ^ (j : ℕ) :
          Polynomial ℂ) = ∏ k : Fin m, (Polynomial.X - Polynomial.C (φ k u)) := by
  exact r1p2_roots_holo hρ hc hsep

/-- The minimal polynomial of a diagonalizable matrix solves the Hankel system (adjugate form). -/
lemma r1p1_minpoly_hankel {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsDiagonalizable M) {m : ℕ}
    (hcard : (spec M).card = m) (j : Fin m) :
    (hankel M m).det * (∏ μ ∈ spec M, (Polynomial.X - Polynomial.C μ)).coeff j =
      -((hankel M m).adjugate *ᵥ fun i : Fin m => (M ^ (i.val + m)).trace) j := by
  classical
  obtain ⟨P, d, hP, hPd⟩ := hM
  set q := ∏ μ ∈ spec M, (Polynomial.X - Polynomial.C μ) with hq
  have hqm : q.Monic := Polynomial.monic_prod_X_sub_C (fun μ => μ) _
  have hqdeg : q.natDegree = m := by
    rw [hq, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hcm : q.coeff m = 1 := hqdeg ▸ hqm.coeff_natDegree
  have hS := r1p1_spec_eq hP hPd
  have hq0 : Polynomial.aeval M q = 0 := by
    refine r1p1_aeval_eq_zero hP hPd fun i => ?_
    rw [hq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (hS ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
  have hsys : hankel M m *ᵥ (fun j : Fin m => q.coeff j) =
      -fun i : Fin m => (M ^ (i.val + m)).trace := by
    funext i
    have h0 : (M ^ (i : ℕ) * Polynomial.aeval M q).trace = 0 := by
      rw [hq0, Matrix.mul_zero, Matrix.trace_zero]
    rw [Polynomial.aeval_eq_sum_range, hqdeg, Finset.sum_range_succ, Matrix.mul_add,
      Finset.mul_sum, Matrix.trace_add, Matrix.trace_sum] at h0
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_add, hcm, one_mul] at h0
    have e1 : (hankel M m *ᵥ fun j : Fin m => q.coeff j) i =
        ∑ j ∈ Finset.range m, q.coeff j * (M ^ ((i : ℕ) + j)).trace := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => q.coeff j * (M ^ ((i : ℕ) + j)).trace) m]
      simp only [Matrix.mulVec, dotProduct, hankel, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e1]
    simp only [Pi.neg_apply]
    linear_combination h0
  have h1 : (hankel M m).adjugate *ᵥ (hankel M m *ᵥ fun j : Fin m => q.coeff j) =
      (hankel M m).det • fun j : Fin m => q.coeff j := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsys, Matrix.mulVec_neg] at h1
  have h2 := congrFun h1 j
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h2
  exact h2.symm

/-- Evaluating the adjugate of the polynomial Hankel matrix. -/
lemma r1p1_hp_adj_eval (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (u : ℂ) :
    (r1p1_hp A B m).adjugate.map (Polynomial.eval u) = (hankel (A + u • B) m).adjugate := by
  have e := RingHom.map_adjugate (Polynomial.evalRingHom u) (r1p1_hp A B m)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom,
    r1p1_hp_eval] at e
  exact e

/-- The candidate coefficients `- H⁻¹ h`, as quotients of polynomials in `u`. -/
noncomputable def r1p1_cf (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (j : Fin m) (u : ℂ) : ℂ :=
  (-((r1p1_hp A B m).adjugate *ᵥ fun i : Fin m => ((r1p1_pp A B) ^ (i.val + m)).trace) j).eval u /
    ((r1p1_hp A B m).det).eval u

lemma r1p1_cf_eval (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (j : Fin m) (u : ℂ) :
    r1p1_cf A B m j u = -((hankel (A + u • B) m).adjugate *ᵥ
      fun i : Fin m => ((A + u • B) ^ (i.val + m)).trace) j / (hankel (A + u • B) m).det := by
  unfold r1p1_cf
  rw [r1p1_hp_det_eval]
  congr 1
  simp only [Polynomial.eval_neg, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, r1p1_trace_pow_eval]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← r1p1_hp_adj_eval A B m u, Matrix.map_apply]

/-- Off the exceptional set the product of the linear factors has the coefficients `r1p1_cf`. -/
lemma r1p1_minpoly_form {A B : Matrix (Fin n) (Fin n) ℂ} {m : ℕ} {u : ℂ}
    (hu : IsDiagonalizable (A + u • B)) (hcard : (spec (A + u • B)).card = m)
    (hdet : (hankel (A + u • B) m).det ≠ 0) :
    (∏ μ ∈ spec (A + u • B), (Polynomial.X - Polynomial.C μ)) =
      Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (r1p1_cf A B m j u) * Polynomial.X ^ (j : ℕ) := by
  classical
  set q := ∏ μ ∈ spec (A + u • B), (Polynomial.X - Polynomial.C μ) with hq
  have hqm : q.Monic := Polynomial.monic_prod_X_sub_C (fun μ => μ) _
  have hqdeg : q.natDegree = m := by
    rw [hq, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hcoef : ∀ j : Fin m, q.coeff j = r1p1_cf A B m j u := by
    intro j
    rw [r1p1_cf_eval, eq_div_iff hdet, mul_comm]
    exact r1p1_minpoly_hankel hu hcard j
  conv_lhs => rw [hqm.as_sum, hqdeg]
  rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (q.coeff i) * Polynomial.X ^ i) m]
  simp only [hcoef]

/-- (G1.d, local branches off the exceptional set.) Let `H u = hankel (A + u • B) m`.
`det (H u1) ≠ 0` (`hankel_det_eq_zero_iff`), and `det (H u)` is continuous, so it stays nonzero
on a ball, where `card (spec (A + u • B)) = m`. On that ball put `c u = - (H u)⁻¹ h u` with
`h u i = tr ((A + u • B) ^ (i + m))`; entries of `(H u)⁻¹` are adjugate entries over the
determinant, so `c` is holomorphic. The polynomial `∏_{μ ∈ spec} (X - μ)` kills `A + u • B`
(diagonalizable), so its lower coefficients solve the same Hankel system, hence equal `c u`.
Its roots at `u1` are simple, and `roots_holomorphic` gives the branches; `spec` is their range. -/
lemma exists_local_branches {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ u : ℂ, IsDiagonalizable (A + u • B)) {m : ℕ}
    (hm : ∀ u : ℂ, (spec (A + u • B)).card ≤ m) {u1 : ℂ}
    (hu1 : (spec (A + u1 • B)).card = m) :
    ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, LocBr A B m (Metric.ball u1 ε) φ := by
  classical
  have hDe := r1p1_hp_det_eval A B m
  have hD1 : ((r1p1_hp A B m).det).eval u1 ≠ 0 := by
    rw [hDe]
    intro h0
    rw [hankel_det_eq_zero_iff (h u1) (hm u1), hu1] at h0
    exact lt_irrefl m h0
  have hWo : IsOpen {u : ℂ | ((r1p1_hp A B m).det).eval u ≠ 0} :=
    isOpen_ne_fun (Polynomial.continuous _) continuous_const
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo u1 hD1
  have hgood : ∀ u ∈ Metric.ball u1 ρ,
      (hankel (A + u • B) m).det ≠ 0 ∧ (spec (A + u • B)).card = m := by
    intro u hu
    have h1 : (hankel (A + u • B) m).det ≠ 0 := by
      rw [← hDe]
      exact hρW hu
    exact ⟨h1, le_antisymm (hm u)
      (not_lt.1 fun hlt => h1 ((hankel_det_eq_zero_iff (h u) (hm u)).2 hlt))⟩
  have hcd : ∀ j, DifferentiableOn ℂ (r1p1_cf A B m j) (Metric.ball u1 ρ) := by
    intro j
    exact (Polynomial.differentiable _).differentiableOn.div
      (Polynomial.differentiable _).differentiableOn (fun u hu => hρW hu)
  have hsep : (Polynomial.X ^ m + ∑ j : Fin m,
      Polynomial.C (r1p1_cf A B m j u1) * Polynomial.X ^ (j : ℕ) : Polynomial ℂ).Separable := by
    rw [← r1p1_minpoly_form (h u1) hu1 (hgood u1 (Metric.mem_ball_self hρ)).1]
    exact Polynomial.separable_prod_X_sub_C_iff'.2 fun x _ y _ hxy => hxy
  obtain ⟨ε, hε, φ, hφd, hφ⟩ := roots_holomorphic hρ hcd hsep
  refine ⟨min ε ρ, lt_min hε hρ, φ,
    fun k => (hφd k).mono (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
  intro u hu
  have huε : u ∈ Metric.ball u1 ε := Metric.ball_subset_ball (min_le_left _ _) hu
  have huρ : u ∈ Metric.ball u1 ρ := Metric.ball_subset_ball (min_le_right _ _) hu
  obtain ⟨hinj, hprod⟩ := hφ u huε
  refine ⟨hinj, fun z => ?_⟩
  have hq := r1p1_minpoly_form (h u) (hgood u huρ).2 (hgood u huρ).1
  rw [hprod] at hq
  have he := congrArg (Polynomial.eval z) hq
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at he
  constructor
  · intro hz
    have h0 : ∏ μ ∈ spec (A + u • B), (z - μ) = 0 := Finset.prod_eq_zero hz (sub_self z)
    rw [he] at h0
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨k, (sub_eq_zero.1 hk).symm⟩
  · rintro ⟨k, hk⟩
    have h0 : ∏ k : Fin m, (z - φ k u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, sub_self])
    rw [← he] at h0
    obtain ⟨μ, hμ, h0'⟩ := Finset.prod_eq_zero_iff.1 h0
    rwa [sub_eq_zero.1 h0']

/-! Helpers for isCoveringMapOn_specCurve -/

/-- Abstract form: if over the open set `U` the set `S` is the union of the graphs of `m`
continuous functions with pairwise distinct values, then the first projection `S → ℂ` is evenly
covered at every point of `U`, with fibre `Fin m`. -/
lemma r1p2_evenlyCovered {S : Set (ℂ × ℂ)} {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    {m : ℕ} (φ : Fin m → ℂ → ℂ) (hc : ∀ k, ContinuousOn (φ k) U)
    (hinj : ∀ u ∈ U, Function.Injective (fun k => φ k u))
    (hS : ∀ u ∈ U, ∀ z, (u, z) ∈ S ↔ ∃ k, φ k u = z) :
    IsEvenlyCovered (fun p : S => (p : ℂ × ℂ).1) x (Fin m) := by
  classical
  have hfc : Continuous (fun p : S => (p : ℂ × ℂ).1) :=
    continuous_fst.comp continuous_subtype_val
  have hex : ∀ q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U,
      ∃ k, φ k (q : S).1.1 = (q : S).1.2 := fun q => (hS _ q.2 (q : S).1.2).1 (q : S).2
  let idx : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U → Fin m := fun q => (hex q).choose
  have hidx : ∀ q, φ (idx q) (q : S).1.1 = (q : S).1.2 := fun q => (hex q).choose_spec
  have hidx_iff : ∀ q k, idx q = k ↔ φ k (q : S).1.1 = (q : S).1.2 := by
    intro q k
    constructor
    · rintro rfl
      exact hidx q
    · intro h
      exact hinj _ q.2 ((hidx q).trans h.symm)
  have hcu : Continuous (fun q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U => (q : S).1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcz : Continuous (fun q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U => (q : S).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcφ : ∀ l, Continuous (fun q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U => φ l (q : S).1.1) :=
    fun l => (hc l).comp_continuous hcu (fun q => q.2)
  have hidx_cont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro k
    have hset : idx ⁻¹' {k} =
        ⋂ l : Fin m, {q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U |
          l ≠ k → φ l (q : S).1.1 ≠ (q : S).1.2} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hidx_iff]
      constructor
      · intro h l hlk hl
        exact hlk (hinj _ q.2 (hl.trans h.symm))
      · intro h
        by_cases hk : idx q = k
        · rw [← hk]
          exact hidx q
        · exact absurd (hidx q) (h (idx q) hk)
    rw [hset]
    apply isOpen_iInter_of_finite
    intro l
    by_cases hlk : l = k
    · have h1 : {q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U |
          l ≠ k → φ l (q : S).1.1 ≠ (q : S).1.2} = Set.univ := by
        ext q
        simp [hlk]
      rw [h1]
      exact isOpen_univ
    · have h1 : {q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U |
          l ≠ k → φ l (q : S).1.1 ≠ (q : S).1.2} =
          {q : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U | φ l (q : S).1.1 ≠ (q : S).1.2} := by
        ext q
        simp [hlk]
      rw [h1]
      exact isOpen_ne_fun (hcφ l) hcz
  refine ⟨inferInstance, U, hx, hU, hU.preimage hfc, ?_⟩
  let toF : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U → U × Fin m := fun q =>
    (⟨(q : S).1.1, q.2⟩, idx q)
  let invF : U × Fin m → (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U := fun p =>
    ⟨⟨(p.1.1, φ p.2 p.1.1), (hS p.1.1 p.1.2 _).2 ⟨p.2, rfl⟩⟩, p.1.2⟩
  have hleft : ∀ q, invF (toF q) = q := by
    intro q
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (hidx q)
  have hright : ∀ p, toF (invF p) = p := by
    intro p
    refine Prod.ext rfl ?_
    exact (hidx_iff _ _).2 rfl
  have hcinv : Continuous invF := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    refine continuous_prod_of_discrete_right.2 (fun k => ?_)
    exact (hc k).comp_continuous continuous_subtype_val (fun u => u.2)
  let H : (fun p : S => (p : ℂ × ℂ).1) ⁻¹' U ≃ₜ U × Fin m :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (hcu.subtype_mk _).prodMk hidx_cont
      continuous_invFun := hcinv }
  exact ⟨H, fun q => rfl⟩

/-- (G2.b, the spectral curve is a covering over the complement of `E`.) For
`v ∉ E` take the local branches on `ball v ε`. Their graphs are closed (continuous functions),
pairwise disjoint and finitely many, so each is clopen in the preimage of the ball, and
`p ↦ (p.1, the k with φ_k p.1 = p.2)` is a homeomorphism from the preimage onto `ball v ε × Fin m`
with inverse `(u, k) ↦ (u, φ_k u)`. That is `IsEvenlyCovered` with fibre `Fin m` (unfold the
definition in Topology/Covering/Basic.lean), and `IsEvenlyCovered.to_isEvenlyCovered_preimage`
turns it into the fibre form that `IsCoveringMapOn` asks for. -/
lemma isCoveringMapOn_specCurve {A B : Matrix (Fin n) (Fin n) ℂ} {E : Set ℂ} {m : ℕ}
    (hloc : ∀ u1 : ℂ, u1 ∉ E → ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, LocBr A B m (Metric.ball u1 ε) φ) :
    IsCoveringMapOn (fun p : specCurve A B => (p : ℂ × ℂ).1) Eᶜ := by
  intro x hx
  obtain ⟨ε, hε, φ, hφd, hφ⟩ := hloc x hx
  exact (r1p2_evenlyCovered (S := specCurve A B) Metric.isOpen_ball (Metric.mem_ball_self hε) φ
    (fun k => (hφd k).continuousOn) (fun u hu => (hφ u hu).1)
    (fun u hu z => (hφ u hu).2 z)).to_isEvenlyCovered_preimage

/-! Helpers for goodExc_of_local_branches -/

/-- Abstract form: local branches near every point off `E` plus the covering property give
`m` global branches on every ball that avoids `E` (lift the inclusion of the ball from each of
the `m` points over the centre, then compare with a local branch near each point). -/
lemma r1p2_global {S : Set (ℂ × ℂ)} {E : Set ℂ} {m : ℕ}
    (hloc : ∀ u1 : ℂ, u1 ∉ E → ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ,
      (∀ k, DifferentiableOn ℂ (φ k) (Metric.ball u1 ε)) ∧
      ∀ u ∈ Metric.ball u1 ε, Function.Injective (fun k => φ k u) ∧
        ∀ z, (u, z) ∈ S ↔ ∃ k, φ k u = z)
    (cov : IsCoveringMapOn (fun q : S => (q : ℂ × ℂ).1) Eᶜ)
    {c : ℂ} {r : ℝ} (hsub : Metric.ball c r ⊆ Eᶜ) :
    ∃ Φ : Fin m → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (Φ k) (Metric.ball c r)) ∧
      ∀ u ∈ Metric.ball c r, Function.Injective (fun k => Φ k u) ∧
        ∀ z, (u, z) ∈ S ↔ ∃ k, Φ k u = z := by
  classical
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun _ _ => 0, fun k => ?_, fun u hu => ?_⟩
    · rw [Metric.ball_eq_empty.2 hr]
      exact differentiableOn_empty
    · rw [Metric.ball_eq_empty.2 hr] at hu
      exact absurd hu (Set.notMem_empty u)
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨ε0, hε0, φ0, -, hφ0⟩ := hloc c (hsub hc)
  have hc0 : c ∈ Metric.ball c ε0 := Metric.mem_ball_self hε0
  have := Metric.contractibleSpace_ball (x := c) hr
  have : LocallyPathConnectedSpace (Metric.ball c r) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  let ι : C(Metric.ball c r, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs : ∀ a, ι a ∈ Eᶜ := fun a => hsub a.2
  let a0 : Metric.ball c r := ⟨c, hc⟩
  let e0 : Fin m → S := fun k => ⟨(c, φ0 k c), ((hφ0 c hc0).2 _).2 ⟨k, rfl⟩⟩
  have hlift : ∀ k, ∃ F : C(Metric.ball c r, S), F a0 = e0 k ∧
      (fun q : S => (q : ℂ × ℂ).1) ∘ F = ι := fun k =>
    (cov.existsUnique_continuousMap_lifts ι (rfl : ((e0 k : S) : ℂ × ℂ).1 = ι a0) hs).exists
  choose F hF using hlift
  have huniq : ∀ (G H : C(Metric.ball c r, S)) (a : Metric.ball c r),
      (fun q : S => (q : ℂ × ℂ).1) ∘ G = ι → (fun q : S => (q : ℂ × ℂ).1) ∘ H = ι →
        G a = H a → G = H := by
    intro G H a hG hH hGH
    have he : ((G a : S) : ℂ × ℂ).1 = ι a := congrFun hG a
    obtain ⟨F', -, hF'u⟩ := cov.existsUnique_continuousMap_lifts ι he hs
    exact (hF'u G ⟨rfl, hG⟩).trans (hF'u H ⟨hGH.symm, hH⟩).symm
  have hF1 : ∀ k (a : Metric.ball c r), ((F k a : S) : ℂ × ℂ).1 = a := fun k a =>
    congrFun (hF k).2 a
  let Φ : Fin m → ℂ → ℂ := fun k u =>
    if h : u ∈ Metric.ball c r then ((F k ⟨u, h⟩ : S) : ℂ × ℂ).2 else 0
  have hΦ : ∀ k (a : Metric.ball c r), Φ k a = ((F k a : S) : ℂ × ℂ).2 := by
    intro k a
    simp only [Φ, dif_pos a.2]
  have hFeq : ∀ k (a : Metric.ball c r), ((F k a : S) : ℂ × ℂ) = ((a : ℂ), Φ k a) :=
    fun k a => Prod.ext (hF1 k a) (hΦ k a).symm
  have hmem : ∀ k (a : Metric.ball c r), ((a : ℂ), Φ k a) ∈ S := fun k a =>
    hFeq k a ▸ (F k a).2
  have hinjΦ : ∀ u ∈ Metric.ball c r, Function.Injective (fun k => Φ k u) := by
    intro u hu k l hkl
    have hkl' : Φ k ((⟨u, hu⟩ : Metric.ball c r) : ℂ) =
        Φ l ((⟨u, hu⟩ : Metric.ball c r) : ℂ) := hkl
    have hFkl : F k ⟨u, hu⟩ = F l ⟨u, hu⟩ := Subtype.ext (by rw [hFeq, hFeq, hkl'])
    have h1 : F k a0 = F l a0 := by rw [huniq _ _ _ (hF k).2 (hF l).2 hFkl]
    rw [(hF k).1, (hF l).1] at h1
    have h2 : φ0 k c = φ0 l c := congrArg (fun q : S => (q : ℂ × ℂ).2) h1
    exact (hφ0 c hc0).1 h2
  have hsurjΦ : ∀ u ∈ Metric.ball c r, ∀ z, (u, z) ∈ S → ∃ k, Φ k u = z := by
    intro u hu z hz
    let a : Metric.ball c r := ⟨u, hu⟩
    let e : S := ⟨(u, z), hz⟩
    obtain ⟨G, ⟨hGa, hGp⟩, -⟩ :=
      cov.existsUnique_continuousMap_lifts ι (a₀ := a) (e₀ := e) rfl hs
    have hG0 : ((G a0 : S) : ℂ × ℂ).1 = c := congrFun hGp a0
    have hmemG : (c, ((G a0 : S) : ℂ × ℂ).2) ∈ S := by
      have h := (G a0).2
      rw [show ((G a0 : S) : ℂ × ℂ) = (c, ((G a0 : S) : ℂ × ℂ).2) from Prod.ext hG0 rfl] at h
      exact h
    obtain ⟨k, hk⟩ := ((hφ0 c hc0).2 _).1 hmemG
    have hGk : G a0 = F k a0 := by
      rw [(hF k).1]
      apply Subtype.ext
      exact Prod.ext hG0 hk.symm
    have hGF : G = F k := huniq _ _ _ hGp (hF k).2 hGk
    refine ⟨k, ?_⟩
    calc Φ k u = ((F k a : S) : ℂ × ℂ).2 := hΦ k a
      _ = ((G a : S) : ℂ × ℂ).2 := by rw [hGF]
      _ = z := congrArg (fun q : S => (q : ℂ × ℂ).2) hGa
  have hspec : ∀ u ∈ Metric.ball c r, ∀ z, (u, z) ∈ S ↔ ∃ k, Φ k u = z := by
    intro u hu z
    constructor
    · exact hsurjΦ u hu z
    · rintro ⟨k, rfl⟩
      exact hmem k ⟨u, hu⟩
  have hcontΦ : ∀ k, ContinuousOn (Φ k) (Metric.ball c r) := by
    intro k
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (Metric.ball c r).domRestrict (Φ k) = fun a => ((F k a : S) : ℂ × ℂ).2 :=
      funext fun a => hΦ k a
    rw [h1]
    exact continuous_snd.comp (continuous_subtype_val.comp (F k).continuous)
  have hdiffΦ : ∀ k, ∀ u ∈ Metric.ball c r, DifferentiableAt ℂ (Φ k) u := by
    intro k u hu
    obtain ⟨ε1, hε1, ψ, hψd, hψ⟩ := hloc u (hsub hu)
    have hu1 : u ∈ Metric.ball u ε1 := Metric.mem_ball_self hε1
    obtain ⟨l, hl⟩ := ((hψ u hu1).2 (Φ k u)).1 (hmem k ⟨u, hu⟩)
    have hΦc : ContinuousAt (Φ k) u := (hcontΦ k).continuousAt (Metric.isOpen_ball.mem_nhds hu)
    have hψc : ∀ l', ContinuousAt (ψ l') u := fun l' =>
      ((hψd l').differentiableAt (Metric.isOpen_ball.mem_nhds hu1)).continuousAt
    have hev : ∀ᶠ v in nhds u, ∀ l', l' ≠ l → ψ l' v ≠ Φ k v := by
      rw [Filter.eventually_all]
      intro l'
      by_cases hl' : l' = l
      · exact Filter.Eventually.of_forall (fun v h => absurd hl' h)
      · have hne : ψ l' u - Φ k u ≠ 0 := by
          rw [← hl]
          exact sub_ne_zero.2 (fun h => hl' ((hψ u hu1).1 h))
        filter_upwards [((hψc l').sub hΦc).eventually_ne hne] with v hv _
        exact sub_ne_zero.1 hv
    have hball1 : ∀ᶠ v in nhds u, v ∈ Metric.ball u ε1 := Metric.isOpen_ball.mem_nhds hu1
    have hball2 : ∀ᶠ v in nhds u, v ∈ Metric.ball c r := Metric.isOpen_ball.mem_nhds hu
    have heq : Φ k =ᶠ[nhds u] ψ l := by
      filter_upwards [hev, hball1, hball2] with v hv hv1 hv2
      obtain ⟨l'', hl''⟩ := ((hψ v hv1).2 (Φ k v)).1 (hmem k ⟨v, hv2⟩)
      by_cases h : l'' = l
      · rw [← h, hl'']
      · exact absurd hl'' (hv l'' h)
    exact ((hψd l).differentiableAt (Metric.isOpen_ball.mem_nhds hu1)).congr_of_eventuallyEq heq
  exact ⟨Φ, fun k u hu => (hdiffΦ k u hu).differentiableWithinAt,
    fun u hu => ⟨hinjΦ u hu, hspec u hu⟩⟩

/-- (G2.c, global branches on balls.) Let `ball c r ⊆ Eᶜ`, `r > 0` (an empty
ball is trivial). Lift the inclusion `C(ball c r, ℂ)` through the covering of
`isCoveringMapOn_specCurve` from each of the `m` points over `c`
(`IsCoveringMapOn.existsUnique_continuousMap_lifts`, with `contractibleSpace_ball` and
`isOpen_ball.locallyPathConnectedSpace` as in T2.lean). Uniqueness of lifts, applied with the base
point moved to any `u`, gives injectivity and surjectivity onto `spec`. Near each `u` a lift is
continuous with values in `spec` and so equals one local branch, hence is holomorphic. -/
lemma goodExc_of_local_branches {A B : Matrix (Fin n) (Fin n) ℂ} {E : Set ℂ} {m : ℕ}
    (hE : E.Finite)
    (hloc : ∀ u1 : ℂ, u1 ∉ E → ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, LocBr A B m (Metric.ball u1 ε) φ) :
    GoodExc A B E := by
  refine ⟨hE, m, fun c r hsub => ?_⟩
  exact r1p2_global (S := specCurve A B) hloc (isCoveringMapOn_specCurve hloc) hsub

/-- A spectral idempotent commutes with its matrix. -/
lemma r1p1_specProj_comm (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    specProj M μ * M = M * specProj M μ := by
  unfold specProj
  have h1 : Polynomial.aeval M (lagr (spec M) μ * Polynomial.X) =
      Polynomial.aeval M (Polynomial.X * lagr (spec M) μ) := by rw [mul_comm]
  rwa [map_mul, map_mul, Polynomial.aeval_X] at h1

/-- When `ψ` lists the spectrum injectively, the idempotent is an explicit list product. -/
lemma r1p1_specProj_eq_prod {M : Matrix (Fin n) (Fin n) ℂ} {m : ℕ} {ψ : Fin m → ℂ}
    (hinj : Function.Injective ψ) (hspec : spec M = Finset.univ.image ψ) (k : Fin m) :
    specProj M (ψ k) = (((Finset.univ.erase k).toList).map fun j =>
      Polynomial.aeval M (Polynomial.C (ψ k - ψ j)⁻¹ * (Polynomial.X - Polynomial.C (ψ j)))).prod := by
  unfold specProj lagr
  rw [hspec, ← Finset.image_erase hinj, Finset.prod_image (fun x _ y _ hxy => hinj hxy),
    ← Finset.prod_map_toList, map_list_prod, List.map_map]
  rfl

/-- A continuous function with natural-number values on a preconnected set is constant. -/
lemma r1p1_const_of_nat {s : Set ℂ} (hs : IsPreconnected s) {f : ℂ → ℂ} (hf : ContinuousOn f s)
    (hnat : ∀ u ∈ s, ∃ k : ℕ, f u = k) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hg : ContinuousOn (fun u => (f u).re) s := Complex.continuous_re.comp_continuousOn hf
  have key : ∀ {x y : ℂ} {a b : ℕ}, x ∈ s → y ∈ s → f x = a → f y = b → ¬ a < b := by
    intro x y a b hx hy ha hb hab
    have hmem : ((a : ℝ) + 1 / 2) ∈ Set.Icc ((fun u => (f u).re) x) ((fun u => (f u).re) y) := by
      simp only [ha, hb, Complex.natCast_re]
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      constructor <;> linarith
    obtain ⟨z, hz, hz'⟩ := hs.intermediate_value hx hy hg hmem
    obtain ⟨c, hc⟩ := hnat z hz
    simp only [hc, Complex.natCast_re] at hz'
    have h2 : (2 * c : ℝ) = 2 * a + 1 := by linarith
    have h3 : 2 * c = 2 * a + 1 := by exact_mod_cast h2
    omega
  obtain ⟨a, ha⟩ := hnat x hx
  obtain ⟨b, hb⟩ := hnat y hy
  rw [ha, hb]
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hab (key hx hy ha hb)
  · rw [hab]
  · exact absurd hab (key hy hx hb ha)

/-- Difference quotients: if `(u - v) F u = (ψ u - ψ v) G u` near `v`, then `F v = ψ' v G v`. -/
lemma r1p1_slope {U : Set ℂ} (hU : IsOpen U) {v : ℂ} (hv : v ∈ U) {ψ F G : ℂ → ℂ}
    (hψ : DifferentiableAt ℂ ψ v) (hF : ContinuousAt F v) (hG : ContinuousAt G v)
    (hrel : ∀ u ∈ U, (u - v) * F u = (ψ u - ψ v) * G u) : F v = deriv ψ v * G v := by
  have h1 : Filter.Tendsto (fun u => slope ψ v u * G u) (nhdsWithin v {v}ᶜ)
      (nhds (deriv ψ v * G v)) :=
    hψ.hasDerivAt.tendsto_slope.mul (hG.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : (fun u => slope ψ v u * G u) =ᶠ[nhdsWithin v {v}ᶜ] F := by
    have hU' : U ∈ nhdsWithin v {v}ᶜ := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hv)
    filter_upwards [hU', self_mem_nhdsWithin] with u hu huv
    have hne : u - v ≠ 0 := sub_ne_zero.2 huv
    rw [slope_def_field, div_mul_eq_mul_div, div_eq_iff hne]
    linear_combination (hrel u hu).symm
  exact tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' h2)

/-- Continuity of the trace along a continuous matrix-valued function. -/
lemma r1p1_contAt_trace {f : ℂ → Matrix (Fin n) (Fin n) ℂ} {v : ℂ} (hf : ContinuousAt f v) :
    ContinuousAt (fun u => (f u).trace) v :=
  (continuous_id.matrix_trace).continuousAt.comp hf

/-- (G1.e, local formula.) On the ball,
`P_k u = specProj (A + u • B) (φ k u) = ∏_{j ≠ k} (T u - φ j u) / (φ k u - φ j u)` (reindex
`spec` as the image of the injective `φ · u`) is holomorphic entrywise, and its trace is a natural
number (`specProj_spec`) depending continuously on `u`, so it is a constant `e k` on the
connected ball. Differentiating `T P_k = φ_k P_k` and multiplying by `P_k` on the left gives
`P_k B P_k = φ_k' P_k`, so `tr (P_k B P_k B) = e_k (φ_k')^2`. Also `T^2 = ∑ φ_k^2 P_k`. If the
ball is empty take `e = 0`. -/
lemma gfun_local {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ u : ℂ, IsDiagonalizable (A + u • B))
    {m : ℕ} {c : ℂ} {r : ℝ} {φ : Fin m → ℂ → ℂ} (hφ : LocBr A B m (Metric.ball c r) φ) :
    ∃ e : Fin m → ℕ, (∀ k, e k ≤ n) ∧ ∀ u ∈ Metric.ball c r,
      gfun A B u = ∑ k, (e k : ℂ) * deriv (φ k) u ^ 2 ∧
      ∑ k, (e k : ℂ) * φ k u ^ 2 = ((A + u • B) * (A + u • B)).trace := by
  classical
  obtain ⟨hφd, hφs⟩ := hφ
  set U := Metric.ball c r with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hinj : ∀ u ∈ U, Function.Injective (fun k => φ k u) := fun u hu => (hφs u hu).1
  have hspec : ∀ u ∈ U, spec (A + u • B) = Finset.univ.image (fun k => φ k u) := by
    intro u hu
    ext z
    rw [(hφs u hu).2 z, Finset.mem_image]
    simp
  have hmem : ∀ k, ∀ u ∈ U, φ k u ∈ spec (A + u • B) :=
    fun k u hu => ((hφs u hu).2 (φ k u)).2 ⟨k, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ,
      ∀ k u, Q k u = specProj (A + u • B) (φ k u) := ⟨_, fun _ _ => rfl⟩
  have hTQ : ∀ k, ∀ u ∈ U, (A + u • B) * Q k u = φ k u • Q k u := by
    intro k u hu
    rw [hQdef]
    exact (specProj_spec (h u)).2.1 _ (hmem k u hu)
  have hQT : ∀ k, ∀ u ∈ U, Q k u * (A + u • B) = φ k u • Q k u := by
    intro k u hu
    rw [hQdef, r1p1_specProj_comm, ← hQdef]
    exact hTQ k u hu
  have hQQ : ∀ k, ∀ u ∈ U, Q k u * Q k u = Q k u := by
    intro k u hu
    rw [hQdef]
    have := (specProj_spec (h u)).2.2.1 _ (hmem k u hu) _ (hmem k u hu)
    rwa [if_pos rfl] at this
  have hφc : ∀ k, ContinuousOn (φ k) U := fun k => (hφd k).continuousOn
  have hQc : ∀ k, ContinuousOn (Q k) U := by
    intro k
    have hcont : ContinuousOn (fun u => (((Finset.univ.erase k).toList).map fun j =>
        Polynomial.aeval (A + u • B) (Polynomial.C (φ k u - φ j u)⁻¹ *
          (Polynomial.X - Polynomial.C (φ j u)))).prod) U := by
      refine continuousOn_list_prod _ fun j hj => ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase (Finset.mem_toList.1 hj)
      simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
      refine ContinuousOn.mul ?_ ?_
      · refine (continuous_algebraMap ℂ _).comp_continuousOn ?_
        exact ContinuousOn.inv₀ ((hφc k).sub (hφc j))
          fun u hu => sub_ne_zero.2 fun he => hjk ((hinj u hu) he).symm
      · refine ContinuousOn.sub ?_ ((continuous_algebraMap ℂ _).comp_continuousOn (hφc j))
        exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    refine hcont.congr fun u hu => ?_
    rw [hQdef]
    exact r1p1_specProj_eq_prod (hinj u hu) (hspec u hu) k
  have hderiv : ∀ k, ∀ v ∈ U,
      (Q k v * B * Q k v * B).trace = deriv (φ k) v ^ 2 * (Q k v).trace := by
    intro k v hv
    have hQc' : ContinuousAt (Q k) v := (hQc k).continuousAt (hUo.mem_nhds hv)
    have hφd' : DifferentiableAt ℂ (φ k) v := (hφd k).differentiableAt (hUo.mem_nhds hv)
    have key : ∀ u ∈ U, (u - v) • (Q k v * B * Q k u) = (φ k u - φ k v) • (Q k v * Q k u) := by
      intro u hu
      have e1 : Q k v * (A + u • B) * Q k u = φ k u • (Q k v * Q k u) := by
        rw [Matrix.mul_assoc, hTQ k u hu, Matrix.mul_smul]
      have e2 : Q k v * (A + v • B) * Q k u = φ k v • (Q k v * Q k u) := by
        rw [hQT k v hv, Matrix.smul_mul]
      have e3 : Q k v * (A + u • B) * Q k u - Q k v * (A + v • B) * Q k u =
          (u - v) • (Q k v * B * Q k u) := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        have : A + u • B - (A + v • B) = (u - v) • B := by
          rw [sub_smul]
          abel
        rw [this, Matrix.mul_smul, Matrix.smul_mul]
      rw [← e3, e1, e2, sub_smul]
    have r1 : ∀ u ∈ U, (u - v) * (Q k v * B * Q k u * B).trace =
        (φ k u - φ k v) * (Q k v * Q k u * B).trace := by
      intro u hu
      have := congrArg (fun X => (X * B).trace) (key u hu)
      simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using this
    have r2 : ∀ u ∈ U, (u - v) * (Q k v * B * Q k u).trace =
        (φ k u - φ k v) * (Q k v * Q k u).trace := by
      intro u hu
      have := congrArg Matrix.trace (key u hu)
      simpa only [Matrix.trace_smul, smul_eq_mul] using this
    have s1 := r1p1_slope hUo hv hφd' (F := fun u => (Q k v * B * Q k u * B).trace)
      (G := fun u => (Q k v * Q k u * B).trace)
      (r1p1_contAt_trace ((continuousAt_const.mul hQc').mul continuousAt_const))
      (r1p1_contAt_trace ((continuousAt_const.mul hQc').mul continuousAt_const)) r1
    have s2 := r1p1_slope hUo hv hφd' (F := fun u => (Q k v * B * Q k u).trace)
      (G := fun u => (Q k v * Q k u).trace)
      (r1p1_contAt_trace (continuousAt_const.mul hQc'))
      (r1p1_contAt_trace (continuousAt_const.mul hQc')) r2
    have e1 : (Q k v * Q k v * B).trace = (Q k v * B).trace := by rw [hQQ k v hv]
    have e2 : (Q k v * B * Q k v).trace = (Q k v * B).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ k v hv]
    have e3 : (Q k v * Q k v).trace = (Q k v).trace := by rw [hQQ k v hv]
    rw [s1, e1, ← e2, s2, e3]
    ring
  have hTT : ∀ u : ℂ, ((A + u • B) * (A + u • B)).trace =
      ∑ μ ∈ spec (A + u • B), μ ^ 2 * (specProj (A + u • B) μ).trace := by
    intro u
    obtain ⟨hsum, hTP, -, -⟩ := specProj_spec (h u)
    have : (A + u • B) * (A + u • B) =
        ∑ μ ∈ spec (A + u • B), μ ^ 2 • specProj (A + u • B) μ := by
      calc (A + u • B) * (A + u • B)
          = (A + u • B) * (A + u • B) * ∑ μ ∈ spec (A + u • B), specProj (A + u • B) μ := by
            rw [hsum, Matrix.mul_one]
        _ = ∑ μ ∈ spec (A + u • B), (A + u • B) * ((A + u • B) * specProj (A + u • B) μ) := by
            rw [Finset.mul_sum]
            simp only [Matrix.mul_assoc]
        _ = ∑ μ ∈ spec (A + u • B), μ ^ 2 • specProj (A + u • B) μ := by
            refine Finset.sum_congr rfl fun μ hμ => ?_
            rw [hTP μ hμ, Matrix.mul_smul, hTP μ hμ, smul_smul, sq]
    rw [this, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul]
  by_cases hr : 0 < r
  swap
  · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun u hu => ?_⟩
    rw [hU, Metric.ball_eq_empty.2 (not_lt.1 hr)] at hu
    exact absurd hu (Set.notMem_empty u)
  have hc : c ∈ U := Metric.mem_ball_self hr
  choose e he using fun k => (specProj_spec (h c)).2.2.2 (φ k c) (hmem k c hc)
  have htr : ∀ k, ∀ u ∈ U, (Q k u).trace = e k := by
    intro k u hu
    have hQtc : ContinuousOn (fun u => (Q k u).trace) U :=
      (continuous_id.matrix_trace).comp_continuousOn (hQc k)
    have hnat : ∀ u ∈ U, ∃ j : ℕ, (Q k u).trace = j := by
      intro u hu
      obtain ⟨j, -, -, hj⟩ := (specProj_spec (h u)).2.2.2 (φ k u) (hmem k u hu)
      exact ⟨j, by rw [hQdef]; exact hj⟩
    rw [r1p1_const_of_nat Metric.isPreconnected_ball hQtc hnat hu hc, hQdef]
    exact (he k).2.2
  refine ⟨e, fun k => (he k).2.1, fun u hu => ⟨?_, ?_⟩⟩
  · show pinchTrace (A + u • B) B = _
    unfold pinchTrace
    rw [hspec u hu, Finset.sum_image (fun x _ y _ hxy => hinj u hu hxy)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hQdef, hderiv k u hu, htr k u hu]
    ring
  · rw [hTT u, hspec u hu, Finset.sum_image (fun x _ y _ hxy => hinj u hu hxy)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hQdef, htr k u hu]
    ring

/-- (G3.b, derivative bound near a diagonalizable point.) Take `K` from
`bauer_fike` and `δ > 0` with `3 K δ` below the least gap of `spec M0`. On the ball
`ball w0 r` (`r ≤ ‖w0‖ / 2`, so `‖w‖ ≤ 3 ‖w0‖ / 2`) the selection `φ` lies within `3 K ‖w0‖ / 2`
of `spec M0`, and these closed balls are disjoint and the ball is connected, so `φ` stays near ONE
`μ`. The Cauchy estimate `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` for `φ - μ` on the
sphere of radius `r / 2` gives `‖φ' w0‖ ≤ 3 K ‖w0‖ / r`, so `C = 3 K`. -/
lemma deriv_bound_of_isDiagonalizable (M0 M1 : Matrix (Fin n) (Fin n) ℂ)
    (h0 : IsDiagonalizable M0) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (w0 : ℂ) (r : ℝ), 0 < ‖w0‖ → ‖w0‖ < δ → 0 < r → r ≤ ‖w0‖ / 2 →
      ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball w0 r) →
        (∀ w ∈ Metric.ball w0 r, φ w ∈ spec (M0 + w • M1)) → ‖deriv φ w0‖ ≤ C * ‖w0‖ / r := by
  classical
  obtain ⟨K, hK0, hK⟩ := bauer_fike M0 M1 h0
  set S := spec M0 with hS
  have hev : ∀ᶠ δ in nhds (0:ℝ), ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → (4 * K + 2) * δ < ‖μ - ν‖ := by
    rw [Filter.eventually_all_finset]
    intro μ _
    rw [Filter.eventually_all_finset]
    intro ν _
    by_cases hμν : μ = ν
    · exact Filter.Eventually.of_forall fun _ h => absurd hμν h
    · have hpos : 0 < ‖μ - ν‖ := norm_pos_iff.2 (sub_ne_zero.2 hμν)
      have ht : Filter.Tendsto (fun δ : ℝ => (4 * K + 2) * δ) (nhds 0) (nhds 0) :=
        (continuous_const_mul (4 * K + 2)).tendsto' 0 0 (by simp)
      filter_upwards [ht.eventually (gt_mem_nhds hpos)] with δ hδ _ using hδ
  obtain ⟨ε, hε, hεS⟩ := Metric.eventually_nhds_iff.1 hev
  have hδS := hεS (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  refine ⟨ε / 2, by positivity, 3 * K, ?_⟩
  intro w0 r hw0 hw0δ hr hrw φ hφd hφs
  set ρ : ℝ := K * (3 / 2 * ‖w0‖) with hρ
  set τ : ℝ := 2 * K * ‖w0‖ + ‖w0‖ with hτ
  have hρτ : ρ < τ := by nlinarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hsep : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → 2 * τ < ‖μ - ν‖ := by
    intro μ hμ ν hν hne
    have h1 := hδS μ hμ ν hν hne
    have h2 : (4 * K + 2) * ‖w0‖ ≤ (4 * K + 2) * (ε / 2) := by
      apply mul_le_mul_of_nonneg_left hw0δ.le
      linarith
    nlinarith
  have hwle : ∀ w ∈ Metric.ball w0 r, ‖w‖ ≤ 3 / 2 * ‖w0‖ := by
    intro w hw
    have h1 : ‖w - w0‖ < r := by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw
    have h2 : ‖w‖ ≤ ‖w0‖ + ‖w - w0‖ := by
      calc ‖w‖ = ‖w0 + (w - w0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w0‖ + ‖w - w0‖ := norm_add_le _ _
    linarith
  have hnear : ∀ w ∈ Metric.ball w0 r, ∃ μ ∈ S, ‖φ w - μ‖ ≤ K * ‖w‖ ∧ ‖φ w - μ‖ ≤ ρ := by
    intro w hw
    obtain ⟨μ, hμ, hle⟩ := hK w (φ w) (hφs w hw)
    exact ⟨μ, hμ, hle, hle.trans (mul_le_mul_of_nonneg_left (hwle w hw) hK0)⟩
  obtain ⟨μ0, hμ0, -, hμ0le⟩ := hnear w0 (Metric.mem_ball_self hr)
  have hcont : ContinuousOn φ (Metric.ball w0 r) := hφd.continuousOn
  have himage : φ '' Metric.ball w0 r ⊆ Metric.ball μ0 τ := by
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ μ ∈ S.erase μ0, Metric.ball μ τ)
      Metric.isOpen_ball (isOpen_biUnion fun _ _ => Metric.isOpen_ball) ?_ ?_ ?_
      ((convex_ball w0 r).isPreconnected.image φ hcont)
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_iUnion₂] at hz2
      obtain ⟨μ, hμ, hz3⟩ := hz2
      have hμS := Finset.mem_of_mem_erase hμ
      have hne := Finset.ne_of_mem_erase hμ
      have h0 := hsep μ hμS μ0 hμ0 hne
      have h1 : dist z μ0 < τ := hz1
      have h2 : dist z μ < τ := hz3
      have h3 : ‖μ - μ0‖ ≤ dist z μ + dist z μ0 := by
        rw [← dist_eq_norm]; exact dist_triangle_left μ μ0 z
      linarith
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨μ, hμ, -, hle⟩ := hnear w hw
      by_cases hμe : μ = μ0
      · left
        rw [Metric.mem_ball, dist_eq_norm, ← hμe]
        linarith
      · right
        rw [Set.mem_iUnion₂]
        exact ⟨μ, Finset.mem_erase.2 ⟨hμe, hμ⟩, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
    · exact ⟨φ w0, ⟨w0, Metric.mem_ball_self hr, rfl⟩, by
        rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  have hbound : ∀ w ∈ Metric.ball w0 r, ‖φ w - μ0‖ ≤ K * ‖w‖ := by
    intro w hw
    obtain ⟨μ, hμ, hle, hle'⟩ := hnear w hw
    have hin : φ w ∈ Metric.ball μ0 τ := himage ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hin
    by_cases hμe : μ = μ0
    · rw [← hμe]; exact hle
    · exfalso
      have h0 := hsep μ hμ μ0 hμ0 hμe
      have h3 : ‖μ - μ0‖ ≤ ‖φ w - μ‖ + ‖φ w - μ0‖ := by
        calc ‖μ - μ0‖ = ‖(φ w - μ0) - (φ w - μ)‖ := by congr 1; ring
          _ ≤ ‖φ w - μ0‖ + ‖φ w - μ‖ := norm_sub_le _ _
          _ = ‖φ w - μ‖ + ‖φ w - μ0‖ := add_comm _ _
      linarith
  have hr2 : 0 < r / 2 := by positivity
  have hdcl : DiffContOnCl ℂ (fun w => φ w - μ0) (Metric.ball w0 (r / 2)) :=
    (hφd.sub_const μ0).diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))
  have hsph : ∀ z ∈ Metric.sphere w0 (r / 2), ‖φ z - μ0‖ ≤ K * (3 / 2 * ‖w0‖) := by
    intro z hz
    have hz' : z ∈ Metric.ball w0 r :=
      Metric.closedBall_subset_ball (by linarith) (Metric.sphere_subset_closedBall hz)
    calc ‖φ z - μ0‖ ≤ K * ‖z‖ := hbound z hz'
      _ ≤ K * (3 / 2 * ‖w0‖) := mul_le_mul_of_nonneg_left (hwle z hz') hK0
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hdcl hsph
  rw [deriv_sub_const] at hcauchy
  calc ‖deriv φ w0‖ ≤ K * (3 / 2 * ‖w0‖) / (r / 2) := hcauchy
    _ = 3 * K * ‖w0‖ / r := by field_simp

/-- (G3.c, holomorphy off `E`.) `E` is finite, so closed; around `u ∉ E` take a
ball inside `Eᶜ`, its branches from `GoodExc`, and `gfun_local`: on the ball
`g = ∑ e_k (φ_k')^2`, and the derivative of a holomorphic function on an open set is holomorphic
(`DifferentiableOn.deriv`), so `g` is differentiable at `u`. -/
lemma gfun_differentiableOn {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ u : ℂ, IsDiagonalizable (A + u • B)) {E : Set ℂ} (hE : GoodExc A B E) :
    DifferentiableOn ℂ (gfun A B) Eᶜ := by
  obtain ⟨hEf, m, hm⟩ := hE
  intro u hu
  have hEc : IsOpen Eᶜ := hEf.isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hEc u hu
  obtain ⟨φ, hφ⟩ := hm u r hball
  obtain ⟨e, -, he⟩ := gfun_local h hφ
  have hd' : ∀ k, DifferentiableOn ℂ (deriv (φ k)) (Metric.ball u r) :=
    fun k => (hφ.1 k).deriv Metric.isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun v => ∑ k, (e k : ℂ) * deriv (φ k) v ^ 2)
      (Metric.ball u r) :=
    DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul ((hd' k).pow 2)
  have hcongr : DifferentiableOn ℂ (gfun A B) (Metric.ball u r) :=
    hdiff.congr fun v hv => (he v hv).1
  exact (hcongr.differentiableAt (Metric.ball_mem_nhds u hr)).differentiableWithinAt

/-- (G3.d, bounded near every point.) Fix `u0` and take `δ, C` from
`deriv_bound_of_isDiagonalizable (A + u0 • B) B`. For `0 < ‖u - u0‖ < ε` small the ball
`ball u (‖u - u0‖ / 2)` avoids the finite `E`; its branches, shifted by `u0`, are eigenvalue
selections of `(A + u0 • B) + w • B` on `ball (u - u0) (‖u - u0‖ / 2)`, so `‖φ_k' u‖ ≤ 2 C`, and
`gfun_local` gives `‖g u‖ ≤ m n (2 C)^2`. -/
lemma gfun_bdd_near {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ u : ℂ, IsDiagonalizable (A + u • B))
    {E : Set ℂ} (hE : GoodExc A B E) (u0 : ℂ) :
    ∃ ε > 0, ∃ C : ℝ, ∀ u : ℂ, u ∉ E → 0 < ‖u - u0‖ → ‖u - u0‖ < ε → ‖gfun A B u‖ ≤ C := by
  classical
  obtain ⟨hEf, m, hm⟩ := hE
  obtain ⟨δ, hδ, C, hC⟩ := deriv_bound_of_isDiagonalizable (A + u0 • B) B (h u0)
  have hopen : IsOpen ((E \ {u0})ᶜ) := (hEf.sdiff).isClosed.isOpen_compl
  obtain ⟨ε1, hε1, hball1⟩ := Metric.isOpen_iff.1 hopen u0 (by simp)
  refine ⟨min δ (ε1 / 2), lt_min hδ (by positivity), ∑ _k : Fin m, (n : ℝ) * (2 * C) ^ 2, ?_⟩
  intro u hu hpos hlt
  set ρ := ‖u - u0‖ with hρ
  have hlt1 : ρ < δ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : ρ < ε1 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hsub : Metric.ball u (ρ / 2) ⊆ Eᶜ := by
    intro v hv hvE
    have hv1 : ‖v - u‖ < ρ / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hv; exact hv
    have hv2 : ‖v - u0‖ ≤ ‖v - u‖ + ‖u - u0‖ := by
      calc ‖v - u0‖ = ‖(v - u) + (u - u0)‖ := by congr 1; ring
        _ ≤ ‖v - u‖ + ‖u - u0‖ := norm_add_le _ _
    have hv3 : v ≠ u0 := by
      intro hvu
      rw [hvu, norm_sub_rev] at hv1
      linarith
    have hv4 : v ∈ Metric.ball u0 ε1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    exact hball1 hv4 ⟨hvE, hv3⟩
  obtain ⟨φ, hφ⟩ := hm u (ρ / 2) hsub
  obtain ⟨e, hen, he⟩ := gfun_local h hφ
  have humem : u ∈ Metric.ball u (ρ / 2) := Metric.mem_ball_self (by positivity)
  rw [(he u humem).1]
  have hderiv : ∀ k, ‖deriv (φ k) u‖ ≤ 2 * C := by
    intro k
    have hmaps : ∀ w ∈ Metric.ball (u - u0) (ρ / 2), w + u0 ∈ Metric.ball u (ρ / 2) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have : w + u0 - u = w - (u - u0) := by ring
      rw [this]
      exact hw
    have hψd : DifferentiableOn ℂ (fun w => φ k (w + u0)) (Metric.ball (u - u0) (ρ / 2)) :=
      (hφ.1 k).comp (differentiableOn_id.add_const u0) hmaps
    have hψs : ∀ w ∈ Metric.ball (u - u0) (ρ / 2),
        φ k (w + u0) ∈ spec ((A + u0 • B) + w • B) := by
      intro w hw
      have h1 := ((hφ.2 (w + u0) (hmaps w hw)).2 (φ k (w + u0))).2 ⟨k, rfl⟩
      have heqM : A + (w + u0) • B = (A + u0 • B) + w • B := by rw [add_smul]; abel
      rwa [heqM] at h1
    have h2 := hC (u - u0) (ρ / 2) hpos hlt1 (by positivity) le_rfl
      (fun w => φ k (w + u0)) hψd hψs
    rw [deriv_comp_add_const, sub_add_cancel] at h2
    calc ‖deriv (φ k) u‖ ≤ C * ρ / (ρ / 2) := h2
      _ = 2 * C := by field_simp
  calc ‖∑ k, (e k : ℂ) * deriv (φ k) u ^ 2‖ ≤ ∑ k, ‖(e k : ℂ) * deriv (φ k) u ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, (n : ℝ) * (2 * C) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : (e k : ℝ) ≤ n := by exact_mod_cast hen k
      have h2 : ‖deriv (φ k) u‖ ^ 2 ≤ (2 * C) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hderiv k) 2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The scalar estimate behind `gfun_near_infty`. -/
lemma r1p3_infty_algebra {m : ℕ} (s tAA tAB tBA tBB : ℂ) (hs1 : ‖s‖ ≤ 1) (e : Fin m → ℕ)
    (hen : ∀ k, e k ≤ n) (a b : Fin m → ℂ) (Λ C8 : ℝ) (hΛ : 0 ≤ Λ)
    (ha : ∀ k, ‖a k‖ ≤ Λ) (hb : ∀ k, ‖b k‖ ≤ C8)
    (hsum : ∑ k, (e k : ℂ) * a k ^ 2 = s ^ 2 * tAA + s * tAB + s * tBA + tBB) :
    ‖∑ k, (e k : ℂ) * (a k - s * b k) ^ 2 - tBB‖ ≤
      ‖s‖ * (‖tAA‖ + ‖tAB‖ + ‖tBA‖ + 2 * ∑ _k : Fin m, (n : ℝ) * (Λ * C8) +
        ∑ _k : Fin m, (n : ℝ) * C8 ^ 2) := by
  have hexp : ∑ k, (e k : ℂ) * (a k - s * b k) ^ 2 - tBB =
      s * (s * tAA + tAB + tBA - 2 * ∑ k, (e k : ℂ) * (a k * b k) +
        s * ∑ k, (e k : ℂ) * b k ^ 2) := by
    have h1 : ∀ k, (e k : ℂ) * (a k - s * b k) ^ 2 = (e k : ℂ) * a k ^ 2 -
        2 * s * ((e k : ℂ) * (a k * b k)) + s ^ 2 * ((e k : ℂ) * b k ^ 2) := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    ring
  rw [hexp, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hS1 : ‖∑ k, (e k : ℂ) * (a k * b k)‖ ≤ ∑ _k : Fin m, (n : ℝ) * (Λ * C8) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 : (e k : ℝ) ≤ n := by exact_mod_cast hen k
    exact mul_le_mul h1 (mul_le_mul (ha k) (hb k) (norm_nonneg _) hΛ) (by positivity)
      (by positivity)
  have hS2 : ‖∑ k, (e k : ℂ) * b k ^ 2‖ ≤ ∑ _k : Fin m, (n : ℝ) * C8 ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : (e k : ℝ) ≤ n := by exact_mod_cast hen k
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2) (by positivity)
      (by positivity)
  have hS2' : ‖s * ∑ k, (e k : ℂ) * b k ^ 2‖ ≤ ∑ _k : Fin m, (n : ℝ) * C8 ^ 2 := by
    rw [norm_mul]
    calc ‖s‖ * ‖∑ k, (e k : ℂ) * b k ^ 2‖ ≤ 1 * ‖∑ k, (e k : ℂ) * b k ^ 2‖ :=
          mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hS2
  have hA1 : ‖s * tAA‖ ≤ ‖tAA‖ := by
    rw [norm_mul]
    calc ‖s‖ * ‖tAA‖ ≤ 1 * ‖tAA‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ = ‖tAA‖ := one_mul _
  have h2S1 : ‖2 * ∑ k, (e k : ℂ) * (a k * b k)‖ ≤ 2 * ∑ _k : Fin m, (n : ℝ) * (Λ * C8) := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, h2]
    linarith
  have t1 := norm_add_le (s * tAA + tAB + tBA - 2 * ∑ k, (e k : ℂ) * (a k * b k))
    (s * ∑ k, (e k : ℂ) * b k ^ 2)
  have t2 := norm_sub_le (s * tAA + tAB + tBA) (2 * ∑ k, (e k : ℂ) * (a k * b k))
  have t3 := norm_add_le (s * tAA + tAB) tBA
  have t4 := norm_add_le (s * tAA) tAB
  linarith

/-- (G3.e, behaviour at infinity.) For large `‖u‖` the ball `ball u (‖u‖ / 4)`
avoids `E`. With `s = 1 / u` and `ψ_k s' = s' φ_k (1 / s')`, an eigenvalue selection of `B + s' A`
on `ball s (‖s‖ / 8)`, `deriv_bound_of_isDiagonalizable B A` gives `‖ψ_k' s‖ ≤ 8 C`, and
`φ_k' u = ψ_k s - s ψ_k' s`. By `gfun_local`, `∑ e_k ψ_k s ^ 2 = s^2 tr (T u ^ 2) = tr ((B + s A)^2)`,
and `ψ_k s` is bounded (`bauer_fike_entry` with `P = 1`), so `g u - tr (B B) = O(‖s‖)`. -/
lemma gfun_near_infty {A B : Matrix (Fin n) (Fin n) ℂ} (hB0 : IsDiagonalizable B)
    (h : ∀ u : ℂ, IsDiagonalizable (A + u • B)) {E : Set ℂ} (hE : GoodExc A B E) :
    ∃ R C : ℝ, ∀ u : ℂ, u ∉ E → R < ‖u‖ → ‖gfun A B u - (B * B).trace‖ ≤ C / ‖u‖ := by
  classical
  obtain ⟨hEf, m, hm⟩ := hE
  obtain ⟨δ, hδ, C, hC⟩ := deriv_bound_of_isDiagonalizable B A hB0
  obtain ⟨K, hK0, hK⟩ := bauer_fike B A hB0
  obtain ⟨RE, hRE⟩ := hEf.isBounded.subset_closedBall 0
  set Λ : ℝ := ∑ μ ∈ spec B, ‖μ‖ + K with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set C8 : ℝ := 8 * |C| with hC8
  have hC80 : 0 ≤ C8 := by positivity
  refine ⟨max (max 1 (2 * RE)) (2 / δ), ‖(A * A).trace‖ + ‖(A * B).trace‖ + ‖(B * A).trace‖ +
    2 * ∑ _k : Fin m, (n : ℝ) * (Λ * C8) + ∑ _k : Fin m, (n : ℝ) * C8 ^ 2, ?_⟩
  intro u hu hRu
  have hu1 : 1 < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hRu
  have hu2 : 2 * RE < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hRu
  have hu3 : 2 / δ < ‖u‖ := lt_of_le_of_lt (le_max_right _ _) hRu
  have hupos : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 hupos
  set s : ℂ := u⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero hu0
  have hsn : ‖s‖ = ‖u‖⁻¹ := norm_inv u
  have hspos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hsu : s * u = 1 := inv_mul_cancel₀ hu0
  have hus : u = s⁻¹ := (inv_inv u).symm
  have hs1 : ‖s‖ ≤ 1 := by rw [hsn]; exact inv_le_one_of_one_le₀ hu1.le
  have hsδ : ‖s‖ < δ := by
    rw [hsn, inv_lt_comm₀ hupos hδ]
    have : δ⁻¹ < 2 / δ := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hδ]
    linarith
  have hsub : Metric.ball u (‖u‖ / 4) ⊆ Eᶜ := by
    intro v hv hvE
    have h1 := hRE hvE
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have h2 : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by
      calc ‖u‖ = ‖v - (v - u)‖ := by congr 1; ring
        _ ≤ ‖v‖ + ‖v - u‖ := norm_sub_le _ _
    linarith [norm_nonneg v]
  obtain ⟨φ, hφ⟩ := hm u (‖u‖ / 4) hsub
  obtain ⟨e, hen, he⟩ := gfun_local h hφ
  have humem : u ∈ Metric.ball u (‖u‖ / 4) := Metric.mem_ball_self (by positivity)
  obtain ⟨hg, htr⟩ := he u humem
  have hmaps : ∀ s' ∈ Metric.ball s (‖s‖ / 8), s' ≠ 0 ∧ s'⁻¹ ∈ Metric.ball u (‖u‖ / 4) := by
    intro s' hs'
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have h1 : ‖s‖ ≤ ‖s'‖ + ‖s' - s‖ := by
      calc ‖s‖ = ‖s' - (s' - s)‖ := by congr 1; ring
        _ ≤ ‖s'‖ + ‖s' - s‖ := norm_sub_le _ _
    have hs'pos : 0 < ‖s'‖ := by linarith
    have hs'0 : s' ≠ 0 := norm_pos_iff.1 hs'pos
    refine ⟨hs'0, ?_⟩
    have e1 : s'⁻¹ - u = (s - s') * (s'⁻¹ * u) := by
      rw [hus]
      field_simp
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖s'⁻¹ - u‖ = ‖s - s'‖ * ‖s'‖⁻¹ * ‖u‖ := by
          rw [e1, norm_mul, norm_mul, norm_inv, mul_assoc]
      _ < (1 / 4) * ‖u‖ := by
          apply mul_lt_mul_of_pos_right _ hupos
          rw [← div_eq_mul_inv, div_lt_iff₀ hs'pos, norm_sub_rev]
          linarith
      _ = ‖u‖ / 4 := by ring
  have hψd : ∀ k, DifferentiableOn ℂ (fun s' => s' * φ k s'⁻¹) (Metric.ball s (‖s‖ / 8)) := by
    intro k
    have hinv : DifferentiableOn ℂ (fun s' : ℂ => s'⁻¹) (Metric.ball s (‖s‖ / 8)) :=
      differentiableOn_id.inv fun s' hs' => (hmaps s' hs').1
    have hcomp : DifferentiableOn ℂ (fun s' => φ k s'⁻¹) (Metric.ball s (‖s‖ / 8)) :=
      (hφ.1 k).comp hinv fun s' hs' => (hmaps s' hs').2
    exact differentiableOn_id.mul hcomp
  have hψs : ∀ k, ∀ s' ∈ Metric.ball s (‖s‖ / 8), s' * φ k s'⁻¹ ∈ spec (B + s' • A) := by
    intro k s' hs'
    obtain ⟨hs'0, hs'u⟩ := hmaps s' hs'
    have h1 := ((hφ.2 s'⁻¹ hs'u).2 (φ k s'⁻¹)).2 ⟨k, rfl⟩
    have h2 := r1p3_smul_mem_spec s' h1
    have heqM : s' • (A + s'⁻¹ • B) = B + s' • A := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs'0, one_smul, add_comm]
    rwa [heqM] at h2
  have hb : ∀ k, ‖deriv (fun s' => s' * φ k s'⁻¹) s‖ ≤ C8 := by
    intro k
    have h1 := hC s (‖s‖ / 8) hspos hsδ (by positivity) (by linarith) _ (hψd k) (hψs k)
    calc ‖deriv (fun s' => s' * φ k s'⁻¹) s‖ ≤ C * ‖s‖ / (‖s‖ / 8) := h1
      _ = 8 * C := by field_simp
      _ ≤ C8 := by rw [hC8]; linarith [le_abs_self C]
  have hdf : ∀ k, deriv (φ k) u = s * φ k u - s * deriv (fun s' => s' * φ k s'⁻¹) s := by
    intro k
    have hφu : HasDerivAt (φ k) (deriv (φ k) u) u :=
      ((hφ.1 k).differentiableAt (Metric.ball_mem_nhds u (by positivity))).hasDerivAt
    have hφu' : HasDerivAt (φ k) (deriv (φ k) u) s⁻¹ := by rw [← hus]; exact hφu
    have hcomp := hφu'.comp s (hasDerivAt_inv hs0)
    have hprod := (hasDerivAt_id' s).mul hcomp
    have hd : deriv (fun s' => s' * φ k s'⁻¹) s =
        1 * φ k s⁻¹ + s * (deriv (φ k) u * -(s ^ 2)⁻¹) := hprod.deriv
    rw [hd, ← hus]
    field_simp
    ring
  have ha : ∀ k, ‖s * φ k u‖ ≤ Λ := by
    intro k
    have h1 : s * φ k s⁻¹ ∈ spec (B + s • A) := hψs k s (Metric.mem_ball_self (by positivity))
    rw [← hus] at h1
    obtain ⟨μ, hμ, hle⟩ := hK s _ h1
    have h2 : ‖μ‖ ≤ ∑ ν ∈ spec B, ‖ν‖ :=
      Finset.single_le_sum (f := fun ν => ‖ν‖) (fun _ _ => norm_nonneg _) hμ
    have h3 : ‖s * φ k u‖ ≤ ‖s * φ k u - μ‖ + ‖μ‖ := by
      calc ‖s * φ k u‖ = ‖(s * φ k u - μ) + μ‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h4 : K * ‖s‖ ≤ K := by nlinarith
    rw [hΛ]
    linarith
  have hTT : ((A + u • B) * (A + u • B)).trace = (A * A).trace + u * (A * B).trace +
      u * (B * A).trace + u ^ 2 * (B * B).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have hsum_a : ∑ k, (e k : ℂ) * (s * φ k u) ^ 2 = s ^ 2 * (A * A).trace + s * (A * B).trace +
      s * (B * A).trace + (B * B).trace := by
    have e1 : ∑ k, (e k : ℂ) * (s * φ k u) ^ 2 = s ^ 2 * ∑ k, (e k : ℂ) * φ k u ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, htr, hTT]
    linear_combination (s * (A * B).trace + s * (B * A).trace + (s * u + 1) * (B * B).trace) * hsu
  have key := r1p3_infty_algebra s (A * A).trace (A * B).trace (B * A).trace (B * B).trace hs1 e
    hen (fun k => s * φ k u) (fun k => deriv (fun s' => s' * φ k s'⁻¹) s) Λ C8 hΛ0 ha hb
    hsum_a
  have hg' : gfun A B u = ∑ k, (e k : ℂ) *
      (s * φ k u - s * deriv (fun s' => s' * φ k s'⁻¹) s) ^ 2 := by
    rw [hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdf k]
  rw [hg']
  refine key.trans (le_of_eq ?_)
  rw [hsn, div_eq_mul_inv, mul_comm]

/-- (G3.f, removable singularities plus Liouville.) Pure complex analysis.
Extend `f` across each point of the finite `E` by `limUnder` (bounded on a punctured ball that
meets no other point of `E`, so `Complex.differentiableOn_update_limUnder_of_bddAbove`), get an
entire function, bounded on a large closed ball by compactness and within `C / ‖u‖` of `c`
outside it, apply `Differentiable.apply_eq_apply_of_bounded`, and read the constant off at
infinity. -/
lemma eq_of_removable_liouville {f : ℂ → ℂ} {E : Set ℂ} (hE : E.Finite)
    (hd : DifferentiableOn ℂ f Eᶜ)
    (hb : ∀ u0 : ℂ, ∃ ε > 0, ∃ C : ℝ, ∀ u : ℂ, u ∉ E → 0 < ‖u - u0‖ → ‖u - u0‖ < ε → ‖f u‖ ≤ C)
    (c : ℂ) (hinf : ∃ R C : ℝ, ∀ u : ℂ, u ∉ E → R < ‖u‖ → ‖f u - c‖ ≤ C / ‖u‖) :
    ∀ u : ℂ, u ∉ E → f u = c := by
  classical
  set F : ℂ → ℂ := fun u => if u ∈ E then Filter.limUnder (nhdsWithin u {u}ᶜ) f else f u with hF
  have hEc : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hFd : Differentiable ℂ F := by
    intro z
    by_cases hz : z ∈ E
    · obtain ⟨ε, hε, C, hC⟩ := hb z
      have hopen : IsOpen ((E \ {z})ᶜ) := (hE.sdiff).isClosed.isOpen_compl
      obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hopen z (by simp)
      set ρ := min ε ε' with hρ
      have hρ0 : 0 < ρ := lt_min hε hε'
      have hnot : ∀ u ∈ Metric.ball z ρ \ {z}, u ∉ E := by
        intro u hu huE
        have h1 : u ∈ Metric.ball z ε' := Metric.ball_subset_ball (min_le_right _ _) hu.1
        exact hball h1 ⟨huE, hu.2⟩
      have hdiff : DifferentiableOn ℂ f (Metric.ball z ρ \ {z}) := hd.mono hnot
      have hbdd : BddAbove (norm ∘ f '' (Metric.ball z ρ \ {z})) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hu1 : dist u z < ρ := hu.1
        rw [dist_eq_norm] at hu1
        have hu2 : u ≠ z := hu.2
        exact hC u (hnot u hu) (norm_pos_iff.2 (sub_ne_zero.2 hu2))
          (lt_of_lt_of_le hu1 (min_le_left _ _))
      have hG := Complex.differentiableOn_update_limUnder_of_bddAbove
        (Metric.ball_mem_nhds z hρ0) hdiff hbdd
      have hGz : DifferentiableAt ℂ (Function.update f z (Filter.limUnder (nhdsWithin z {z}ᶜ) f)) z :=
        hG.differentiableAt (Metric.ball_mem_nhds z hρ0)
      refine hGz.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds z hρ0] with u hu
      by_cases huz : u = z
      · subst huz
        simp [hF, hz]
      · have huE : u ∉ E := hnot u ⟨hu, huz⟩
        simp [hF, huE, Function.update_of_ne huz]
    · have hFf : F =ᶠ[nhds z] f := by
        filter_upwards [hEc.mem_nhds hz] with u hu
        have hu' : u ∉ E := hu
        simp [hF, hu']
      exact ((hd z hz).differentiableAt (hEc.mem_nhds hz)).congr_of_eventuallyEq hFf
  obtain ⟨R, C, hRC⟩ := hinf
  obtain ⟨R2, hR2⟩ := hE.isBounded.subset_closedBall 0
  have htend : Filter.Tendsto F (Filter.cocompact ℂ) (nhds c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := max (max R R2) (max 1 (|C| / ε)) with hM
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (Filter.eventually_gt_atTop M)]
      with u hu
    have hu1 : R < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu
    have hu2 : R2 < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu
    have hu3 : 1 < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    have hu4 : |C| / ε < ‖u‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu
    have huE : u ∉ E := by
      intro huE
      have := hR2 huE
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have hFu : F u = f u := by simp [hF, huE]
    rw [dist_eq_norm, hFu]
    have hpos : 0 < ‖u‖ := by linarith
    calc ‖f u - c‖ ≤ C / ‖u‖ := hRC u huE hu1
      _ ≤ |C| / ‖u‖ := by gcongr; exact le_abs_self C
      _ < ε := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hu4
        linarith
  intro u hu
  have := hFd.apply_eq_of_tendsto_cocompact u htend
  simpa [hF, hu] using this

/-- (G3.g, the real axis.) For real `t`, `T = A + t B` is Hermitian, so it is
diagonalizable with real spectrum, and its idempotents `P_μ` (`specProj_spec`) are Hermitian
(`lagr` has real coefficients on a real node set), with `∑ P_μ = 1` and `P_μ P_ν = 0` for
`μ ≠ ν`. Then `tr (B B) - g t = ∑_{μ ≠ ν} tr ((P_ν B P_μ)ᴴ (P_ν B P_μ))`, a sum of terms that are
`≥ 0` (`Matrix.trace_conjTranspose_mul_self_eq_zero_iff`, `open scoped ComplexOrder`). So every
off-diagonal block vanishes, `B = ∑ P_μ B P_μ` commutes with `T = ∑ μ P_μ`, and `A B = B A`. -/
lemma commute_of_gfun_eq {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) (ht : gfun A B (t : ℂ) = (B * B).trace) : A * B = B * A := by
  classical
  open scoped ComplexOrder in
  set T : Matrix (Fin n) (Fin n) ℂ := A + (t : ℂ) • B with hTdef
  have hTH : T.IsHermitian := by
    show Tᴴ = T
    rw [hTdef, conjTranspose_add, conjTranspose_smul, hA.eq, hB.eq, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨hsum, heig, horth, -⟩ := specProj_spec (isDiagonalizable_of_isHermitian hTH)
  have hg : gfun A B (t : ℂ) = ∑ μ ∈ spec T, (specProj T μ * B * specProj T μ * B).trace := rfl
  set S := spec T with hS
  set P : ℂ → Matrix (Fin n) (Fin n) ℂ := specProj T with hP
  have hreal : ∀ μ ∈ S, star μ = μ := by
    intro μ hμ
    have hμ' : T.charpoly.IsRoot μ :=
      (Polynomial.mem_roots (Matrix.charpoly_monic T).ne_zero).1 (Multiset.mem_toFinset.1 hμ)
    rw [Polynomial.IsRoot.def, hTH.charpoly_eq, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hμ'
    obtain ⟨i, -, hi⟩ := hμ'
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi]
    exact RCLike.conj_ofReal _
  have hPH : ∀ μ ∈ S, (P μ)ᴴ = P μ := by
    intro μ hμ
    have hQT : ∀ ν ∈ S, (P ν)ᴴ * T = ν • (P ν)ᴴ := by
      intro ν hν
      have := congrArg conjTranspose (heig ν hν)
      rw [conjTranspose_mul, conjTranspose_smul, hTH.eq, hreal ν hν] at this
      exact this
    have hQP : ∀ ν ∈ S, ν ≠ μ → (P ν)ᴴ * P μ = 0 := by
      intro ν hν hne
      have h1 : (P ν)ᴴ * T * P μ = ν • ((P ν)ᴴ * P μ) := by rw [hQT ν hν, Matrix.smul_mul]
      have h2 : (P ν)ᴴ * T * P μ = μ • ((P ν)ᴴ * P μ) := by
        rw [Matrix.mul_assoc, heig μ hμ, Matrix.mul_smul]
      have h3 : (ν - μ) • ((P ν)ᴴ * P μ) = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    have hsumH : ∑ ν ∈ S, (P ν)ᴴ = 1 := by
      rw [← conjTranspose_sum, hsum, conjTranspose_one]
    have e1 : P μ = (P μ)ᴴ * P μ := by
      calc P μ = (∑ ν ∈ S, (P ν)ᴴ) * P μ := by rw [hsumH, Matrix.one_mul]
        _ = ∑ ν ∈ S, (P ν)ᴴ * P μ := by rw [Finset.sum_mul]
        _ = (P μ)ᴴ * P μ :=
          Finset.sum_eq_single μ (fun ν hν hne => hQP ν hν hne) (fun h => absurd hμ h)
    have e2 : (P μ)ᴴ = (P μ)ᴴ * P μ := by
      calc (P μ)ᴴ = (P μ)ᴴ * ∑ ν ∈ S, P ν := by rw [hsum, Matrix.mul_one]
        _ = ∑ ν ∈ S, (P μ)ᴴ * P ν := by rw [Finset.mul_sum]
        _ = (P μ)ᴴ * P μ := by
          refine Finset.sum_eq_single μ (fun ν hν hne => ?_) (fun h => absurd hμ h)
          have := congrArg conjTranspose (hQP ν hν hne)
          rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
    exact e2.trans e1.symm
  have hPP : ∀ μ ∈ S, P μ * P μ = P μ := fun μ hμ => by rw [horth μ hμ μ hμ, if_pos rfl]
  have hterm : ∀ μ ∈ S, ∀ ν ∈ S, (P μ * B * P ν * B).trace =
      ((P ν * B * P μ)ᴴ * (P ν * B * P μ)).trace := by
    intro μ hμ ν hν
    have hc : (P ν * B * P μ)ᴴ = P μ * B * P ν := by
      rw [conjTranspose_mul, conjTranspose_mul, hPH μ hμ, hPH ν hν, hB.eq, Matrix.mul_assoc]
    rw [hc]
    have e : (P μ * B * P ν) * (P ν * B * P μ) = (P μ * B * P ν * B) * P μ := by
      calc (P μ * B * P ν) * (P ν * B * P μ) = P μ * B * (P ν * P ν) * B * P μ := by
            simp only [Matrix.mul_assoc]
        _ = (P μ * B * P ν * B) * P μ := by rw [hPP ν hν]
    rw [e, Matrix.trace_mul_comm (P μ * B * P ν * B) (P μ)]
    have e3 : P μ * (P μ * B * P ν * B) = (P μ * P μ) * B * P ν * B := by
      simp only [Matrix.mul_assoc]
    rw [e3, hPP μ hμ]
  have hnonneg : ∀ μ ∈ S, ∀ ν ∈ S, 0 ≤ (P μ * B * P ν * B).trace := by
    intro μ hμ ν hν
    rw [hterm μ hμ ν hν]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hBB : (B * B).trace = ∑ μ ∈ S, ∑ ν ∈ S, (P μ * B * P ν * B).trace := by
    have e : B * B = (∑ μ ∈ S, P μ) * B * (∑ ν ∈ S, P ν) * B := by
      rw [hsum, Matrix.one_mul, Matrix.mul_one]
    rw [e]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_comm
  have hzero : ∑ μ ∈ S, ∑ ν ∈ S.erase μ, (P μ * B * P ν * B).trace = 0 := by
    have e : ∀ μ ∈ S, ∑ ν ∈ S.erase μ, (P μ * B * P ν * B).trace =
        ∑ ν ∈ S, (P μ * B * P ν * B).trace - (P μ * B * P μ * B).trace :=
      fun μ hμ => Finset.sum_erase_eq_sub hμ
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← hBB, ← hg, ht, sub_self]
  have hoff : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → P ν * B * P μ = 0 := by
    intro μ hμ ν hν hne
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun μ hμ => Finset.sum_nonneg
      (fun ν hν => hnonneg μ hμ ν (Finset.mem_of_mem_erase hν)))).1 hzero μ hμ
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ν hν => hnonneg μ hμ ν (Finset.mem_of_mem_erase hν))).1 h1 ν
      (Finset.mem_erase.2 ⟨Ne.symm hne, hν⟩)
    rw [hterm μ hμ ν hν] at h2
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h2
  have hBdec : B = ∑ ν ∈ S, P ν * B * P ν := by
    calc B = (∑ ν ∈ S, P ν) * B * (∑ μ ∈ S, P μ) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
      _ = ∑ ν ∈ S, (P ν * B * ∑ μ ∈ S, P μ) := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ ν ∈ S, ∑ μ ∈ S, P ν * B * P μ := by simp_rw [Finset.mul_sum]
      _ = ∑ ν ∈ S, P ν * B * P ν := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        exact Finset.sum_eq_single ν (fun μ hμ hne => hoff μ hμ ν hν hne) (fun h => absurd hν h)
  have hPT : ∀ μ ∈ S, P μ * T = μ • P μ := by
    intro μ hμ
    have := congrArg conjTranspose (heig μ hμ)
    rw [conjTranspose_mul, conjTranspose_smul, hTH.eq, hPH μ hμ, hreal μ hμ] at this
    exact this
  have hTB : T * B = B * T := by
    rw [hBdec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, heig μ hμ, Matrix.mul_assoc (P μ * B), hPT μ hμ,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hTdef, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at hTB
  exact add_right_cancel hTB

/-! Assembly -/

/-- The Hermitian case of the Motzkin-Taussky theorem: if `A + u B` is diagonalizable for every
complex `u`, then `A` and `B` commute. Assembled from the fifteen lemmas above. -/
theorem hermitian_motzkin_taussky {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : ∀ u : ℂ, IsDiagonalizable (A + u • B)) : A * B = B * A := by
  obtain ⟨m, hm, hEf⟩ := finite_exceptional h
  have hloc : ∀ u1 : ℂ, u1 ∉ {u : ℂ | (spec (A + u • B)).card < m} →
      ∃ ε > 0, ∃ φ : Fin m → ℂ → ℂ, LocBr A B m (Metric.ball u1 ε) φ := by
    intro u1 hu1
    exact exists_local_branches h hm (le_antisymm (hm u1) (not_lt.1 hu1))
  have hE := goodExc_of_local_branches hEf hloc
  have hconst := eq_of_removable_liouville hEf (gfun_differentiableOn h hE)
    (gfun_bdd_near h hE) (B * B).trace
    (gfun_near_infty (isDiagonalizable_of_isHermitian hB) h hE)
  have hfin : (Complex.ofReal ⁻¹' {u : ℂ | (spec (A + u • B)).card < m}).Finite :=
    hEf.preimage Complex.ofReal_injective.injOn
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  exact commute_of_gfun_eq hA hB t (hconst _ ht)

end OMA.P_mo_164209

open OMA.S_mo_164209 OMA.P_mo_164209 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_164209.main := by
  intro n A B hA hB hAB
  have h1 : ∃ u : ℂ, ¬ IsDiagonalizable (A + u • B) := by
    by_contra hcon
    exact hAB (hermitian_motzkin_taussky hA hB (fun u => not_not.1 (not_exists.1 hcon u)))
  obtain ⟨u, hu⟩ := h1
  have hconj : (A + u • B)ᴴ = A + star u • B := by
    rw [conjTranspose_add, conjTranspose_smul, hA.eq, hB.eq]
  refine ⟨u, star u, ?_, hu, ?_⟩
  · intro huv
    have hH : (A + u • B).IsHermitian := by
      show (A + u • B)ᴴ = A + u • B
      rw [hconj, ← huv]
    exact hu (isDiagonalizable_of_isHermitian hH)
  · intro hd
    have h2 := isDiagonalizable_conjTranspose hd
    rw [← hconj, conjTranspose_conjTranspose] at h2
    exact hu h2
