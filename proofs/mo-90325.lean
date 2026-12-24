import OMAStatements.S_mo_90325
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
QYshen-0521, answering Kim Morrison's MathOverflow question 90325.
The Lagrange polynomial for a nonzero eigenvalue gives its orthogonal
spectral projection. We give the polynomial a factor X so the same
construction works when the generated algebra need not contain 1.
-/

namespace Morrison

open OMA.S_mo_90325 Polynomial

private theorem spectralProjection {n : ℕ} {x : Mat n} (hx : x.IsHermitian)
    (hx0 : x ≠ 0) :
    ∃ (p : Mat n) (q : Polynomial ℂ), x * aeval x q = p ∧
      Projection p ∧ p ≠ 0 ∧ (NonScalar x → p ≠ 1) := by
  classical
  let z : Fin n → ℂ := RCLike.ofReal ∘ hx.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Mat n) hx.eigenvectorUnitary
  let G : (Fin n → ℂ) →ₐ[ℂ] Mat n := U.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
  have hG : Function.Injective G := U.injective.comp Matrix.diagonal_injective
  have hz : G z = x := hx.spectral_theorem.symm
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    have : z = 0 := funext h
    exact hx0 (by rw [← hz, this, map_zero])
  let s := Finset.univ.image z
  have hmem (j : Fin n) : z j ∈ s := Finset.mem_image_of_mem z (Finset.mem_univ j)
  let L := Lagrange.basis s id (z i)
  let b : Fin n → ℂ := fun j => if z j = z i then 1 else 0
  have hL (j : Fin n) : L.eval (z j) = b j := by
    by_cases e : z j = z i
    · simpa [b, e, L] using Lagrange.eval_basis_self (v := id) Function.injective_id.injOn (hmem i)
    · simpa [b, e, L] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm e) (hmem j)
  let q : Polynomial ℂ := C (z i)⁻¹ * L
  have hb : z * aeval z q = b := by
    funext j
    rw [Pi.mul_apply, aeval_pi_apply₂, coe_aeval_eq_eval]
    simp only [q, eval_mul, eval_C, hL]
    by_cases e : z j = z i <;> simp [b, e, hi]
  refine ⟨G b, q, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hz, aeval_algHom_apply, ← map_mul, hb]
  · have hd : (Matrix.diagonal b).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
        (fun j => by by_cases h : z j = z i <;> simp [b, h, IsSelfAdjoint])
    change star (U (Matrix.diagonal b)) = U (Matrix.diagonal b)
    rw [← map_star, Matrix.isHermitian_iff_isSelfAdjoint.mp hd]
  · rw [← map_mul]
    apply congrArg G
    funext j
    by_cases h : z j = z i <;> simp [b, h]
  · intro e
    have he : b = 0 := hG (by simpa using e)
    simpa [b] using congrFun he i
  · intro hn e
    have he : b = 1 := hG (by simpa using e)
    have hconst : z = algebraMap ℂ (Fin n → ℂ) (z i) := by
      funext j
      change z j = z i
      by_contra hj
      simpa [b, hj] using congrFun he j
    exact hn (z i) (hz.symm.trans ((congrArg G hconst).trans (G.commutes _)))

private theorem affine_of_idempotent {n : ℕ} {p : Mat n} (h : IsIdempotentElem p)
    (f : Polynomial ℂ) : ∃ a b : ℂ, aeval p f = a • (1 : Mat n) + b • p := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
      obtain ⟨a, b, e⟩ := hf
      obtain ⟨c, d, t⟩ := hg
      exact ⟨a + c, b + d, by rw [map_add, e, t, add_smul, add_smul]; abel⟩
  | monomial k c =>
      cases k with
      | zero => exact ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
      | succ k => exact ⟨0, c, by simp [aeval_monomial, h.pow_succ_eq, Algebra.smul_def]⟩

private theorem proper_nonScalar {n : ℕ} {p : Mat n} (h : p * p = p)
    (h0 : p ≠ 0) (h1 : p ≠ 1) : NonScalar p := by
  let _ : Nontrivial (Mat n) := ⟨p, 0, h0⟩
  intro z e
  have hz : z ^ 2 = z := (algebraMap ℂ (Mat n)).injective (by rw [map_pow, ← e, pow_two, h])
  rcases eq_zero_or_one_of_sq_eq_self hz with hz | hz
  · exact h0 (by simpa [hz] using e)
  · exact h1 (by simpa [hz] using e)

theorem criterion : ∀ (n : ℕ) (V : Submodule ℂ (Mat n)),
    ((∃ x : Mat n, x.IsHermitian ∧ NonScalar x ∧
      ∀ f : Polynomial ℂ, aeval x f ∈ V) ↔
      (1 : Mat n) ∈ V ∧ ∃ p : Mat n, p ∈ V ∧ Projection p ∧ p ≠ 0 ∧ p ≠ 1) ∧
    ((∃ x : Mat n, x.IsHermitian ∧ x ≠ 0 ∧
      ∀ f : Polynomial ℂ, x * aeval x f ∈ V) ↔
      ∃ p : Mat n, p ∈ V ∧ Projection p ∧ p ≠ 0) := by
  intro n V
  constructor
  · constructor
    · rintro ⟨x, hx, hn, hV⟩
      have hx0 : x ≠ 0 := by simpa using hn 0
      obtain ⟨p, q, he, hp, hp0, hp1⟩ := spectralProjection hx hx0
      have hq : (aeval x) ((X : Polynomial ℂ) * q) = p := calc
        _ = (aeval x) (X : Polynomial ℂ) * (aeval x) q := map_mul _ _ _
        _ = p := by rw [aeval_X, he]
      exact ⟨by simpa using hV 1, p, hq ▸ hV (X * q), hp, hp0, hp1 hn⟩
    · rintro ⟨h1, p, hV, hp, hp0, hp1⟩
      refine ⟨p, hp.1, proper_nonScalar hp.2 hp0 hp1, fun q => ?_⟩
      obtain ⟨a, b, e⟩ := affine_of_idempotent hp.2 q
      rw [e]
      exact V.add_mem (V.smul_mem a h1) (V.smul_mem b hV)
  · constructor
    · rintro ⟨x, hx, h0, hV⟩
      obtain ⟨p, q, he, hp, hp0, _⟩ := spectralProjection hx h0
      exact ⟨p, he ▸ hV q, hp, hp0⟩
    · rintro ⟨p, hV, hp, hp0⟩
      refine ⟨p, hp.1, hp0, fun q => ?_⟩
      obtain ⟨a, b, e⟩ := affine_of_idempotent hp.2 q
      rw [e, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hp.2]
      exact V.add_mem (V.smul_mem a hV) (V.smul_mem b hV)


open scoped Matrix.Norms.L2Operator

theorem all_candidates {n : ℕ} (p : Mat n) :
    Projection p ↔ ∃ (s : Finset (Fin n)) (u : unitary (Mat n)), candidate s u = p := by
  classical
  constructor
  · intro hp
    let z : Fin n → ℂ := RCLike.ofReal ∘ hp.1.eigenvalues
    let U := Unitary.conjStarAlgAut ℂ (Mat n) hp.1.eigenvectorUnitary
    let G : (Fin n → ℂ) →ₐ[ℂ] Mat n := U.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
    have hG : Function.Injective G := U.injective.comp Matrix.diagonal_injective
    have hz : G z = p := hp.1.spectral_theorem.symm
    have h2 : z * z = z := hG (by rw [map_mul, hz, hp.2])
    refine ⟨Finset.univ.filter (fun i => z i = 1), hp.1.eigenvectorUnitary, ?_⟩
    change G _ = p
    rw [← hz]
    apply congrArg G
    funext i
    have hi : z i ^ 2 = z i := by simpa [pow_two] using congrFun h2 i
    rcases eq_zero_or_one_of_sq_eq_self hi with e | e <;> simp [e]
  · rintro ⟨s, u, rfl⟩
    let b : Fin n → ℂ := fun i => if i ∈ s then 1 else 0
    let U := Unitary.conjStarAlgAut ℂ (Mat n) u
    change (U (Matrix.diagonal b)).IsHermitian ∧ U (Matrix.diagonal b) * U (Matrix.diagonal b) = _
    refine ⟨?_, ?_⟩
    · have hd : (Matrix.diagonal b).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr
          (fun i => by by_cases e : i ∈ s <;> simp [b, e, IsSelfAdjoint])
      change star (U _) = _
      rw [← map_star, Matrix.isHermitian_iff_isSelfAdjoint.mp hd]
    · rw [← map_mul, Matrix.diagonal_mul_diagonal]
      apply congrArg U
      apply congrArg Matrix.diagonal
      funext i
      by_cases e : i ∈ s <;> simp [b, e]

private theorem compact_unitaries (n : ℕ) : IsCompact (unitary (Mat n) : Set (Mat n)) := by
  have hc : IsClosed (unitary (Mat n) : Set (Mat n)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  apply (isCompact_closedBall (0 : Mat n) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : Nontrivial (Mat n)
  · let _ := h
    rw [CStarRing.norm_of_mem_unitary hx]
  · let _ : Subsingleton (Mat n) := not_nontrivial_iff_subsingleton.mp h
    simp [Subsingleton.elim x 0]

theorem attained {n : ℕ} (V : Submodule ℂ (Mat n)) (s : Finset (Fin n)) :
    ∃ u : unitary (Mat n), (∀ w, err V s u ≤ err V s w) ∧
      (err V s u = 0 ↔ ∃ w, candidate s w ∈ V) := by
  classical
  let D : Mat n := Matrix.diagonal (fun i => if i ∈ s then 1 else 0)
  let f : Mat n → ℝ := fun X => Metric.infDist (X * D * star X) (V : Set (Mat n))
  have hf : Continuous f := (Metric.continuous_infDist_pt _).comp
    ((continuous_id.mul continuous_const).mul continuous_star)
  obtain ⟨X, hX, hmin⟩ := (compact_unitaries n).exists_isMinOn ⟨1, (unitary (Mat n)).one_mem⟩ hf.continuousOn
  let u : unitary (Mat n) := ⟨X, hX⟩
  have hle (w : unitary (Mat n)) : err V s u ≤ err V s w := hmin w.property
  refine ⟨u, hle, ?_⟩
  constructor
  · intro h
    refine ⟨u, ?_⟩
    have hm : candidate s u ∈ closure (V : Set (Mat n)) :=
      (Metric.mem_closure_iff_infDist_zero ⟨0, V.zero_mem⟩).mpr h
    change candidate s u ∈ (V : Set (Mat n))
    rw [← V.closed_of_finiteDimensional.closure_eq]
    exact hm
  · rintro ⟨w, hw⟩
    exact le_antisymm ((hle w).trans (Metric.infDist_zero_of_mem hw).le) Metric.infDist_nonneg

private theorem coord_norm_le {n : ℕ} (s : Finset (Fin n)) :
    ‖(Matrix.diagonal (fun i => if i ∈ s then 1 else 0) : Mat n)‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i ∈ s <;> simp [h]

theorem close_candidates {n : ℕ} (s : Finset (Fin n)) (u w : unitary (Mat n)) :
    dist (candidate s u) (candidate s w) ≤ 2 * dist (u : Mat n) (w : Mat n) := by
  classical
  let D : Mat n := Matrix.diagonal (fun i => if i ∈ s then 1 else 0)
  have hD : ‖D‖ ≤ 1 := coord_norm_le s
  let U : Mat n := u
  let W : Mat n := w
  have hdiff : candidate s u - candidate s w =
      (U-W)*D*star U + W*(D*(star U - star W)) := by
    change U*D*star U - W*D*star W = _
    noncomm_ring
  have hL : ‖(U-W)*D*star U‖ ≤ ‖U-W‖ := calc
    _ = ‖(U-W)*D‖ := CStarRing.norm_mul_coe_unitary _ (star u)
    _ ≤ ‖U-W‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ ‖U-W‖ := mul_le_of_le_one_right (norm_nonneg _) hD
  have hR : ‖W*(D*(star U-star W))‖ ≤ ‖U-W‖ := calc
    _ = ‖D*(star U-star W)‖ := CStarRing.norm_coe_unitary_mul w _
    _ ≤ ‖D‖ * ‖star U-star W‖ := norm_mul_le _ _
    _ ≤ ‖star U-star W‖ := mul_le_of_le_one_left (norm_nonneg _) hD
    _ = ‖U-W‖ := by rw [← star_sub, norm_star]
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  exact (norm_add_le _ _).trans (by change _ ≤ 2 * ‖U-W‖; linarith)

theorem exists_unitary_net {n : ℕ} (hc : IsCompact (unitary (Mat n) : Set (Mat n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (unitary (Mat n)), ∀ u : unitary (Mat n),
      ∃ w ∈ N, dist (w : Mat n) (u : Mat n) < ε := by
  classical
  have hu : IsCompact (Set.univ : Set (unitary (Mat n))) := isCompact_iff_isCompact_univ.mp hc
  obtain ⟨s, _, fs, hs⟩ := hu.finite_cover_balls hε
  refine ⟨fs.toFinset, fun u => ?_⟩
  obtain ⟨w, hw, hball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ u))
  exact ⟨w, fs.mem_toFinset.mpr hw, by rw [dist_comm]; exact hball⟩

theorem best_on_net {n : ℕ} (V : Submodule ℂ (Mat n)) (s : Finset (Fin n))
    (N : Finset (unitary (Mat n))) (ε : ℝ)
    (hnet : ∀ u : unitary (Mat n), ∃ w ∈ N, dist (w : Mat n) (u : Mat n) < ε) :
    ∃ w ∈ N, (∀ v ∈ N, err V s w ≤ err V s v) ∧
      Projection (candidate s w) ∧
      ∀ u : unitary (Mat n), err V s w ≤ err V s u + 2 * ε := by
  classical
  obtain ⟨z, hz, _⟩ := hnet 1
  obtain ⟨w, hw, hmin⟩ := N.exists_min_image (err V s) ⟨z, hz⟩
  refine ⟨w, hw, hmin, (Morrison.all_candidates _).mpr ⟨s, w, rfl⟩, fun u => ?_⟩
  obtain ⟨v, hv, hd⟩ := hnet u
  calc
    err V s w ≤ err V s v := hmin v hv
    _ ≤ err V s u + dist (candidate s v) (candidate s u) := Metric.infDist_le_infDist_add_dist
    _ ≤ err V s u + 2 * ε := by
      exact add_le_add_right ((close_candidates s v u).trans
        (mul_le_mul_of_nonneg_left hd.le (by norm_num))) _

end Morrison

theorem OMA.solution : type_of% @OMA.S_mo_90325.main :=
  fun n V => ⟨Morrison.criterion n V, Morrison.all_candidates, Morrison.attained V,
    Morrison.close_candidates, fun _ => Morrison.exists_unitary_net (Morrison.compact_unitaries n),
    Morrison.best_on_net V⟩
