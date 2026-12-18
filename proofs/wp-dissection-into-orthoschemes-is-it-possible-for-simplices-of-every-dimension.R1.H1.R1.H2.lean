import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1
import Mathlib

/-!
Hadwiger's 1956 theorem for 3-dimensional tetrahedra: every affinely independent 3-simplex in `ℝ³`
can be dissected into finitely many orthoschemes with pairwise disjoint interiors.

Proof outline:
1. Using the incenter `I` of the tetrahedron `conv(v₀, v₁, v₂, v₃)`, split `T` into 4 cones
   `conv(I, F_k)` over the 4 triangular faces `F_k`.
2. For each face `F_k`, the orthogonal foot `H_k` of `I` onto the face plane lies strictly inside
   `F_k` (since `inner n_k n_l < 1` for distinct inward unit normals), splitting `conv(I, F_k)`
   into 3 tetrahedra `conv(I, H_k, a, b)` with `I - H_k` orthogonal to the base plane `(H_k, a, b)`.
3. Each `conv(I, H_k, a, b)` splits into at most 3 orthoschemes via elementary edge splits:
   - if both base angles at `a, b` are acute, drop the foot `M ∈ (a, b)` of `H_k` onto `ab` (2 orthoschemes);
   - if one base angle is right, it is already 1 orthoscheme;
   - if one base angle (say at `a`) is obtuse, drop the foot `Q ∈ (H_k, b)` of `a` onto `H_k b`
     (giving orthoscheme `conv(I, H_k, Q, a)` and residual `conv(a, Q, I, b)` with `a - Q ⊥ plane(Q, I, b)`),
     then drop the foot `R ∈ (I, b)` of `Q` onto `I b` (giving 2 orthoschemes `conv(a, Q, R, I)`
     and `conv(a, Q, R, b)`).
-/

namespace OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
open BigOperators

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def HasOrthDissection (S : Set E3) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Set E3),
    (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = S ∧
    ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

private lemma hasOrthDissection_of_union {m : ℕ} {S : Set E3} {P : Fin m → Set E3}
    (hU : (⋃ r, P r) = S)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (interior (P r₁)) (interior (P r₂)))
    (hP : ∀ r, HasOrthDissection (P r)) :
    HasOrthDissection S := by
  choose k T hTo hTu hTd using hP
  let ι := Σ r : Fin m, Fin (k r)
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨N, fun i => T (e i).1 (e i).2, ?_, ?_, ?_⟩
  · intro i; exact hTo (e i).1 (e i).2
  · rw [← hU]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(e i).1, ?_⟩
      rw [← hTu (e i).1]
      exact Set.mem_iUnion.mpr ⟨(e i).2, hi⟩
    · rintro ⟨r, hr⟩
      rw [← hTu r] at hr
      rcases Set.mem_iUnion.mp hr with ⟨j, hj⟩
      refine ⟨e.symm ⟨r, j⟩, ?_⟩
      have he : e (e.symm ⟨r, j⟩) = ⟨r, j⟩ := e.apply_symm_apply _
      rw [he]
      exact hj
  · intro i j hij
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    by_cases hr : (e i).1 = (e j).1
    · dsimp only
      generalize hi_eq : e i = p₁
      generalize hj_eq : e j = p₂
      rw [hi_eq, hj_eq] at hr hne
      rcases p₁ with ⟨r₁, a₁⟩
      rcases p₂ with ⟨r₂, a₂⟩
      dsimp only at hr ⊢
      subst hr
      have ha : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
      exact hTd r₁ a₁ a₂ ha
    · have hsub1 : interior (T (e i).1 (e i).2) ⊆ interior (P (e i).1) :=
        interior_mono (by rw [← hTu (e i).1]; exact Set.subset_iUnion _ (e i).2)
      have hsub2 : interior (T (e j).1 (e j).2) ⊆ interior (P (e j).1) :=
        interior_mono (by rw [← hTu (e j).1]; exact Set.subset_iUnion _ (e j).2)
      exact (hdisj (e i).1 (e j).1 hr).mono hsub1 hsub2

private lemma hasOrthDissection_of_isOrthoscheme {S : Set E3} (h : IsOrthoscheme S) :
    HasOrthDissection S := by
  refine ⟨1, fun _ => S, fun _ => h, ?_, ?_⟩
  · ext x; simp
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

private lemma hasOrthDissection_of_orth_tuple (p₀ p₁ p₂ p₃ : E3)
    (h01 : p₁ - p₀ ≠ 0) (h12 : p₂ - p₁ ≠ 0) (h23 : p₃ - p₂ ≠ 0)
    (h01_12 : inner ℝ (p₁ - p₀) (p₂ - p₁) = 0)
    (h01_23 : inner ℝ (p₁ - p₀) (p₃ - p₂) = 0)
    (h12_23 : inner ℝ (p₂ - p₁) (p₃ - p₂) = 0) :
    HasOrthDissection (convexHull ℝ ({p₀, p₁, p₂, p₃} : Set E3)) := by
  apply hasOrthDissection_of_isOrthoscheme
  let w : Fin 4 → E3 := ![p₀, p₁, p₂, p₃]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [w] using h01
    · simpa [w] using h12
    · simpa [w] using h23
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [w, real_inner_comm]
  · congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [w]

private lemma disjoint_interiors_of_halfspace (S₁ S₂ : Set E3)
    (p u : E3) (hu : u ≠ 0) (c : ℝ)
    (h1 : S₁ ⊆ {x | c ≤ inner ℝ (x - p) u})
    (h2 : S₂ ⊆ {x | inner ℝ (x - p) u ≤ c}) :
    Disjoint (interior S₁) (interior S₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hopen : IsOpen (interior S₁ ∩ interior S₂) := isOpen_interior.inter isOpen_interior
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx1, hx2⟩
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let δ : ℝ := ε / (2 * ‖u‖)
  have hδpos : 0 < δ := by positivity
  let y : E3 := x + δ • u
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = δ • u := by dsimp [y]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hδpos.le]
    dsimp [δ]
    have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hunorm.ne']
    linarith
  have hy_mem := hball hy_ball
  have hx_ge : c ≤ inner ℝ (x - p) u := h1 (interior_subset hx1)
  have hy_le : inner ℝ (y - p) u ≤ c := h2 (interior_subset hy_mem.2)
  have hinc : inner ℝ (y - p) u = inner ℝ (x - p) u + δ * ‖u‖ ^ 2 := by
    have hsub : y - p = (x - p) + δ • u := by dsimp [y]; abel
    rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hpos_du : 0 < δ * ‖u‖ ^ 2 := by positivity
  linarith

private lemma convex_halfspace_ge (p u : E3) (c : ℝ) :
    Convex ℝ {x : E3 | c ≤ inner ℝ (x - p) u} := by
  intro x hx y hy α β hα hβ hαβ
  dsimp at hx hy ⊢
  have hlin : α • x + β • y - p = α • (x - p) + β • (y - p) := by
    calc
      α • x + β • y - p = α • x + β • y - (α + β) • p := by rw [hαβ, one_smul]
      _ = α • (x - p) + β • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx hα
  have h2 := mul_le_mul_of_nonneg_left hy hβ
  have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  linarith

private lemma convex_halfspace_le (p u : E3) (c : ℝ) :
    Convex ℝ {x : E3 | inner ℝ (x - p) u ≤ c} := by
  intro x hx y hy α β hα hβ hαβ
  dsimp at hx hy ⊢
  have hlin : α • x + β • y - p = α • (x - p) + β • (y - p) := by
    calc
      α • x + β • y - p = α • x + β • y - (α + β) • p := by rw [hαβ, one_smul]
      _ = α • (x - p) + β • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx hα
  have h2 := mul_le_mul_of_nonneg_left hy hβ
  have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  linarith

/-! ### Explicit 3D Cross Product and Dual Barycentric Coordinates -/

private noncomputable def cross3 (x y : E3) : E3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm
    ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private lemma inner_e3_eq (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma cross3_apply_0 (x y : E3) : cross3 x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
private lemma cross3_apply_1 (x y : E3) : cross3 x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
private lemma cross3_apply_2 (x y : E3) : cross3 x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

private lemma inner_cross3_left (x y : E3) : inner ℝ (cross3 x y) x = 0 := by
  rw [inner_e3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma inner_cross3_right (x y : E3) : inner ℝ (cross3 x y) y = 0 := by
  rw [inner_e3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma inner_cross3_ne_zero_of_linIndep {a b c : E3}
    (hli : LinearIndependent ℝ ![a, b, c]) :
    inner ℝ (cross3 a b) c ≠ 0 := by
  intro h0
  -- If det(a, b, c) = 0, then the 3×3 matrix M = ![a, b, c] has det = 0, contradicting hli
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => (![a, b, c] i : E3) j)
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    rw [inner_e3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2] at h0
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnot : ¬ LinearIndependent ℝ (fun i : Fin 3 => M i) := by
    intro hlin
    exact (Matrix.isUnit_iff_isUnit_det M |>.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hlin)).ne_zero hdet
  apply hnot
  -- Show linear independence of rows M i from hli
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  apply hli g
  ext j
  have hgj := congr_fun hg j
  simpa [M, Finset.sum_apply, Pi.smul_apply] using hgj

private lemma inner_cross3_ne_zero_of_affineIndep (v : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (k : Fin 4) :
    inner ℝ (cross3 (v (k.succAbove 1) - v (k.succAbove 0))
      (v (k.succAbove 2) - v (k.succAbove 0))) (v k - v (k.succAbove 0)) ≠ 0 := by
  have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ v (k.succAbove 0)).mp hv
  let f : Fin 3 → {j : Fin 4 // j ≠ k.succAbove 0} := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨k.succAbove 1, fun h => by have := k.succAbove_right_injective h; simp at this⟩
    | ⟨1, _⟩ => ⟨k.succAbove 2, fun h => by have := k.succAbove_right_injective h; simp at this⟩
    | ⟨2, _⟩ => ⟨k, (k.succAbove_ne 0).symm⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; dsimp only [f] at hval;
          first
          | exact absurd (k.succAbove_right_injective hval) (by decide)
          | exact absurd hval (k.succAbove_ne _)
          | exact absurd hval.symm (k.succAbove_ne _))
  have hcomp : LinearIndependent ℝ (fun i : Fin 3 => v (f i).1 - v (k.succAbove 0)) :=
    hli0.comp f hf_inj
  have heq : (fun i : Fin 3 => v (f i).1 - v (k.succAbove 0)) =
      ![v (k.succAbove 1) - v (k.succAbove 0),
        v (k.succAbove 2) - v (k.succAbove 0),
        v k - v (k.succAbove 0)] := by
    ext i j
    fin_cases i <;> rfl
  rw [heq] at hcomp
  exact inner_cross3_ne_zero_of_linIndep hcomp

/-- Dual normal vector `u_k` for vertex `k` of an affinely independent 3-simplex `v : Fin 4 → E3`:
satisfies `inner (v j - v (k.succAbove 0)) u_k = if j = k then 1 else 0`. -/
private noncomputable def dualNormal (v : Fin 4 → E3) (k : Fin 4) : E3 :=
  let raw := cross3 (v (k.succAbove 1) - v (k.succAbove 0)) (v (k.succAbove 2) - v (k.succAbove 0))
  (inner ℝ raw (v k - v (k.succAbove 0)))⁻¹ • raw

private lemma inner_dualNormal_v (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (k j : Fin 4) :
    inner ℝ (v j - v (k.succAbove 0)) (dualNormal v k) = if j = k then 1 else 0 := by
  unfold dualNormal
  set raw := cross3 (v (k.succAbove 1) - v (k.succAbove 0)) (v (k.succAbove 2) - v (k.succAbove 0))
  have hne : inner ℝ raw (v k - v (k.succAbove 0)) ≠ 0 :=
    inner_cross3_ne_zero_of_affineIndep v hv k
  rw [inner_smul_right]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hc : inner ℝ (v j - v (j.succAbove 0)) raw = inner ℝ raw (v j - v (j.succAbove 0)) :=
      real_inner_comm raw (v j - v (j.succAbove 0))
    rw [hc, inv_mul_cancel₀ hne]
  · simp only [hjk, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
    fin_cases m
    · simp
    · change (inner ℝ raw (v k - v (k.succAbove 0)))⁻¹ *
          inner ℝ (v (k.succAbove 1) - v (k.succAbove 0)) raw = 0
      rw [real_inner_comm raw, inner_cross3_left, mul_zero]
    · change (inner ℝ raw (v k - v (k.succAbove 0)))⁻¹ *
          inner ℝ (v (k.succAbove 2) - v (k.succAbove 0)) raw = 0
      rw [real_inner_comm raw, inner_cross3_right, mul_zero]

private lemma dualNormal_ne_zero (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (k : Fin 4) :
    dualNormal v k ≠ 0 := by
  intro h0
  have h1 := inner_dualNormal_v v hv k k
  rw [h0, inner_zero_right] at h1
  simp at h1

private lemma dualNormal_sum_eq_zero (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) :
    ∑ k : Fin 4, dualNormal v k = 0 := by
  -- Inner product of `∑ k, dualNormal v k` with `v j - v 0` is 0 for j = 1, 2, 3
  set s := ∑ k : Fin 4, dualNormal v k
  have hperp : ∀ j : Fin 4, inner ℝ (v j - v 0) s = 0 := by
    intro j
    rw [inner_sum]
    have hterm : ∀ k : Fin 4, inner ℝ (v j - v 0) (dualNormal v k) =
        (if j = k then (1 : ℝ) else 0) - (if (0 : Fin 4) = k then 1 else 0) := by
      intro k
      have hsub : v j - v 0 = (v j - v (k.succAbove 0)) - (v 0 - v (k.succAbove 0)) := by abel
      rw [hsub, inner_sub_left, inner_dualNormal_v v hv k j, inner_dualNormal_v v hv k 0]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib]
    simp
  -- Since `v 1 - v 0, v 2 - v 0, v 3 - v 0` form a basis of E3, s = 0
  have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  let b : Fin 3 → E3 := fun i => v i.succ - v 0
  have hli : LinearIndependent ℝ b := by
    let f : Fin 3 → {j : Fin 4 // j ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
    have hf : Function.Injective f := fun i j h => Fin.succ_injective _ (congr_arg Subtype.val h)
    exact hli0.comp f hf
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hs_mem : s ∈ Submodule.span ℝ (Set.range b) := by rw [hspan]; trivial
  have hs_orth : ∀ w ∈ Submodule.span ℝ (Set.range b), inner ℝ w s = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact hperp i.succ
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  exact inner_self_eq_zero.mp (hs_orth s hs_mem)

private noncomputable def baryCoord (v : Fin 4 → E3) (k : Fin 4) (x : E3) : ℝ :=
  inner ℝ (x - v (k.succAbove 0)) (dualNormal v k)

private lemma baryCoord_v (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (k j : Fin 4) :
    baryCoord v k (v j) = if j = k then 1 else 0 :=
  inner_dualNormal_v v hv k j

private lemma baryCoord_sum (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (x : E3) :
    ∑ k : Fin 4, baryCoord v k x = 1 := by
  have hdiff : ∑ k : Fin 4, baryCoord v k x - ∑ k : Fin 4, baryCoord v k (v 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin 4, baryCoord v k x - baryCoord v k (v 0) =
        inner ℝ (x - v 0) (dualNormal v k) := by
      intro k
      unfold baryCoord
      rw [← inner_sub_left]
      congr 1; abel
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← inner_sum, dualNormal_sum_eq_zero v hv,
      inner_zero_right]
  have h0 : ∑ k : Fin 4, baryCoord v k (v 0) = 1 := by
    simp [baryCoord_v v hv]
  linarith

private lemma baryCoord_comb (v : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (c : Fin 4 → ℝ) (hsum : ∑ j : Fin 4, c j = 1) (k : Fin 4) :
    baryCoord v k (∑ j : Fin 4, c j • v j) = c k := by
  unfold baryCoord
  have hsub : (∑ j : Fin 4, c j • v j) - v (k.succAbove 0) =
      ∑ j : Fin 4, c j • (v j - v (k.succAbove 0)) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [hsub, sum_inner]
  have hterm : ∀ j : Fin 4, inner ℝ (c j • (v j - v (k.succAbove 0))) (dualNormal v k) =
      if j = k then c j else 0 := by
    intro j
    rw [inner_smul_left, RCLike.conj_to_real, inner_dualNormal_v v hv k j]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

private lemma eq_sum_baryCoord (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (x : E3) :
    x = ∑ j : Fin 4, baryCoord v j x • v j := by
  set y := ∑ j : Fin 4, baryCoord v j x • v j
  have hsame : ∀ k : Fin 4, inner ℝ (x - y) (dualNormal v k) = 0 := by
    intro k
    have hsub : x - y = (x - v (k.succAbove 0)) - (y - v (k.succAbove 0)) := by abel
    rw [hsub, inner_sub_left]
    change baryCoord v k x - baryCoord v k y = 0
    rw [baryCoord_comb v hv _ (baryCoord_sum v hv x) k, sub_self]
  -- Since dualNormal v 1, 2, 3 span E3, x - y = 0
  have hli_u : LinearIndependent ℝ (fun i : Fin 3 => dualNormal v i.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : inner ℝ (v i.succ - v 0) (∑ j : Fin 3, g j • dualNormal v j.succ) = 0 := by
      rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    have hterm : ∀ j : Fin 3, inner ℝ (v i.succ - v 0) (g j • dualNormal v j.succ) =
        if j = i then g j else 0 := by
      intro j
      rw [inner_smul_right]
      have hsub : v i.succ - v 0 =
          (v i.succ - v (j.succ.succAbove 0)) - (v 0 - v (j.succ.succAbove 0)) := by abel
      rw [hsub, inner_sub_left, inner_dualNormal_v v hv j.succ i.succ,
        inner_dualNormal_v v hv j.succ 0]
      have h0ne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      by_cases hji : j = i
      · subst hji; simp [h0ne]
      · have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
        simp [h0ne, hne, hji]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)] at h0
    simpa using h0
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin 3 => dualNormal v i.succ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_u, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hmem : x - y ∈ Submodule.span ℝ (Set.range (fun i : Fin 3 => dualNormal v i.succ)) := by
    rw [hspan]; trivial
  have horth : ∀ w ∈ Submodule.span ℝ (Set.range (fun i : Fin 3 => dualNormal v i.succ)),
      inner ℝ (x - y) w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨i, rfl⟩; exact hsame i.succ
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (x - y) hmem))

private lemma mem_convexHull_fin4_iff (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) (x : E3) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ k : Fin 4, 0 ≤ baryCoord v k x := by
  constructor
  · intro hx k
    have hsub : convexHull ℝ (Set.range v) ⊆ {z : E3 | 0 ≤ inner ℝ (z - v (k.succAbove 0)) (dualNormal v k)} := by
      refine convexHull_min ?_ (convex_halfspace_ge _ _ 0)
      rintro _ ⟨j, rfl⟩
      show 0 ≤ inner ℝ (v j - v (k.succAbove 0)) (dualNormal v k)
      rw [inner_dualNormal_v v hv k j]
      split_ifs <;> norm_num
    exact hsub hx
  · intro hnonneg
    rw [eq_sum_baryCoord v hv x]
    exact Convex.sum_mem (convex_convexHull ℝ (Set.range v))
      (fun k _ => hnonneg k) (baryCoord_sum v hv x)
      (fun k _ => subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩)

private lemma range_fin4_eq (p₀ p₁ p₂ p₃ : E3) :
    Set.range ![p₀, p₁, p₂, p₃] = ({p₀, p₁, p₂, p₃} : Set E3) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-! ### Edge Split of a 3-Simplex -/

private lemma affineIndependent_edge_split {p₀ p₁ p₂ p₃ : E3}
    (hv : AffineIndependent ℝ ![p₀, p₁, p₂, p₃])
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q := (1 - t) • p₂ + t • p₃
    AffineIndependent ℝ ![p₀, p₁, p₂, q] ∧ AffineIndependent ℝ ![p₀, p₁, q, p₃] := by
  intro q
  have h1 : AffineIndependent ℝ ![p₀, p₁, p₂, q] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)] at hv
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg i
    have hsub : q - p₀ = (1 - t) • (p₂ - p₀) + t • (p₃ - p₀) := by
      dsimp [q]; rw [smul_sub, smul_sub]
      calc (1 - t) • p₂ + t • p₃ - p₀ = (1 - t) • p₂ + t • p₃ - ((1 - t) + t) • p₀ := by ring_nf; simp
        _ = (1 - t) • p₂ - (1 - t) • p₀ + (t • p₃ - t • p₀) := by rw [add_smul]; abel
    let g' : {j : Fin 4 // j ≠ 0} → ℝ := fun j =>
      if j.1 = 1 then g ⟨1, by decide⟩
      else if j.1 = 2 then g ⟨2, by decide⟩ + (1 - t) * g ⟨3, by decide⟩
      else t * g ⟨3, by decide⟩
    have hg' : ∑ j : {j : Fin 4 // j ≠ 0}, g' j • ((![p₀, p₁, p₂, p₃] : Fin 4 → E3) j.1 - p₀) = 0 := by
      have hsum3 : ∀ f : {j : Fin 4 // j ≠ 0} → E3,
          ∑ j : {j : Fin 4 // j ≠ 0}, f j =
            f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
        intro f
        have hu : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
          ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        abel
      rw [hsum3] at hg ⊢
      simp only [g', vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg ⊢
      simp only [show (2 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      rw [← hg, hsub]
      module
    have hz := hv g' hg'
    have hz3 : g' ⟨3, by decide⟩ = 0 := hz ⟨3, by decide⟩
    have hz2 : g' ⟨2, by decide⟩ = 0 := hz ⟨2, by decide⟩
    have hz1 : g' ⟨1, by decide⟩ = 0 := hz ⟨1, by decide⟩
    simp only [g', show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte] at hz1 hz2 hz3
    have h3 : g ⟨3, by decide⟩ = 0 := (mul_eq_zero.mp hz3).resolve_left ht0.ne'
    have h2 : g ⟨2, by decide⟩ = 0 := by rw [h3, mul_zero, add_zero] at hz2; exact hz2
    rcases i with ⟨idx, hidx⟩
    fin_cases idx
    · exact absurd rfl hidx
    · exact hz1
    · exact h2
    · exact h3
  have h2 : AffineIndependent ℝ ![p₀, p₁, q, p₃] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)] at hv
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg i
    have hsub : q - p₀ = (1 - t) • (p₂ - p₀) + t • (p₃ - p₀) := by
      dsimp [q]; rw [smul_sub, smul_sub]
      calc (1 - t) • p₂ + t • p₃ - p₀ = (1 - t) • p₂ + t • p₃ - ((1 - t) + t) • p₀ := by ring_nf; simp
        _ = (1 - t) • p₂ - (1 - t) • p₀ + (t • p₃ - t • p₀) := by rw [add_smul]; abel
    let g' : {j : Fin 4 // j ≠ 0} → ℝ := fun j =>
      if j.1 = 1 then g ⟨1, by decide⟩
      else if j.1 = 2 then (1 - t) * g ⟨2, by decide⟩
      else t * g ⟨2, by decide⟩ + g ⟨3, by decide⟩
    have hg' : ∑ j : {j : Fin 4 // j ≠ 0}, g' j • ((![p₀, p₁, p₂, p₃] : Fin 4 → E3) j.1 - p₀) = 0 := by
      have hsum3 : ∀ f : {j : Fin 4 // j ≠ 0} → E3,
          ∑ j : {j : Fin 4 // j ≠ 0}, f j =
            f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
        intro f
        have hu : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
          ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        abel
      rw [hsum3] at hg ⊢
      simp only [g', vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg ⊢
      simp only [show (2 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      rw [← hg, hsub]
      module
    have hz := hv g' hg'
    have hz3 : g' ⟨3, by decide⟩ = 0 := hz ⟨3, by decide⟩
    have hz2 : g' ⟨2, by decide⟩ = 0 := hz ⟨2, by decide⟩
    have hz1 : g' ⟨1, by decide⟩ = 0 := hz ⟨1, by decide⟩
    simp only [g', show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte] at hz1 hz2 hz3
    have h2' : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hz2).resolve_left (by linarith)
    have h3' : g ⟨3, by decide⟩ = 0 := by rw [h2', mul_zero, zero_add] at hz3; exact hz3
    rcases i with ⟨idx, hidx⟩
    fin_cases idx
    · exact absurd rfl hidx
    · exact hz1
    · exact h2'
    · exact h3'
  exact ⟨h1, h2⟩

private lemma simplex_split_edge {p₀ p₁ p₂ p₃ : E3}
    (hv : AffineIndependent ℝ ![p₀, p₁, p₂, p₃])
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hL : HasOrthDissection (convexHull ℝ ({p₀, p₁, p₂, (1 - t) • p₂ + t • p₃} : Set E3)))
    (hR : HasOrthDissection (convexHull ℝ ({p₀, p₁, (1 - t) • p₂ + t • p₃, p₃} : Set E3))) :
    HasOrthDissection (convexHull ℝ ({p₀, p₁, p₂, p₃} : Set E3)) := by
  let v : Fin 4 → E3 := ![p₀, p₁, p₂, p₃]
  let q : E3 := (1 - t) • p₂ + t • p₃
  let S₁ : Set E3 := convexHull ℝ ({p₀, p₁, p₂, q} : Set E3)
  let S₂ : Set E3 := convexHull ℝ ({p₀, p₁, q, p₃} : Set E3)
  have hU : S₁ ∪ S₂ = convexHull ℝ ({p₀, p₁, p₂, p₃} : Set E3) := by
    apply Set.Subset.antisymm
    · apply Set.union_subset
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (by linarith) ht0.le (by ring)
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (by linarith) ht0.le (by ring)
        · exact subset_convexHull ℝ _ (by simp)
    · intro x hx
      rw [← range_fin4_eq, mem_convexHull_fin4_iff v hv] at hx
      set c₀ := baryCoord v 0 x
      set c₁ := baryCoord v 1 x
      set c₂ := baryCoord v 2 x
      set c₃ := baryCoord v 3 x
      have hc0 : 0 ≤ c₀ := hx 0
      have hc1 : 0 ≤ c₁ := hx 1
      have hsum : c₀ + c₁ + c₂ + c₃ = 1 := by
        have := baryCoord_sum v hv x
        rw [Fin.sum_univ_four] at this
        linarith
      have hxeq : x = c₀ • p₀ + c₁ • p₁ + c₂ • p₂ + c₃ • p₃ := by
        have := eq_sum_baryCoord v hv x
        rw [Fin.sum_univ_four] at this
        simpa [v, c₀, c₁, c₂, c₃, add_assoc] using this
      by_cases hcmp : (1 - t) * c₃ ≤ t * c₂
      · left
        have hdecomp : x = c₀ • p₀ + c₁ • p₁ + (c₂ - (1 - t) / t * c₃) • p₂ + (c₃ / t) • q := by
          rw [hxeq]
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul]
          have h1 : c₃ / t * t = c₃ := div_mul_cancel₀ c₃ ht0.ne'
          have h2 : c₃ / t * (1 - t) = (1 - t) / t * c₃ := by ring
          rw [h1, h2, sub_smul]
          abel
        rw [hdecomp]
        have hw : (c₀ : ℝ) + c₁ + (c₂ - (1 - t) / t * c₃) + c₃ / t = 1 := by
          have : (c₂ - (1 - t) / t * c₃) + c₃ / t = c₂ + c₃ := by field_simp [ht0.ne']; ring
          linarith
        have hnn2 : 0 ≤ c₂ - (1 - t) / t * c₃ := by
          have : (1 - t) / t * c₃ ≤ c₂ := by rw [div_mul_eq_mul_div, div_le_iff₀ ht0]; linarith
          linarith
        have hnn3 : 0 ≤ c₃ / t := div_nonneg (hx 3) ht0.le
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({p₀, p₁, p₂, q} : Set E3))
          (t := Finset.univ)
          (w := ![c₀, c₁, c₂ - (1 - t) / t * c₃, c₃ / t])
          (z := ![p₀, p₁, p₂, q])
          (fun i _ => by fin_cases i <;> simp [hc0, hc1, hnn2, hnn3])
          (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem
        simpa [add_assoc] using hmem
      · right
        have hcmp' : t * c₂ ≤ (1 - t) * c₃ := le_of_not_ge hcmp
        have h1t : 0 < 1 - t := by linarith
        have hdecomp : x = c₀ • p₀ + c₁ • p₁ + (c₂ / (1 - t)) • q + (c₃ - t / (1 - t) * c₂) • p₃ := by
          rw [hxeq]
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul]
          have h1 : c₂ / (1 - t) * (1 - t) = c₂ := div_mul_cancel₀ c₂ h1t.ne'
          have h2 : c₂ / (1 - t) * t = t / (1 - t) * c₂ := by ring
          rw [h1, h2, sub_smul]
          abel
        rw [hdecomp]
        have hw : (c₀ : ℝ) + c₁ + c₂ / (1 - t) + (c₃ - t / (1 - t) * c₂) = 1 := by
          have : c₂ / (1 - t) + (c₃ - t / (1 - t) * c₂) = c₂ + c₃ := by field_simp [h1t.ne']; ring
          linarith
        have hnn2 : 0 ≤ c₂ / (1 - t) := div_nonneg (hx 2) h1t.le
        have hnn3 : 0 ≤ c₃ - t / (1 - t) * c₂ := by
          have : t / (1 - t) * c₂ ≤ c₃ := by rw [div_mul_eq_mul_div, div_le_iff₀ h1t]; linarith
          linarith
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({p₀, p₁, q, p₃} : Set E3))
          (t := Finset.univ)
          (w := ![c₀, c₁, c₂ / (1 - t), c₃ - t / (1 - t) * c₂])
          (z := ![p₀, p₁, q, p₃])
          (fun i _ => by fin_cases i <;> simp [hc0, hc1, hnn2, hnn3])
          (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem
        simpa [add_assoc] using hmem
  have hdisj : Disjoint (interior S₁) (interior S₂) := by
    let u : E3 := t • dualNormal v 2 - (1 - t) • dualNormal v 3
    have hu : u ≠ 0 := by
      intro h0
      have hi : inner ℝ (p₂ - p₀) u = 0 := by rw [h0, inner_zero_right]
      have hev : inner ℝ (p₂ - p₀) u = t := by
        dsimp [u]
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        have h2 : inner ℝ (p₂ - p₀) (dualNormal v 2) = 1 := by
          have hs : p₂ - p₀ = (v 2 - v ((2 : Fin 4).succAbove 0)) - (v 0 - v ((2 : Fin 4).succAbove 0)) := by
            simp [v]
          rw [hs, inner_sub_left, inner_dualNormal_v v hv 2 2, inner_dualNormal_v v hv 2 0]; simp
        have h3 : inner ℝ (p₂ - p₀) (dualNormal v 3) = 0 := by
          have hs : p₂ - p₀ = (v 2 - v ((3 : Fin 4).succAbove 0)) - (v 0 - v ((3 : Fin 4).succAbove 0)) := by
            simp [v]
          rw [hs, inner_sub_left, inner_dualNormal_v v hv 3 2, inner_dualNormal_v v hv 3 0]; simp
        rw [h2, h3]; ring
      linarith
    have heval : ∀ x : E3, inner ℝ (x - p₀) u = t * baryCoord v 2 x - (1 - t) * baryCoord v 3 x := by
      intro x
      dsimp [u]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      have h2 : inner ℝ (x - p₀) (dualNormal v 2) = baryCoord v 2 x := by
        unfold baryCoord
        have : (2 : Fin 4).succAbove 0 = 0 := by decide
        rw [this]; rfl
      have h3 : inner ℝ (x - p₀) (dualNormal v 3) = baryCoord v 3 x := by
        unfold baryCoord
        have : (3 : Fin 4).succAbove 0 = 0 := by decide
        rw [this]; rfl
      rw [h2, h3]
    refine disjoint_interiors_of_halfspace S₁ S₂ p₀ u hu 0 ?_ ?_
    · refine convexHull_min ?_ (convex_halfspace_ge p₀ u 0)
      intro x hx
      show 0 ≤ inner ℝ (x - p₀) u
      rw [heval]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change 0 ≤ t * baryCoord v 2 (v 0) - (1 - t) * baryCoord v 3 (v 0)
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change 0 ≤ t * baryCoord v 2 (v 1) - (1 - t) * baryCoord v 3 (v 1)
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change 0 ≤ t * baryCoord v 2 (v 2) - (1 - t) * baryCoord v 3 (v 2)
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
      · have hq : q = ∑ j : Fin 4, (![0, 0, 1 - t, t] : Fin 4 → ℝ) j • v j := by
          rw [Fin.sum_univ_four]; simp [v, q]
        rw [hq, baryCoord_comb v hv _ (by rw [Fin.sum_univ_four]; simp),
          baryCoord_comb v hv _ (by rw [Fin.sum_univ_four]; simp)]
        simp; linarith
    · refine convexHull_min ?_ (convex_halfspace_le p₀ u 0)
      intro x hx
      show inner ℝ (x - p₀) u ≤ 0
      rw [heval]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change t * baryCoord v 2 (v 0) - (1 - t) * baryCoord v 3 (v 0) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change t * baryCoord v 2 (v 1) - (1 - t) * baryCoord v 3 (v 1) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · have hq : q = ∑ j : Fin 4, (![0, 0, 1 - t, t] : Fin 4 → ℝ) j • v j := by
          rw [Fin.sum_univ_four]; simp [v, q]
        rw [hq, baryCoord_comb v hv _ (by rw [Fin.sum_univ_four]; simp),
          baryCoord_comb v hv _ (by rw [Fin.sum_univ_four]; simp)]
        simp; linarith
      · change t * baryCoord v 2 (v 3) - (1 - t) * baryCoord v 3 (v 3) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
  refine hasOrthDissection_of_union (P := ![S₁, S₂]) ?_ ?_ ?_
  · ext x; simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hU]; rfl
  · intro r₁ r₂ hr
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hr
  · intro r; fin_cases r
    · exact hL
    · exact hR

/-! ### Step 3: Dissecting a Right-Altitude Tetrahedron `conv(I, H, a, b)` into ≤ 3 Orthoschemes -/

private lemma dissect_right_altitude_obtuse (I H p q : E3)
    (hvpq : AffineIndependent ℝ ![I, H, p, q])
    (h1 : inner ℝ (H - I) (p - H) = 0) (h2 : inner ℝ (H - I) (q - H) = 0)
    (hobt : inner ℝ (H - p) (q - p) < 0) :
    HasOrthDissection (convexHull ℝ ({I, H, p, q} : Set E3)) := by
  have hIH_ne : H - I ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hvpq.injective (show (![I, H, p, q] : Fin 4 → E3) 1 = ![I, H, p, q] 0 from h)
    simp at this)
  have hpH : p - H ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hvpq.injective (show (![I, H, p, q] : Fin 4 → E3) 2 = ![I, H, p, q] 1 from h)
    simp at this)
  have hqH : q - H ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hvpq.injective (show (![I, H, p, q] : Fin 4 → E3) 3 = ![I, H, p, q] 1 from h)
    simp at this)
  have hpq : q - p ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hvpq.injective (show (![I, H, p, q] : Fin 4 → E3) 3 = ![I, H, p, q] 2 from h)
    simp at this)
  have hqH_pos : 0 < ‖q - H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqH)
  let s : ℝ := inner ℝ (p - H) (q - H) / ‖q - H‖ ^ 2
  have hnum_pos : 0 < inner ℝ (p - H) (q - H) := by
    have hdecomp : q - H = (p - H) + (q - p) := by abel
    rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
    have hneg : inner ℝ (p - H) (q - p) = -inner ℝ (H - p) (q - p) := by
      rw [show p - H = -(H - p) by abel, inner_neg_left]
    rw [hneg]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hpH)]
  have hnum_lt : inner ℝ (p - H) (q - H) < ‖q - H‖ ^ 2 := by
    have h1' : ‖q - H‖ ^ 2 - inner ℝ (p - H) (q - H) = inner ℝ (q - p) (q - H) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]; congr 1; abel
    have h2' : inner ℝ (q - p) (q - H) = ‖q - p‖ ^ 2 - inner ℝ (H - p) (q - p) := by
      rw [show q - H = (q - p) - (H - p) by abel, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (q - p) (H - p)]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hpq)]
  have hs0 : 0 < s := div_pos hnum_pos hqH_pos
  have hs1 : s < 1 := (div_lt_one hqH_pos).mpr hnum_lt
  let Q : E3 := (1 - s) • H + s • q
  have hQH : Q - H = s • (q - H) := by
    dsimp [Q]; rw [smul_sub, sub_smul, one_smul]; abel
  have hpQ_orth_qH : inner ℝ (p - Q) (q - H) = 0 := by
    have hsub : p - Q = (p - H) - s • (q - H) := by rw [← hQH]; abel
    rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    dsimp [s]
    rw [div_mul_cancel₀ _ hqH_pos.ne', sub_self]
  have hpQ_ne : p - Q ≠ 0 := by
    intro h0
    have hpQ_eq : p = (1 - s) • H + s • q := sub_eq_zero.mp h0
    have hsub2 : p - H = s • (q - H) := by
      rw [hpQ_eq, smul_sub, sub_smul, one_smul]; abel
    have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![I, H, p, q] 1).mp hvpq
    rw [Fintype.linearIndependent_iff] at hli0
    let g : {j : Fin 4 // j ≠ 1} → ℝ := fun j =>
      if j.1 = 2 then 1 else if j.1 = 3 then -s else 0
    have hg : ∑ j : {j : Fin 4 // j ≠ 1}, g j • ((![I, H, p, q] : Fin 4 → E3) j.1 -ᵥ H) = 0 := by
      have hu : (Finset.univ : Finset {j : Fin 4 // j ≠ 1}) =
          {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [g, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 2 by decide,
        ↓reduceIte, zero_smul, one_smul, neg_smul, zero_add]
      rw [hsub2]; abel
    have h10 := hli0 g hg ⟨2, by decide⟩
    simp [g] at h10
  have hQH_ne : Q - H ≠ 0 := by
    rw [hQH]; exact smul_ne_zero hs0.ne' hqH
  have hset_eq : ({I, H, p, q} : Set E3) = {I, p, H, q} := by ext x; simp; tauto
  have hv_perm : AffineIndependent ℝ ![I, p, H, q] := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hcomp := hvpq.comp_embedding σ.toEmbedding
    have heq : (![I, H, p, q] ∘ σ.toEmbedding) = ![I, p, H, q] := by
      ext i j; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    rwa [heq] at hcomp
  rw [hset_eq]
  have h_aff := affineIndependent_edge_split hv_perm hs0 hs1
  refine simplex_split_edge hv_perm hs0 hs1 ?_ ?_
  · have hsL : ({I, p, H, Q} : Set E3) = {I, H, Q, p} := by ext x; simp; tauto
    rw [hsL]
    refine hasOrthDissection_of_orth_tuple I H Q p hIH_ne hQH_ne hpQ_ne ?_ ?_ ?_
    · rw [hQH, inner_smul_right, h2, mul_zero]
    · have hsub : p - Q = (p - H) - s • (q - H) := by rw [← hQH]; abel
      rw [hsub, inner_sub_right, inner_smul_right, h1, h2, mul_zero, sub_zero]
    · rw [hQH, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hpQ_orth_qH, mul_zero]
  · have hsR : ({I, p, Q, q} : Set E3) = {p, Q, I, q} := by ext x; simp; tauto
    have hvR : AffineIndependent ℝ ![p, Q, I, q] := by
      let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
      have hcomp := h_aff.2.comp_embedding σ.toEmbedding
      have heq : (![I, p, Q, q] ∘ σ.toEmbedding) = ![p, Q, I, q] := by
        ext i j; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
      rwa [heq] at hcomp
    rw [hsR]
    have hIq_ne : q - I ≠ 0 := sub_ne_zero.mpr (fun h => by
      have := hvR.injective (show (![p, Q, I, q] : Fin 4 → E3) 3 = ![p, Q, I, q] 2 from h)
      simp at this)
    have hIq_pos : 0 < ‖q - I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hIq_ne)
    let t : ℝ := inner ℝ (Q - I) (q - I) / ‖q - I‖ ^ 2
    have hQ_I : Q - I = (H - I) + s • (q - H) := by rw [← hQH]; abel
    have hq_I : q - I = (H - I) + (q - H) := by abel
    have hnum_t : inner ℝ (Q - I) (q - I) = ‖H - I‖ ^ 2 + s * ‖q - H‖ ^ 2 := by
      rw [hQ_I, hq_I, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left]
      simp only [RCLike.conj_to_real]
      have h2' : inner ℝ (q - H) (H - I) = 0 := by rw [real_inner_comm]; exact h2
      rw [h2, h2', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hden_t : ‖q - I‖ ^ 2 = ‖H - I‖ ^ 2 + ‖q - H‖ ^ 2 := by
      rw [hq_I, norm_add_sq_real, h2]; ring
    have ht0 : 0 < t := by
      dsimp [t]; rw [hnum_t, hden_t]
      exact div_pos (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hIH_ne)])
        (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hIH_ne)])
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one hIq_pos, hnum_t, hden_t]
      nlinarith
    let R : E3 := (1 - t) • I + t • q
    have hIR : I - R = (-t) • (q - I) := by dsimp [R]; module
    have hqR : q - R = (1 - t) • (q - I) := by dsimp [R]; module
    have hRQ_orth : inner ℝ (R - Q) (q - I) = 0 := by
      have hsub : R - Q = t • (q - I) - (Q - I) := by dsimp [R]; module
      rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      dsimp [t]
      rw [div_mul_cancel₀ _ hIq_pos.ne', sub_self]
    have hQp_ne : Q - p ≠ 0 := by
      intro h0; exact hpQ_ne (by rw [show p - Q = -(Q - p) by abel, h0, neg_zero])
    have hRQ_ne : R - Q ≠ 0 := by
      intro h0
      have hRQ_eq : R = Q := sub_eq_zero.mp h0
      have haff2 := affineIndependent_edge_split hvR ht0 ht1
      have h13 := haff2.1.injective (show (![p, Q, I, R] : Fin 4 → E3) 3 = ![p, Q, I, R] 1 from hRQ_eq)
      simp at h13
    have hIR_ne : I - R ≠ 0 := by rw [hIR]; exact smul_ne_zero (by linarith) hIq_ne
    have hqR_ne : q - R ≠ 0 := by rw [hqR]; exact smul_ne_zero (by linarith) hIq_ne
    have hQp_orth_HI : inner ℝ (Q - p) (H - I) = 0 := by
      have hsub : Q - p = s • (q - H) - (p - H) := by rw [← hQH]; abel
      have h1' : inner ℝ (p - H) (H - I) = 0 := by rw [real_inner_comm]; exact h1
      have h2' : inner ℝ (q - H) (H - I) = 0 := by rw [real_inner_comm]; exact h2
      rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1', h2', mul_zero, sub_self]
    have hQp_orth_qH : inner ℝ (Q - p) (q - H) = 0 := by
      rw [show Q - p = -(p - Q) by abel, inner_neg_left, hpQ_orth_qH, neg_zero]
    have hQp_orth_qI : inner ℝ (Q - p) (q - I) = 0 := by
      rw [hq_I, inner_add_right, hQp_orth_HI, hQp_orth_qH, add_zero]
    have hQp_orth_RQ : inner ℝ (Q - p) (R - Q) = 0 := by
      have hsub : R - Q = t • (q - I) - (H - I) - s • (q - H) := by
        have : R - Q = t • (q - I) - (Q - I) := by dsimp [R]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [this, hQ_I]; abel
      rw [hsub, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hQp_orth_qI, hQp_orth_HI, hQp_orth_qH]
      ring
    refine simplex_split_edge hvR ht0 ht1 ?_ ?_
    · have hs1 : ({p, Q, I, R} : Set E3) = {p, Q, R, I} := by ext x; simp; tauto
      rw [hs1]
      refine hasOrthDissection_of_orth_tuple p Q R I hQp_ne hRQ_ne hIR_ne hQp_orth_RQ ?_ ?_
      · rw [hIR, inner_smul_right, hQp_orth_qI, mul_zero]
      · rw [hIR, inner_smul_right, hRQ_orth, mul_zero]
    · refine hasOrthDissection_of_orth_tuple p Q R q hQp_ne hRQ_ne hqR_ne hQp_orth_RQ ?_ ?_
      · rw [hqR, inner_smul_right, hQp_orth_qI, mul_zero]
      · rw [hqR, inner_smul_right, hRQ_orth, mul_zero]

private lemma dissect_right_altitude_tet (I H a b : E3)
    (hv : AffineIndependent ℝ ![I, H, a, b])
    (hIH_a : inner ℝ (H - I) (a - H) = 0)
    (hIH_b : inner ℝ (H - I) (b - H) = 0) :
    HasOrthDissection (convexHull ℝ ({I, H, a, b} : Set E3)) := by
  have hIH_ne : H - I ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hv.injective (show (![I, H, a, b] : Fin 4 → E3) 1 = ![I, H, a, b] 0 from h)
    simp at this)
  have hab_ne : b - a ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hv.injective (show (![I, H, a, b] : Fin 4 → E3) 3 = ![I, H, a, b] 2 from h)
    simp at this)
  have hHa_ne : a - H ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hv.injective (show (![I, H, a, b] : Fin 4 → E3) 2 = ![I, H, a, b] 1 from h)
    simp at this)
  have hHb_ne : b - H ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hv.injective (show (![I, H, a, b] : Fin 4 → E3) 3 = ![I, H, a, b] 1 from h)
    simp at this)
  have hIH_ab : inner ℝ (H - I) (b - a) = 0 := by
    have hs : b - a = (b - H) - (a - H) := by abel
    rw [hs, inner_sub_right, hIH_b, hIH_a, sub_self]
  by_cases ha_obt : inner ℝ (H - a) (b - a) < 0
  · exact dissect_right_altitude_obtuse I H a b hv hIH_a hIH_b ha_obt
  · by_cases ha_eq : inner ℝ (H - a) (b - a) = 0
    · refine hasOrthDissection_of_orth_tuple I H a b hIH_ne hHa_ne hab_ne hIH_a hIH_ab ?_
      rw [show a - H = -(H - a) by abel, inner_neg_left, ha_eq, neg_zero]
    · have ha_pos : 0 < inner ℝ (H - a) (b - a) := lt_of_le_of_ne (le_of_not_gt ha_obt) (Ne.symm ha_eq)
      by_cases hb_obt : inner ℝ (H - b) (a - b) < 0
      · have hset_sw : ({I, H, a, b} : Set E3) = {I, H, b, a} := by ext x; simp; tauto
        have hv_sw : AffineIndependent ℝ ![I, H, b, a] := by
          let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
          have hcomp := hv.comp_embedding σ.toEmbedding
          have heq : (![I, H, a, b] ∘ σ.toEmbedding) = ![I, H, b, a] := by
            ext i j; fin_cases i <;> rfl
          rwa [heq] at hcomp
        rw [hset_sw]
        exact dissect_right_altitude_obtuse I H b a hv_sw hIH_b hIH_a hb_obt
      · by_cases hb_eq : inner ℝ (H - b) (a - b) = 0
        · -- Right angle at b: (I, H, b, a) is already an orthoscheme!
          have hset_sw : ({I, H, a, b} : Set E3) = {I, H, b, a} := by ext x; simp; tauto
          rw [hset_sw]
          have hba_ne : a - b ≠ 0 := by rw [show a - b = -(b - a) by abel]; exact neg_ne_zero.mpr hab_ne
          have hIH_ba : inner ℝ (H - I) (a - b) = 0 := by
            rw [show a - b = -(b - a) by abel, inner_neg_right, hIH_ab, neg_zero]
          refine hasOrthDissection_of_orth_tuple I H b a hIH_ne hHb_ne hba_ne hIH_b hIH_ba ?_
          rw [show b - H = -(H - b) by abel, inner_neg_left, hb_eq, neg_zero]
        · -- Both angles acute! Drop foot M ∈ (a, b) of H onto line ab -> 2 orthoschemes!
          have hb_pos : 0 < inner ℝ (H - b) (a - b) := lt_of_le_of_ne (le_of_not_gt hb_obt) (Ne.symm hb_eq)
          have hab_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab_ne)
          let t : ℝ := inner ℝ (H - a) (b - a) / ‖b - a‖ ^ 2
          have ht0 : 0 < t := div_pos ha_pos hab_pos
          have hsum_ab : inner ℝ (H - a) (b - a) + inner ℝ (H - b) (a - b) = ‖b - a‖ ^ 2 := by
            rw [show a - b = -(b - a) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
              show (H - a) - (H - b) = b - a by abel, real_inner_self_eq_norm_sq]
          have ht1 : t < 1 := (div_lt_one hab_pos).mpr (by linarith)
          let M : E3 := (1 - t) • a + t • b
          have haM : a - M = (-t) • (b - a) := by dsimp [M]; module
          have hbM : b - M = (1 - t) • (b - a) := by dsimp [M]; module
          have hMH_orth : inner ℝ (M - H) (b - a) = 0 := by
            have hsub : M - H = t • (b - a) - (H - a) := by dsimp [M]; module
            rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
            dsimp [t]
            rw [div_mul_cancel₀ _ hab_pos.ne', sub_self]
          have hIH_MH : inner ℝ (H - I) (M - H) = 0 := by
            have hsub : M - H = (1 - t) • (a - H) + t • (b - H) := by
              dsimp [M]; rw [smul_sub, smul_sub]
              calc (1 - t) • a + t • b - H = (1 - t) • a + t • b - ((1 - t) + t) • H := by ring_nf; simp
                _ = (1 - t) • a - (1 - t) • H + (t • b - t • H) := by rw [add_smul]; abel
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hIH_a, hIH_b]
            ring
          have haff_M := affineIndependent_edge_split hv ht0 ht1
          have hMH_ne : M - H ≠ 0 := sub_ne_zero.mpr (fun h => by
            have := haff_M.1.injective (show (![I, H, a, M] : Fin 4 → E3) 3 = ![I, H, a, M] 1 from h)
            simp at this)
          have haM_ne : a - M ≠ 0 := by rw [haM]; exact smul_ne_zero (by linarith) hab_ne
          have hbM_ne : b - M ≠ 0 := by rw [hbM]; exact smul_ne_zero (by linarith) hab_ne
          refine simplex_split_edge hv ht0 ht1 ?_ ?_
          · have hs1 : ({I, H, a, M} : Set E3) = {I, H, M, a} := by ext x; simp; tauto
            rw [hs1]
            refine hasOrthDissection_of_orth_tuple I H M a hIH_ne hMH_ne haM_ne hIH_MH ?_ ?_
            · rw [haM, inner_smul_right, hIH_ab, mul_zero]
            · rw [haM, inner_smul_right, hMH_orth, mul_zero]
          · refine hasOrthDissection_of_orth_tuple I H M b hIH_ne hMH_ne hbM_ne hIH_MH ?_ ?_
            · rw [hbM, inner_smul_right, hIH_ab, mul_zero]
            · rw [hbM, inner_smul_right, hMH_orth, mul_zero]

/-! ### Step 2: Splitting a Cone `conv(I, a, b, c)` at an Interior Base Point `H` -/

private lemma affineIndependent_face_cone {I a b c : E3}
    (hv : AffineIndependent ℝ ![I, a, b, c])
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) (hsum : μ₁ + μ₂ + μ₃ = 1) :
    let H := μ₁ • a + μ₂ • b + μ₃ • c
    AffineIndependent ℝ ![I, H, a, b] ∧
    AffineIndependent ℝ ![I, H, b, c] ∧
    AffineIndependent ℝ ![I, H, c, a] := by
  intro H
  have hgen : ∀ (p q r : E3) (α β γ : ℝ),
      AffineIndependent ℝ ![I, p, q, r] → 0 < γ → α + β + γ = 1 →
      AffineIndependent ℝ ![I, α • p + β • q + γ • r, p, q] := by
    intro p q r α β γ hvp hγ hαβγ
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)] at hvp ⊢
    rw [Fintype.linearIndependent_iff] at hvp ⊢
    intro g hg i
    have hsub : (α • p + β • q + γ • r) - I = α • (p - I) + β • (q - I) + γ • (r - I) := by
      simp_rw [smul_sub]
      calc α • p + β • q + γ • r - I = α • p + β • q + γ • r - (α + β + γ) • I := by rw [hαβγ, one_smul]
        _ = _ := by rw [add_smul, add_smul]; abel
    have hsum3 : ∀ f : {j : Fin 4 // j ≠ 0} → E3,
        ∑ j : {j : Fin 4 // j ≠ 0}, f j =
          f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
      intro f
      have hu : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    let g' : {j : Fin 4 // j ≠ 0} → ℝ := fun j =>
      if j.1 = 1 then α * g ⟨1, by decide⟩ + g ⟨2, by decide⟩
      else if j.1 = 2 then β * g ⟨1, by decide⟩ + g ⟨3, by decide⟩
      else γ * g ⟨1, by decide⟩
    have hg' : ∑ j : {j : Fin 4 // j ≠ 0}, g' j • ((![I, p, q, r] : Fin 4 → E3) j.1 -ᵥ I) = 0 := by
      rw [hsum3] at hg ⊢
      simp only [g', vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg ⊢
      simp only [show (2 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      rw [← hg, hsub]
      module
    have hz := hvp g' hg'
    have hz3 := hz ⟨3, by decide⟩
    have hz2 := hz ⟨2, by decide⟩
    have hz1 := hz ⟨1, by decide⟩
    simp only [g', show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte] at hz1 hz2 hz3
    have h1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hz3).resolve_left hγ.ne'
    have h2 : g ⟨2, by decide⟩ = 0 := by rw [h1, mul_zero, zero_add] at hz1; exact hz1
    have h3 : g ⟨3, by decide⟩ = 0 := by rw [h1, mul_zero, zero_add] at hz2; exact hz2
    rcases i with ⟨idx, hidx⟩
    fin_cases idx
    · exact absurd rfl hidx
    · exact h1
    · exact h2
    · exact h3
  have hv2 : AffineIndependent ℝ ![I, b, c, a] := by
    let σ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
    have hcomp := hv.comp_embedding σ.toEmbedding
    have heq : (![I, a, b, c] ∘ σ.toEmbedding) = ![I, b, c, a] := by
      ext i j; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    rwa [heq] at hcomp
  have hv3 : AffineIndependent ℝ ![I, c, a, b] := by
    let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
    have hcomp := hv.comp_embedding σ.toEmbedding
    have heq : (![I, a, b, c] ∘ σ.toEmbedding) = ![I, c, a, b] := by
      ext i j; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    rwa [heq] at hcomp
  refine ⟨hgen a b c μ₁ μ₂ μ₃ hv hμ₃ hsum, ?_, ?_⟩
  · have hH : μ₂ • b + μ₃ • c + μ₁ • a = H := by dsimp [H]; abel
    rw [← hH]
    exact hgen b c a μ₂ μ₃ μ₁ hv2 hμ₁ (by linarith)
  · have hH : μ₃ • c + μ₁ • a + μ₂ • b = H := by dsimp [H]; abel
    rw [← hH]
    exact hgen c a b μ₃ μ₁ μ₂ hv3 hμ₂ (by linarith)

private lemma dissect_face_cone (I a b c : E3)
    (hv : AffineIndependent ℝ ![I, a, b, c])
    (H : E3) (μ₁ μ₂ μ₃ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hsum : μ₁ + μ₂ + μ₃ = 1) (hH : H = μ₁ • a + μ₂ • b + μ₃ • c)
    (hIH_a : inner ℝ (H - I) (a - H) = 0)
    (hIH_b : inner ℝ (H - I) (b - H) = 0)
    (hIH_c : inner ℝ (H - I) (c - H) = 0) :
    HasOrthDissection (convexHull ℝ ({I, a, b, c} : Set E3)) := by
  let v : Fin 4 → E3 := ![I, a, b, c]
  let S : Fin 3 → Set E3 := ![
    convexHull ℝ ({I, H, a, b} : Set E3),
    convexHull ℝ ({I, H, b, c} : Set E3),
    convexHull ℝ ({I, H, c, a} : Set E3)]
  have haff := affineIndependent_face_cone hv hμ₁ hμ₂ hμ₃ hsum
  rw [← hH] at haff
  have hU : (⋃ r : Fin 3, S r) = convexHull ℝ ({I, a, b, c} : Set E3) := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun r => ?_
      have hH_mem : H ∈ convexHull ℝ ({I, a, b, c} : Set E3) := by
        rw [hH]
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({I, a, b, c} : Set E3))
          (t := Finset.univ) (w := ![0, μ₁, μ₂, μ₃]) (z := ![I, a, b, c])
          (fun i _ => by fin_cases i <;> simp [hμ₁.le, hμ₂.le, hμ₃.le])
          (by rw [Fin.sum_univ_four]; simp; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem
        simpa [add_assoc] using hmem
      fin_cases r <;>
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact hH_mem
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
    · intro x hx
      rw [← range_fin4_eq, mem_convexHull_fin4_iff v hv] at hx
      set c₀ := baryCoord v 0 x
      set c₁ := baryCoord v 1 x
      set c₂ := baryCoord v 2 x
      set c₃ := baryCoord v 3 x
      have hc0 : 0 ≤ c₀ := hx 0
      have hcsum : c₀ + c₁ + c₂ + c₃ = 1 := by
        have := baryCoord_sum v hv x; rw [Fin.sum_univ_four] at this; linarith
      have hxeq : x = c₀ • I + c₁ • a + c₂ • b + c₃ • c := by
        have := eq_sum_baryCoord v hv x; rw [Fin.sum_univ_four] at this
        simpa [v, c₀, c₁, c₂, c₃, add_assoc] using this
      -- Pick minimum among c₁/μ₁, c₂/μ₂, c₃/μ₃
      have hmin : (c₃ / μ₃ ≤ c₁ / μ₁ ∧ c₃ / μ₃ ≤ c₂ / μ₂) ∨
          (c₁ / μ₁ ≤ c₂ / μ₂ ∧ c₁ / μ₁ ≤ c₃ / μ₃) ∨
          (c₂ / μ₂ ≤ c₃ / μ₃ ∧ c₂ / μ₂ ≤ c₁ / μ₁) := by
        by_cases h1 : c₃ / μ₃ ≤ c₁ / μ₁
        · by_cases h2 : c₃ / μ₃ ≤ c₂ / μ₂
          · left; exact ⟨h1, h2⟩
          · right; right; exact ⟨le_of_not_ge h2, le_trans (le_of_not_ge h2) h1⟩
        · by_cases h3 : c₁ / μ₁ ≤ c₂ / μ₂
          · right; left; exact ⟨h3, le_of_not_ge h1⟩
          · right; right; exact ⟨le_trans (le_of_not_ge h3) (le_of_not_ge h1), le_of_not_ge h3⟩
      rcases hmin with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        set t := c₃ / μ₃
        have ht0 : 0 ≤ t := div_nonneg (hx 3) hμ₃.le
        have hwa : 0 ≤ c₁ - t * μ₁ := by
          have : t * μ₁ ≤ c₁ := (le_div_iff₀ hμ₁).mp hm1; linarith
        have hwb : 0 ≤ c₂ - t * μ₂ := by
          have : t * μ₂ ≤ c₂ := (le_div_iff₀ hμ₂).mp hm2; linarith
        have hwt : c₀ + t + (c₁ - t * μ₁) + (c₂ - t * μ₂) = 1 := by
          have ht3 : t * μ₃ = c₃ := div_mul_cancel₀ c₃ hμ₃.ne'
          nlinarith
        have hdecomp : x = c₀ • I + t • H + (c₁ - t * μ₁) • a + (c₂ - t * μ₂) • b := by
          rw [hxeq, hH, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            div_mul_cancel₀ c₃ hμ₃.ne', sub_smul, sub_smul]
          abel
        rw [hdecomp]
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({I, H, a, b} : Set E3))
          (t := Finset.univ) (w := ![c₀, t, c₁ - t * μ₁, c₂ - t * μ₂]) (z := ![I, H, a, b])
          (fun i _ => by fin_cases i <;> simp [hc0, ht0, hwa, hwb])
          (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem; simpa [S, add_assoc] using hmem
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        set t := c₁ / μ₁
        have ht0 : 0 ≤ t := div_nonneg (hx 1) hμ₁.le
        have hwb : 0 ≤ c₂ - t * μ₂ := by
          have : t * μ₂ ≤ c₂ := (le_div_iff₀ hμ₂).mp hm1; linarith
        have hwc : 0 ≤ c₃ - t * μ₃ := by
          have : t * μ₃ ≤ c₃ := (le_div_iff₀ hμ₃).mp hm2; linarith
        have hwt : c₀ + t + (c₂ - t * μ₂) + (c₃ - t * μ₃) = 1 := by
          have ht1 : t * μ₁ = c₁ := div_mul_cancel₀ c₁ hμ₁.ne'
          nlinarith
        have hdecomp : x = c₀ • I + t • H + (c₂ - t * μ₂) • b + (c₃ - t * μ₃) • c := by
          rw [hxeq, hH, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            div_mul_cancel₀ c₁ hμ₁.ne', sub_smul, sub_smul]
          abel
        rw [hdecomp]
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({I, H, b, c} : Set E3))
          (t := Finset.univ) (w := ![c₀, t, c₂ - t * μ₂, c₃ - t * μ₃]) (z := ![I, H, b, c])
          (fun i _ => by fin_cases i <;> simp [hc0, ht0, hwb, hwc])
          (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem; simpa [S, add_assoc] using hmem
      · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
        set t := c₂ / μ₂
        have ht0 : 0 ≤ t := div_nonneg (hx 2) hμ₂.le
        have hwc : 0 ≤ c₃ - t * μ₃ := by
          have : t * μ₃ ≤ c₃ := (le_div_iff₀ hμ₃).mp hm1; linarith
        have hwa : 0 ≤ c₁ - t * μ₁ := by
          have : t * μ₁ ≤ c₁ := (le_div_iff₀ hμ₁).mp hm2; linarith
        have hwt : c₀ + t + (c₃ - t * μ₃) + (c₁ - t * μ₁) = 1 := by
          have ht2 : t * μ₂ = c₂ := div_mul_cancel₀ c₂ hμ₂.ne'
          nlinarith
        have hdecomp : x = c₀ • I + t • H + (c₃ - t * μ₃) • c + (c₁ - t * μ₁) • a := by
          rw [hxeq, hH, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            div_mul_cancel₀ c₂ hμ₂.ne', sub_smul, sub_smul]
          abel
        rw [hdecomp]
        have hmem := Convex.sum_mem (convex_convexHull ℝ ({I, H, c, a} : Set E3))
          (t := Finset.univ) (w := ![c₀, t, c₃ - t * μ₃, c₁ - t * μ₁]) (z := ![I, H, c, a])
          (fun i _ => by fin_cases i <;> simp [hc0, ht0, hwc, hwa])
          (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
          (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
        rw [Fin.sum_univ_four] at hmem; simpa [S, add_assoc] using hmem
  have hH_bary : baryCoord v 1 H = μ₁ ∧ baryCoord v 2 H = μ₂ ∧ baryCoord v 3 H = μ₃ := by
    have hHsum : H = ∑ j : Fin 4, (![0, μ₁, μ₂, μ₃] : Fin 4 → ℝ) j • v j := by
      rw [Fin.sum_univ_four]; simp [v, hH, add_assoc]
    have h1 : ∑ j : Fin 4, (![0, μ₁, μ₂, μ₃] : Fin 4 → ℝ) j = 1 := by
      rw [Fin.sum_univ_four]; simp; linarith
    rw [hHsum]
    exact ⟨by simpa using baryCoord_comb v hv _ h1 1,
      by simpa using baryCoord_comb v hv _ h1 2,
      by simpa using baryCoord_comb v hv _ h1 3⟩
  have hsep : ∀ (i₁ i₂ : Fin 4) (w₁ w₂ : ℝ), i₁ ≠ 0 → i₂ ≠ 0 → i₁ ≠ i₂ →
      0 < w₁ → 0 < w₂ → baryCoord v i₁ H = w₁ → baryCoord v i₂ H = w₂ →
      ∀ (P₁ P₂ : Set E3),
        (∀ x ∈ P₁, w₂ * baryCoord v i₁ x - w₁ * baryCoord v i₂ x ≥ 0) →
        (∀ x ∈ P₂, w₂ * baryCoord v i₁ x - w₁ * baryCoord v i₂ x ≤ 0) →
        Disjoint (interior (convexHull ℝ P₁)) (interior (convexHull ℝ P₂)) := by
    intro i₁ i₂ w₁ w₂ hi1 hi2 h12 hw1 hw2 _ _ P₁ P₂ hP1 hP2
    let u : E3 := w₂ • dualNormal v i₁ - w₁ • dualNormal v i₂
    have heval : ∀ x : E3, inner ℝ (x - I) u = w₂ * baryCoord v i₁ x - w₁ * baryCoord v i₂ x := by
      intro x
      dsimp [u]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      have h01 : i₁.succAbove 0 = 0 := by fin_cases i₁ <;> [exact absurd rfl hi1; rfl; rfl; rfl]
      have h02 : i₂.succAbove 0 = 0 := by fin_cases i₂ <;> [exact absurd rfl hi2; rfl; rfl; rfl]
      have e1 : inner ℝ (x - I) (dualNormal v i₁) = baryCoord v i₁ x := by
        unfold baryCoord; rw [h01]; rfl
      have e2 : inner ℝ (x - I) (dualNormal v i₂) = baryCoord v i₂ x := by
        unfold baryCoord; rw [h02]; rfl
      rw [e1, e2]
    have hu : u ≠ 0 := by
      intro h0
      have hv1 := heval (v i₁)
      rw [h0, inner_zero_right, baryCoord_v v hv, baryCoord_v v hv, if_pos rfl,
        if_neg h12] at hv1
      linarith
    refine disjoint_interiors_of_halfspace _ _ I u hu 0 ?_ ?_
    · refine convexHull_min (fun x hx => by show 0 ≤ inner ℝ (x - I) u; rw [heval]; exact hP1 x hx)
        (convex_halfspace_ge I u 0)
    · refine convexHull_min (fun x hx => by show inner ℝ (x - I) u ≤ 0; rw [heval]; exact hP2 x hx)
        (convex_halfspace_le I u 0)
  have hdisj01 : Disjoint (interior (S 0)) (interior (S 1)) := by
    refine hsep 1 3 μ₁ μ₃ (by decide) (by decide) (by decide) hμ₁ hμ₃ hH_bary.1 hH_bary.2.2
      {I, H, a, b} {I, H, b, c} ?_ ?_
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₃ * baryCoord v 1 (v 0) - μ₁ * baryCoord v 3 (v 0) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.1, hH_bary.2.2]; linarith
      · change μ₃ * baryCoord v 1 (v 1) - μ₁ * baryCoord v 3 (v 1) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
      · change μ₃ * baryCoord v 1 (v 2) - μ₁ * baryCoord v 3 (v 2) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₃ * baryCoord v 1 (v 0) - μ₁ * baryCoord v 3 (v 0) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.1, hH_bary.2.2]; linarith
      · change μ₃ * baryCoord v 1 (v 2) - μ₁ * baryCoord v 3 (v 2) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change μ₃ * baryCoord v 1 (v 3) - μ₁ * baryCoord v 3 (v 3) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
  have hdisj02 : Disjoint (interior (S 0)) (interior (S 2)) := by
    refine hsep 2 3 μ₂ μ₃ (by decide) (by decide) (by decide) hμ₂ hμ₃ hH_bary.2.1 hH_bary.2.2
      {I, H, a, b} {I, H, c, a} ?_ ?_
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₃ * baryCoord v 2 (v 0) - μ₂ * baryCoord v 3 (v 0) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.2.1, hH_bary.2.2]; linarith
      · change μ₃ * baryCoord v 2 (v 1) - μ₂ * baryCoord v 3 (v 1) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change μ₃ * baryCoord v 2 (v 2) - μ₂ * baryCoord v 3 (v 2) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₃ * baryCoord v 2 (v 0) - μ₂ * baryCoord v 3 (v 0) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.2.1, hH_bary.2.2]; linarith
      · change μ₃ * baryCoord v 2 (v 3) - μ₂ * baryCoord v 3 (v 3) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
      · change μ₃ * baryCoord v 2 (v 1) - μ₂ * baryCoord v 3 (v 1) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
  have hdisj12 : Disjoint (interior (S 1)) (interior (S 2)) := by
    refine hsep 2 1 μ₂ μ₁ (by decide) (by decide) (by decide) hμ₂ hμ₁ hH_bary.2.1 hH_bary.1
      {I, H, b, c} {I, H, c, a} ?_ ?_
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₁ * baryCoord v 2 (v 0) - μ₂ * baryCoord v 1 (v 0) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.2.1, hH_bary.1]; linarith
      · change μ₁ * baryCoord v 2 (v 2) - μ₂ * baryCoord v 1 (v 2) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
      · change μ₁ * baryCoord v 2 (v 3) - μ₂ * baryCoord v 1 (v 3) ≥ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change μ₁ * baryCoord v 2 (v 0) - μ₂ * baryCoord v 1 (v 0) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · rw [hH_bary.2.1, hH_bary.1]; linarith
      · change μ₁ * baryCoord v 2 (v 3) - μ₂ * baryCoord v 1 (v 3) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp
      · change μ₁ * baryCoord v 2 (v 1) - μ₂ * baryCoord v 1 (v 1) ≤ 0
        rw [baryCoord_v v hv, baryCoord_v v hv]; simp; linarith
  refine hasOrthDissection_of_union hU ?_ ?_
  · intro r₁ r₂ hr
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hr
    · exact hdisj01
    · exact hdisj02
    · exact hdisj01.symm
    · exact absurd rfl hr
    · exact hdisj12
    · exact hdisj02.symm
    · exact hdisj12.symm
    · exact absurd rfl hr
  · intro r
    fin_cases r
    · exact dissect_right_altitude_tet I H a b haff.1 hIH_a hIH_b
    · exact dissect_right_altitude_tet I H b c haff.2.1 hIH_b hIH_c
    · exact dissect_right_altitude_tet I H c a haff.2.2 hIH_c hIH_a

/-! ### Step 1: Incenter Decomposition of Any 3-Simplex in `ℝ³` -/

private lemma affineIndependent_incenter_cone (v : Fin 4 → E3) (hv : AffineIndependent ℝ v)
    (c : Fin 4 → ℝ) (hc : ∀ j, 0 < c j) (hcsum : ∑ j, c j = 1) (k : Fin 4) :
    let I := ∑ j : Fin 4, c j • v j
    AffineIndependent ℝ ![I, v (k.succAbove 0), v (k.succAbove 1), v (k.succAbove 2)] := by
  intro I
  let w : Fin 4 → E3 := ![I, v (k.succAbove 0), v (k.succAbove 1), v (k.succAbove 2)]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ w (1 : Fin 4)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum3 : ∀ f : {j : Fin 4 // j ≠ 1} → E3,
      ∑ j : {j : Fin 4 // j ≠ 1}, f j =
        f ⟨0, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset {j : Fin 4 // j ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  rw [hsum3] at hg
  simp only [w, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
  -- Apply inner product with dualNormal v k: only the I term survives!
  have h0k : inner ℝ (g ⟨0, by decide⟩ • (I - v (k.succAbove 0)) +
      g ⟨2, by decide⟩ • (v (k.succAbove 1) - v (k.succAbove 0)) +
      g ⟨3, by decide⟩ • (v (k.succAbove 2) - v (k.succAbove 0))) (dualNormal v k) = 0 := by
    rw [hg, inner_zero_left]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    inner_dualNormal_v v hv k (k.succAbove 1), inner_dualNormal_v v hv k (k.succAbove 2),
    if_neg (k.succAbove_ne 1), if_neg (k.succAbove_ne 2), mul_zero, mul_zero, add_zero, add_zero] at h0k
  have hIk : inner ℝ (I - v (k.succAbove 0)) (dualNormal v k) = c k :=
    baryCoord_comb v hv c hcsum k
  rw [hIk] at h0k
  have hg0 : g ⟨0, by decide⟩ = 0 := (mul_eq_zero.mp h0k).resolve_right (hc k).ne'
  rw [hg0, zero_smul, zero_add] at hg
  -- Now apply dualNormal v (k.succAbove 1) and dualNormal v (k.succAbove 2)
  have h12 : ∀ (m : Fin 3), m ≠ 0 →
      inner ℝ (v (k.succAbove m) - v (k.succAbove 0)) (dualNormal v (k.succAbove m)) = 1 := by
    intro m hm
    have hs : v (k.succAbove m) - v (k.succAbove 0) =
        (v (k.succAbove m) - v ((k.succAbove m).succAbove 0)) -
          (v (k.succAbove 0) - v ((k.succAbove m).succAbove 0)) := by abel
    rw [hs, inner_sub_left, inner_dualNormal_v v hv, inner_dualNormal_v v hv, if_pos rfl,
      if_neg (fun h => hm (k.succAbove_right_injective h).symm), sub_zero]
  have h12_off : ∀ (m₁ m₂ : Fin 3), m₁ ≠ 0 → m₂ ≠ 0 → m₁ ≠ m₂ →
      inner ℝ (v (k.succAbove m₁) - v (k.succAbove 0)) (dualNormal v (k.succAbove m₂)) = 0 := by
    intro m₁ m₂ _ hm2 hne
    have hs : v (k.succAbove m₁) - v (k.succAbove 0) =
        (v (k.succAbove m₁) - v ((k.succAbove m₂).succAbove 0)) -
          (v (k.succAbove 0) - v ((k.succAbove m₂).succAbove 0)) := by abel
    rw [hs, inner_sub_left, inner_dualNormal_v v hv, inner_dualNormal_v v hv,
      if_neg (fun h => hne (k.succAbove_right_injective h)),
      if_neg (fun h => hm2 (k.succAbove_right_injective h).symm), sub_zero]
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have h0 : inner ℝ (g ⟨2, by decide⟩ • (v (k.succAbove 1) - v (k.succAbove 0)) +
        g ⟨3, by decide⟩ • (v (k.succAbove 2) - v (k.succAbove 0))) (dualNormal v (k.succAbove 1)) = 0 := by
      rw [hg, inner_zero_left]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      h12 1 (by decide), h12_off 2 1 (by decide) (by decide) (by decide)] at h0
    linarith
  have hg3 : g ⟨3, by decide⟩ = 0 := by
    have h0 : inner ℝ (g ⟨2, by decide⟩ • (v (k.succAbove 1) - v (k.succAbove 0)) +
        g ⟨3, by decide⟩ • (v (k.succAbove 2) - v (k.succAbove 0))) (dualNormal v (k.succAbove 2)) = 0 := by
      rw [hg, inner_zero_left]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      h12_off 1 2 (by decide) (by decide) (by decide), h12 2 (by decide)] at h0
    linarith
  intro ⟨idx, hidx⟩
  fin_cases idx
  · exact hg0
  · exact absurd rfl hidx
  · exact hg2
  · exact hg3

private lemma hadwiger_d3 (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) :
    HasOrthDissection (convexHull ℝ (Set.range v)) := by
  let α : Fin 4 → ℝ := fun k => ‖dualNormal v k‖
  have hα : ∀ k, 0 < α k := fun k => norm_pos_iff.mpr (dualNormal_ne_zero v hv k)
  let A : ℝ := ∑ j : Fin 4, α j
  have hA : 0 < A := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  let r : ℝ := A⁻¹
  have hr : 0 < r := inv_pos.mpr hA
  let c : Fin 4 → ℝ := fun k => α k / A
  have hc : ∀ k, 0 < c k := fun k => div_pos (hα k) hA
  have hcsum : ∑ k : Fin 4, c k = 1 := by
    dsimp [c]; rw [← Finset.sum_div]; exact div_self hA.ne'
  let I : E3 := ∑ j : Fin 4, c j • v j
  let n : Fin 4 → E3 := fun k => (α k)⁻¹ • dualNormal v k
  have hn_norm : ∀ k, ‖n k‖ = 1 := fun k => by
    dsimp [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hα k)).le, inv_mul_cancel₀ (hα k).ne']
  have hn_inner_lt_one : ∀ k l : Fin 4, k ≠ l → inner ℝ (n k) (n l) < 1 := by
    intro k l hkl
    have hle : inner ℝ (n k) (n l) ≤ 1 := by
      calc inner ℝ (n k) (n l) ≤ |inner ℝ (n k) (n l)| := le_abs_self _
        _ ≤ ‖n k‖ * ‖n l‖ := abs_real_inner_le_norm (n k) (n l)
        _ = 1 := by rw [hn_norm k, hn_norm l, mul_one]
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hnsq : ‖n k - n l‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hn_norm k, hn_norm l, heq]; ring
    have hneq : n k = n l := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
    -- Pick a third vertex m ≠ k, m ≠ l
    have hex : ∃ m : Fin 4, m ≠ k ∧ m ≠ l := by
      have hcard : ({k, l} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        have h2 : ({k, l} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
        have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
        omega
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨m, hm.1, hm.2⟩
    rcases hex with ⟨m, hmk, hml⟩
    have hu_eq : dualNormal v k = (α k / α l) • dualNormal v l := by
      have h1 : (α k)⁻¹ • dualNormal v k = (α l)⁻¹ • dualNormal v l := hneq
      calc dualNormal v k = α k • ((α k)⁻¹ • dualNormal v k) := by
            rw [smul_smul, mul_inv_cancel₀ (hα k).ne', one_smul]
        _ = α k • ((α l)⁻¹ • dualNormal v l) := by rw [h1]
        _ = (α k / α l) • dualNormal v l := by rw [smul_smul, div_eq_mul_inv]
    have hval1 : inner ℝ (v k - v m) (dualNormal v k) = 1 := by
      have hs : v k - v m = (v k - v (k.succAbove 0)) - (v m - v (k.succAbove 0)) := by abel
      rw [hs, inner_sub_left, inner_dualNormal_v v hv k k, inner_dualNormal_v v hv k m,
        if_pos rfl, if_neg hmk, sub_zero]
    have hval2 : inner ℝ (v k - v m) (dualNormal v l) = 0 := by
      have hs : v k - v m = (v k - v (l.succAbove 0)) - (v m - v (l.succAbove 0)) := by abel
      rw [hs, inner_sub_left, inner_dualNormal_v v hv l k, inner_dualNormal_v v hv l m,
        if_neg hkl, if_neg hml, sub_zero]
    rw [hu_eq, inner_smul_right, hval2, mul_zero] at hval1
    linarith
  let P : Fin 4 → Set E3 := fun k =>
    convexHull ℝ ({I, v (k.succAbove 0), v (k.succAbove 1), v (k.succAbove 2)} : Set E3)
  have hU : (⋃ k : Fin 4, P k) = convexHull ℝ (Set.range v) := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun k => convexHull_min ?_ (convex_convexHull ℝ (Set.range v))
      have hImem : I ∈ convexHull ℝ (Set.range v) :=
        Convex.sum_mem (convex_convexHull ℝ (Set.range v)) (fun j _ => (hc j).le) hcsum
          (fun j _ => subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hImem
      · exact subset_convexHull ℝ _ ⟨k.succAbove 0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨k.succAbove 1, rfl⟩
      · exact subset_convexHull ℝ _ ⟨k.succAbove 2, rfl⟩
    · intro x hx
      rw [mem_convexHull_fin4_iff v hv] at hx
      -- Choose k minimizing baryCoord v k x / c k
      obtain ⟨k, _, hkmin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 4 => baryCoord v j x / c j)
        Finset.univ_nonempty
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      set t := baryCoord v k x / c k
      have ht0 : 0 ≤ t := div_nonneg (hx k) (hc k).le
      have hw_nn : ∀ m : Fin 3, 0 ≤ baryCoord v (k.succAbove m) x - t * c (k.succAbove m) := by
        intro m
        have hle := hkmin (k.succAbove m) (Finset.mem_univ _)
        have : t * c (k.succAbove m) ≤ baryCoord v (k.succAbove m) x :=
          (le_div_iff₀ (hc (k.succAbove m))).mp hle
        linarith
      have hsum_w : t + ∑ m : Fin 3, (baryCoord v (k.succAbove m) x - t * c (k.succAbove m)) = 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : baryCoord v k x + ∑ m : Fin 3, baryCoord v (k.succAbove m) x = 1 := by
          rw [← Fin.sum_univ_succAbove (fun j => baryCoord v j x) k]; exact baryCoord_sum v hv x
        have h2 : c k + ∑ m : Fin 3, c (k.succAbove m) = 1 := by
          rw [← Fin.sum_univ_succAbove c k]; exact hcsum
        have htk : t * c k = baryCoord v k x := div_mul_cancel₀ _ (hc k).ne'
        nlinarith
      have hdecomp : x = t • I + ∑ m : Fin 3, (baryCoord v (k.succAbove m) x - t * c (k.succAbove m)) • v (k.succAbove m) := by
        have hx1 := eq_sum_baryCoord v hv x
        rw [Fin.sum_univ_succAbove (fun j => baryCoord v j x • v j) k] at hx1
        have hI1 : I = c k • v k + ∑ m : Fin 3, c (k.succAbove m) • v (k.succAbove m) := by
          dsimp [I]; rw [Fin.sum_univ_succAbove (fun j => c j • v j) k]
        calc
          x = baryCoord v k x • v k + ∑ m : Fin 3, baryCoord v (k.succAbove m) x • v (k.succAbove m) := hx1
          _ = t • (c k • v k + ∑ m : Fin 3, c (k.succAbove m) • v (k.succAbove m)) +
                ∑ m : Fin 3, (baryCoord v (k.succAbove m) x - t * c (k.succAbove m)) • v (k.succAbove m) := by
              rw [smul_add, smul_smul, div_mul_cancel₀ _ (hc k).ne', Finset.smul_sum]
              simp_rw [smul_smul, sub_smul, Finset.sum_sub_distrib]
              abel
          _ = t • I + ∑ m : Fin 3, (baryCoord v (k.succAbove m) x - t * c (k.succAbove m)) • v (k.succAbove m) := by
              rw [← hI1]
      rw [hdecomp, Fin.sum_univ_three]
      have hmem := Convex.sum_mem (convex_convexHull ℝ ({I, v (k.succAbove 0), v (k.succAbove 1), v (k.succAbove 2)} : Set E3))
        (t := Finset.univ)
        (w := ![t, baryCoord v (k.succAbove 0) x - t * c (k.succAbove 0),
          baryCoord v (k.succAbove 1) x - t * c (k.succAbove 1),
          baryCoord v (k.succAbove 2) x - t * c (k.succAbove 2)])
        (z := ![I, v (k.succAbove 0), v (k.succAbove 1), v (k.succAbove 2)])
        (fun i _ => by fin_cases i <;> simp [ht0, hw_nn 0, hw_nn 1, hw_nn 2])
        (by rw [Fin.sum_univ_four]; rw [Fin.sum_univ_three] at hsum_w; simp; linarith)
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
      rw [Fin.sum_univ_four] at hmem
      simpa [P, add_assoc] using hmem
  have hdisj : ∀ k l : Fin 4, k ≠ l → Disjoint (interior (P k)) (interior (P l)) := by
    intro k l hkl
    let u : E3 := c k • dualNormal v l - c l • dualNormal v k
    have heval : ∀ x : E3, inner ℝ (x - I) u = c k * baryCoord v l x - c l * baryCoord v k x := by
      intro x
      dsimp [u]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      have h1 : inner ℝ (x - I) (dualNormal v l) = baryCoord v l x - c l := by
        have hs : x - I = (x - v (l.succAbove 0)) - (I - v (l.succAbove 0)) := by abel
        rw [hs, inner_sub_left]
        change baryCoord v l x - baryCoord v l I = baryCoord v l x - c l
        rw [baryCoord_comb v hv c hcsum l]
      have h2 : inner ℝ (x - I) (dualNormal v k) = baryCoord v k x - c k := by
        have hs : x - I = (x - v (k.succAbove 0)) - (I - v (k.succAbove 0)) := by abel
        rw [hs, inner_sub_left]
        change baryCoord v k x - baryCoord v k I = baryCoord v k x - c k
        rw [baryCoord_comb v hv c hcsum k]
      rw [h1, h2]; ring
    have hu : u ≠ 0 := by
      intro h0
      have hv1 := heval (v l)
      rw [h0, inner_zero_right, baryCoord_v v hv, baryCoord_v v hv, if_pos rfl,
        if_neg hkl.symm] at hv1
      linarith [hc k]
    refine disjoint_interiors_of_halfspace (P k) (P l) I u hu 0 ?_ ?_
    · refine convexHull_min ?_ (convex_halfspace_ge I u 0)
      intro x hx; show 0 ≤ inner ℝ (x - I) u; rw [heval]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [baryCoord_comb v hv c hcsum l, baryCoord_comb v hv c hcsum k]; linarith
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (k.succAbove_ne 0)]; split_ifs <;> linarith [hc k]
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (k.succAbove_ne 1)]; split_ifs <;> linarith [hc k]
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (k.succAbove_ne 2)]; split_ifs <;> linarith [hc k]
    · refine convexHull_min ?_ (convex_halfspace_le I u 0)
      intro x hx; show inner ℝ (x - I) u ≤ 0; rw [heval]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [baryCoord_comb v hv c hcsum l, baryCoord_comb v hv c hcsum k]; linarith
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (l.succAbove_ne 0)]; split_ifs <;> linarith [hc l]
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (l.succAbove_ne 1)]; split_ifs <;> linarith [hc l]
      · rw [baryCoord_v v hv, baryCoord_v v hv, if_neg (l.succAbove_ne 2)]; split_ifs <;> linarith [hc l]
  refine hasOrthDissection_of_union hU hdisj ?_
  intro k
  let H : E3 := I - r • n k
  have hHbary : ∀ j : Fin 4, baryCoord v j H = c j - r * α j * inner ℝ (n k) (n j) := by
    intro j
    unfold baryCoord
    have hs : H - v (j.succAbove 0) = (I - v (j.succAbove 0)) - r • n k := by dsimp [H]; abel
    rw [hs, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hIj : inner ℝ (I - v (j.succAbove 0)) (dualNormal v j) = c j :=
      baryCoord_comb v hv c hcsum j
    have huj : dualNormal v j = α j • n j := by
      dsimp [n]; rw [smul_smul, mul_inv_cancel₀ (hα j).ne', one_smul]
    rw [hIj, huj, inner_smul_right]; ring
  have hHk : baryCoord v k H = 0 := by
    rw [hHbary k, real_inner_self_eq_norm_sq, hn_norm k]
    dsimp [c, r]; field_simp [hA.ne']; ring
  have hHpos : ∀ m : Fin 3, 0 < baryCoord v (k.succAbove m) H := by
    intro m
    rw [hHbary (k.succAbove m)]
    have hlt := hn_inner_lt_one k (k.succAbove m) (k.succAbove_ne m).symm
    have hcr : c (k.succAbove m) = r * α (k.succAbove m) := by
      dsimp [c, r]; rw [div_eq_inv_mul]
    rw [hcr]
    nlinarith [mul_pos hr (hα (k.succAbove m))]
  have hHsum : baryCoord v (k.succAbove 0) H + baryCoord v (k.succAbove 1) H +
      baryCoord v (k.succAbove 2) H = 1 := by
    have h1 := baryCoord_sum v hv H
    rw [Fin.sum_univ_succAbove (fun j => baryCoord v j H) k, hHk, zero_add, Fin.sum_univ_three] at h1
    linarith
  have hHeq : H = baryCoord v (k.succAbove 0) H • v (k.succAbove 0) +
      baryCoord v (k.succAbove 1) H • v (k.succAbove 1) +
      baryCoord v (k.succAbove 2) H • v (k.succAbove 2) := by
    have h1 := eq_sum_baryCoord v hv H
    rw [Fin.sum_univ_succAbove (fun j => baryCoord v j H • v j) k, hHk, zero_smul, zero_add,
      Fin.sum_univ_three] at h1
    simpa [add_assoc] using h1
  have hIH_orth : ∀ m : Fin 3, inner ℝ (H - I) (v (k.succAbove m) - H) = 0 := by
    intro m
    have hHI : H - I = (-r) • n k := by dsimp [H]; rw [neg_smul]; abel
    rw [hHI, inner_smul_left, RCLike.conj_to_real]
    have h1 : inner ℝ (n k) (v (k.succAbove m) - H) =
        (α k)⁻¹ * (baryCoord v k (v (k.succAbove m)) - baryCoord v k H) := by
      dsimp [n]
      rw [inner_smul_left, RCLike.conj_to_real]
      congr 1
      unfold baryCoord
      rw [← inner_sub_left, real_inner_comm]
      congr 1; abel
    rw [h1, baryCoord_v v hv, if_neg (k.succAbove_ne m), hHk]
    ring
  exact dissect_face_cone I (v (k.succAbove 0)) (v (k.succAbove 1)) (v (k.succAbove 2))
    (affineIndependent_incenter_cone v hv c hc hcsum k)
    H (baryCoord v (k.succAbove 0) H) (baryCoord v (k.succAbove 1) H) (baryCoord v (k.succAbove 2) H)
    (hHpos 0) (hHpos 1) (hHpos 2) hHsum hHeq (hIH_orth 0) (hIH_orth 1) (hIH_orth 2)

end OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H2 := by
  intro v hv _ _
  exact OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2.hadwiger_d3 v hv
