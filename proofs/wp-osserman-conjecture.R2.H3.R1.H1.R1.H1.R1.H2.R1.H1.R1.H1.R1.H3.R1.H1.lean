import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-
Dimension 16, three tangent Jacobi eigenvalues, multiplicities 8, 4 and 3, and the eigenvalue of
multiplicity 8 lies strictly between the other two.

1. Shift by the middle eigenvalue. The operators T(u,u) get constant rank seven and an indefinite form.
   Fix X. In a frame of image and kernel of T(X,X) the kernel block of T(y,y) is b(y)^T G b(y), with b
   linear and G an indefinite diagonal form (`block`).
2. At generic y this gives T(y,y) = M G M^T with M rational, and the polar part r of M is skew (`global7`).
3. The cubic relation on ker T(X,X) shows: if a form w b(.) k vanishes in y, then k is isotropic, over each
   field (`relF`). So each such form has rank at least five, and rank nine if w is real.
4. If r has a pole along a prime q, its residue is nilpotent and skew over the function field of q = 0. The
   set of polynomials that vanish on its image is stable under rotations, so the rank is at most five at
   each complex isotropic vector (`poleRank`). The form G is indefinite, so there is a real isotropic
   vector. This contradicts step 3. So there is no pole and M is linear (`lin`).
5. The pencil |u|^2 G - M^T M / l has constant rank three and kernel dimension four, and (4 + 1) * 3 < 16. So
   the diagonal form splits (`peel7`, `factor7`) and each eigenprojection is quadratic in u.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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


end Glue
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K

lemma rank_proj {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) :
    (W.rank : ℝ) = W.trace := by
  have h : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
    intro i
    have a1 := h.mulVec_eigenvectorBasis i
    have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
        W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
    rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
    have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := h.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h0 j)
    have a4 := smul_left_injective ℝ a3 a2
    have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
    rcases mul_eq_zero.1 a5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  rw [h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h5 | h5 <;> simp [h5]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.Alg
open Matrix

lemma adj {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) (y : Fin n → ℝ) :
    M.mulVec x ⬝ᵥ y = x ⬝ᵥ M.transpose.mulVec y := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma skd {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u z : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec z = -(z ⬝ᵥ S.mulVec u) := by
  rw [dotProduct_comm, adj, hS, neg_mulVec, dotProduct_neg]

lemma skd0 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec u = 0 := by
  have := skd hS u u
  linarith

/-- Two skew matrices that vanish on a common subspace of codimension two are proportional. -/
lemma prop_of_codim_two {p : ℕ} {S ω : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S)
    (hω : ω.transpose = -ω) (W : Submodule ℝ (Fin p → ℝ)) (hW : p ≤ Module.finrank ℝ W + 2)
    (h1 : ∀ w ∈ W, S.mulVec w = 0) (h2 : ∀ w ∈ W, ω.mulVec w = 0) (h0 : ω ≠ 0) :
    ∃ s : ℝ, S = s • ω := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : Fin p → ℝ, x ⬝ᵥ ω.mulVec y ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (Matrix.ext fun i j => ?_)
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa using this
  have hyx : y ⬝ᵥ ω.mulVec x = -(x ⬝ᵥ ω.mulVec y) := skd hω y x
  let φ : (Fin p → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![(dotProductBilin ℝ ℝ x).comp ω.mulVecLin, (dotProductBilin ℝ ℝ y).comp ω.mulVecLin]
  have p0 : ∀ z, φ z 0 = x ⬝ᵥ ω.mulVec z := fun z => rfl
  have p1 : ∀ z, φ z 1 = y ⬝ᵥ ω.mulVec z := fun z => rfl
  have hφ : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨(r 1 / (y ⬝ᵥ ω.mulVec x)) • x +
      (r 0 / (x ⬝ᵥ ω.mulVec y)) • y, ?_⟩
    have hyx' : y ⬝ᵥ ω.mulVec x ≠ 0 := by rw [hyx]; exact neg_ne_zero.2 hxy
    ext i
    fin_cases i
    · show φ _ 0 = r 0
      rw [p0, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hxy]
    · show φ _ 1 = r 1
      rw [p1, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hyx']
  have hker : W = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le (fun w hw => ?_) ?_
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases i
      · show φ w 0 = 0
        rw [p0, h2 w hw, dotProduct_zero]
      · show φ w 1 = 0
        rw [p1, h2 w hw, dotProduct_zero]
    · have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
  have dec : ∀ z, ∃ w ∈ W, ∃ a b : ℝ, z = w + (a • x + b • y) := by
    intro z
    obtain ⟨d, hd⟩ : ∃ d, d = x ⬝ᵥ ω.mulVec y := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := hd ▸ hxy
    refine ⟨z - ((-(y ⬝ᵥ ω.mulVec z) / d) • x + ((x ⬝ᵥ ω.mulVec z) / d) • y), ?_, _, _,
      (sub_add_cancel _ _).symm⟩
    rw [hker, LinearMap.mem_ker]
    ext i
    fin_cases i
    · show φ _ 0 = 0
      rw [p0, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
    · show φ _ 1 = 0
      rw [p1, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, hyx, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
  have form : ∀ {R : Matrix (Fin p) (Fin p) ℝ}, R.transpose = -R → (∀ w ∈ W, R.mulVec w = 0) →
      ∀ w ∈ W, ∀ w' ∈ W, ∀ a b a' b' : ℝ, (w + (a • x + b • y)) ⬝ᵥ
        R.mulVec (w' + (a' • x + b' • y)) = (a * b' - b * a') * (x ⬝ᵥ R.mulVec y) := by
    intro R hR hRW w hw w' hw' a b a' b'
    have e1 : ∀ z, w ⬝ᵥ R.mulVec z = 0 := fun z => by
      rw [skd hR, hRW w hw, dotProduct_zero, neg_zero]
    simp only [mulVec_add, mulVec_smul, hRW w' hw', zero_add, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, e1, skd0 hR, skd hR y x, smul_eq_mul]
    ring
  refine ⟨(x ⬝ᵥ S.mulVec y) / (x ⬝ᵥ ω.mulVec y), Matrix.ext fun i j => ?_⟩
  obtain ⟨w, hw, a, b, h3⟩ := dec (Pi.single i 1)
  obtain ⟨w', hw', a', b', h4⟩ := dec (Pi.single j 1)
  have e1 := form hS h1 w hw w' hw' a b a' b'
  have e2 := form hω h2 w hw w' hw' a b a' b'
  rw [← h3, ← h4] at e1 e2
  have e3 : ∀ R : Matrix (Fin p) (Fin p) ℝ,
      (Pi.single i 1 : Fin p → ℝ) ⬝ᵥ R.mulVec (Pi.single j 1) = R i j := by
    intro R
    simp
  rw [e3] at e1 e2
  rw [Matrix.smul_apply, e1, e2, smul_eq_mul]
  field_simp

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
open Matrix
/-- Two matrices of small rank have a common kernel vector. -/
lemma common2 {n ν : ℕ} (hn : 2 * ν < n) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) : ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod B.mulVecLin.rangeRestrict
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) <
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg Prod.snd h)⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.diagonal :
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

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.OZ

section

open Matrix
section alg1
/-- Chain rule for a derivation. -/
lemma chain {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : σ → A) (p : MvPolynomial σ ℂ) :
    D (MvPolynomial.aeval f p) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s p) * D (f s) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algHom_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, MvPolynomial.pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb.symm]
      · simp
    · exact Finset.sum_congr rfl fun s _ => by ring

variable {κ : Type} [Field κ] [CharZero κ]

/-- Matrix of the map y ↦ f(w, y). -/
def Tm {κ : Type} [CommRing κ] (β : Fin 16 → Matrix (Fin 7) (Fin 9) κ) (w : Fin 7 → κ) : Matrix (Fin 16) (Fin 9) κ :=
  Matrix.of fun i j => (w ᵥ* β i) j

omit [CharZero κ] in
lemma rk_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) κ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Tm_rank (β : Fin 16 → Matrix (Fin 7) (Fin 9) κ)
    (iso : ∀ w : Fin 7 → κ, w ≠ 0 → ∀ k, Tm β w *ᵥ k = 0 → k ⬝ᵥ k = 0)
    (w : Fin 7 → κ) (hw : w ≠ 0) : 5 ≤ (Tm β w).rank := by
  have h1 := iso w hw
  generalize Tm β w = M at h1
  have h2 : ∀ k k', M *ᵥ k = 0 → M *ᵥ k' = 0 → k ⬝ᵥ k' = 0 := by
    intro k k' a a'
    have e := h1 (k + k') (by rw [mulVec_add, a, a', add_zero])
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h1 k a, h1 k' a', dotProduct_comm k' k, zero_add, add_zero, ← two_mul] at e
    exact (mul_eq_zero.1 e).resolve_left two_ne_zero
  have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at r
  have r' : Module.finrank κ (LinearMap.range M.mulVecLin) = M.rank := rfl
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank κ (LinearMap.ker M.mulVecLin) := ⟨_, rfl⟩
  let b := Module.finBasisOfFinrankEq κ (LinearMap.ker M.mulVecLin) hd.symm
  let P : Matrix (Fin 9) (Fin d) κ := Matrix.of fun i j => (b j : Fin 9 → κ) i
  have li : LinearIndependent κ P.col := b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have rP : P.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card li, Fintype.card_fin]
  have z : Pᵀ * P = 0 := by
    ext i j
    exact h2 _ _ (b i).2 (b j).2
  have := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
  rw [Matrix.rank_transpose, rP, Fintype.card_fin] at this
  omega

lemma skew_self {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (x : Fin 7 → κ) : x ⬝ᵥ (W *ᵥ x) = 0 := by
  have : x ⬝ᵥ (W *ᵥ x) = -(x ⬝ᵥ (W *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact self_eq_neg.1 this

lemma skew_sw {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (x y : Fin 7 → κ) : x ⬝ᵥ (W *ᵥ y) = -((W *ᵥ x) ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct]

/-- A nonzero skew matrix has rank at least two. -/
lemma skew_rank {W : Matrix (Fin 7) (Fin 7) κ} (h : Wᵀ = -W) (h0 : W ≠ 0) :
    2 ≤ Module.finrank κ (LinearMap.range W.mulVecLin) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, W a b ≠ 0 := by
    by_contra hh; push Not at hh; exact h0 (by ext i j; exact hh i j)
  have e : (Pi.single a 1 : Fin 7 → κ) ⬝ᵥ (W *ᵥ Pi.single b 1) = W a b := by simp
  have li : LinearIndependent κ ![(⟨W *ᵥ Pi.single a 1, ⟨_, rfl⟩⟩ : LinearMap.range W.mulVecLin), ⟨W *ᵥ Pi.single b 1, ⟨_, rfl⟩⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • (W *ᵥ Pi.single a 1) + t • (W *ᵥ Pi.single b 1) = 0 := congrArg Subtype.val hst
    have k1 := congrArg (fun x => (Pi.single a 1 : Fin 7 → κ) ⬝ᵥ x) hst'
    have k2 := congrArg (fun x => (Pi.single b 1 : Fin 7 → κ) ⬝ᵥ x) hst'
    simp only [dotProduct_add, dotProduct_smul, skew_self h, e, dotProduct_zero, smul_eq_mul, mul_zero, zero_add, add_zero] at k1 k2
    rw [skew_sw h, dotProduct_comm, e] at k2
    refine ⟨?_, ?_⟩
    · simpa [hab] using k2
    · simpa [hab] using k1
  simpa using li.fintype_card_le_finrank

/-- The dimension count at a generic point of a pole. -/
lemma core (β : Fin 16 → Matrix (Fin 7) (Fin 9) κ)
    (iso : ∀ w : Fin 7 → κ, w ≠ 0 → ∀ k, Tm β w *ᵥ k = 0 → k ⬝ᵥ k = 0)
    (W : Matrix (Fin 7) (Fin 7) κ) (hs : Wᵀ = -W) (h0 : W ≠ 0) (h2 : W * W = 0)
    (B : Matrix (Fin 7) (Fin 9) κ) (hB : W * B = 0)
    (φ : (Fin 16 → κ) →ₗ[κ] κ) (D : (Fin 16 → κ) →ₗ[κ] Matrix (Fin 7) (Fin 7) κ)
    (d1 : ∀ v, φ v = 0 → D v * B + W * (∑ i, v i • β i) = 0) (d2 : ∀ v, (D v)ᵀ = -D v)
    (d3 : ∀ v, φ v = 0 → D v * W + W * D v = 0)
    (c g : Fin 7 → κ) (g1 : ∀ v, φ v = 0 → g ⬝ᵥ (D v *ᵥ c) = 0) (g2 : ∀ e, g ⬝ᵥ (W *ᵥ e) = 0) :
    (Tm β (W *ᵥ c)).rank ≤ 5 ∧ ∀ X : Matrix (Fin 7) (Fin 7) κ, Xᵀ = -X → g ⬝ᵥ (X *ᵥ (W *ᵥ c)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = W *ᵥ c := ⟨_, rfl⟩
  rw [← hw]
  by_cases w0 : w = 0
  · rw [w0]
    refine ⟨?_, fun X _ => by simp⟩
    rw [show Tm β 0 = 0 by ext i j; simp [Tm], Matrix.rank_zero]; norm_num
  have r5 := Tm_rank β iso w w0
  -- the map (v, e) ↦ D v c + W e
  let ev : Matrix (Fin 7) (Fin 7) κ →ₗ[κ] (Fin 7 → κ) :=
    { toFun := fun M => M *ᵥ c, map_add' := fun _ _ => add_mulVec _ _ _, map_smul' := fun _ _ => smul_mulVec _ _ _ }
  let Ψ : (LinearMap.ker φ × (Fin 7 → κ)) →ₗ[κ] (Fin 7 → κ) :=
    ((ev ∘ₗ D) ∘ₗ (LinearMap.ker φ).subtype).coprod W.mulVecLin
  have hΨ : ∀ v e, Ψ (v, e) = D v.1 *ᵥ c + W *ᵥ e := fun v e => rfl
  -- the zero set of the transposed map
  have key : ∀ v, φ v = 0 → (∃ e, D v *ᵥ c + W *ᵥ e = 0) → (Tm β w)ᵀ *ᵥ v = 0 := by
    rintro v hv ⟨e, he⟩
    have a := congrArg (fun M => c ᵥ* M) (d1 v hv)
    simp only [vecMul_add, vecMul_zero, ← vecMul_vecMul] at a
    have b1 : c ᵥ* D v = W *ᵥ e := by
      rw [← mulVec_transpose, d2, neg_mulVec]; linear_combination (norm := module) -he
    have b2 : c ᵥ* W = -w := by rw [← mulVec_transpose, hs, neg_mulVec, hw]
    have b3 : (W *ᵥ e) ᵥ* B = 0 := by
      have : W *ᵥ e = -(e ᵥ* W) := by rw [← mulVec_transpose, hs, neg_mulVec, neg_neg]
      rw [this, neg_vecMul, vecMul_vecMul, hB, vecMul_zero, neg_zero]
    rw [b1, b2, b3, zero_add, neg_vecMul, neg_eq_zero] at a
    rw [← a]
    ext j
    simp only [mulVec, transpose_apply, Tm, of_apply, dotProduct, vecMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have zdim : Module.finrank κ (LinearMap.ker (Tm β w)ᵀ.mulVecLin) = 16 - (Tm β w).rank := by
    have := LinearMap.finrank_range_add_finrank_ker (Tm β w)ᵀ.mulVecLin
    rw [← Matrix.rank, Matrix.rank_transpose] at this
    simp at this; omega
  have tdim : 15 ≤ Module.finrank κ (LinearMap.ker φ) := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have h1 := (LinearMap.range φ).finrank_le
    simp at this h1; omega
  have wdim := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have wr := skew_rank hs h0
  have pdim := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod] at pdim
  have kdim : Module.finrank κ (LinearMap.ker Ψ) ≤ Module.finrank κ (LinearMap.ker (Tm β w)ᵀ.mulVecLin) +
      Module.finrank κ (LinearMap.ker W.mulVecLin) := by
    let f : LinearMap.ker Ψ →ₗ[κ] LinearMap.ker (Tm β w)ᵀ.mulVecLin :=
      LinearMap.codRestrict _ ((LinearMap.ker φ).subtype ∘ₗ LinearMap.fst κ _ _ ∘ₗ (LinearMap.ker Ψ).subtype)
        (fun x => key _ x.1.1.2 ⟨x.1.2, x.2⟩)
    have f1 := LinearMap.finrank_range_add_finrank_ker (V := LinearMap.ker Ψ) (V₂ := LinearMap.ker (Tm β w)ᵀ.mulVecLin) (K := κ) f
    have f2 := (LinearMap.range f).finrank_le
    let g' : LinearMap.ker f →ₗ[κ] LinearMap.ker W.mulVecLin :=
      LinearMap.codRestrict _ (LinearMap.snd κ _ _ ∘ₗ (LinearMap.ker Ψ).subtype ∘ₗ (LinearMap.ker f).subtype)
        (fun x => by
          have a : Ψ x.1.1 = 0 := x.1.2
          have b : (x.1.1.1 : Fin 16 → κ) = 0 := congrArg Subtype.val (show f x.1 = 0 from x.2)
          have : D x.1.1.1.1 *ᵥ c + W *ᵥ x.1.1.2 = 0 := a
          rw [b, map_zero, zero_mulVec, zero_add] at this
          exact this)
    have g3 : Function.Injective g' := by
      intro x y hxy
      have b : (x.1.1.1 : Fin 16 → κ) = 0 := congrArg Subtype.val (show f x.1 = 0 from x.2)
      have b' : (y.1.1.1 : Fin 16 → κ) = 0 := congrArg Subtype.val (show f y.1 = 0 from y.2)
      have c' : x.1.1.2 = y.1.1.2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (b.trans b'.symm)) c'))
    have := LinearMap.finrank_le_finrank_of_injective g3
    omega
  -- the target hyperplane
  let ω : (Fin 7 → κ) →ₗ[κ] κ := dotProductBilin κ κ w
  have hω : ∀ x, ω x = w ⬝ᵥ x := fun x => rfl
  have odim : Module.finrank κ (LinearMap.ker ω) ≤ 6 := by
    have o1 := LinearMap.finrank_range_add_finrank_ker ω
    have : LinearMap.range ω ≠ ⊥ := by
      intro h
      apply w0
      ext s
      have : ω (Pi.single s 1) = 0 := by
        have : ω (Pi.single s 1) ∈ LinearMap.range ω := ⟨_, rfl⟩
        rw [h] at this; simpa using this
      simpa [hω] using this
    have o2 := Submodule.one_le_finrank_iff.2 this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at o1; omega
  have ww : ∀ e, w ⬝ᵥ (W *ᵥ e) = 0 := by
    intro e
    rw [skew_sw hs, hw, mulVec_mulVec, h2]; simp
  have le : LinearMap.range Ψ ≤ LinearMap.ker ω := by
    rintro _ ⟨⟨v, e⟩, rfl⟩
    rw [LinearMap.mem_ker, hω, hΨ, dotProduct_add, ww, add_zero, hw]
    have t : (D v.1 * W)ᵀ = -(D v.1 * W) := by
      rw [transpose_mul, hs, d2]; simp only [neg_mul, mul_neg, neg_neg]
      exact eq_neg_of_add_eq_zero_right (d3 v.1 v.2)
    rw [dotProduct_comm]
    have : (D v.1 *ᵥ c) ⬝ᵥ (W *ᵥ c) = -(c ⬝ᵥ ((D v.1 * W) *ᵥ c)) := by
      rw [← mulVec_mulVec, skew_sw (d2 v.1), neg_neg]
    rw [this, skew_self t, neg_zero]
  have hle := Submodule.finrank_mono le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at *
  refine ⟨by omega, fun X hX => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have : X *ᵥ w ∈ LinearMap.range Ψ := by
    rw [eq, LinearMap.mem_ker, hω, skew_self hX]
  obtain ⟨⟨v, e⟩, hve⟩ := this
  rw [← hve, hΨ, dotProduct_add, g1 _ v.2, g2, add_zero]
end alg1
end

section

open Matrix
section alg2
abbrev Sr := MvPolynomial (Fin 16) ℂ

/-- Either the rational factor is a polynomial matrix, or it has a pole along a prime. -/
lemma pole (B A : Matrix (Fin 7) (Fin 9) Sr) (X S : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (hd : d ≠ 0) :
    ∀ W : Matrix (Fin 7) (Fin 7) Sr, W * B = d • A → Wᵀ = -W → W * W = d • (d • X + (W * S - S * W)) →
    (∃ r : Matrix (Fin 7) (Fin 7) Sr, r * B = A) ∨
    ∃ (q d' : Sr) (W Y : Matrix (Fin 7) (Fin 7) Sr), Prime q ∧ W * B = (q * d') • A ∧ Wᵀ = -W ∧
      W * W = q • Y ∧ ∃ i j, ¬ q ∣ W i j := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hd
  | h₂ d hu =>
    intro W h1 h2 h3
    obtain ⟨u, rfl⟩ := hu
    left
    refine ⟨(↑u⁻¹ : Sr) • W, ?_⟩
    rw [Matrix.smul_mul, h1, smul_smul, Units.inv_mul, one_smul]
  | h₃ d q hd0 hq ih =>
    intro W h1 h2 h3
    by_cases hW : ∀ i j, q ∣ W i j
    · choose W' hW' using hW
      have e : W = q • Matrix.of W' := by ext i j : 2; simp [hW' i j]
      have q0 := hq.ne_zero
      have can : ∀ {m n : ℕ} (M N : Matrix (Fin m) (Fin n) Sr), q • M = q • N → M = N := by
        intro m n M N h
        refine Matrix.ext fun i j => mul_left_cancel₀ q0 ?_
        have := congrFun (congrFun h i) j
        rwa [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
      refine ih hd0 (Matrix.of W') (can _ _ ?_) (can _ _ ?_) (can _ _ (can _ _ ?_))
      · rw [← Matrix.smul_mul, ← e, h1, smul_smul]
      · rw [← transpose_smul, ← e, h2, e, smul_neg]
      · have : q • q • (Matrix.of W' * Matrix.of W') = (q • Matrix.of W') * (q • Matrix.of W') := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
        rw [this, ← e, h3, e]
        simp only [Matrix.smul_mul, Matrix.mul_smul]
        module
    · right
      push Not at hW
      exact ⟨q, d, W, _, hq, h1, h2, by rw [h3, mul_smul], hW⟩

/-- A polynomial that vanishes with all rotation derivatives vanishes along nilpotent rotations. -/
lemma flow (J : Set (MvPolynomial (Fin 7) ℂ)) (w1 : Fin 7 → ℂ) (h1 : ∀ p ∈ J, MvPolynomial.eval w1 p = 0)
    (X : Matrix (Fin 7) (Fin 7) ℂ) (hX : X *ᵥ (X *ᵥ (X *ᵥ w1)) = 0)
    (hJ : ∀ p ∈ J, (∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p) ∈ J)
    (chain : ∀ (f : Fin 7 → Polynomial ℂ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.derivative (MvPolynomial.aeval f p) =
      ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s p) * Polynomial.derivative (f s)) :
    ∀ p ∈ J, MvPolynomial.eval (w1 + X *ᵥ w1 + (1 / 2 : ℂ) • (X *ᵥ (X *ᵥ w1))) p = 0 := by
  obtain ⟨w2, e2⟩ : ∃ w2, w2 = X *ᵥ w1 := ⟨_, rfl⟩
  obtain ⟨w3, e3⟩ : ∃ w3, w3 = X *ᵥ w2 := ⟨_, rfl⟩
  rw [← e2, ← e3] at hX ⊢
  let f : Fin 7 → Polynomial ℂ := fun s => Polynomial.C (w1 s) + Polynomial.C (w2 s) * Polynomial.X +
    Polynomial.C (1 / 2 * w3 s) * (Polynomial.X * Polynomial.X)
  have ev : ∀ (t : ℂ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.eval t (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s => Polynomial.eval t (f s)) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom, ← MvPolynomial.coe_aeval_eq_eval]
    have := MvPolynomial.map_aeval f (Polynomial.evalRingHom t) p
    rw [this]
    simp only [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    ext x; simp
  have df : ∀ s, Polynomial.derivative (f s) = ∑ t, Polynomial.C (X s t) * f t := by
    intro s
    have a1 : (∑ t, X s t * w1 t) = w2 s := by rw [e2]; rfl
    have a2 : (∑ t, X s t * w2 t) = w3 s := by rw [e3]; rfl
    have a3 : (∑ t, X s t * w3 t) = 0 := congrFun hX s
    have : ∑ t, Polynomial.C (X s t) * f t = Polynomial.C (∑ t, X s t * w1 t) + Polynomial.C (∑ t, X s t * w2 t) * Polynomial.X +
        Polynomial.C (1 / 2 * ∑ t, X s t * w3 t) * (Polynomial.X * Polynomial.X) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, f]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, a1, a2, a3]
    simp only [f, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
    simp only [zero_mul, zero_add, mul_one, one_mul, mul_zero, map_zero, add_zero]
    rw [← two_mul, ← mul_assoc, mul_comm _ (2 : Polynomial ℂ), ← map_ofNat Polynomial.C 2, ← map_mul]
    congr 3; ring
  have step : ∀ p, Polynomial.derivative (MvPolynomial.aeval f p) =
      MvPolynomial.aeval f (∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p) := by
    intro p
    rw [chain, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [df, map_mul, map_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.algHom_C]; rfl
  have at0 : ∀ p ∈ J, Polynomial.eval 0 (MvPolynomial.aeval f p) = 0 := by
    intro p hp
    rw [ev]
    have : (fun s => Polynomial.eval 0 (f s)) = w1 := by ext s; simp [f]
    rw [this]; exact h1 p hp
  have it : ∀ n : ℕ, ∀ p ∈ J, Polynomial.eval 0 (Polynomial.derivative^[n] (MvPolynomial.aeval f p)) = 0 := by
    intro n
    induction n with
    | zero => exact at0
    | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply, step]
      exact ih _ (hJ p hp)
  intro p hp
  have z : MvPolynomial.aeval f p = 0 := by
    ext n
    have := it n p hp
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
    · simpa using h
  have := ev 1 p
  rw [z, Polynomial.eval_zero] at this
  rw [this]
  congr 2
  ext s
  simp [f]
end alg2
end

section

open Matrix
section alg3

/-- Kernel vectors of the forms T_w are isotropic, over every field that contains the complex numbers. -/
def Iso (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℂ) : Prop :=
  ∀ (κ : Type) [Field κ] [Algebra ℂ κ] (w : Fin 7 → κ), w ≠ 0 → ∀ k,
    Tm (fun i => (τ i).map (algebraMap ℂ κ)) w *ᵥ k = 0 → k ⬝ᵥ k = 0

noncomputable def Bh (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℂ) : Matrix (Fin 7) (Fin 9) Sr :=
  Matrix.of fun s j => ∑ i, MvPolynomial.C (τ i s j) * MvPolynomial.X i

/-- The vector W c. -/
noncomputable def fv (W : Matrix (Fin 7) (Fin 7) Sr) (c : Fin 7 → ℂ) : Fin 7 → Sr := W *ᵥ (fun t => MvPolynomial.C (c t))

noncomputable def JJ (q : Sr) (W : Matrix (Fin 7) (Fin 7) Sr) : Set (MvPolynomial (Fin 7) ℂ) :=
  {p | ∀ c : Fin 7 → ℂ, q ∣ MvPolynomial.aeval (fv W c) p}

variable {κ : Type} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Rotation derivatives. -/
noncomputable def rot (X : Matrix (Fin 7) (Fin 7) ℂ) (p : MvPolynomial (Fin 7) ℂ) : MvPolynomial (Fin 7) ℂ :=
  ∑ s, (∑ t, MvPolynomial.C (X s t) * MvPolynomial.X t) * MvPolynomial.pderiv s p

lemma map_dmul (φ : Sr →ₐ[ℂ] κ) (i : Fin 16) {l m n : ℕ} (M : Matrix (Fin l) (Fin m) Sr) (N : Matrix (Fin m) (Fin n) Sr) :
    (M * N).map (fun x => φ (MvPolynomial.pderiv i x)) =
      M.map (fun x => φ (MvPolynomial.pderiv i x)) * N.map φ + M.map φ * N.map (fun x => φ (MvPolynomial.pderiv i x)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1600000 in
lemma glob (φ : Sr →ₐ[ℂ] κ) (q : Sr) (hq : ∀ f, φ f = 0 ↔ q ∣ f) (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℂ) (hτ : Iso τ)
    (A : Matrix (Fin 7) (Fin 9) Sr) (Y W : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (h1 : W * Bh τ = (q * d) • A) (h2 : Wᵀ = -W)
    (h3 : W * W = q • Y) (h4 : ∃ i j, ¬ q ∣ W i j) :
    (∀ p ∈ JJ q W, ∀ X : Matrix (Fin 7) (Fin 7) ℂ, Xᵀ = -X → rot X p ∈ JJ q W) ∧
    ∀ c, (Tm (fun i => (τ i).map (algebraMap ℂ κ)) (φ ∘ fv W c)).rank ≤ 5 := by
  have φq : φ q = 0 := (hq q).2 dvd_rfl
  let β : Fin 16 → Matrix (Fin 7) (Fin 9) κ := fun i => (τ i).map (algebraMap ℂ κ)
  let δ : Fin 16 → Sr → κ := fun i x => φ (MvPolynomial.pderiv i x)
  have δq : ∀ i (a b : Sr), δ i (q * a * b) = δ i q * (φ a * φ b) := by
    intro i a b
    simp only [δ, Derivation.leibniz, map_add, smul_eq_mul, map_mul, φq]; ring
  let Φ : (Fin 16 → κ) →ₗ[κ] κ := dotProductBilin κ κ (fun i => δ i q)
  have hΦ : ∀ v, Φ v = ∑ i, δ i q * v i := fun v => rfl
  let D : (Fin 16 → κ) →ₗ[κ] Matrix (Fin 7) (Fin 7) κ :=
    { toFun := fun v => ∑ i, v i • W.map (δ i)
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hD : ∀ v, D v = ∑ i, v i • W.map (δ i) := fun v => rfl
  have iso := hτ κ
  have hWs : (W.map φ)ᵀ = -W.map φ := by
    have := congrArg (fun M => M.map φ) h2
    ext i j
    have := congrFun (congrFun this i) j
    simpa using this
  have hW0 : W.map φ ≠ 0 := by
    obtain ⟨i, j, hij⟩ := h4
    intro h
    exact hij ((hq _).1 (congrFun (congrFun h i) j))
  have hW2 : W.map φ * W.map φ = 0 := by
    rw [← Matrix.map_mul, h3]; ext i j; simp [φq]
  have hWB : W.map φ * (Bh τ).map φ = 0 := by
    rw [← Matrix.map_mul, h1]; ext i j; simp [φq]
  have hBδ : ∀ i, (Bh τ).map (δ i) = β i := by
    intro i
    ext s j
    simp only [Matrix.map_apply, δ, Bh, of_apply, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero,
      smul_eq_mul, map_mul, β]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, map_one, mul_one, mul_zero, add_zero]; exact φ.commutes _
    · intro b _ hb; simp [Pi.single_apply, hb.symm]
    · simp
  have d1 : ∀ v, Φ v = 0 → D v * (Bh τ).map φ + W.map φ * (∑ i, v i • β i) = 0 := by
    intro v hv
    have e : ∀ i, W.map (δ i) * (Bh τ).map φ + W.map φ * β i = (δ i q * φ d) • A.map φ := by
      intro i
      rw [← hBδ i, ← map_dmul φ i W (Bh τ), h1]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show φ (MvPolynomial.pderiv i (q * d * A a b)) = δ i (q * d * A a b) from rfl, δq]; ring
    rw [hD, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ i, v i • W.map (δ i) * (Bh τ).map φ + W.map φ * v i • β i = (δ i q * v i) • (φ d • A.map φ) := by
      intro i
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e, smul_smul, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_smul, ← hΦ, hv, zero_smul]
  have d2 : ∀ v, (D v)ᵀ = -D v := by
    intro v
    rw [hD, transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    have := congrFun (congrFun h2 a) b
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp only [transpose_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul, this, δ, map_neg, mul_neg]
  have d3 : ∀ v, Φ v = 0 → D v * W.map φ + W.map φ * D v = 0 := by
    intro v hv
    have e : ∀ i, W.map (δ i) * W.map φ + W.map φ * W.map (δ i) = δ i q • Y.map φ := by
      intro i
      rw [← map_dmul φ i W W, h3]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      have := δq i (Y a b) 1
      rw [mul_one, map_one, mul_one] at this
      exact this
    rw [hD, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ i, v i • W.map (δ i) * W.map φ + W.map φ * v i • W.map (δ i) = (δ i q * v i) • Y.map φ := by
      intro i
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_smul, ← hΦ, hv, zero_smul]
  have hfv : ∀ c, φ ∘ fv W c = W.map φ *ᵥ (fun t => algebraMap ℂ κ (c t)) := by
    intro c
    ext s
    simp only [Function.comp, fv, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    exact Finset.sum_congr rfl fun t _ => by congr 1; exact φ.commutes _
  have ae : ∀ (f : Fin 7 → Sr) (p : MvPolynomial (Fin 7) ℂ), φ (MvPolynomial.aeval f p) = MvPolynomial.aeval (φ ∘ f) p := by
    intro f p
    exact MvPolynomial.comp_aeval_apply (R := ℂ) (f := f) φ p
  have main : ∀ p ∈ JJ q W, ∀ c, (∀ v, Φ v = 0 → (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ
        (D v *ᵥ (fun t => algebraMap ℂ κ (c t))) = 0) ∧
      ∀ e, (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ (W.map φ *ᵥ e) = 0 := by
    intro p hp c
    constructor
    · intro v hv
      obtain ⟨h, hh⟩ := hp c
      have e : ∀ i, ∑ s, φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p)) *
          (W.map (δ i) *ᵥ (fun t => algebraMap ℂ κ (c t))) s = δ i q * φ h := by
        intro i
        have a := congrArg (δ i) hh
        rw [show q * h = q * h * 1 by ring, δq, map_one, mul_one] at a
        rw [← a]
        simp only [δ]
        rw [chain, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul]
        congr 1
        simp only [fv, mulVec, dotProduct, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, zero_add, smul_eq_mul, map_mul,
          Matrix.map_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [mul_zero, zero_add, map_mul, mul_comm]; congr 1; exact (φ.commutes _).symm
      rw [hD, sum_mulVec, dotProduct_sum]
      have : ∀ i, (fun s => φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p))) ⬝ᵥ
          ((v i • W.map (δ i)) *ᵥ (fun t => algebraMap ℂ κ (c t))) = φ h * (δ i q * v i) := by
        intro i
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, e]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, ← hΦ, hv, mul_zero]
    · -- polarization in the constant vector
      have es : ∀ t, ∑ s, φ (MvPolynomial.aeval (fv W c) (MvPolynomial.pderiv s p)) * W.map φ s t = 0 := by
        intro t
        let F : Fin 7 → Polynomial κ := fun s => Polynomial.C (φ (fv W c s)) + Polynomial.C (φ (W s t)) * Polynomial.X
        have evF : ∀ (z : κ) (p : MvPolynomial (Fin 7) ℂ), Polynomial.eval z (MvPolynomial.aeval F p) =
            MvPolynomial.aeval (fun s => Polynomial.eval z (F s)) p := by
          intro z p
          have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := F) ((Polynomial.aeval (R := κ) z).restrictScalars ℂ) p
          simpa [Polynomial.coe_aeval_eq_eval] using this
        have z0 : MvPolynomial.aeval F p = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
          refine Set.Infinite.mono (s := Set.range (algebraMap ℂ κ)) ?_ (Set.infinite_range_of_injective (algebraMap ℂ κ).injective)
          rintro _ ⟨z, rfl⟩
          show Polynomial.eval _ _ = 0
          rw [evF]
          have := (hq _).2 (hp (c + Pi.single t z))
          rw [ae] at this
          rw [← this]
          congr 2
          ext s
          simp only [F, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Function.comp]
          have : fv W (c + Pi.single t z) s = fv W c s + W s t * MvPolynomial.C z := by
            simp only [fv, mulVec, dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single t] <;> simp +contextual [Pi.single_apply]
          rw [this, map_add, map_mul]
          congr 2
          exact (φ.commutes _).symm
        have c1 := chain ((Polynomial.derivative' (R := κ)).restrictScalars ℂ) F p
        have c2 := congrArg (Polynomial.eval 0) c1
        rw [z0, map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at c2
        rw [c2]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.eval_mul, evF, ae]
        congr 1
        · congr 2; ext s; simp [F]
        · show _ = Polynomial.eval 0 (Polynomial.derivative (F s))
          simp [F]
      intro e
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrArg (· * e t) (es t)
      simp only [Finset.sum_mul, zero_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · intro p hp X hX c
    rw [← hq]
    obtain ⟨m1, m2⟩ := main p hp c
    have k := (core β iso (W.map φ) hWs hW0 hW2 _ hWB Φ D d1 d2 d3 _ _ m1 m2).2 (X.map (algebraMap ℂ κ)) (by
      ext i j
      have := congrFun (congrFun hX i) j
      simp only [transpose_apply, Matrix.neg_apply] at this
      simp [this])
    rw [← k, ← hfv, rot, map_sum, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul, mul_comm]
    congr 1
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, mulVec, dotProduct, Matrix.map_apply, Function.comp]
    exact Finset.sum_congr rfl fun t _ => by
      congr 1
      rw [MvPolynomial.algHom_C]; exact φ.commutes _
  · intro c
    rw [hfv]
    exact (core β iso (W.map φ) hWs hW0 hW2 _ hWB Φ D d1 d2 d3 _ 0 (by simp) (by simp)).1
end alg3
end

section

open Matrix
section alg4
open scoped ComplexOrder in
lemma posC (w : Fin 7 → ℂ) (hw : w ≠ 0) : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.1 h)
/-- An isotropic vector that is not orthogonal to two given ones. -/
lemma wstar {w0 w1 : Fin 7 → ℂ} (h0 : w0 ≠ 0) (h1 : w1 ≠ 0) (i0 : w0 ⬝ᵥ w0 = 0) (i1 : w1 ⬝ᵥ w1 = 0) :
    ∃ w : Fin 7 → ℂ, w ⬝ᵥ w = 0 ∧ w ⬝ᵥ w0 ≠ 0 ∧ w ⬝ᵥ w1 ≠ 0 := by
  have pos := posC
  have iso : ∀ w : Fin 7 → ℂ, w ⬝ᵥ w = 0 → star w ⬝ᵥ star w = 0 := fun w hw => by
    have := congrArg star hw
    simpa [dotProduct, mul_comm] using this
  by_cases b : w0 ⬝ᵥ w1 = 0
  · by_cases a : star w1 ⬝ᵥ w0 = 0
    · refine ⟨star w1 + star w0, ?_, ?_, ?_⟩
      · have : star w1 ⬝ᵥ star w0 = 0 := by
          have := congrArg star b
          simpa [dotProduct, mul_comm] using this
        rw [add_dotProduct, dotProduct_add, dotProduct_add, iso _ i0, iso _ i1, dotProduct_comm (star w0) (star w1), this]; simp
      · rw [add_dotProduct, a, zero_add]; exact pos _ h0
      · have : star w0 ⬝ᵥ w1 = 0 := by
          have := congrArg star a
          simpa [dotProduct, mul_comm] using this
        rw [add_dotProduct, this, add_zero]; exact pos _ h1
    · exact ⟨star w1, iso _ i1, a, pos _ h1⟩
  · let f : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (Matrix.of ![fun s => (w0 s).re, fun s => (w0 s).im, fun s => (w1 s).re, fun s => (w1 s).im]).mulVecLin
    have hf := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp)
    obtain ⟨e, he, e0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    have hz : f e = 0 := he
    have z0 := congrFun hz 0
    have z1 := congrFun hz 1
    have z2 := congrFun hz 2
    have z3 := congrFun hz 3
    simp only [f, mulVecLin_apply, mulVec, of_apply, dotProduct, Pi.zero_apply, cons_val_zero, cons_val_one, cons_val] at z0 z1 z2 z3
    obtain ⟨E, hE⟩ : ∃ E : Fin 7 → ℂ, E = fun s => (e s : ℂ) := ⟨_, rfl⟩
    have E0 : E ⬝ᵥ w0 = 0 := by
      apply Complex.ext <;> simp [dotProduct, hE] <;> simpa [mul_comm] using ‹_›
    have E1 : E ⬝ᵥ w1 = 0 := by
      apply Complex.ext <;> simp [dotProduct, hE] <;> simpa [mul_comm] using ‹_›
    have EE : E ⬝ᵥ E ≠ 0 := by
      intro h
      apply e0
      have : e ⬝ᵥ e = 0 := by
        have h' : ((e ⬝ᵥ e : ℝ) : ℂ) = 0 := by rw [← h, hE]; simp [dotProduct]
        exact_mod_cast h'
      exact dotProduct_self_eq_zero.1 this
    refine ⟨w0 + (-(E ⬝ᵥ E) / (2 * (w0 ⬝ᵥ w1))) • w1 + E, ?_, ?_, ?_⟩
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, i0, i1, E0, E1, dotProduct_comm w1 w0,
        dotProduct_comm w0 E, dotProduct_comm w1 E]
      field_simp; ring
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, i0, E0, dotProduct_comm w1 w0]
      field_simp; simpa using EE
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, i1, E1]
      simpa using b

/-- Two isotropic vectors with the same product with an isotropic vector are joined by a nilpotent rotation. -/
lemma nilrot {w0 w1 w : Fin 7 → ℂ} (i0 : w0 ⬝ᵥ w0 = 0) (i1 : w1 ⬝ᵥ w1 = 0) (iw : w ⬝ᵥ w = 0) {β : ℂ} (hβ : β ≠ 0)
    (h0 : w ⬝ᵥ w0 = β) (h1 : w ⬝ᵥ w1 = β) : ∃ X : Matrix (Fin 7) (Fin 7) ℂ, Xᵀ = -X ∧ X *ᵥ (X *ᵥ (X *ᵥ w1)) = 0 ∧
      w1 + X *ᵥ w1 + (1 / 2 : ℂ) • (X *ᵥ (X *ᵥ w1)) = w0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (w0 ⬝ᵥ w1) / β := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = w0 - w1 - μ • w := ⟨_, rfl⟩
  have zw : z ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, hz]; simp only [dotProduct_sub, dotProduct_smul, h0, h1, iw, smul_eq_mul]; ring
  have z1 : z ⬝ᵥ w1 = 0 := by
    rw [hz]; simp only [sub_dotProduct, smul_dotProduct, i1, h1, smul_eq_mul, hμ]; field_simp; ring
  have zz : z ⬝ᵥ z = -(2 * μ * β) := by
    conv_lhs => rw [hz]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, i1, i0, h1, h0, iw, smul_eq_mul, dotProduct_comm w0 w,
      dotProduct_comm w1 w, dotProduct_comm w1 w0]
    rw [show w0 ⬝ᵥ w1 = μ * β by rw [hμ]; field_simp]; ring
  let X : Matrix (Fin 7) (Fin 7) ℂ := β⁻¹ • (vecMulVec z w - vecMulVec w z)
  have hX : ∀ v, X *ᵥ v = β⁻¹ • ((w ⬝ᵥ v) • z - (z ⬝ᵥ v) • w) := by
    intro v
    simp only [X, smul_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have a1 : X *ᵥ w1 = z := by rw [hX, h1, z1, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have a2 : X *ᵥ z = (2 * μ) • w := by
    rw [hX, dotProduct_comm w z, zw, zz, zero_smul, zero_sub, ← neg_smul, smul_smul]; congr 1; field_simp
  have a3 : X *ᵥ w = 0 := by rw [hX, iw, zw]; simp
  refine ⟨X, ?_, ?_, ?_⟩
  · simp only [X, transpose_smul, transpose_sub, transpose_vecMulVec]
    rw [← smul_neg, neg_sub]
  · rw [a1, a2, mulVec_smul, a3, smul_zero]
  · rw [a1, a2, smul_smul, hz]
    module
end alg4
end

section

open Matrix
section alg5
lemma minor (N : Matrix (Fin 16) (Fin 9) ℂ) (h : 6 ≤ N.rank) :
    ∃ (L : Matrix (Fin 6) (Fin 16) ℂ) (Q : Matrix (Fin 9) (Fin 6) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 9) (Fin 6) ℂ := Matrix.of fun j i => r i j
  have hc : (N * Q).col = fun i => ((f i : LinearMap.range N.mulVecLin) : Fin 16 → ℂ) := by
    ext i a
    rw [← hr i]; rfl
  have li : LinearIndependent ℂ (N * Q).col := by
    rw [hc]
    exact hf.map' (LinearMap.range N.mulVecLin).subtype (Submodule.ker_subtype _)
  have inj : Function.Injective (N * Q).mulVecLin := Matrix.mulVec_injective_iff.2 li
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (N * Q).mulVecLin (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, Q, ?_⟩
  have : LinearMap.toMatrix' g * N * Q = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]; congr 1
    exact (LinearMap.toMatrix'_toLin' (N * Q)).symm
  rw [this, det_one]; exact one_ne_zero

/-- A pole forces small rank at every isotropic vector. -/
lemma poleRank (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℂ) (hτ : Iso τ) (q : Sr) (hq : Prime q)
    (A : Matrix (Fin 7) (Fin 9) Sr) (Y W : Matrix (Fin 7) (Fin 7) Sr) (d : Sr) (h1 : W * Bh τ = (q * d) • A) (h2 : Wᵀ = -W)
    (h3 : W * W = q • Y) (h4 : ∃ i j, ¬ q ∣ W i j) (w0 : Fin 7 → ℂ) (hw : w0 ≠ 0) (iw : w0 ⬝ᵥ w0 = 0) :
    (Tm τ w0).rank ≤ 5 := by
  by_contra hr
  obtain ⟨L, Q, hLQ⟩ := minor (Tm τ w0) (by omega)
  let I : Ideal Sr := Ideal.span {q}
  haveI : I.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  let κ := FractionRing (Sr ⧸ I)
  let φ : Sr →ₐ[ℂ] κ := (IsScalarTower.toAlgHom ℂ (Sr ⧸ I) κ).comp (Ideal.Quotient.mkₐ ℂ I)
  have hφ : ∀ f, φ f = 0 ↔ q ∣ f := by
    intro f
    show algebraMap (Sr ⧸ I) κ (Ideal.Quotient.mk I f) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (Sr ⧸ I) κ), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  obtain ⟨g1, g2⟩ := glob φ q hφ τ hτ A Y W d h1 h2 h3 h4
  let TP : Matrix (Fin 16) (Fin 9) (MvPolynomial (Fin 7) ℂ) := Matrix.of fun i j => ∑ s, MvPolynomial.X s * MvPolynomial.C (τ i s j)
  let p : MvPolynomial (Fin 7) ℂ := ((L.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 7) ℂ) : Matrix (Fin 6) (Fin 16) (MvPolynomial (Fin 7) ℂ)) * TP * (Q.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 7) ℂ) : Matrix (Fin 9) (Fin 6) (MvPolynomial (Fin 7) ℂ))).det
  have evp : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (f : Fin 7 → S), MvPolynomial.aeval f p =
      (L.map (algebraMap ℂ S) * Tm (fun i => (τ i).map (algebraMap ℂ S)) f * Q.map (algebraMap ℂ S)).det := by
    intro S _ _ f
    show MvPolynomial.aeval f (Matrix.det _) = _
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    congr 2
    · congr 1
      · ext i j; simp [MvPolynomial.algHom_C]
      · ext i j; simp [TP, Tm, vecMul, dotProduct, MvPolynomial.algHom_C]
    · ext i j; simp [MvPolynomial.algHom_C]
  have hp : p ∈ JJ q W := by
    intro c
    rw [← hφ, MvPolynomial.comp_aeval_apply (R := ℂ) (f := fv W c) φ p]
    change MvPolynomial.aeval (φ ∘ fv W c) p = 0
    rw [evp]
    by_contra hne
    have r6 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
    rw [Fintype.card_fin] at r6
    have := (Matrix.rank_mul_le_left (L.map (algebraMap ℂ κ) * Tm (fun i => (τ i).map (algebraMap ℂ κ)) (φ ∘ fv W c)) (Q.map (algebraMap ℂ κ))).trans
      (Matrix.rank_mul_le_right _ _)
    have := g2 c
    omega
  -- a point of the pole where W is not zero
  obtain ⟨a, b, hab⟩ := h4
  obtain ⟨ζ, z1, z2⟩ : ∃ ζ : Fin 16 → ℂ, MvPolynomial.eval ζ q = 0 ∧ MvPolynomial.eval ζ (W a b) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hab
    have : W a b ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact hh x (hx q (Ideal.mem_span_singleton_self q))
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.IsPrime.radical inferInstance, Ideal.mem_span_singleton] at this
    exact this
  have van : ∀ p ∈ JJ q W, ∀ c, MvPolynomial.eval ((W.map (MvPolynomial.eval ζ)) *ᵥ c) p = 0 := by
    intro p hp c
    obtain ⟨h, hh⟩ := hp c
    have e := congrArg (MvPolynomial.eval ζ) hh
    rw [map_mul, z1, zero_mul] at e
    rw [← e]
    have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := fv W c) (MvPolynomial.aeval ζ) p
    rw [show MvPolynomial.eval ζ (MvPolynomial.aeval (fv W c) p) = MvPolynomial.aeval ζ (MvPolynomial.aeval (fv W c) p) from rfl, this]
    show MvPolynomial.aeval _ p = _
    congr 2
    ext s
    simp [fv, mulVec, dotProduct]
  obtain ⟨V, hV⟩ : ∃ V, V = W.map (MvPolynomial.eval ζ) := ⟨_, rfl⟩
  rw [← hV] at van
  have V2 : V * V = 0 := by
    rw [hV, ← Matrix.map_mul, h3]; ext i j; simp [z1]
  have Vt : Vᵀ = -V := by
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp [hV, this]
  obtain ⟨w1, hw1⟩ : ∃ w1, w1 = V *ᵥ Pi.single b 1 := ⟨_, rfl⟩
  have w10 : w1 ≠ 0 := by
    intro h
    apply z2
    have := congrFun h a
    rw [hw1, hV] at this
    simpa using this
  have i1 : w1 ⬝ᵥ w1 = 0 := by
    rw [hw1, skew_sw Vt, mulVec_mulVec, V2]; simp
  obtain ⟨w, iw', wn0, wn1⟩ := wstar hw w10 iw i1
  obtain ⟨X, x1, x2, x3⟩ := nilrot (w0 := w0) (w1 := ((w ⬝ᵥ w0) / (w ⬝ᵥ w1)) • w1) (w := w) iw (by simp [smul_dotProduct, dotProduct_smul, i1]) iw' wn0 rfl
    (by rw [dotProduct_smul, smul_eq_mul]; field_simp)
  have fl := flow (JJ q W) (((w ⬝ᵥ w0) / (w ⬝ᵥ w1)) • w1) (fun p hp => by rw [hw1, ← mulVec_smul]; exact van p hp _) X x2
    (fun p hp => g1 p hp X x1) (fun f p => chain (Polynomial.derivative' (R := ℂ)) f p) p hp
  rw [x3] at fl
  apply hLQ
  have := evp w0
  rw [show MvPolynomial.aeval w0 p = MvPolynomial.eval w0 p from rfl, fl] at this
  rw [this]
  congr 2
end alg5
end

section

open Matrix
section alg6

abbrev Rr := MvPolynomial (Fin 16) ℝ

noncomputable def BR (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) : Matrix (Fin 7) (Fin 9) Rr :=
  Matrix.of fun s j => ∑ i, MvPolynomial.C (τ i s j) * MvPolynomial.X i
noncomputable def AR (α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) : Matrix (Fin 7) (Fin 9) Rr :=
  Matrix.of fun s j => ∑ i, ∑ k, MvPolynomial.C (α i k s j) * (MvPolynomial.X i * MvPolynomial.X k)
def bb (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (y : Fin 16 → ℝ) : Matrix (Fin 7) (Fin 9) ℝ :=
  Matrix.of fun s j => ∑ i, τ i s j * y i
def aa (α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (y : Fin 16 → ℝ) : Matrix (Fin 7) (Fin 9) ℝ :=
  Matrix.of fun s j => ∑ i, ∑ k, α i k s j * (y i * y k)

lemma evB (τ y) : (BR τ).map (MvPolynomial.eval y) = bb τ y := by
  ext s j; simp [BR, bb]
lemma evA (α y) : (AR α).map (MvPolynomial.eval y) = aa α y := by
  ext s j; simp [AR, aa]

/-- The form B(y) is onto for generic y. -/
lemma gen (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ)
    (hi : ∀ c : Fin 7 → ℝ, c ≠ 0 → ∀ k, Tm τ c *ᵥ k = 0 → k = 0) :
    (BR τ * (BR τ)ᵀ).det ≠ 0 := by
  intro h0
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have z : ∀ y, (fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y = 0 := by
    intro y
    have e : (bb τ y * (bb τ y)ᵀ) *ᵥ (fun s => MvPolynomial.eval y (w s)) = 0 := by
      ext s
      have := congrArg (MvPolynomial.eval y) (congrFun hw s)
      rw [← evB]
      simpa [mulVec, dotProduct, Matrix.mul_apply] using this
    have e2 : ((fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y) ⬝ᵥ ((fun s => MvPolynomial.eval y (w s)) ᵥ* bb τ y) = 0 := by
      rw [← mulVec_mulVec, mulVec_transpose] at e
      have := congrArg (fun x => (fun s => MvPolynomial.eval y (w s)) ⬝ᵥ x) e
      simpa [dotProduct_mulVec] using this
    exact dotProduct_self_eq_zero.1 e2
  have zp : ∀ j, ∑ s, w s * BR τ s j = 0 := by
    intro j
    apply MvPolynomial.funext
    intro y
    have := congrFun (z y) j
    rw [← evB] at this
    simpa [vecMul, dotProduct] using this
  obtain ⟨y0, s0, hy⟩ : ∃ y0 s0, MvPolynomial.eval y0 (w s0) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact w0 (funext fun s => MvPolynomial.funext fun y => by simpa using hh y s)
  obtain ⟨c, hc⟩ : ∃ c : Fin 7 → ℝ, c = fun s => MvPolynomial.eval y0 (w s) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := fun h => hy (by have := congrFun h s0; rw [hc] at this; exact this)
  have hf := LinearMap.ker_ne_bot_of_finrank_lt (f := (bb τ y0).mulVecLin) (by simp)
  obtain ⟨e, he, e0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have he' : bb τ y0 *ᵥ e = 0 := he
  have k : Tm τ c *ᵥ e = 0 := by
    ext i
    have a : ∀ j, ∑ s, (MvPolynomial.eval y0 (MvPolynomial.pderiv i (w s)) * bb τ y0 s j + c s * τ i s j) = 0 := by
      intro j
      have := congrArg (fun p => MvPolynomial.eval y0 (MvPolynomial.pderiv i p)) (zp j)
      simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_comm, ← evB, hc]
      congr 1
      · congr 1
        have : MvPolynomial.pderiv i (BR τ s j) = MvPolynomial.C (τ i s j) := by
          simp only [BR, of_apply, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_apply, hb.symm]
          · simp
        rw [this, MvPolynomial.eval_C]
      · rw [Matrix.map_apply, mul_comm]
    have b := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => congrArg (· * e j) (a j)
    simp only [Finset.sum_add_distrib, add_mul, zero_mul, Finset.sum_const_zero, Finset.sum_mul] at b
    have b1 : ∑ j, ∑ s, MvPolynomial.eval y0 (MvPolynomial.pderiv i (w s)) * bb τ y0 s j * e j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have := congrFun he' s
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
    rw [b1, zero_add] at b
    simpa [mulVec, dotProduct, Tm, vecMul, Finset.sum_mul] using b
  exact e0 (hi c c0 e k)

/-- A polynomial factor gives a linear factor. -/
lemma linr (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ)
    (r : Matrix (Fin 7) (Fin 7) Sr) (h : r * (BR τ).map (MvPolynomial.map (algebraMap ℝ ℂ)) = (AR α).map (MvPolynomial.map (algebraMap ℝ ℂ)))
    : ∃ ρ : Fin 16 → Matrix (Fin 7) (Fin 7) ℝ, ∀ y, (∑ i, y i • ρ i) * bb τ y = aa α y := by
  refine ⟨fun i => Matrix.of fun s t => (MvPolynomial.eval 0 (MvPolynomial.pderiv i (r s t))).re, fun y => ?_⟩
  · ext s j
    let f : Fin 16 → Polynomial ℂ := fun i => Polynomial.C (y i : ℂ) * Polynomial.X
    have a := congrArg (MvPolynomial.aeval f) (congrFun (congrFun h s) j)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply] at a
    have b : ∀ u, MvPolynomial.aeval f (MvPolynomial.map (algebraMap ℝ ℂ) (BR τ u j)) = Polynomial.C ((bb τ y u j : ℝ) : ℂ) * Polynomial.X := by
      intro u
      simp only [BR, bb, of_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C, f,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]; rfl
    have c : MvPolynomial.aeval f (MvPolynomial.map (algebraMap ℝ ℂ) (AR α s j)) = Polynomial.C ((aa α y s j : ℝ) : ℂ) * Polynomial.X * Polynomial.X := by
      simp only [AR, aa, of_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C, f,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show (algebraMap ℂ (Polynomial ℂ)) ((algebraMap ℝ ℂ) (α i k s j)) = Polynomial.C ((α i k s j : ℝ) : ℂ) from rfl]
      ring
    simp only [b, c] at a
    simp only [← mul_assoc, ← Finset.sum_mul] at a
    have a2 := mul_right_cancel₀ Polynomial.X_ne_zero a
    have a3 := congrArg (fun p => (Polynomial.eval 0 (Polynomial.derivative p)).re) a2
    simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Complex.re_sum, Complex.ofReal_re, Complex.re_mul_ofReal] at a3
    rw [← a3]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have c1 := chain (Polynomial.derivative' (R := ℂ)) f (r s u)
    have c2 := congrArg (fun p => (Polynomial.eval 0 p).re) c1
    simp only [Polynomial.derivative'_apply] at c2
    rw [c2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Polynomial.eval_finsetSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ev : Polynomial.eval 0 (MvPolynomial.aeval f (MvPolynomial.pderiv i (r s u))) = MvPolynomial.eval 0 (MvPolynomial.pderiv i (r s u)) := by
      have := MvPolynomial.comp_aeval_apply (R := ℂ) (f := f) (Polynomial.aeval (R := ℂ) (0 : ℂ)) (MvPolynomial.pderiv i (r s u))
      simp only [Polynomial.coe_aeval_eq_eval] at this
      rw [this]
      have z : (fun i => Polynomial.eval 0 (f i)) = 0 := by ext i; simp [f]
      rw [z]; rfl
    have dd : Polynomial.eval 0 (Polynomial.derivative (f i)) = (y i : ℂ) := by simp [f]
    rw [Polynomial.eval_mul, ev, dd, Complex.re_mul_ofReal, mul_comm]
end alg6
end

section

open Matrix
section alg7

/-- The matrix with entries sum_j tau_i s j k_j. -/
def Fk {κ : Type} [CommRing κ] (τ : Fin 16 → Matrix (Fin 7) (Fin 9) κ) (k : Fin 9 → κ) : Matrix (Fin 16) (Fin 7) κ :=
  Matrix.of fun i s => ∑ j, τ i s j * k j

/-- The quadratic relation of the Gram matrix on the kernel. -/
def Rel (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (e : Fin 7 → ℝ) (s p : ℝ) : Prop :=
  ∀ k : Fin 9 → ℝ, ((Fk τ k)ᵀ * Fk τ k * diagonal fun t => 1 / e t) * ((Fk τ k)ᵀ * Fk τ k * diagonal fun t => 1 / e t) =
    (s * (k ⬝ᵥ k)) • ((Fk τ k)ᵀ * Fk τ k * diagonal fun t => 1 / e t) - (p * (k ⬝ᵥ k) ^ 2) • 1

lemma relF {τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ} {e : Fin 7 → ℝ} {s p : ℝ} (h : Rel τ e s p) (he : ∀ t, e t ≠ 0) (hp : p ≠ 0)
    {κ : Type} [Field κ] (ι : ℝ →+* κ) (v : Fin 7 → κ) (hv : v ≠ 0) (k : Fin 9 → κ)
    (h0 : Fk (fun i => (τ i).map ι) k *ᵥ v = 0) : k ⬝ᵥ k = 0 := by
  let FR : Matrix (Fin 16) (Fin 7) (MvPolynomial (Fin 9) ℝ) := Matrix.of fun i s => ∑ j, MvPolynomial.C (τ i s j) * MvPolynomial.X j
  let GP : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 9) ℝ) := diagonal fun t => MvPolynomial.C (1 / e t)
  let nP : MvPolynomial (Fin 9) ℝ := ∑ j, MvPolynomial.X j * MvPolynomial.X j
  have mg : ∀ {S : Type} [CommRing S] (θ : MvPolynomial (Fin 9) ℝ →+* S), GP.map θ = diagonal fun t => θ (MvPolynomial.C (1 / e t)) := by
    intro S _ θ
    exact diagonal_map (map_zero θ)
  have hP : (FRᵀ * FR * GP) * (FRᵀ * FR * GP) = (MvPolynomial.C s * nP) • (FRᵀ * FR * GP) - (MvPolynomial.C p * nP ^ 2) • 1 := by
    refine Matrix.ext fun a b => MvPolynomial.funext fun x => ?_
    have f1 : FR.map (MvPolynomial.eval x) = Fk τ x := by ext i s; simp [FR, Fk]
    have f2 : MvPolynomial.eval x nP = x ⬝ᵥ x := by simp [nP, dotProduct]
    have f3 : (FRᵀ * FR * GP).map (MvPolynomial.eval x) = (Fk τ x)ᵀ * Fk τ x * diagonal fun t => 1 / e t := by
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, f1, mg]; simp only [MvPolynomial.eval_C]
    have f4 := congrFun (congrFun (show ((FRᵀ * FR * GP) * (FRᵀ * FR * GP)).map (MvPolynomial.eval x) = _ by
      rw [Matrix.map_mul, f3, h x]) a) b
    rw [Matrix.map_apply] at f4
    rw [f4]
    have f5 := congrFun (congrFun f3 a) b
    rw [Matrix.map_apply] at f5
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, MvPolynomial.eval_C, f2, f5]
    congr 2
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  let θ : MvPolynomial (Fin 9) ℝ →+* κ := MvPolynomial.eval₂Hom ι k
  have g1 : FR.map θ = Fk (fun i => (τ i).map ι) k := by ext i s; simp [FR, Fk, θ]
  have g2 : θ nP = k ⬝ᵥ k := by simp [nP, θ, dotProduct]
  have g3 : GP.map θ = diagonal fun t => ι (1 / e t) := by rw [mg]; simp [θ]
  let y : Fin 7 → κ := fun t => ι (e t) * v t
  have y0 : y ≠ 0 := by
    intro hy
    apply hv
    ext t
    have := congrFun hy t
    exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero ι).2 (he t))
  have g4 : (GP.map θ) *ᵥ y = v := by
    ext t
    rw [g3, mulVec_diagonal]
    show ι (1 / e t) * (ι (e t) * v t) = v t
    rw [← mul_assoc, ← map_mul, one_div_mul_cancel (he t), map_one, one_mul]
  have g5 : (FRᵀ * FR * GP).map θ *ᵥ y = 0 := by
    rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, g4, ← mulVec_mulVec, g1, h0, mulVec_zero]
  have g6 := congrArg (fun M => M.map θ *ᵥ y) hP
  have g7 : ∀ (x z : MvPolynomial (Fin 9) ℝ) (Q : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 9) ℝ)),
      (x • Q - z • (1 : Matrix (Fin 7) (Fin 7) _)).map θ = θ x • Q.map θ - θ z • 1 := by
    intro x z Q
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, Matrix.one_apply, apply_ite θ,
      map_one, map_zero]
  rw [g7, Matrix.map_mul, ← mulVec_mulVec, g5, mulVec_zero, sub_mulVec, smul_mulVec, g5, smul_zero, zero_sub, smul_mulVec, one_mulVec] at g6
  have g8 := (smul_eq_zero.1 (neg_eq_zero.1 g6.symm)).resolve_right y0
  rw [map_mul, map_pow, g2] at g8
  have : θ (MvPolynomial.C p) ≠ 0 := by
    have : θ (MvPolynomial.C p) = ι p := by simp [θ]
    rw [this, map_ne_zero]; exact hp
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 g8).resolve_left this)

lemma Fk_Tm {κ : Type} [CommRing κ] (τ : Fin 16 → Matrix (Fin 7) (Fin 9) κ) (k : Fin 9 → κ) (w : Fin 7 → κ) :
    Fk τ k *ᵥ w = Tm τ w *ᵥ k := by
  ext i
  simp only [Fk, Tm, mulVec, vecMul, dotProduct, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma isoR {τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ} {e : Fin 7 → ℝ} {s p : ℝ} (h : Rel τ e s p) (he : ∀ t, e t ≠ 0) (hp : p ≠ 0)
    (c : Fin 7 → ℝ) (hc : c ≠ 0) (k : Fin 9 → ℝ) (hk : Tm τ c *ᵥ k = 0) : k = 0 :=
  dotProduct_self_eq_zero.1 (relF h he hp (RingHom.id ℝ) c hc k (by rw [Fk_Tm]; simpa using hk))

/-- The complex forms after normalization of the diagonal form. -/
noncomputable def tC (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (g : Fin 7 → ℂ) : Fin 16 → Matrix (Fin 7) (Fin 9) ℂ :=
  fun i => Matrix.of fun s j => g s * (τ i s j : ℂ)

lemma isoC {τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ} {e : Fin 7 → ℝ} {s p : ℝ} (h : Rel τ e s p) (he : ∀ t, e t ≠ 0) (hp : p ≠ 0)
    {g : Fin 7 → ℂ} (hg : ∀ t, g t ≠ 0) : Iso (tC τ g) := by
  intro κ _ _ w hw k hk
  refine relF h he hp ((algebraMap ℂ κ).comp (algebraMap ℝ ℂ)) (fun t => algebraMap ℂ κ (g t) * w t) ?_ k ?_
  · intro h0
    apply hw
    ext t
    exact (mul_eq_zero.1 (congrFun h0 t)).resolve_left ((map_ne_zero (algebraMap ℂ κ)).2 (hg t))
  · rw [← Fk_Tm] at hk
    rw [← hk]
    ext i
    simp only [Fk, mulVec, dotProduct, of_apply, Finset.sum_mul, tC, Matrix.map_apply, map_mul, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show algebraMap ℝ ℂ = Complex.ofRealHom from rfl]; simp only [Complex.ofRealHom_eq_coe]; ring

/-- At a real isotropic vector the rank is nine. -/
lemma fullRank {τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ} (hi : ∀ c : Fin 7 → ℝ, c ≠ 0 → ∀ k, Tm τ c *ᵥ k = 0 → k = 0)
    {g : Fin 7 → ℂ} (hg : ∀ t, g t ≠ 0) (v : Fin 7 → ℝ) (hv : v ≠ 0) :
    (Tm (tC τ g) fun t => (v t : ℂ) / g t).rank = 9 := by
  have e : Tm (tC τ g) (fun t => (v t : ℂ) / g t) = (Tm τ v).map Complex.ofReal := by
    ext i j
    simp only [Tm, tC, vecMul, dotProduct, of_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun t _ => by have := hg t; field_simp
  rw [e]
  have inj : LinearIndependent ℂ ((Tm τ v).map Complex.ofReal).col := by
    refine Matrix.mulVec_injective_iff.1 ?_
    refine (injective_iff_map_eq_zero ((Tm τ v).map Complex.ofReal).mulVecLin).2 fun k hk => ?_
    have hk' : (Tm τ v).map Complex.ofReal *ᵥ k = 0 := hk
    have a1 := hi v hv (fun j => (k j).re) (by
      ext i
      have := congrArg Complex.re (congrFun hk' i)
      simpa [mulVec, dotProduct] using this)
    have a2 := hi v hv (fun j => (k j).im) (by
      ext i
      have := congrArg Complex.im (congrFun hk' i)
      simpa [mulVec, dotProduct] using this)
    ext j
    exact Complex.ext (congrFun a1 j) (congrFun a2 j)
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card inj, Fintype.card_fin]
end alg7
end

section

open Matrix
section alg8

/-- The rational factor is linear. -/
lemma lin {τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ} {e : Fin 7 → ℝ} {s p : ℝ} (h : Rel τ e s p) (he : ∀ t, e t ≠ 0) (hp : p ≠ 0)
    {t1 t2 : Fin 7} (h1 : 0 < e t1) (h2 : e t2 < 0)
    (α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (SP CP : Matrix (Fin 7) (Fin 7) Rr)
    (k1 : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 → aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * bb τ y = aa α y)
    (k2 : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 → (aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e)ᵀ =
      -(aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e))
    (k3 : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 →
      (SP.map (MvPolynomial.eval y) + aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e) * diagonal (fun t => 1 / e t) *
      (SP.map (MvPolynomial.eval y) - aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e) = CP.map (MvPolynomial.eval y)) :
    ∃ ρ : Fin 16 → Matrix (Fin 7) (Fin 7) ℝ, ∀ y, (∑ i, y i • ρ i) * bb τ y = aa α y := by
  have hi := isoR h he hp
  have hd := gen τ hi
  obtain ⟨d, hdd⟩ : ∃ d, d = (BR τ * (BR τ)ᵀ).det := ⟨_, rfl⟩
  have dz : ∀ {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) Rr), (∀ y, MvPolynomial.eval y d ≠ 0 →
      P.map (MvPolynomial.eval y) = Q.map (MvPolynomial.eval y)) → P = Q := by
    intro m n P Q h
    refine Matrix.ext fun i j => ?_
    have : (P i j - Q i j) * d = 0 := by
      apply MvPolynomial.funext
      intro y
      by_cases hy : MvPolynomial.eval y d = 0
      · simp [hy]
      · have := congrFun (congrFun (h y hy) i) j
        simp only [Matrix.map_apply] at this
        simp [this]
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hdd ▸ hd)
  let GP : Matrix (Fin 7) (Fin 7) Rr := diagonal fun t => MvPolynomial.C (1 / e t)
  let EP : Matrix (Fin 7) (Fin 7) Rr := diagonal fun t => MvPolynomial.C (e t)
  let W := AR α * (BR τ)ᵀ * (BR τ * (BR τ)ᵀ).adjugate * EP
  let X := SP * GP * SP - CP
  have eG : ∀ y, (BR τ * (BR τ)ᵀ).map (MvPolynomial.eval y) = bb τ y * (bb τ y)ᵀ := by
    intro y; rw [Matrix.map_mul, transpose_map, evB]
  have ed : ∀ y, MvPolynomial.eval y d = (bb τ y * (bb τ y)ᵀ).det := by
    intro y; rw [hdd, RingHom.map_det, RingHom.mapMatrix_apply, eG]
  have eGP : ∀ y, GP.map (MvPolynomial.eval y) = diagonal fun t => 1 / e t := by
    intro y
    rw [show GP.map (MvPolynomial.eval y) = diagonal _ from diagonal_map (map_zero _)]; simp only [MvPolynomial.eval_C]
  have eEP : ∀ y, EP.map (MvPolynomial.eval y) = diagonal e := by
    intro y
    rw [show EP.map (MvPolynomial.eval y) = diagonal _ from diagonal_map (map_zero _)]; simp only [MvPolynomial.eval_C]
  have sm : ∀ {m n : ℕ} (y) (x : Rr) (M : Matrix (Fin m) (Fin n) Rr), (x • M).map (MvPolynomial.eval y) =
      MvPolynomial.eval y x • M.map (MvPolynomial.eval y) := by
    intro m n y x M; ext i j; simp
  have eW : ∀ y, MvPolynomial.eval y d ≠ 0 → W.map (MvPolynomial.eval y) = MvPolynomial.eval y d •
      (aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e) := by
    intro y hy
    rw [ed] at hy
    have ad : (bb τ y * (bb τ y)ᵀ).adjugate = (bb τ y * (bb τ y)ᵀ).det • (bb τ y * (bb τ y)ᵀ)⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.2 hy), one_smul]
    have := RingHom.map_adjugate (MvPolynomial.eval y) (BR τ * (BR τ)ᵀ)
    simp only [RingHom.mapMatrix_apply] at this
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, this, eG, evA, transpose_map, evB, eEP, ad, ed, Matrix.mul_smul, Matrix.smul_mul]
  have GE : (diagonal e * diagonal fun t => 1 / e t) = (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext t; exact mul_one_div_cancel (he t)
  have e1 : W * GP * BR τ = d • AR α := by
    refine dz _ _ fun y hy => ?_
    have hy' := hy; rw [ed] at hy'
    rw [Matrix.map_mul, Matrix.map_mul, eW y hy, eGP, evB, sm, evA, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ (diagonal e), GE,
      Matrix.mul_one, k1 y hy']
  have e2 : Wᵀ = -W := by
    refine dz _ _ fun y hy => ?_
    have hy' := hy; rw [ed] at hy'
    rw [transpose_map, show (-W).map (MvPolynomial.eval y) = -W.map (MvPolynomial.eval y) by ext; simp, eW y hy, transpose_smul, k2 y hy', smul_neg]
  have e3 : W * GP * W = d • (d • X + (W * GP * SP - SP * GP * W)) := by
    refine dz _ _ fun y hy => ?_
    have hy' := hy; rw [ed] at hy'
    have k := k3 y hy'
    rw [Matrix.map_mul, Matrix.map_mul, sm, Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_sub _ (fun a b => map_sub _ a b), sm,
      Matrix.map_sub _ (fun a b => map_sub _ a b)]
    simp only [Matrix.map_mul]
    rw [eW y hy, eGP, ← k]
    generalize aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * diagonal e = r
    generalize SP.map (MvPolynomial.eval y) = S
    generalize (diagonal fun t => 1 / e t) = G
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub]
    module
  rw [← hdd] at hd
  -- complexify and normalize
  choose g hg using fun t => IsAlgClosed.exists_pow_nat_eq ((1 / e t : ℝ) : ℂ) (n := 2) two_pos
  have hg0 : ∀ t, g t ≠ 0 := by
    intro t h0
    have := hg t
    rw [h0, zero_pow two_ne_zero] at this
    exact one_div_ne_zero (he t) (by exact_mod_cast this.symm)
  obtain ⟨m, hm⟩ : ∃ m : Rr →+* Sr, m = MvPolynomial.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  have hd' : m d ≠ 0 := by
    intro h
    apply hd
    apply MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [← hm, h, map_zero]
  let g1 : Matrix (Fin 7) (Fin 7) Sr := diagonal fun t => MvPolynomial.C (g t)
  let g2 : Matrix (Fin 7) (Fin 7) Sr := diagonal fun t => MvPolynomial.C (g t)⁻¹
  have g1t : g1ᵀ = g1 := diagonal_transpose _
  have g11 : GP.map m = g1 * g1 := by
    rw [show GP.map m = diagonal _ from diagonal_map (map_zero _), diagonal_mul_diagonal]
    congr 1; ext t : 1
    show m (MvPolynomial.C (1 / e t)) = _
    rw [hm, MvPolynomial.map_C, ← map_mul, ← sq, hg]; rfl
  have g21 : g2 * g1 = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext t : 1
    rw [← map_mul, inv_mul_cancel₀ (hg0 t), map_one]
  have smm : ∀ {l n : ℕ} (x : Rr) (M : Matrix (Fin l) (Fin n) Rr), (x • M).map m = m x • M.map m := by
    intro l n x M; ext i j : 2; simp
  have f1 : (g1 * W.map m * g1) * (g1 * (BR τ).map m) = m d • (g1 * (AR α).map m) := by
    calc _ = g1 * (W.map m * (g1 * g1) * (BR τ).map m) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← g11, ← Matrix.map_mul, ← Matrix.map_mul, e1, smm, Matrix.mul_smul]
  have f2 : (g1 * W.map m * g1)ᵀ = -(g1 * W.map m * g1) := by
    have : (W.map m)ᵀ = -(W.map m) := by
      rw [← transpose_map, e2]; ext i j : 2; simp
    rw [transpose_mul, transpose_mul, this, g1t]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have f3 : (g1 * W.map m * g1) * (g1 * W.map m * g1) = m d • (m d • (g1 * X.map m * g1) +
      ((g1 * W.map m * g1) * (g1 * SP.map m * g1) - (g1 * SP.map m * g1) * (g1 * W.map m * g1))) := by
    have q1 : ∀ M N : Matrix (Fin 7) (Fin 7) Rr, (g1 * M.map m * g1) * (g1 * N.map m * g1) = g1 * (M * GP * N).map m * g1 := by
      intro M N
      rw [Matrix.map_mul, Matrix.map_mul, g11]; simp only [Matrix.mul_assoc]
    rw [q1, q1, q1, e3, smm, Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_sub _ (fun a b => map_sub _ a b), smm]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  rcases pole (g1 * (BR τ).map m) (g1 * (AR α).map m) _ _ (m d) hd' _ f1 f2 f3 with ⟨r, r1⟩ | ⟨q, d', W', Y, q1, q2, q3, q4, q5⟩
  · refine linr τ α (g2 * r * g1) ?_
    rw [hm] at r1
    calc _ = g2 * (r * (g1 * (BR τ).map (MvPolynomial.map (algebraMap ℝ ℂ)))) := by simp only [Matrix.mul_assoc]
      _ = (g2 * g1) * (AR α).map (MvPolynomial.map (algebraMap ℝ ℂ)) := by rw [r1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [g21, Matrix.one_mul]
  · exfalso
    have hB : g1 * (BR τ).map m = Bh (tC τ g) := by
      refine Matrix.ext fun i j => ?_
      rw [diagonal_mul]
      simp only [Matrix.map_apply, BR, Bh, tC, of_apply, map_sum, map_mul, hm, MvPolynomial.map_C, MvPolynomial.map_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
    rw [hB] at q2
    have t12 : t1 ≠ t2 := by rintro rfl; linarith
    let v : Fin 7 → ℝ := Pi.single t1 (Real.sqrt (-e t2)) + Pi.single t2 (Real.sqrt (e t1))
    have v1 : v t1 = Real.sqrt (-e t2) := by simp [v, t12]
    have v2 : v t2 = Real.sqrt (e t1) := by simp [v, t12.symm]
    have v3 : ∀ t, t ≠ t1 → t ≠ t2 → v t = 0 := by intro t a b; simp [v, a, b]
    have v0 : v ≠ 0 := by
      intro h0
      have := congrFun h0 t2
      rw [v2] at this
      exact (Real.sqrt_pos.2 h1).ne' this
    have iv : ∑ t, v t * v t * e t = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ {t1, t2}), Finset.sum_pair t12, v1, v2, Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt h1.le]
      · ring
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        rw [v3 t ht.1 ht.2]; ring
    have r5 := poleRank (tC τ g) (isoC h he hp hg0) q q1 _ Y W' d' q2 q3 q4 q5 (fun t => (v t : ℂ) / g t) (by
      intro h0
      apply v0
      ext t
      have := congrFun h0 t
      simpa [hg0 t] using this) (by
      have : ((∑ t, v t * v t * e t : ℝ) : ℂ) = 0 := by rw [iv]; simp
      rw [← this, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      have a := hg t
      have b : (e t : ℂ) ≠ 0 := by exact_mod_cast he t
      push_cast at a
      have a' : (e t : ℂ) * g t ^ 2 = 1 := by rw [a]; field_simp
      have c := hg0 t
      field_simp
      linear_combination (-(v t : ℂ) ^ 2) * a')
    rw [fullRank hi hg0 v v0] at r5
    omega
end alg8
end

section

open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
section glob7

/-- A symmetric matrix is determined by a compression of full rank. -/
lemma comp7 {S : Matrix (Fin 16) (Fin 16) ℝ} (hS : Sᵀ = S) (hr : S.rank = 7) {Z : Matrix (Fin 16) (Fin 7) ℝ}
    {G L : Matrix (Fin 7) (Fin 7) ℝ} (h : Zᵀ * S * Z = G) (hLG : L * G = 1) : S = S * Z * L * (S * Z)ᵀ := by
  have h1 : LinearMap.range (S * Z).mulVecLin ≤ LinearMap.range S.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Z *ᵥ v, by simp [mulVec_mulVec]⟩
  have h2 : 7 ≤ (S * Z).rank := by
    calc 7 = (1 : Matrix (Fin 7) (Fin 7) ℝ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (L * Zᵀ * (S * Z)).rank := by rw [← hLG, ← h]; simp only [Matrix.mul_assoc]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (by
    show S.rank ≤ (S * Z).rank
    rw [hr]; exact h2)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [toLin'_apply, toLin'_apply]
  have : S *ᵥ v ∈ LinearMap.range (S * Z).mulVecLin := by rw [h3]; exact ⟨v, rfl⟩
  obtain ⟨q, hq⟩ := this
  have hq' : (S * Z) *ᵥ q = S *ᵥ v := hq
  have e : (S * Z)ᵀ *ᵥ v = G *ᵥ q := by
    rw [← h, transpose_mul, hS, ← mulVec_mulVec, ← hq', mulVec_mulVec, Matrix.mul_assoc]
  rw [← mulVec_mulVec, e, ← mulVec_mulVec, mulVec_mulVec q L G, hLG, one_mulVec, hq']

lemma vsum (u : Fin 16 → ℝ) : u = ∑ j, u j • (Pi.single j 1 : Fin 16 → ℝ) := by
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

lemma bb_eq (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (y) : bb τ y = ∑ i, y i • τ i := by
  ext s j; simp [bb, Matrix.sum_apply, mul_comm]
lemma aa_eq (α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ) (y) : aa α y = ∑ i, ∑ k, (y i * y k) • α i k := by
  ext s j; simp [aa, Matrix.sum_apply, mul_comm]

variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)

lemma Tsum (y : Fin 16 → ℝ) : T y y = ∑ i, ∑ k, (y i * y k) • T (Pi.single i 1) (Pi.single k 1) := by
  conv_lhs => rw [vsum y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

lemma Tsum1 (X y : Fin 16 → ℝ) : T X y = ∑ i, y i • T X (Pi.single i 1) := by
  conv_lhs => rw [vsum y]
  simp only [map_sum, map_smul]

/-- Adapted frame at a point. -/
lemma frame {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : Aᵀ = A) (hr : A.rank = 7) :
    ∃ (U : Matrix (Fin 16) (Fin 7) ℝ) (V : Matrix (Fin 16) (Fin 9) ℝ) (e : Fin 7 → ℝ), (∀ t, e t ≠ 0) ∧ Vᵀ * V = 1 ∧ Uᵀ * U = 1 ∧ Uᵀ * V = 0 ∧
      U * Uᵀ + V * Vᵀ = 1 ∧ A * V = 0 ∧ A = U * diagonal e * Uᵀ := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := spec hA
  rw [hr] at h4
  have h5 : Fintype.card {i // ¬ e i ≠ 0} = 9 := by
    rw [Fintype.card_subtype_compl, ← h4, Fintype.card_fin]
  let σ : Fin 7 ≃ {i // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h4])
  let ρ : Fin 9 ≃ {i // ¬ e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h5])
  let U : Matrix (Fin 16) (Fin 7) ℝ := Matrix.of fun a s => x (σ s) a
  let V : Matrix (Fin 16) (Fin 9) ℝ := Matrix.of fun a s => x (ρ s) a
  have sp : ∀ f : Fin 16 → ℝ, ∑ s, f (σ s) + ∑ s, f (ρ s) = ∑ i, f i := by
    intro f
    rw [Equiv.sum_comp σ (fun i : {i // e i ≠ 0} => f i), Equiv.sum_comp ρ (fun i : {i // ¬ e i ≠ 0} => f i)]
    exact Fintype.sum_subtype_add_sum_subtype (fun i => e i ≠ 0) f
  have hUV : U * Uᵀ + V * Vᵀ = 1 := by
    ext a b
    have k := congrFun (h3 (Pi.single b 1)) a
    simp only [dotProduct_single, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
    rw [Matrix.add_apply, mul_apply, mul_apply]
    simp only [U, V, transpose_apply, of_apply]
    rw [sp fun i => x i a * x i b, Matrix.one_apply]
    rw [Pi.single_apply] at k
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hUU : Uᵀ * U = 1 := by
    ext a b
    refine (h1 (σ a) (σ b)).trans ?_
    simp [Matrix.one_apply, Subtype.val_inj, σ.injective.eq_iff]
  have hVV : Vᵀ * V = 1 := by
    ext a b
    refine (h1 (ρ a) (ρ b)).trans ?_
    simp [Matrix.one_apply, Subtype.val_inj, ρ.injective.eq_iff]
  have hUV0 : Uᵀ * V = 0 := by
    ext a b
    refine (h1 (σ a) (ρ b)).trans ?_
    rw [if_neg]; rfl
    intro h
    exact (ρ b).2 (h ▸ (σ a).2)
  have hAV : A * V = 0 := by
    ext a b
    have := congrFun (h2 (ρ b)) a
    rw [not_not.1 (ρ b).2, zero_smul] at this
    exact this
  have hAU : A * U = U * diagonal fun s => e (σ s) := by
    ext a b
    rw [mul_diagonal]
    have := congrFun (h2 (σ b)) a
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  refine ⟨U, V, fun s => e (σ s), fun s => (σ s).2, hVV, hUU, hUV0, hUV, hAV, ?_⟩
  calc A = A * (U * Uᵀ + V * Vᵀ) := by rw [hUV, Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAV, hAU, Matrix.zero_mul, add_zero]

variable (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v)ᵀ = T u v)
  (hp : ∀ u v x y, (T u v) *ᵥ x ⬝ᵥ y = (T x y) *ᵥ u ⬝ᵥ v) (hr : ∀ u, u ≠ 0 → (T u u).rank = 7)
include hs ht hr

/-- The kernel block of the Jacobi operator. -/
lemma block {X : Fin 16 → ℝ} (hX : X ≠ 0) {U : Matrix (Fin 16) (Fin 7) ℝ} {V : Matrix (Fin 16) (Fin 9) ℝ} {e : Fin 7 → ℝ}
    (he : ∀ t, e t ≠ 0) (hAV : T X X * V = 0) (hA : T X X = U * diagonal e * Uᵀ) (hU : Uᵀ * U = 1) (y : Fin 16 → ℝ) :
    Vᵀ * T y y * V = ((2 : ℝ) • (Uᵀ * T X y * V))ᵀ * diagonal (fun t => 1 / e t) * ((2 : ℝ) • (Uᵀ * T X y * V)) := by
  refine eq_of_quad ?_ ?_ fun k => ?_
  · simp only [transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
  · simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have adj : ∀ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x z), (Mᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (M *ᵥ z) := by
    intro n m M x z; rw [mulVec_transpose, dotProduct_mulVec]
  obtain ⟨w, hw⟩ : ∃ w, w = V *ᵥ k := ⟨_, rfl⟩
  have w0 : T X X *ᵥ w = 0 := by rw [hw, mulVec_mulVec, hAV, zero_mulVec]
  obtain ⟨x, hx⟩ := first_order T hs 7 hr hX w0 y
  obtain ⟨z, hz⟩ := second_order T hs 7 hr hX w0 y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (ht X X), w0, dotProduct_zero, sym_dot (ht X y), ← hx] at h1
  have h2 : ((2 : ℝ) • (Uᵀ * T X y * V)) *ᵥ k = (2 : ℝ) • (diagonal e *ᵥ (Uᵀ *ᵥ x)) := by
    rw [smul_mulVec, ← mulVec_mulVec, ← hw, ← mulVec_mulVec, ← hx, hA]
    simp only [← mulVec_mulVec]
    rw [mulVec_mulVec _ Uᵀ U, hU, one_mulVec]
  have h3 : x ⬝ᵥ T X X *ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ x)) := by
    rw [adj, hA]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h4 : (Vᵀ * T y y * V) *ᵥ k ⬝ᵥ k = T y y *ᵥ w ⬝ᵥ w := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, adj, ← mulVec_mulVec, ← hw]
  rw [h4, Matrix.mul_assoc, ← mulVec_mulVec, adj, ← mulVec_mulVec, h2]
  rw [h3] at h1
  have h5 : diagonal (fun t => 1 / e t) *ᵥ ((2 : ℝ) • (diagonal e *ᵥ (Uᵀ *ᵥ x))) = (2 : ℝ) • (Uᵀ *ᵥ x) := by
    rw [mulVec_smul]; congr 1
    ext t; rw [mulVec_diagonal, mulVec_diagonal]; have := he t; field_simp
  rw [h5, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul] at h1 ⊢
  linarith

omit hs hr in
include hp in
lemma relT {s p : ℝ} (hr : ∀ u, u ≠ 0 → (T u u).rank = 7)
    (hcub : ∀ w, T w w * (T w w * T w w) = (s * (w ⬝ᵥ w)) • (T w w * T w w) - (p * (w ⬝ᵥ w) ^ 2) • T w w)
    {V : Matrix (Fin 16) (Fin 9) ℝ} {e : Fin 7 → ℝ} (he : ∀ t, e t ≠ 0) (hV : Vᵀ * V = 1) (τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ)
    (hb : ∀ y, Vᵀ * T y y * V = (bb τ y)ᵀ * diagonal (fun t => 1 / e t) * bb τ y) : Rel τ e s p := by
  have adj : ∀ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x z), (Mᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (M *ᵥ z) := by
    intro n m M x z; rw [mulVec_transpose, dotProduct_mulVec]
  intro k
  by_cases k0 : k = 0
  · subst k0
    have : Fk τ 0 = 0 := by ext; simp [Fk]
    simp [this]
  obtain ⟨w, hw⟩ : ∃ w, w = V *ᵥ k := ⟨_, rfl⟩
  have wk : w ⬝ᵥ w = k ⬝ᵥ k := by rw [hw, ← adj, mulVec_mulVec, hV, one_mulVec]
  have w0 : w ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at wk
    exact k0 (dotProduct_self_eq_zero.1 wk.symm)
  obtain ⟨F, hF⟩ : ∃ F, F = Fk τ k := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 7) (Fin 7) ℝ, G = diagonal fun t => 1 / e t := ⟨_, rfl⟩
  have Fy : ∀ y, Fᵀ *ᵥ y = bb τ y *ᵥ k := by
    intro y
    ext t
    simp only [hF, Fk, bb, mulVec, dotProduct, transpose_apply, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eT : T w w = F * G * Fᵀ := by
    refine eq_of_quad (ht w w) (by simp only [transpose_mul, transpose_transpose, hG, diagonal_transpose, Matrix.mul_assoc]) fun y => ?_
    have h1 : (F * G * Fᵀ) *ᵥ y ⬝ᵥ y = (G *ᵥ (Fᵀ *ᵥ y)) ⬝ᵥ (Fᵀ *ᵥ y) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      conv_lhs => rw [← transpose_transpose F, adj, transpose_transpose]
    have h2 : (Vᵀ * T y y * V) *ᵥ k ⬝ᵥ k = T y y *ᵥ w ⬝ᵥ w := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, adj, ← mulVec_mulVec, ← hw]
    rw [h1, hp, ← h2, hb, Fy, Matrix.mul_assoc, ← mulVec_mulVec, adj, ← mulVec_mulVec, ← hG, dotProduct_comm]
  have rF : 7 ≤ F.rank := by
    refine (hr w w0).symm.le.trans ?_
    rw [eT, Matrix.mul_assoc]; exact Matrix.rank_mul_le_left _ _
  obtain ⟨L, hL⟩ := left_inv (fun v hv => inj_of_rank rF hv)
  have hL' : Fᵀ * Lᵀ = 1 := by rw [← transpose_mul, hL, transpose_one]
  have c := hcub w
  rw [wk, eT] at c
  have c2 := congrArg (fun M => diagonal e * (L * M * Lᵀ)) c
  have EG : diagonal e * G = 1 := by
    rw [hG, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext t; exact mul_one_div_cancel (he t)
  rw [← hG, ← hF]
  have q1 : diagonal e * (L * (F * G * Fᵀ * (F * G * Fᵀ * (F * G * Fᵀ))) * Lᵀ) = (Fᵀ * F * G) * (Fᵀ * F * G) := by
    calc _ = diagonal e * ((L * F) * G * (Fᵀ * F * G) * (Fᵀ * F * G) * (Fᵀ * Lᵀ)) := by simp only [Matrix.mul_assoc]
      _ = (diagonal e * G) * (Fᵀ * F * G) * (Fᵀ * F * G) := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [EG, Matrix.one_mul]
  have q2 : diagonal e * (L * (F * G * Fᵀ * (F * G * Fᵀ)) * Lᵀ) = Fᵀ * F * G := by
    calc _ = diagonal e * ((L * F) * G * (Fᵀ * F * G) * (Fᵀ * Lᵀ)) := by simp only [Matrix.mul_assoc]
      _ = (diagonal e * G) * (Fᵀ * F * G) := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [EG, Matrix.one_mul]
  have q3 : diagonal e * (L * (F * G * Fᵀ) * Lᵀ) = 1 := by
    calc _ = diagonal e * ((L * F) * G * (Fᵀ * Lᵀ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hL', Matrix.one_mul, Matrix.mul_one, EG]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at c2
  rw [q1, q2, q3] at c2
  exact c2
end glob7
end

section

open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
section glob10

theorem global7 (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
    (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v)ᵀ = T u v)
    (hp : ∀ u v x y, (T u v) *ᵥ x ⬝ᵥ y = (T x y) *ᵥ u ⬝ᵥ v) (hr : ∀ u, u ≠ 0 → (T u u).rank = 7) {s p : ℝ} (hp0 : p ≠ 0)
    (hcub : ∀ w, T w w * (T w w * T w w) = (s * (w ⬝ᵥ w)) • (T w w * T w w) - (p * (w ⬝ᵥ w) ^ 2) • T w w)
    {X : Fin 16 → ℝ} (hX : X ≠ 0) (hpos : ∃ v, 0 < (T X X) *ᵥ v ⬝ᵥ v) (hneg : ∃ v, (T X X) *ᵥ v ⬝ᵥ v < 0) :
    ∃ (e : Fin 7 → ℝ) (M : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ), (∀ t, e t ≠ 0) ∧
      ∀ u, T u u = mm M u * diagonal (fun t => 1 / e t) * (mm M u)ᵀ := by
  obtain ⟨U, V, e, he, hV, hU, hUV, hUV1, hAV, hA⟩ := frame (ht X X) (hr X hX)
  have hVU : Vᵀ * U = 0 := by rw [← transpose_transpose U, ← transpose_mul, hUV, transpose_zero]
  have form : ∀ v, (T X X) *ᵥ v ⬝ᵥ v = ∑ t, e t * ((Uᵀ *ᵥ v) t * (Uᵀ *ᵥ v) t) := by
    intro v
    rw [hA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [mulVec_diagonal]; ring
  obtain ⟨t1, h1⟩ : ∃ t, 0 < e t := by
    by_contra hh
    push Not at hh
    obtain ⟨v, hv⟩ := hpos
    rw [form] at hv
    exact absurd hv (not_lt.2 (Finset.sum_nonpos fun t _ => mul_nonpos_of_nonpos_of_nonneg (hh t) (mul_self_nonneg _)))
  obtain ⟨t2, h2⟩ : ∃ t, e t < 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨v, hv⟩ := hneg
    rw [form] at hv
    exact absurd hv (not_lt.2 (Finset.sum_nonneg fun t _ => mul_nonneg (hh t) (mul_self_nonneg _)))
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 16 → Matrix (Fin 7) (Fin 9) ℝ, τ = fun i => (2 : ℝ) • (Uᵀ * T X (Pi.single i 1) * V) := ⟨_, rfl⟩
  have hb : ∀ y, bb τ y = (2 : ℝ) • (Uᵀ * T X y * V) := by
    intro y
    rw [bb_eq, Tsum1 T X y, hτ, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  have hK : ∀ y, Vᵀ * T y y * V = (bb τ y)ᵀ * diagonal (fun t => 1 / e t) * bb τ y := by
    intro y; rw [hb]; exact block T hs ht hr hX he hAV hA hU y
  have rel : Rel τ e s p := relT T ht hp hr hcub he hV τ hK
  have hd := gen τ (isoR rel he hp0)
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 7) (Fin 7) ℝ, G = diagonal fun t => 1 / e t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin 7) (Fin 7) ℝ, E = diagonal e := ⟨_, rfl⟩
  have Et : Eᵀ = E := by rw [hE]; exact diagonal_transpose _
  have EG : E * G = 1 := by
    rw [hE, hG, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext t; exact mul_one_div_cancel (he t)
  have GE : G * E = 1 := by
    rw [hE, hG, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext t; exact one_div_mul_cancel (he t)
  let S : (Fin 16 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ := fun y => Uᵀ * T X y * U
  -- pointwise identities
  have ptw7 : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 →
      Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * bb τ y = Uᵀ * T y y * V ∧
      Uᵀ * T y y * U = (Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹) * E *
        (Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹)ᵀ := by
    intro y hy
    have y0 : y ≠ 0 := by
      rintro rfl
      apply hy
      have : bb τ 0 = 0 := by rw [hb]; simp
      rw [this, Matrix.zero_mul]; exact det_zero
    have hk := hK y
    rw [← hG] at hk
    obtain ⟨b, hbd⟩ : ∃ b, b = bb τ y := ⟨_, rfl⟩
    rw [← hbd] at hy hk ⊢
    have hu : IsUnit (b * bᵀ).det := isUnit_iff_ne_zero.2 hy
    obtain ⟨K, hKd⟩ : ∃ K, K = (b * bᵀ)⁻¹ := ⟨_, rfl⟩
    have i1 : b * bᵀ * K = 1 := by rw [hKd]; exact Matrix.mul_nonsing_inv _ hu
    have i2 : K * (b * bᵀ) = 1 := by rw [hKd]; exact Matrix.nonsing_inv_mul _ hu
    have Kt : Kᵀ = K := by rw [hKd, transpose_nonsing_inv, transpose_mul, transpose_transpose]
    rw [← hKd]
    have z1 : (V * bᵀ * K)ᵀ * T y y * (V * bᵀ * K) = G := by
      calc _ = K * b * (Vᵀ * T y y * V) * bᵀ * K := by
            simp only [transpose_mul, transpose_transpose, Kt, Matrix.mul_assoc]
        _ = K * (b * bᵀ) * G * (b * bᵀ * K) := by rw [hk]; simp only [Matrix.mul_assoc]
        _ = G := by rw [i1, i2, Matrix.one_mul, Matrix.mul_one]
    have z2 := comp7 (ht y y) (hr y y0) z1 EG
    have z3 : Uᵀ * (T y y * (V * bᵀ * K)) = Uᵀ * T y y * V * bᵀ * K := by simp only [Matrix.mul_assoc]
    have z4 : Vᵀ * (T y y * (V * bᵀ * K)) = bᵀ * G := by
      calc _ = (Vᵀ * T y y * V) * bᵀ * K := by simp only [Matrix.mul_assoc]
        _ = bᵀ * G * (b * bᵀ * K) := by rw [hk]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [i1, Matrix.mul_one]
    constructor
    · symm
      have Gt : Gᵀ = G := by rw [hG]; exact diagonal_transpose _
      calc Uᵀ * T y y * V = Uᵀ * (T y y * (V * bᵀ * K) * E * (T y y * (V * bᵀ * K))ᵀ) * V := by rw [← z2]
        _ = (Uᵀ * (T y y * (V * bᵀ * K))) * E * (Vᵀ * (T y y * (V * bᵀ * K)))ᵀ := by
            rw [transpose_mul Vᵀ, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * T y y * V * bᵀ * K * (E * G) * b := by
            rw [z3, z4, transpose_mul, transpose_transpose, Gt]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [EG, Matrix.mul_one]
    · calc Uᵀ * T y y * U = Uᵀ * (T y y * (V * bᵀ * K) * E * (T y y * (V * bᵀ * K))ᵀ) * U := by rw [← z2]
        _ = (Uᵀ * (T y y * (V * bᵀ * K))) * E * (Uᵀ * (T y y * (V * bᵀ * K)))ᵀ := by
            rw [transpose_mul Uᵀ, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [z3]
  -- the symmetric part
  have sym7 : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 →
      (2 : ℝ) • S y = (Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹) * E +
        E * (Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹)ᵀ := by
    intro y hy
    have b1 : bb τ (X + y) = bb τ y := by
      rw [hb, hb, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hAV, Matrix.mul_zero, zero_add]
    have T1 : T (X + y) (X + y) = T X X + (2 : ℝ) • T X y + T y y := by
      simp only [map_add, LinearMap.add_apply, hs y X]; module
    have a1 : Uᵀ * T (X + y) (X + y) * V = bb τ y + Uᵀ * T y y * V := by
      rw [T1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc _ (T X X), hAV, Matrix.mul_zero, zero_add, hb,
        Matrix.mul_smul, Matrix.smul_mul]
    have c1 : Uᵀ * T (X + y) (X + y) * U = E + (2 : ℝ) • S y + Uᵀ * T y y * U := by
      have : Uᵀ * T X X * U = E := by
        rw [hA, ← hE]
        calc _ = (Uᵀ * U) * E * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = E := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      rw [T1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, this, Matrix.mul_smul, Matrix.smul_mul]
    have h3 := (ptw7 (X + y) (by rw [b1]; exact hy)).2
    have h4 := (ptw7 y hy).2
    rw [b1, a1, c1, h4] at h3
    have i1 : bb τ y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)
    rw [Matrix.add_mul, Matrix.add_mul, i1] at h3
    generalize Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = Q at h3 ⊢
    rw [transpose_add, transpose_one] at h3
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one] at h3
    linear_combination (norm := abel) h3
  -- polynomial data
  let α : Fin 16 → Fin 16 → Matrix (Fin 7) (Fin 9) ℝ := fun i k =>
    Uᵀ * T (Pi.single i 1) (Pi.single k 1) * V - S (Pi.single i 1) * G * τ k
  have hS : ∀ y, S y = ∑ i, y i • S (Pi.single i 1) := by
    intro y
    simp only [S]
    rw [Tsum1 T X y, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hα : ∀ y, aa α y = Uᵀ * T y y * V - S y * G * bb τ y := by
    intro y
    have e1 : Uᵀ * T y y * V = ∑ i, ∑ k, (y i * y k) • (Uᵀ * T (Pi.single i 1) (Pi.single k 1) * V) := by
      rw [Tsum T y]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have e2 : S y * G * bb τ y = ∑ i, ∑ k, (y i * y k) • (S (Pi.single i 1) * G * τ k) := by
      rw [hS y, bb_eq]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Finset.smul_sum]
      try rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [aa_eq, e1, e2]
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
    rfl
  let SP : Matrix (Fin 7) (Fin 7) Rr := Matrix.of fun a b => ∑ i, MvPolynomial.C (S (Pi.single i 1) a b) * MvPolynomial.X i
  let CP : Matrix (Fin 7) (Fin 7) Rr := Matrix.of fun a b => ∑ i, ∑ k,
    MvPolynomial.C ((Uᵀ * T (Pi.single i 1) (Pi.single k 1) * U) a b) * (MvPolynomial.X i * MvPolynomial.X k)
  have eS : ∀ y, SP.map (MvPolynomial.eval y) = S y := by
    intro y
    rw [hS y]; ext a b; simp [SP, Matrix.sum_apply, mul_comm]
  have eC : ∀ y, CP.map (MvPolynomial.eval y) = Uᵀ * T y y * U := by
    intro y
    have e1 : Uᵀ * T y y * U = ∑ i, ∑ k, (y i * y k) • (Uᵀ * T (Pi.single i 1) (Pi.single k 1) * U) := by
      rw [Tsum T y]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1]; ext a b
    simp only [CP, Matrix.map_apply, of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have rr : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 → aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ =
      Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ - S y * G := by
    intro y hy
    have i1 : bb τ y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)
    rw [hα, Matrix.sub_mul, Matrix.sub_mul]
    congr 1
    calc _ = S y * G * (bb τ y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [i1, Matrix.mul_one]
  have St : ∀ y, (S y)ᵀ = S y := by
    intro y; simp only [S, transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
  have rE : ∀ y, (bb τ y * (bb τ y)ᵀ).det ≠ 0 → aa α y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * E =
      Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ * E - S y := by
    intro y hy
    rw [rr y hy, Matrix.sub_mul, Matrix.mul_assoc (S y), GE, Matrix.mul_one]
  obtain ⟨ρ, hρ⟩ := lin rel he hp0 h1 h2 α SP CP (fun y hy => by
      rw [rr y hy, Matrix.sub_mul, (ptw7 y hy).1, hα]) (fun y hy => by
      rw [← hE, rE y hy, transpose_sub, transpose_mul, Et, St]
      have := sym7 y hy
      rw [two_smul] at this
      linear_combination (norm := abel) -this) (fun y hy => by
      rw [← hE, ← hG, rE y hy, eS, eC, (ptw7 y hy).2]
      have := sym7 y hy
      rw [two_smul] at this
      generalize Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = Q at this ⊢
      have k : S y - (Q * E - S y) = E * Qᵀ := by linear_combination (norm := abel) this
      rw [k, add_sub_cancel]
      calc _ = Q * (E * G) * E * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [EG, Matrix.mul_one])
  -- the linear factor
  let N0 : Fin 16 → Matrix (Fin 7) (Fin 7) ℝ := fun i => ρ i + S (Pi.single i 1) * G
  let N : (Fin 16 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ := fun y => ∑ i, y i • N0 i
  have hN : ∀ y, N y = ∑ i, y i • ρ i + S y * G := by
    intro y
    simp only [N, N0, smul_add, Finset.sum_add_distrib]
    rw [hS y, Matrix.sum_mul]; simp only [Matrix.smul_mul]
  have hNb : ∀ y, N y * bb τ y = Uᵀ * T y y * V := by
    intro y
    rw [hN, Matrix.add_mul, hρ, hα, sub_add_cancel]
  have hNc : ∀ y, Uᵀ * T y y * U = N y * E * (N y)ᵀ := by
    let NP : Matrix (Fin 7) (Fin 7) Rr := Matrix.of fun a b => ∑ i, MvPolynomial.C (N0 i a b) * MvPolynomial.X i
    let EP : Matrix (Fin 7) (Fin 7) Rr := diagonal fun t => MvPolynomial.C (e t)
    have eN : ∀ y, NP.map (MvPolynomial.eval y) = N y := by
      intro y; ext a b; simp [NP, N, Matrix.sum_apply, mul_comm]
    have eE : ∀ y, EP.map (MvPolynomial.eval y) = E := by
      intro y
      rw [show EP.map (MvPolynomial.eval y) = diagonal _ from diagonal_map (map_zero _), hE]; simp only [MvPolynomial.eval_C]
    have eQ : ∀ y, (NP * EP * NPᵀ).map (MvPolynomial.eval y) = N y * E * (N y)ᵀ := by
      intro y; rw [Matrix.map_mul, Matrix.map_mul, transpose_map, eN, eE]
    have key : CP = NP * EP * NPᵀ := by
      refine Matrix.ext fun i j => ?_
      have : (CP i j - (NP * EP * NPᵀ) i j) * (BR τ * (BR τ)ᵀ).det = 0 := by
        apply MvPolynomial.funext
        intro y
        have ed : MvPolynomial.eval y (BR τ * (BR τ)ᵀ).det = (bb τ y * (bb τ y)ᵀ).det := by
          rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, evB]
        by_cases hy : (bb τ y * (bb τ y)ᵀ).det = 0
        · rw [map_mul, ed, hy, mul_zero, map_zero]
        · have i1 : bb τ y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)
          have q : Uᵀ * T y y * V * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹ = N y := by
            rw [← hNb]
            calc _ = N y * (bb τ y * (bb τ y)ᵀ * (bb τ y * (bb τ y)ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [i1, Matrix.mul_one]
          have h3 := (ptw7 y hy).2
          rw [q, ← eC, ← eQ] at h3
          have h4 := congrFun (congrFun h3 i) j
          rw [Matrix.map_apply, Matrix.map_apply] at h4
          rw [map_mul, map_sub, h4, sub_self, zero_mul, map_zero]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
    intro y
    rw [← eC, key, eQ]
  let m0 : Fin 16 → Matrix (Fin 16) (Fin 7) ℝ := fun i => U * N0 i * E + V * (τ i)ᵀ
  refine ⟨e, fun t => Matrix.of fun a i => m0 i a t, he, fun u => ?_⟩
  have hm : mm (fun t => Matrix.of fun a i => m0 i a t) u = U * N u * E + V * (bb τ u)ᵀ := by
    have : U * N u * E + V * (bb τ u)ᵀ = ∑ i, u i • m0 i := by
      rw [bb_eq]
      simp only [N, m0, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, transpose_sum, Matrix.mul_smul, Matrix.smul_mul,
        transpose_smul]
    rw [this]
    ext a t
    simp [mm, mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have hk := hK u
  rw [hm, ← hG]
  rw [← hG] at hk
  have Gt : Gᵀ = G := by rw [hG]; exact diagonal_transpose _
  have hba : Vᵀ * T u u * U = (bb τ u)ᵀ * (N u)ᵀ := by
    rw [← transpose_mul, hNb]; simp only [transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
  calc T u u = (U * Uᵀ + V * Vᵀ) * T u u * (U * Uᵀ + V * Vᵀ) := by rw [hUV1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᵀ * T u u * U) * Uᵀ + U * (Uᵀ * T u u * V) * Vᵀ + V * (Vᵀ * T u u * U) * Uᵀ + V * (Vᵀ * T u u * V) * Vᵀ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = U * (N u * E * (N u)ᵀ) * Uᵀ + U * (N u * bb τ u) * Vᵀ + V * ((bb τ u)ᵀ * (N u)ᵀ) * Uᵀ + V * ((bb τ u)ᵀ * G * bb τ u) * Vᵀ := by
        rw [hNc, ← hNb, hba, hk]
    _ = U * N u * (E * G) * E * (N u)ᵀ * Uᵀ + U * N u * (E * G) * bb τ u * Vᵀ + V * (bb τ u)ᵀ * (G * E) * (N u)ᵀ * Uᵀ +
          V * (bb τ u)ᵀ * G * bb τ u * Vᵀ := by
        rw [EG, GE]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        simp only [transpose_add, transpose_mul, transpose_transpose, Et, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
end glob10
end

section

open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
section diag7
/-- One vector of the eigenspace of an extremal eigenvalue does not depend on the point. -/
lemma peel7 {n p : ℕ} (hn0 : 0 < n) (l : ℝ) (hl0 : l ≠ 0)
    (L : Matrix (Fin p) (Fin p) ℝ) (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ)
    (hL : L.transpose = L)
    (hrk : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = p)
    (hP : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P)
    (hlP : P.eval l = 0) (hlm : ∀ e, e ≠ 0 → P.eval e = 0 → l⁻¹ ≤ e⁻¹)
    (hrl : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ r : ℕ,
      r + n = (1 - l⁻¹ • (mm M u * L * (mm M u).transpose)).rank + p → (p - r + 1) * r < n) :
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
  obtain ⟨T, hT⟩ := pencil_exists M L⁻¹ l⁻¹
  have hTu : ∀ u, T u u = (u ⬝ᵥ u) • L⁻¹ - l⁻¹ • ((mm M u).transpose * mm M u) := by
    intro u
    rw [hT]
    module
  have hTsm : ∀ (r : ℝ) u, T (r • u) (r • u) = (r * r) • T u u := by
    intro r u
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have h5 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank + n =
      (1 - l⁻¹ • (mm M u * L * (mm M u).transpose)).rank + p := by
    intro u hu
    have h6 : T u u = L⁻¹ * (1 - (l⁻¹ • (L * (mm M u).transpose)) * mm M u) := by
      rw [hTu, hu, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc L, Matrix.nonsing_inv_mul_cancel_left _ _ hLd]
    rw [h6, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hLd),
      rank_swap, Matrix.mul_smul, Matrix.mul_assoc]
  have hT1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank = (T e e).rank := by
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
      · exact hrl e he _ (h5 e he)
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

theorem factor7 (L : Matrix (Fin 7) (Fin 7) ℝ) (M : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ) (P : Polynomial ℝ)
    (hL : L.transpose = L)
    (hrk : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = 7)
    (hP : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P)
    (hu0 : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).mulVec u = 0)
    (hpeel : ∃ (l : ℝ) (w : Fin 7 → ℝ), l ≠ 0 ∧ l * (w ⬝ᵥ L⁻¹.mulVec w) = 1 ∧
      ∀ u : Fin 16 → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w) :
    ∃ (c : Fin 7 → ℝ) (J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin 16 → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then u ⬝ᵥ u else 0) ∧
      ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → mm M u * L * (mm M u).transpose =
          ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  obtain ⟨l, w, hl0, hw, hall⟩ := hpeel
  have hn0 : 0 < 16 := by norm_num
  obtain ⟨e, he⟩ : ∃ e : Fin 16 → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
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
  have hJu1 : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → J0.mulVec u ⬝ᵥ u = 0 := by
    intro u hu
    have h1 := sym_dot (ksym u) (J0.mulVec u) u
    rw [hu0 u hu, dotProduct_zero, hKJ, hu, mul_one, smul_dotProduct, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hl0
  have hJu : ∀ u : Fin 16 → ℝ, J0.mulVec u ⬝ᵥ u = 0 := by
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
  let M' : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ := fun j => ∑ s, B s j • M s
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
  have hdef : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → ∀ x, x ≠ l →
      (mm M' u * L1 * (mm M' u).transpose).charpoly.eval x * (x - l) = P.eval x * x := by
    intro u hu x hx
    have h1 := deflate_eval (mm M u * L * (mm M u).transpose) (J0.mulVec u)
      ((hJn u).trans hu) l l (by rw [hKJ, hu, mul_one]) x hx
    rw [hK', h1, hP u hu, sub_add_cancel]
  obtain ⟨c, J, h1, h2, h3, h4⟩ := factor hn0 6 (by norm_num) L1 M'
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
  refine ⟨Fin.cons l c, Fin.cons J0 J, ?_, ?_, ?_⟩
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
  · intro u hu
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← h4 u hu, hK']
    abel

end diag7
end

section

open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.K.B
section fin12
/-- Orthogonal projections of the same rank have the same characteristic polynomial. -/
lemma proj_charpoly {n : ℕ} {E F : Matrix (Fin n) (Fin n) ℝ} (hE : E.transpose = E) (hE2 : E * E = E)
    (hF : F.transpose = F) (hF2 : F * F = F) (h : E.rank = F.rank) : E.charpoly = F.charpoly := by
  have key : ∀ {W : Matrix (Fin n) (Fin n) ℝ}, W.transpose = W → W * W = W →
      W.charpoly = (Polynomial.X - Polynomial.C 1) ^ W.rank * Polynomial.X ^ (n - W.rank) := by
    intro W h1 h2
    have h := herm h1
    have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
      intro i
      have a1 := h.mulVec_eigenvectorBasis i
      have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
          W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
      rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
      have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
        intro h0
        have := h.eigenvectorBasis.orthonormal.ne_zero i
        exact this (by ext j; exact congrFun h0 j)
      have a4 := smul_left_injective ℝ a3 a2
      have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
      rcases mul_eq_zero.1 a5 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (sub_eq_zero.1 h5)
    have hc : (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).card = W.rank := by
      rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hc' : (Finset.univ.filter fun i => ¬ h.eigenvalues i ≠ 0).card = n - W.rank := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => h.eigenvalues i ≠ 0)
      rw [hc, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h.charpoly_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => h.eigenvalues i ≠ 0)]
    congr 1
    · rw [← hc]
      refine Finset.prod_eq_pow_card fun i hi => ?_
      rw [(he i).resolve_left (Finset.mem_filter.1 hi).2]
      simp
    · rw [← hc']
      refine Finset.prod_eq_pow_card fun i hi => ?_
      rw [not_not.1 (Finset.mem_filter.1 hi).2]
      simp
  rw [key hE hE2, key hF hF2, h]

lemma two_charpoly {n : ℕ} {E1 E2 F1 F2 : Matrix (Fin n) (Fin n) ℝ} {a1 a2 : ℝ} (h1 : a1 ≠ 0)
    (h2 : a2 ≠ 0) (hE : E1 * E2 = 0) (hF : F1 * F2 = 0) (e1 : E1.charpoly = F1.charpoly)
    (e2 : E2.charpoly = F2.charpoly) :
    (a1 • E1 + a2 • E2).charpoly = (a1 • F1 + a2 • F2).charpoly := by
  have key : ∀ {A B : Matrix (Fin n) (Fin n) ℝ}, A * B = 0 → ∀ x : ℝ, x ≠ 0 →
      (a1 • A + a2 • B).charpoly.eval x = (a1 ^ n * A.charpoly.eval (x / a1)) *
        ((a2 / x) ^ n * B.charpoly.eval (x / a2)) := by
    intro A B hAB x hx
    have sc : ∀ c : ℝ, Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) ℝ) := fun c => by
      rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    have hd : ∀ (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ), c ^ n * Q.det = (c • Q).det := fun c Q => by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.eval_charpoly, hd, hd, ← Matrix.det_mul]
    congr 1
    rw [sc, sc, sc, smul_sub, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ h1,
      div_mul_div_cancel₀ hx, div_self h2, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAB, smul_zero,
      sub_zero, smul_smul]
    rw [div_mul_cancel₀ _ hx, one_mul, one_mul]
    module
  refine poly_eq_of_ne 0 fun x hx => ?_
  rw [key hE x hx, key hF x hx, e1, e2]

/-- The polarized Jacobi operator with its symmetries. -/
lemma bil {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (∀ u v, T u v = T v u) ∧ (∀ u v, (T u v).transpose = T u v) ∧
      ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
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
  exact ⟨T, hTu, hs, ht, hp⟩

/-- Two orthogonal projections. -/
structure Two (a1 a2 : ℝ) (J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s1 : P1.transpose = P1
  s2 : P2.transpose = P2
  i1 : P1 * P1 = P1
  i2 : P2 * P2 = P2
  o12 : P1 * P2 = 0
  o21 : P2 * P1 = 0
  hJ : J = a1 • P1 + a2 • P2

namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma sq (h : Two a1 a2 J P1 P2) : J * J = (a1 * a1) • P1 + (a2 * a2) • P2 := by
  rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]

lemma cube (h : Two a1 a2 J P1 P2) : J * (J * J) = (a1 + a2) • (J * J) - (a1 * a2) • J := by
  rw [h.sq, h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]
  module

lemma rank (h : Two a1 a2 J P1 P2) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) : J.rank = P1.rank + P2.rank := by
  have hQ : (P1 + P2).rank = P1.rank + P2.rank := by
    have e := rank_proj (W := P1 + P2) (by rw [transpose_add, h.s1, h.s2]) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.i1, h.i2, h.o12, h.o21, add_zero, zero_add])
    rw [trace_add, ← rank_proj h.s1 h.i1, ← rank_proj h.s2 h.i2] at e
    exact_mod_cast e
  have e1 : J = J * (P1 + P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero, zero_add]
  have e2 : P1 + P2 = J * (a1⁻¹ • P1 + a2⁻¹ • P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
      zero_add, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  refine le_antisymm ?_ ?_
  · rw [e1, ← hQ]
    exact Matrix.rank_mul_le_right _ _
  · rw [← hQ, e2]
    exact Matrix.rank_mul_le_left _ _

end Two

theorem finalA (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    {α β γ : ℝ} (hα : α ∈ σ) (hβ : β ∈ σ) (hγ : γ ∈ σ) (hβα : β ≠ α) (hγα : γ ≠ α) (hβγ : β ≠ γ)
    (hσ : ∀ f : ℝ → Matrix (Fin 16) (Fin 16) ℝ, ∑ t ∈ σ, f t = f α + (f β + f γ))
    (m4 : m β = 4) (m3 : m γ = 3) {ε : ℝ} (e1 : ε * (β - α) < 0) (e2 : 0 < ε * (γ - α)) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ a b, I a b = I b a := fun a b => congrFun (congrFun
    (transpose_one (n := Fin 16) (α := ℝ)).symm a) b
  let R' : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ε * (R i j k l - α * (I l i * I j k - I l j * I i k))
  obtain ⟨T, hTu, hs, ht, hp⟩ := bil (R := R')
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R j i k l - α * (I l j * I i k - I l i * I j k)))
      linear_combination ε * hR1 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R i j l k - α * (I k i * I j l - I k j * I i l)))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination ε * hR2 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) +
        ε * (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        ε * (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination ε * hR3 i j k l)
  -- the shifted Jacobi operator
  have hsh : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → T u u =
      ε • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u)) := by
    intro u hu
    rw [hTu]
    ext l i
    have e1 : ∑ j, ∑ k, u j * u k * I j k = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [I, Matrix.one_apply]
    have e2 : ∑ j, ∑ k, u j * u k * (I l j * I i k) = u l * u i := by
      simp [I, Matrix.one_apply]
    simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have e3 : ∑ j, ∑ k, u j * u k * R' i j k l = ε * ((∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (ε * (R i j k l - α * (I l i * I j k - I l j * I i k))) = _
      ring
    rw [e3, e1, e2, mul_one]
  have hsum := hσ
  have hrk : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).rank = m t := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t htσ
    have e := rank_proj k1 k2
    rw [k3] at e
    exact_mod_cast e
  have hJu : ∀ u : Fin 16 → ℝ,
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
    intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hR1 j i k l]
      ring
    linarith
  have hTwo : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → Two (ε * (β - α)) (ε * (γ - α)) (T u u) (E β u) (E γ u) := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 β hβ).2.1, (k1 γ hγ).2.1, k2 β hβ γ hγ hβγ, k2 γ hγ β hβ hβγ.symm, ?_⟩
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        α • E α u + (β • E β u + γ • E γ u) := by
      rw [← hsum fun t => t • E t u]
      have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
          Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
        simp
      conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2
    rw [hsh u hu, e, ← k3, hsum fun t => E t u]
    module
  obtain ⟨a1, ha1⟩ : ∃ a, a = ε * (β - α) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = ε * (γ - α) := ⟨_, rfl⟩
  have h1 : a1 < 0 := ha1 ▸ e1
  have h2 : 0 < a2 := ha2 ▸ e2
  have h12 : a1 ≠ a2 := (h1.trans h2).ne
  rw [← ha1, ← ha2] at hTwo
  have hTs : ∀ (r : ℝ) v, T (r • v) (r • v) = (r * r) • T v v := fun r v => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  have hr : ∀ u, u ≠ 0 → (T u u).rank = 7 := by
    intro u hu
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
    rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (hTwo v hv).rank h1.ne h2.ne', hrk β hβ v hv, hrk γ hγ v hv, m4, m3]
  have hnn : ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → (r • v) ⬝ᵥ (r • v) = r * r := by
    intro r v hv
    rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
  have hcub : ∀ w, T w w * (T w w * T w w) = ((a1 + a2) * (w ⬝ᵥ w)) • (T w w * T w w) -
      ((a1 * a2) * (w ⬝ᵥ w) ^ 2) • T w w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
    rw [hTs, hnn r v hv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (hTwo v hv).cube]
    module
  have hE0 : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).mulVec u = 0 := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t htσ, (k1 t htσ).2.1]
      intro s hs hst
      exact k2 t htσ s hs (Ne.symm hst)
    rw [← e1, k3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, hu]
    simp
  have hker : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0 := by
    intro u hu
    rw [(hTwo u hu).hJ, add_mulVec, smul_mulVec, smul_mulVec, hE0 β hβ u hu, hE0 γ hγ u hu, smul_zero, smul_zero, add_zero]
  obtain ⟨X, hX1⟩ : ∃ X : Fin 16 → ℝ, X ⬝ᵥ X = 1 := ⟨Pi.single 0 1, by simp⟩
  have hX : X ≠ 0 := by rintro rfl; simp at hX1
  -- a vector in the range of each projection
  have hsign : ∀ (P Q : Matrix (Fin 16) (Fin 16) ℝ) (a b : ℝ), P * P = P → Q * P = 0 → P.rank ≠ 0 → T X X = a • P + b • Q →
      ∃ v, 0 < v ⬝ᵥ v ∧ (T X X).mulVec v = a • v := by
    intro P Q a b p1 p2 p3 p4
    obtain ⟨z, hz⟩ : ∃ z, P.mulVec z ≠ 0 := by
      by_contra hh
      push Not at hh
      apply p3
      have : P = 0 := Matrix.toLin'.injective (LinearMap.ext fun z => by rw [toLin'_apply, hh z]; simp)
      rw [this, Matrix.rank_zero]
    refine ⟨P.mulVec z, lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h => hz (dotProduct_self_eq_zero.1 h.symm)), ?_⟩
    rw [p4, add_mulVec, smul_mulVec, smul_mulVec, mulVec_mulVec, mulVec_mulVec, p1, p2, zero_mulVec, smul_zero, add_zero]
  have HX := hTwo X hX1
  obtain ⟨v1, v1p, v1e⟩ := hsign (E β X) (E γ X) a1 a2 HX.i1 HX.o21 (by rw [hrk β hβ X hX1, m4]; norm_num) HX.hJ
  obtain ⟨v2, v2p, v2e⟩ := hsign (E γ X) (E β X) a2 a1 HX.i2 HX.o12 (by rw [hrk γ hγ X hX1, m3]; norm_num)
    (HX.hJ.trans (add_comm _ _))
  obtain ⟨e, M, he, hM⟩ := global7 T hs ht hp hr (mul_ne_zero h1.ne h2.ne') hcub hX
    ⟨v2, by rw [v2e, smul_dotProduct, smul_eq_mul]; exact mul_pos h2 v2p⟩ ⟨v1, by rw [v1e, smul_dotProduct, smul_eq_mul]; exact mul_neg_of_neg_of_pos h1 v1p⟩
  obtain ⟨L, hLd⟩ : ∃ L : Matrix (Fin 7) (Fin 7) ℝ, L = diagonal fun t => 1 / e t := ⟨_, rfl⟩
  rw [← hLd] at hM
  have hLt : L.transpose = L := by rw [hLd]; exact diagonal_transpose _
  have hrk7 : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = 7 := by
    intro u hu
    rw [← hM]
    exact hr u (by rintro rfl; simp at hu)
  have hP : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = (T X X).charpoly := by
    intro u hu
    have H := hTwo u hu
    rw [← hM, H.hJ, HX.hJ]
    exact two_charpoly h1.ne h2.ne' H.o12 HX.o12
      (proj_charpoly H.s1 H.i1 HX.s1 HX.i1 ((hrk β hβ u hu).trans (hrk β hβ X hX1).symm))
      (proj_charpoly H.s2 H.i2 HX.s2 HX.i2 ((hrk γ hγ u hu).trans (hrk γ hγ X hX1).symm))
  have hpl := peel7 (n := 16) (p := 7) (by norm_num) a1 h1.ne L M (T X X).charpoly hLt hrk7 hP (by
      refine (eig_iff _ _).2 ⟨v1, fun h0 => by simp [h0] at v1p, ?_⟩
      exact v1e) (by
      intro x hx0 hx
      obtain ⟨v, hv0, hv⟩ := (eig_iff _ _).1 hx
      -- the cubic relation gives the possible eigenvalues
      have c := congrArg (fun Q => Q.mulVec v) HX.cube
      simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_smul, smul_smul] at c
      have c2 : (x * (x - a1) * (x - a2)) • v = 0 := by linear_combination (norm := module) c
      have c3 := (smul_eq_zero.1 c2).resolve_right hv0
      rcases mul_eq_zero.1 c3 with c4 | c4
      · rcases mul_eq_zero.1 c4 with c5 | c5
        · exact absurd c5 hx0
        · rw [sub_eq_zero.1 c5]
      · rw [sub_eq_zero.1 c4]
        exact (inv_lt_zero.2 h1).le.trans (inv_pos.2 h2).le) (by
      intro u hu r hre
      have H := hTwo u hu
      rw [← hM] at hre
      have k : (1 - a1⁻¹ • T u u).rank ≤ 12 := by
        have z : (1 - a1⁻¹ • T u u) * E β u = 0 := by
          rw [H.hJ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, H.i1, H.o21,
            smul_zero, add_zero, smul_smul, inv_mul_cancel₀ h1.ne, one_smul, sub_self]
        have := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
        rw [hrk β hβ u hu, m4, Fintype.card_fin] at this
        omega
      have : r ≤ 3 := by omega
      interval_cases r <;> norm_num)
  obtain ⟨c, J, -, hJ2, hJ3⟩ := factor7 L M _ hLt hrk7 hP (fun u hu => by rw [← hM]; exact hker u hu) hpl
  have hne : a1 * (a1 - a2) ≠ 0 := mul_ne_zero h1.ne (sub_ne_zero.2 h12)
  have hEβ : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → E β u =
      ∑ s, ((a1 * (a1 - a2))⁻¹ * (c s * c s - a2 * c s)) • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    intro u hu
    have H := hTwo u hu
    have e1 : T u u = ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
      rw [hM]; exact hJ3 u hu
    have e2 : T u u * T u u = ∑ s, (c s * c s) • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
      rw [e1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      · rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, smul_smul]
        have : (J s).mulVec u ⬝ᵥ (J s).mulVec u = 1 := (hJ2 s s u).trans ((if_pos rfl).trans hu)
        rw [this, one_smul]
      · intro t _ hts
        rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
        have : (J s).mulVec u ⬝ᵥ (J t).mulVec u = 0 := (hJ2 s t u).trans (if_neg (Ne.symm hts))
        rw [this, zero_smul]
        simp
    have e3 : E β u = (a1 * (a1 - a2))⁻¹ • (T u u * T u u - a2 • T u u) := by
      rw [eq_inv_smul_iff₀ hne, H.sq, H.hJ]
      module
    rw [e3, e2, e1, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    module
  obtain ⟨k, hk⟩ : ∃ k : Fin 7 → ℝ, k = fun s => (a1 * (a1 - a2))⁻¹ * (c s * c s - a2 * c s) := ⟨_, rfl⟩
  refine ⟨β, hβ, fun i l j n => ∑ s, k s * (J s l j * J s i n), fun u hu => ?_⟩
  rw [hEβ u hu]
  ext l i
  simp only [of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mulVec,
    dotProduct]
  have e : ∀ s, k s * ((∑ j, J s l j * u j) * ∑ n, J s i n * u n) =
      ∑ j, ∑ n, u j * u n * (k s * (J s l j * J s i n)) := by
    intro s
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have e' := fun s => (congrFun hk s) ▸ e s
  simp only [e']
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  simp only [hk]
 
theorem finalB (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (hc : σ.card = 3) (hm : ∀ t ∈ σ, 3 ≤ m t ∧ m t ≤ 8)
    (h8 : ∃ α ∈ σ, m α = 8 ∧ (∃ β ∈ σ, β < α) ∧ ∃ γ ∈ σ, α < γ) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨α, hα, hα8, ⟨β, hβ, hβα⟩, γ, hγ, hαγ⟩ := h8
  have hβγ : β ≠ γ := (hβα.trans hαγ).ne
  have hσ : σ = {α, β, γ} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hc, Finset.card_eq_three.2 ⟨α, β, γ, hβα.ne', hαγ.ne, hβγ, rfl⟩]
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + f γ) := by
    intro f
    rw [hσ, Finset.sum_insert (by simp [hβα.ne', hαγ.ne]), Finset.sum_pair hβγ]
  have hm15 : m α + (m β + m γ) = 15 := by
    have he : (Pi.single 0 1 : Fin 16 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    obtain ⟨k1, -, k3⟩ := h _ he
    have e1 := congrArg Matrix.trace k3
    rw [hsum fun t => E t _, trace_add, trace_add, (k1 α hα).2.2.1, (k1 β hβ).2.2.1,
      (k1 γ hγ).2.2.1, trace_sub, trace_one, trace_vecMulVec, he, Fintype.card_fin] at e1
    have e2 : ((m α + (m β + m γ) : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by
      push_cast
      rw [e1]
      norm_num
    exact_mod_cast e2
  have b3 := (hm β hβ).1
  have g3 := (hm γ hγ).1
  have : (m β = 4 ∧ m γ = 3) ∨ (m γ = 4 ∧ m β = 3) := by omega
  rcases this with ⟨m4, m3⟩ | ⟨m4, m3⟩
  · exact finalA R σ m E hR h hα hβ hγ hβα.ne hαγ.ne' hβγ hsum m4 m3 (ε := 1) (by linarith) (by linarith)
  · exact finalA R σ m E hR h hα hγ hβ hαγ.ne' hβα.ne hβγ.symm (fun f => by rw [hsum, add_comm (f β)]) m4 m3 (ε := -1)
      (by linarith) (by linarith)
end fin12
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.OZ

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro R σ m E hR h hc hm h8
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.OZ.finalB R σ m E hR h hc hm h8
