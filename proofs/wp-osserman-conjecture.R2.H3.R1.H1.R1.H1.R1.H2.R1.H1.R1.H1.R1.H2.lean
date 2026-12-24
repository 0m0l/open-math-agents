import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Dimension 16, tangent Jacobi eigenvalues of multiplicities nine, three and three.

* Shift by the eigenvalue of multiplicity nine: the Jacobi operators get constant rank six.
* The cubic relation of the shifted operator bounds the kernel of the map k -> T(y,k)X on ker T(X,X)
  by three, so its rank is at least seven. This holds for eigenvalues of any sign.
* A dimension count gives a basis with regular vectors and regular lines, and along regular lines the
  local linear factorizations add. This gives T(u,u) = m(u) D m(u)^T with m linear.
* The diagonal form of this factorization writes each eigenprojection as a sum of outer products of
  linear vector fields, so it is quadratic in u.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K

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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.diagonal :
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

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg
open Matrix

/-- The defect of additivity vanishes. -/
lemma triple {n p : ℕ} (hnp : 3 * p ≤ n + 2) {C Y Z : Matrix (Fin n) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {C' : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hC : C' * C = 1) (hE : E.transpose = E)
    (hB : ∀ v, Y.transpose.mulVec v = 0 → E.mulVec v ⬝ᵥ v = 0)
    (hsY : ∀ (t : ℝ) y, ∃ a, C.transpose.mulVec a = 0 ∧ (Y + t • Z).transpose.mulVec a = y)
    (hsZ : ∀ y, ∃ a, C.transpose.mulVec a = 0 ∧ Z.transpose.mulVec a = y)
    (hABC : ∀ v, C.transpose.mulVec v = 0 → Y.transpose.mulVec v = 0 → Z.transpose.mulVec v = 0 →
      v = 0) {G : Set ℝ} (hG : G.Infinite)
    (h : ∀ t ∈ G, t ≠ 0 ∧ ∃ S : Matrix (Fin p) (Fin p) ℝ, S.transpose = -S ∧
      t • E = (Y + t • Z) * S.transpose * C.transpose + C * S * (Y + t • Z).transpose +
        C * S * D * S.transpose * C.transpose) : E = 0 := by
  have hCt : C.transpose * C'.transpose = 1 := by rw [← transpose_mul, hC, transpose_one]
  have hsY0 : ∀ y, ∃ a, C.transpose.mulVec a = 0 ∧ Y.transpose.mulVec a = y := by
    intro y
    obtain ⟨a, h1, h2⟩ := hsY 0 y
    exact ⟨a, h1, by rwa [zero_smul, add_zero] at h2⟩
  have hsC : ∀ w, ∃ a, Y.transpose.mulVec a = 0 ∧ C.transpose.mulVec a = w := by
    intro w
    obtain ⟨k, h1, h2⟩ := hsY0 (Y.transpose.mulVec (C'.transpose.mulVec w))
    refine ⟨C'.transpose.mulVec w - k, by rw [mulVec_sub, h2, sub_self], ?_⟩
    rw [mulVec_sub, h1, sub_zero, mulVec_mulVec, hCt, one_mulVec]
  have hAB : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ C.transpose.mulVec a = 0 ∧
      Y.transpose.mulVec b = 0 := by
    intro v
    obtain ⟨a, h1, h2⟩ := hsY0 (Y.transpose.mulVec v)
    exact ⟨a, v - a, by abel, h1, by rw [mulVec_sub, h2, sub_self]⟩
  choose! ht S hS hSE using h
  -- the common kernel
  let K : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.ker (C.transpose.mulVecLin.prod Y.transpose.mulVecLin)
  have hK : ∀ v ∈ K, C.transpose.mulVec v = 0 ∧ Y.transpose.mulVec v = 0 := fun v hv => by
    have h1 : (C.transpose.mulVecLin.prod Y.transpose.mulVecLin) v = 0 := hv
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hKn : n ≤ Module.finrank ℝ K + 2 * p := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (C.transpose.mulVecLin.prod Y.transpose.mulVecLin)
    have h2 := Submodule.finrank_le (LinearMap.range
      (C.transpose.mulVecLin.prod Y.transpose.mulVecLin))
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
    rw [Module.finrank_fin_fun] at h1
    show n ≤ Module.finrank ℝ (LinearMap.ker _) + 2 * p
    omega
  let W : Submodule ℝ (Fin p → ℝ) := LinearMap.range (Z.transpose.mulVecLin.comp K.subtype)
  have hW : p ≤ Module.finrank ℝ W + 2 := by
    have : Module.finrank ℝ W = Module.finrank ℝ K := by
      refine LinearMap.finrank_range_of_inj ?_
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      exact Subtype.ext (hABC v.1 (hK v.1 v.2).1 (hK v.1 v.2).2 hv)
    omega
  have tr : ∀ (t : ℝ) (v : Fin n → ℝ), (Y + t • Z).transpose.mulVec v =
      Y.transpose.mulVec v + t • Z.transpose.mulVec v := by
    intro t v
    rw [transpose_add, transpose_smul, add_mulVec, smul_mulVec]
  have hSW : ∀ t ∈ G, ∀ w ∈ W, (S t).mulVec w = 0 := by
    have form : ∀ t ∈ G, ∀ a, Y.transpose.mulVec a = 0 →
        2 * t * (C.transpose.mulVec a ⬝ᵥ (S t).mulVec (Z.transpose.mulVec a)) +
          (S t * D * (S t).transpose).mulVec (C.transpose.mulVec a) ⬝ᵥ C.transpose.mulVec a = 0 := by
      intro t htG a ha
      have e := congrArg (fun R => R.mulVec a ⬝ᵥ a) (hSE t htG)
      have e0 : (Y + t • Z).transpose.mulVec a = t • Z.transpose.mulVec a := by
        rw [tr, ha, zero_add]
      have c1 : ((Y + t • Z) * (S t).transpose * C.transpose).mulVec a ⬝ᵥ a =
          t * (C.transpose.mulVec a ⬝ᵥ (S t).mulVec (Z.transpose.mulVec a)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, adj, e0, dotProduct_smul, smul_eq_mul, adj,
          transpose_transpose]
      have c2 : (C * S t * (Y + t • Z).transpose).mulVec a ⬝ᵥ a =
          t * (C.transpose.mulVec a ⬝ᵥ (S t).mulVec (Z.transpose.mulVec a)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, adj, e0, mulVec_smul, smul_dotProduct, smul_eq_mul,
          dotProduct_comm]
      have c3 : (C * S t * D * (S t).transpose * C.transpose).mulVec a ⬝ᵥ a =
          (S t * D * (S t).transpose).mulVec (C.transpose.mulVec a) ⬝ᵥ C.transpose.mulVec a := by
        rw [← adj, mulVec_mulVec, mulVec_mulVec]
        simp only [Matrix.mul_assoc]
      simp only [add_mulVec _ _ a, add_dotProduct, c1, c2, c3, smul_mulVec, smul_dotProduct,
        hB _ ha, smul_zero] at e
      linear_combination -e
    rintro t htG w ⟨k, rfl⟩
    obtain ⟨k1, k2⟩ := hK k.1 k.2
    show (S t).mulVec (Z.transpose.mulVec k.1) = 0
    refine dotProduct_self_eq_zero.1 ?_
    obtain ⟨a, ha, hw⟩ := hsC ((S t).mulVec (Z.transpose.mulVec k.1))
    have f1 := form t htG a ha
    have f2 := form t htG (a + k.1) (by rw [mulVec_add, ha, k2, add_zero])
    rw [mulVec_add C.transpose, k1, add_zero, mulVec_add Z.transpose, mulVec_add (S t),
      dotProduct_add, hw] at f2
    rw [hw] at f1
    have f3 : 2 * t * ((S t).mulVec (Z.transpose.mulVec k.1) ⬝ᵥ
        (S t).mulVec (Z.transpose.mulVec k.1)) = 0 := by linear_combination f2 - f1
    exact (mul_eq_zero.1 f3).resolve_left (mul_ne_zero two_ne_zero (ht t htG))
  have eA : ∀ t ∈ G, ∀ v, C.transpose.mulVec v = 0 → t • C'.mulVec (E.mulVec v) =
      (S t).mulVec (Y.transpose.mulVec v) + t • (S t).mulVec (Z.transpose.mulVec v) := by
    intro t htG v hv
    have e := congrArg (fun R => C'.mulVec (R.mulVec v)) (hSE t htG)
    simp only [smul_mulVec, mulVec_smul, add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add,
      add_zero, tr] at e
    rw [e, mulVec_mulVec, hC, one_mulVec, mulVec_add, mulVec_smul]
  by_cases hz : ∃ t ∈ G, S t = 0
  · obtain ⟨t, htG, h0⟩ := hz
    have e1 : ∀ v, C.transpose.mulVec v = 0 → E.mulVec v = 0 := by
      intro v hv
      have e := congrArg (fun R => R.mulVec v) (hSE t htG)
      simp only [h0, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_mulVec,
        zero_mulVec] at e
      exact (smul_eq_zero.1 e).resolve_left (ht t htG)
    refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B.eq_of_quad hE transpose_zero fun v => ?_
    obtain ⟨a, b, rfl, ha, hb⟩ := hAB v
    have e2 : E.mulVec b ⬝ᵥ a = 0 := by rw [adj, hE, e1 a ha, dotProduct_zero]
    rw [mulVec_add, e1 a ha, zero_add, dotProduct_add, e2, hB b hb, zero_mulVec, zero_dotProduct,
      add_zero]
  push Not at hz
  exfalso
  obtain ⟨t1, ht1⟩ := hG.nonempty
  obtain ⟨t2, ht2, h2⟩ := hG.exists_notMem_finset {t1}
  obtain ⟨t3, ht3, h3⟩ := hG.exists_notMem_finset {t1, t2}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at h2 h3
  obtain ⟨ω, hω⟩ : ∃ ω, ω = S t1 := ⟨_, rfl⟩
  have w0 : ω ≠ 0 := hω ▸ hz t1 ht1
  have w1 : ω.transpose = -ω := hω ▸ hS t1 ht1
  have w2 : ∀ t ∈ G, ∃ s : ℝ, S t = s • ω := fun t htG =>
    prop_of_codim_two (hS t htG) w1 W hW (hSW t htG) (hω ▸ hSW t1 ht1) w0
  choose! s hs using w2
  have s0 : ∀ t ∈ G, s t ≠ 0 := fun t htG h0 => hz t htG (by rw [hs t htG, h0, zero_smul])
  have eB : ∀ t ∈ G, ∀ v, C.transpose.mulVec v = 0 → (t / s t) • C'.mulVec (E.mulVec v) =
      ω.mulVec (Y.transpose.mulVec v) + t • ω.mulVec (Z.transpose.mulVec v) := by
    intro t htG v hv
    have e := eA t htG v hv
    rw [hs t htG, smul_mulVec, smul_mulVec, smul_comm t (s t), ← smul_add] at e
    rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ (s0 t htG), one_smul]
  have d : t1 - t2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  obtain ⟨β, hβ⟩ : ∃ β, β = (t1 / s t1 - t2 / s t2) / (t1 - t2) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = t1 / s t1 - t1 * β := ⟨_, rfl⟩
  have eq : ∀ v, C.transpose.mulVec v = 0 → ω.mulVec (Z.transpose.mulVec v) =
      β • C'.mulVec (E.mulVec v) := by
    intro v hv
    have a1 := eB t1 ht1 v hv
    have a2 := eB t2 ht2 v hv
    have a3 : (t1 - t2) • ω.mulVec (Z.transpose.mulVec v) =
        (t1 / s t1 - t2 / s t2) • C'.mulVec (E.mulVec v) := by
      rw [sub_smul, sub_smul, a1, a2]
      abel
    rw [hβ, div_eq_inv_mul, mul_smul, ← a3, smul_smul, inv_mul_cancel₀ d, one_smul]
  have ep : ∀ v, C.transpose.mulVec v = 0 → ω.mulVec (Y.transpose.mulVec v) =
      α • C'.mulVec (E.mulVec v) := by
    intro v hv
    have a1 := eB t1 ht1 v hv
    rw [eq v hv, smul_smul] at a1
    rw [hα, sub_smul, a1, add_sub_cancel_right]
  obtain ⟨y, hy⟩ : ∃ y, ω.mulVec y ≠ 0 := by
    by_contra hno
    push Not at hno
    refine w0 (Matrix.ext fun i j => ?_)
    have := congrFun (hno (Pi.single j 1)) i
    simpa using this
  obtain ⟨v2, hv2, hv2'⟩ := hsZ y
  have β0 : β ≠ 0 := fun h0 => hy (by rw [← hv2', eq v2 hv2, h0, zero_smul])
  obtain ⟨v, hv, hv'⟩ := hsY (-α / β) y
  refine hy ?_
  rw [← hv', tr, mulVec_add, mulVec_smul, ep v hv, eq v hv, smul_smul, ← add_smul]
  have : α + -α / β * β = 0 := by rw [div_mul_cancel₀ _ β0]; ring
  rw [this, zero_smul]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

section Glue6
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)


lemma halve {A B : Matrix (Fin n) (Fin n) ℝ} (h : (2 : ℝ) • A = B + B) : A = B := by
  rw [← two_smul ℝ] at h
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

/-- Regularity of u with respect to X. -/
def Reg (X u : Fin n → ℝ) : Prop :=
  ∀ y, (T X X).mulVec y ≠ 0 → ∃ κ, (T X X).mulVec κ = 0 ∧ (T X u).mulVec y ⬝ᵥ κ ≠ 0

include hr in
/-- At a regular point the factor maps the kernel at X onto everything. -/
lemma reg_surj {X u : Fin n → ℝ} (hX : X ≠ 0) {C M : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det) (h0 : T X X = C * D * C.transpose)
    (hM : (2 : ℝ) • T X u = C * D * M.transpose + M * D * C.transpose) (hu : Reg T X u)
    (y : Fin ν → ℝ) : ∃ a, C.transpose.mulVec a = 0 ∧ M.transpose.mulVec a = y := by
  obtain ⟨C', hC⟩ := fac_inj (hr X hX) h0
  have hCt : C.transpose * C'.transpose = 1 := by rw [← transpose_mul, hC, transpose_one]
  let P : Submodule ℝ (Fin ν → ℝ) :=
    (LinearMap.ker C.transpose.mulVecLin).map M.transpose.mulVecLin
  suffices hP : P = ⊤ by
    have : y ∈ P := by rw [hP]; trivial
    obtain ⟨a, h1, h2⟩ := this
    exact ⟨a, h1, h2⟩
  by_contra hP
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top P (lt_top_iff_ne_top.2 hP)
  let x : Fin ν → ℝ := fun i => f (Pi.single i 1)
  have hx : ∀ z, f z = x ⬝ᵥ z := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (z i) : Fin ν → ℝ) = z i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hx0 : x ≠ 0 := fun h => hf (LinearMap.ext fun z => by rw [hx, h, zero_dotProduct]; rfl)
  have k0 : D.mulVec (C.transpose.mulVec (C'.transpose.mulVec (D⁻¹.mulVec x))) = x := by
    rw [mulVec_mulVec (D⁻¹.mulVec x), hCt, one_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hD,
      one_mulVec]
  obtain ⟨κ, h1, h2⟩ := hu (C'.transpose.mulVec (D⁻¹.mulVec x)) (by
    rw [h0, ← mulVec_mulVec, ← mulVec_mulVec, k0]
    intro h
    apply hx0
    have := congrArg (fun z => C'.mulVec z) h
    simpa only [mulVec_mulVec, hC, one_mulVec, mulVec_zero] using this)
  have h3 : C.transpose.mulVec κ = 0 := fac_ker (hr X hX) hD h0 h1
  have h4 : x ⬝ᵥ M.transpose.mulVec κ = 0 := by
    rw [← hx]
    exact hle ⟨κ, h3, rfl⟩
  have h5 := congrArg (fun R => R.mulVec (C'.transpose.mulVec (D⁻¹.mulVec x)) ⬝ᵥ κ) hM
  simp only [smul_mulVec, add_mulVec, smul_dotProduct, add_dotProduct] at h5
  rw [← mulVec_mulVec, ← mulVec_mulVec, adj C, h3, dotProduct_zero, ← mulVec_mulVec, ← mulVec_mulVec, k0,
    adj M, h4, add_zero, smul_eq_mul] at h5
  exact h2 ((mul_eq_zero.1 h5).resolve_left two_ne_zero)

include hs ht hp hr

/-- Extension of the factor at X to one more point. -/
lemma ext_factor (hn : 2 * ν < n) {X : Fin n → ℝ} (hX : X ≠ 0) {C : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hU : IsUnit D.det)
    (h0 : T X X = C * D * C.transpose) {Y : Fin n → ℝ} (hY : Y ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin ν) ℝ, T Y Y = M * D * M.transpose ∧
      (2 : ℝ) • T X Y = C * D * M.transpose + M * D * C.transpose := by
  obtain ⟨w, hw, hw1, hw2⟩ := common2 hn (hr X hX) (hr Y hY)
  have k1 := dual T hs ht hp hr hX hw1
  have k2 := dual T hs ht hp hr hY hw2
  obtain ⟨m, hm1, hm2⟩ := local_norm T hs ht hp hr hX hU h0 hw k1
  refine ⟨m Y, halve (hm2 _ _ k2 k2), ?_⟩
  rw [hm2 _ _ k1 k2, hm1]

/-- Additivity on a pair of points, also when the three kernels have no common vector. -/
lemma pair_add (hn : 2 * ν < n) (hn' : 3 * ν ≤ n + 2) {X : Fin n → ℝ} (hX : X ≠ 0)
    {C : Matrix (Fin n) (Fin ν) ℝ} {D : Matrix (Fin ν) (Fin ν) ℝ} (hU : IsUnit D.det)
    (hDs : D.transpose = D) (h0 : T X X = C * D * C.transpose) {Y Z : Fin n → ℝ}
    (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (rY : ∀ t : ℝ, Reg T X (Y + t • Z)) (rZ : Reg T X Z)
    {M N : Matrix (Fin n) (Fin ν) ℝ} (hM : T Y Y = M * D * M.transpose)
    (hN : T Z Z = N * D * N.transpose)
    (hM2 : (2 : ℝ) • T X Y = C * D * M.transpose + M * D * C.transpose)
    (hN2 : (2 : ℝ) • T X Z = C * D * N.transpose + N * D * C.transpose) :
    (2 : ℝ) • T Y Z = M * D * N.transpose + N * D * M.transpose := by
  have sY := fun t : ℝ => reg_surj T hr hX hU h0 (M := M + t • N) (by
    rw [map_add, map_smul, smul_add, smul_comm (2 : ℝ) t, hM2, hN2]
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add]
    abel) (rY t)
  have sZ := reg_surj T hr hX hU h0 hN2 rZ
  have sY0 : ∀ y, ∃ a, C.transpose.mulVec a = 0 ∧ M.transpose.mulVec a = y := fun y => by
    obtain ⟨a, h1, h2⟩ := sY 0 y
    exact ⟨a, h1, by rwa [zero_smul, add_zero] at h2⟩
  have kX' : ∀ {v}, C.transpose.mulVec v = 0 → (T X X).mulVec v = 0 :=
    fun h => by rw [h0, ← mulVec_mulVec, h, mulVec_zero]
  have kY' : ∀ {v}, M.transpose.mulVec v = 0 → (T Y Y).mulVec v = 0 :=
    fun h => by rw [hM, ← mulVec_mulVec, h, mulVec_zero]
  have kZ' : ∀ {v}, N.transpose.mulVec v = 0 → (T Z Z).mulVec v = 0 :=
    fun h => by rw [hN, ← mulVec_mulVec, h, mulVec_zero]
  have gY : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0 := by
    intro v
    obtain ⟨a, h1, h2⟩ := sY0 (M.transpose.mulVec v)
    exact ⟨a, v - a, by abel, kX' h1, kY' (by rw [mulVec_sub, h2, sub_self])⟩
  have gZ : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Z Z).mulVec b = 0 := by
    intro v
    obtain ⟨a, h1, h2⟩ := sZ (N.transpose.mulVec v)
    exact ⟨a, v - a, by abel, kX' h1, kZ' (by rw [mulVec_sub, h2, sub_self])⟩
  by_cases hc : ∃ w, w ≠ 0 ∧ (T X X).mulVec w = 0 ∧ (T Y Y).mulVec w = 0 ∧ (T Z Z).mulVec w = 0
  · obtain ⟨w, hw, hw1, hw2, hw3⟩ := hc
    have k1 := dual T hs ht hp hr hX hw1
    have k2 := dual T hs ht hp hr hY hw2
    have k3 := dual T hs ht hp hr hZ hw3
    obtain ⟨m, hm1, hm2⟩ := local_norm T hs ht hp hr hX hU h0 hw k1
    have u1 : m Y = M := by
      refine uniq (hr X hX) (hr Y hY) gY hU h0 (halve (hm2 _ _ k2 k2)) hM ?_
      have := hm2 _ _ k1 k2
      rw [hm1] at this
      rw [← this, hM2]
    have u2 : m Z = N := by
      refine uniq (hr X hX) (hr Z hZ) gZ hU h0 (halve (hm2 _ _ k3 k3)) hN ?_
      have := hm2 _ _ k1 k3
      rw [hm1] at this
      rw [← this, hN2]
    rw [hm2 _ _ k2 k3, u1, u2]
  obtain ⟨C', hC⟩ := fac_inj (hr X hX) h0
  have hCt : C.transpose * C'.transpose = 1 := by rw [← transpose_mul, hC, transpose_one]
  have hG : {t : ℝ | t ≠ 0 ∧ Y + t • Z ≠ 0}.Infinite := by
    have h1 : {t : ℝ | t ≠ 0 ∧ Y + t • Z ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, (line_ne (Y := Z) hY).filter_mono nhdsWithin_le_nhds]
        with t a b
      exact ⟨a, b⟩
    intro hf
    exact infinite_of_mem_nhds (0 : ℝ) (insert_mem_nhds_iff.2 h1) (hf.insert 0)
  suffices hE : (2 : ℝ) • T Y Z - (M * D * N.transpose + N * D * M.transpose) = 0 from
    sub_eq_zero.1 hE
  refine triple (D := D⁻¹) hn' hC ?_ ?_ sY sZ ?_ hG ?_
  · simp only [transpose_sub, transpose_smul, ht, transpose_add, transpose_mul,
      transpose_transpose, hDs]
    rw [add_comm (N * (D * M.transpose))]
    simp only [Matrix.mul_assoc]
  · intro v hv
    have k := dual T hs ht hp hr hY (kY' hv)
    have e1 : (T Y Z).mulVec v ⬝ᵥ v = 0 := by rw [hp, k, zero_dotProduct]
    rw [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hv, mulVec_zero, add_zero, sub_dotProduct, smul_dotProduct, e1, adj M, hv, dotProduct_zero,
      smul_zero, sub_zero]
  · intro v h1 h2 h3
    by_contra hv
    exact hc ⟨v, hv, kX' h1, kY' h2, kZ' h3⟩
  rintro t ⟨t0, tu⟩
  refine ⟨t0, ?_⟩
  obtain ⟨F, hF1, hF2⟩ := ext_factor T hs ht hp hr hn hX hU h0 tu
  obtain ⟨P, hP⟩ : ∃ P, P = F - (M + t • N) := ⟨_, rfl⟩
  have hFP : F = M + t • N + P := by rw [hP]; abel
  have e1 : C * D * P.transpose + P * D * C.transpose = 0 := by
    have e2 : (2 : ℝ) • T X (Y + t • Z) = (2 : ℝ) • T X Y + t • ((2 : ℝ) • T X Z) := by
      rw [map_add, map_smul, smul_add, smul_comm]
    rw [hF2, hM2, hN2, hFP] at e2
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add] at e2
    rw [← sub_eq_zero] at e2
    rw [← e2]
    abel
  obtain ⟨S, hS⟩ : ∃ S, S = -(D * P.transpose * C'.transpose) := ⟨_, rfl⟩
  have hPS : P * D = C * S := by
    have e2 := congrArg (fun R => R * C'.transpose) e1
    simp only [Matrix.add_mul, Matrix.mul_assoc, hCt, Matrix.mul_one, Matrix.zero_mul] at e2
    rw [hS, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_right e2
  have hPS' : D * P.transpose = S.transpose * C.transpose := by
    have := congrArg transpose hPS
    rwa [transpose_mul, transpose_mul, hDs] at this
  have hP2 : P = C * S * D⁻¹ := by
    rw [← hPS, Matrix.mul_nonsing_inv_cancel_right _ _ hU]
  have hSS : S.transpose = -S := by
    rw [hPS, Matrix.mul_assoc, hPS'] at e1
    have e2 := congrArg (fun R => C' * R * C'.transpose) e1
    have e3 : C' * (C * (S.transpose * C.transpose) + C * S * C.transpose) * C'.transpose =
        (C' * C) * S.transpose * (C.transpose * C'.transpose) +
          (C' * C) * S * (C.transpose * C'.transpose) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [e3, hC, hCt, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at e2
    exact eq_neg_of_add_eq_zero_left e2
  refine ⟨S, hSS, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M + t • N := ⟨_, rfl⟩
  have e4 : t • ((2 : ℝ) • T Y Z) = F * D * F.transpose - M * D * M.transpose -
      (t * t) • (N * D * N.transpose) := by
    rw [← hF1, pencil_expand T hs, ← hM, ← hN, smul_smul, mul_comm t 2]
    abel
  have e5 : F * D * F.transpose = A * D * A.transpose + (A * S.transpose * C.transpose +
      C * S * A.transpose + C * S * D⁻¹ * S.transpose * C.transpose) := by
    have f1 : A * D * P.transpose = A * S.transpose * C.transpose := by
      rw [Matrix.mul_assoc, hPS', Matrix.mul_assoc]
    have f2 : P * D * P.transpose = C * S * D⁻¹ * S.transpose * C.transpose := by
      nth_rw 1 [hP2]
      rw [Matrix.mul_assoc _ D, hPS']
      simp only [Matrix.mul_assoc]
    rw [hFP, ← hA, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      f1, f2, hPS]
    abel
  have e6 : A * D * A.transpose = M * D * M.transpose + t • (M * D * N.transpose +
      N * D * M.transpose) + (t * t) • (N * D * N.transpose) := by
    rw [hA]
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    abel
  rw [smul_sub, e4, e5, e6, ← hA]
  abel

end Glue6

/-- The linear map κ ↦ T(y, κ) X on the kernel at X. -/
def kmap (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
    (X y : Fin 16 → ℝ) : LinearMap.ker (T X X).mulVecLin →ₗ[ℝ] (Fin 16 → ℝ) where
  toFun κ := (T y κ.1).mulVec X
  map_add' a b := by rw [Submodule.coe_add, map_add, add_mulVec]
  map_smul' r a := by rw [Submodule.coe_smul, map_smul, smul_mulVec, RingHom.id_apply]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

lemma contDiff_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {A : E → Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, ContDiff ℝ 1 fun x => A x i j) :
    ContDiff ℝ 1 fun x => (A x).det := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have : ContDiff ℝ 1 fun x => ∏ i, A x (σ i) i := contDiff_prod fun i _ => h _ _
  exact this.const_smul (Equiv.Perm.sign σ)

lemma contDiff_adj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {A : E → Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, ContDiff ℝ 1 fun x => A x i j) (i j : Fin k) :
    ContDiff ℝ 1 fun x => (A x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]
    exact h a b

section Dim
variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = 6)

abbrev Om (X : Fin 16 → ℝ) : Type :=
  (Fin 7 → LinearMap.ker (T X X).mulVecLin) × (Fin 9 → Fin 16 → ℝ)

def rows (X y : Fin 16 → ℝ) (ω : Om T X) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun r => Sum.elim (fun j => (T y (ω.1 j).1).mulVec X) ω.2 (finSumFinEquiv (m := 7) (n := 9)|>.symm r)

/-- A completing family from the dense sequence. -/
lemma dense_rows {X y : Fin 16 → ℝ} (h7 : 7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y))) :
    ∃ k : ℕ, (rows T X y (TopologicalSpace.denseSeq (Om T X) k)).det ≠ 0 := by
  have hcont : Continuous fun ω : Om T X => (rows T X y ω).det := by
    refine Continuous.matrix_det (continuous_matrix fun r c => ?_)
    simp only [rows, of_apply]
    rcases (finSumFinEquiv (m := 7) (n := 9)).symm r with j | j
    · simp only [Sum.elim_inl]
      have h1 : Continuous fun ω : Om T X => kmap T X y (ω.1 j) :=
        (LinearMap.continuous_of_finiteDimensional _).comp ((continuous_apply j).comp continuous_fst)
      exact (continuous_apply c).comp h1
    · simp only [Sum.elim_inr]
      fun_prop
  have hopen : IsOpen {ω : Om T X | (rows T X y ω).det ≠ 0} := isOpen_ne.preimage hcont
  obtain ⟨k, h1⟩ := (TopologicalSpace.denseRange_denseSeq (Om T X)).exists_mem_open hopen (by
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h7
    choose κ hκ using fun j => LinearMap.mem_range.1 (f j).2
    have hv : LinearIndependent ℝ fun j => kmap T X y (κ j) := by
      have := hf.map' (LinearMap.range (kmap T X y)).subtype (Submodule.ker_subtype _)
      have e : (fun j => kmap T X y (κ j)) = (LinearMap.range (kmap T X y)).subtype ∘ f := funext hκ
      rw [e]
      exact this
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range fun j => kmap T X y (κ j)))
    have hQ9 : Module.finrank ℝ Q = 9 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hQ
      rw [finrank_span_eq_card hv, Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
    let b := Module.finBasisOfFinrankEq ℝ Q hQ9
    have hb : LinearIndependent ℝ fun j => (b j : Fin 16 → ℝ) :=
      b.linearIndependent.map' Q.subtype (Submodule.ker_subtype _)
    have hsum := hv.sum_type hb (hQ.disjoint.mono_right (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact (b j).2)))
    refine ⟨(κ, fun j => (b j : Fin 16 → ℝ)), ?_⟩
    have h2 := hsum.comp _ (finSumFinEquiv (m := 7) (n := 9)).symm.injective
    have h3 : IsUnit (rows T X y (κ, fun j => (b j : Fin 16 → ℝ))) := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit]
      exact h2
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero)
  exact ⟨k, h1⟩

/-- The parametrized directions at X. -/
def dir (c : Fin 6 → Fin 16 → ℝ) (i : Fin 6) (x : Fin 5 → ℝ) : Fin 16 → ℝ :=
  c i + ∑ j, x j • c (i.succAbove j)

noncomputable def par (X Y : Fin 16 → ℝ) (c : Fin 6 → Fin 16 → ℝ) (k : ℕ) (i : Fin 6)
    (p : (Fin 5 → ℝ) × (Fin 9 → ℝ) × ℝ) : Fin 16 → ℝ :=
  (rows T X (dir c i p.1) (TopologicalSpace.denseSeq (Om T X) k)).adjugate.mulVec
    (fun r => Sum.elim (fun _ : Fin 7 => (0 : ℝ)) p.2.1 ((finSumFinEquiv (m := 7) (n := 9)).symm r)) -
    p.2.2 • Y

lemma par_smooth (X Y : Fin 16 → ℝ) (c : Fin 6 → Fin 16 → ℝ) (k : ℕ) (i : Fin 6) :
    ContDiff ℝ 1 (par T X Y c k i) := by
  rw [contDiff_pi]
  intro a
  simp only [par, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  refine ContDiff.sub (ContDiff.sum fun r _ => ContDiff.mul (contDiff_adj (fun r c' => ?_) a r) ?_)
    (by fun_prop)
  · simp only [rows, of_apply]
    rcases (finSumFinEquiv (m := 7) (n := 9)).symm r with j | j
    · simp only [Sum.elim_inl, dir, map_add, map_sum, map_smul, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, add_mulVec, sum_mulVec, smul_mulVec, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [Sum.elim_inr]
      exact contDiff_const
  · rcases (finSumFinEquiv (m := 7) (n := 9)).symm r with j | j
    · simp only [Sum.elim_inl]
      exact contDiff_const
    · simp only [Sum.elim_inr]
      fun_prop

include hs ht hp hr in
/-- The points Z with a non-regular point on the line Z + ℝ Y are few. -/
lemma few {X : Fin 16 → ℝ} (hX : X ≠ 0)
    (h7 : ∀ y, (T X X).mulVec y ≠ 0 → 7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y)))
    (Y : Fin 16 → ℝ) : dimH {Z | ∃ ρ : ℝ, ¬ Reg T X (Z + ρ • Y)} ≤ 15 := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (T X X).mulVecLin) (hr X hX)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  have hsub : {Z | ∃ ρ : ℝ, ¬ Reg T X (Z + ρ • Y)} ⊆
      ⋃ q : ℕ × Fin 6, Set.range (par T X Y c q.1 q.2) := by
    rintro Z ⟨ρ, hZ⟩
    unfold Reg at hZ
    push Not at hZ
    obtain ⟨y, hy, hyu⟩ := hZ
    obtain ⟨u, hu⟩ : ∃ u, u = Z + ρ • Y := ⟨_, rfl⟩
    rw [← hu] at hyu
    -- coordinates of y
    let a := b.repr ⟨(T X X).mulVec y, ⟨y, rfl⟩⟩
    have ha : (T X X).mulVec (∑ i, a i • c i) = (T X X).mulVec y := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨(T X X).mulVec y, ⟨y, rfl⟩⟩)
      rw [Submodule.coe_sum] at h1
      rw [mulVec_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [mulVec_smul, Submodule.coe_smul]
      exact congrArg (a i • ·) (hc i)
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      refine hy ?_
      rw [← ha]
      simp [h]
    obtain ⟨x, hx⟩ : ∃ x : Fin 5 → ℝ, x = fun j => (a i)⁻¹ * a (i.succAbove j) := ⟨_, rfl⟩
    have hdir : dir c i x = (a i)⁻¹ • ∑ j, a j • c j := by
      rw [Fin.sum_univ_succAbove _ i, smul_add, smul_smul, inv_mul_cancel₀ hi, one_smul, dir, hx,
        Finset.smul_sum]
      simp only [smul_smul]
    have hd1 : (T X X).mulVec (dir c i x) = (a i)⁻¹ • (T X X).mulVec y := by
      rw [hdir, mulVec_smul, ha]
    have hd0 : (T X X).mulVec (dir c i x) ≠ 0 := by
      rw [hd1]
      exact smul_ne_zero (inv_ne_zero hi) hy
    have hd2 : ∀ κ, (T X X).mulVec κ = 0 → (T X u).mulVec (dir c i x) ⬝ᵥ κ = 0 := by
      intro κ hκ
      have h1 : (T X X).mulVec (dir c i x - (a i)⁻¹ • y) = 0 := by
        rw [mulVec_sub, mulVec_smul, hd1, sub_self]
      obtain ⟨z, hz⟩ := first_order T hs 6 hr hX h1 u
      have h2 : (T X u).mulVec (dir c i x - (a i)⁻¹ • y) ⬝ᵥ κ = 0 := by
        rw [← hz, sym_dot (ht X X), hκ, dotProduct_zero]
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, hyu κ hκ, smul_zero,
        sub_zero] at h2
      exact h2
    obtain ⟨k, hk⟩ := dense_rows T (h7 _ hd0)
    refine Set.mem_iUnion.2 ⟨(k, i), ?_⟩
    obtain ⟨ω, hω⟩ : ∃ ω, ω = TopologicalSpace.denseSeq (Om T X) k := ⟨_, rfl⟩
    rw [← hω] at hk
    refine ⟨(x, fun j => ω.2 j ⬝ᵥ ((rows T X (dir c i x) ω).det⁻¹ • u), ρ), ?_⟩
    have hB : (rows T X (dir c i x) ω).mulVec ((rows T X (dir c i x) ω).det⁻¹ • u) =
        fun r => Sum.elim (fun _ : Fin 7 => (0 : ℝ))
          (fun j => ω.2 j ⬝ᵥ ((rows T X (dir c i x) ω).det⁻¹ • u))
          ((finSumFinEquiv (m := 7) (n := 9)).symm r) := by
      funext r
      obtain ⟨d, hd⟩ : ∃ d, d = (rows T X (dir c i x) ω).det⁻¹ := ⟨_, rfl⟩
      rw [← hd]
      show Sum.elim (fun j => (T (dir c i x) (ω.1 j).1).mulVec X) ω.2
        ((finSumFinEquiv (m := 7) (n := 9)).symm r) ⬝ᵥ (d • u) = _
      rcases (finSumFinEquiv (m := 7) (n := 9)).symm r with j | j
      · simp only [Sum.elim_inl]
        have h1 := hd2 (ω.1 j).1 (ω.1 j).2
        rw [hp] at h1
        rw [dotProduct_smul, h1, smul_zero]
      · simp only [Sum.elim_inr]
    show (rows T X (dir c i x) (TopologicalSpace.denseSeq (Om T X) k)).adjugate.mulVec _ - ρ • Y = Z
    rw [← hω, ← hB, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul,
      mul_inv_cancel₀ hk, one_smul, hu, add_sub_cancel_right]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun q => (par_smooth T X Y c q.1 q.2).dimH_range_le.trans ?_
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  norm_num

lemma Reg.smul {X u : Fin 16 → ℝ} (h : Reg T X u) {r : ℝ} (hr : r ≠ 0) : Reg T X (r • u) := by
  intro y hy
  obtain ⟨κ, h1, h2⟩ := h y hy
  exact ⟨κ, h1, by rw [map_smul, smul_mulVec, smul_dotProduct]; exact smul_ne_zero hr h2⟩

include hs ht hp hr in
/-- A basis of regular points for which all lines through two basis points are regular. -/
lemma reg_basis {X : Fin 16 → ℝ} (hX : X ≠ 0)
    (h7 : ∀ y, (T X X).mulVec y ≠ 0 → 7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y))) :
    ∀ k : ℕ, k ≤ 16 → ∃ b : Fin k → Fin 16 → ℝ, LinearIndependent ℝ b ∧ (∀ i, Reg T X (b i)) ∧
      ∀ i j, i ≠ j → ∀ t : ℝ, Reg T X (b i + t • b j) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨b, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨S, hS⟩ : ∃ S, S = (⋃ j, {Z | ∃ ρ : ℝ, ¬ Reg T X (Z + ρ • b j)}) ∪
        {Z | ∃ ρ : ℝ, ¬ Reg T X (Z + ρ • (0 : Fin 16 → ℝ))} := ⟨_, rfl⟩
    have hSd : dimH S ≤ 15 := by
      rw [hS, dimH_union, dimH_iUnion]
      exact max_le (iSup_le fun j => few T hs ht hp hr hX h7 _) (few T hs ht hp hr hX h7 _)
    have hdense : Dense Sᶜ := dense_compl_of_dimH_lt_finrank (hSd.trans_lt (by
      rw [Module.finrank_fin_fun]
      norm_num))
    have hopen : IsOpen ((Submodule.span ℝ (Set.range b) : Set (Fin 16 → ℝ))ᶜ) :=
      (Submodule.closed_of_finiteDimensional _).isOpen_compl
    obtain ⟨Z, hZ1, hZ2⟩ := hdense.inter_open_nonempty _ hopen (by
      rw [Set.nonempty_compl]
      intro h
      have h4 : Submodule.span ℝ (Set.range b) = ⊤ := SetLike.coe_injective h
      have h5 := finrank_span_eq_card h1
      rw [h4, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h5
      omega)
    rw [hS] at hZ2
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_not] at hZ2
    obtain ⟨hZ3, hZ4⟩ := hZ2
    have hZ5 : Reg T X Z := by
      have := hZ4 0
      rwa [smul_zero, add_zero] at this
    refine ⟨Fin.cons Z b, LinearIndependent.finCons h1 hZ1, ?_, ?_⟩
    · refine Fin.cases hZ5 h2
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd rfl h
      · intro _ t
        exact hZ3 j t
      · intro _ t
        simp only [Fin.cons_succ, Fin.cons_zero]
        by_cases ht0 : t = 0
        · rw [ht0, zero_smul, add_zero]
          exact h2 i
        · have := (hZ3 i t⁻¹).smul T ht0
          rwa [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul, add_comm] at this
      · intro h t
        exact h3 i j (fun e => h (by rw [e])) t

end Dim
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

lemma at0 {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℝ → F} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ e, e ≠ 0 → f e = g e) : f 0 = g 0 :=
  congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg fun e he => h e he) 0

lemma cmv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {v : ℝ → Fin n → ℝ} (hA : Continuous A)
    (hv : Continuous v) : Continuous fun e => (A e).mulVec (v e) := hA.matrix_mulVec hv

/-- A subspace on which the form of J equals (a1 + a2)|κ|², with J injective, has dimension <= 3. -/
lemma index {J E1 E2 : Matrix (Fin 16) (Fin 16) ℝ} {a1 a2 : ℝ} (hJ : J = a1 • E1 + a2 • E2)
    (s1 : E1.transpose = E1) (i1 : E1 * E1 = E1) (r2 : E2.rank ≤ 3) (h2 : a2 ≠ 0)
    (hsgn : 0 ≤ a2 * (a1 + a2)) (K : Submodule ℝ (Fin 16 → ℝ))
    (h0 : ∀ κ ∈ K, κ ≠ 0 → J.mulVec κ ≠ 0)
    (hf : ∀ κ ∈ K, J.mulVec κ ⬝ᵥ κ = (a1 + a2) * (κ ⬝ᵥ κ)) : Module.finrank ℝ K ≤ 3 := by
  by_contra! hK
  let f := (E2.mulVecLin.rangeRestrict).comp K.subtype
  have hlt : Module.finrank ℝ (LinearMap.range E2.mulVecLin) < Module.finrank ℝ K :=
    lt_of_le_of_lt r2 hK
  obtain ⟨κ, hκ, hκ0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  have h3 : E2.mulVec κ.1 = 0 := congrArg Subtype.val (show f κ = 0 from hκ)
  have h4 : J.mulVec κ.1 = a1 • E1.mulVec κ.1 := by
    rw [hJ, add_mulVec, smul_mulVec, smul_mulVec, h3, smul_zero, add_zero]
  obtain ⟨p, hp⟩ : ∃ p, p = E1.mulVec κ.1 := ⟨_, rfl⟩
  have h5 : p ⬝ᵥ κ.1 = p ⬝ᵥ p := by
    nth_rw 1 [hp]
    rw [← i1, ← mulVec_mulVec, ← hp, sym_dot s1, ← hp]
  have h6 : p ⬝ᵥ p ≤ κ.1 ⬝ᵥ κ.1 := by
    have h7 : 0 ≤ (κ.1 - p) ⬝ᵥ (κ.1 - p) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h5, dotProduct_comm κ.1 p, h5] at h7
    linarith
  have h7 := hf κ.1 κ.2
  rw [h4, ← hp, smul_dotProduct, h5, smul_eq_mul] at h7
  have h8 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h9 : a2 ^ 2 * (p ⬝ᵥ p) = -(a2 * (a1 + a2) * (κ.1 ⬝ᵥ κ.1 - p ⬝ᵥ p)) := by
    linear_combination (-a2) * h7
  have h10 : a2 ^ 2 * (p ⬝ᵥ p) ≤ 0 := by
    rw [h9]
    exact neg_nonpos.2 (mul_nonneg hsgn (sub_nonneg.2 h6))
  have h11 : p ⬝ᵥ p = 0 := by
    have := pow_pos (abs_pos.2 h2) 2
    rw [sq_abs] at this
    nlinarith
  refine h0 κ.1 κ.2 (fun h => hκ0 (Subtype.ext h)) ?_
  rw [h4, ← hp, dotProduct_self_eq_zero.1 h11, smul_zero]

variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = 6)

include hs ht hp hr in
/-- The map κ ↦ T(y, κ) X has rank at least seven. -/
lemma rank_seven {s1 s2 : ℝ} (hs2 : s2 ≠ 0)
    (hcub : ∀ w v, (T w w).mulVec ((T w w).mulVec ((T w w).mulVec v)) =
      (s1 * (w ⬝ᵥ w)) • (T w w).mulVec ((T w w).mulVec v) - (s2 * (w ⬝ᵥ w) ^ 2) • (T w w).mulVec v)
    (hI : ∀ z, z ≠ 0 → ∀ K : Submodule ℝ (Fin 16 → ℝ),
      (∀ κ ∈ K, κ ≠ 0 → (T z z).mulVec κ ≠ 0) →
      (∀ κ ∈ K, (T z z).mulVec κ ⬝ᵥ κ = s1 * (z ⬝ᵥ z) * (κ ⬝ᵥ κ)) → Module.finrank ℝ K ≤ 3)
    {X : Fin 16 → ℝ} (hX : X ≠ 0) (y : Fin 16 → ℝ) (hy : (T X X).mulVec y ≠ 0) :
    7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y)) := by
  have hy0 : y ≠ 0 := fun h => hy (by rw [h, mulVec_zero])
  obtain ⟨z, hz⟩ : ∃ z, z = (T y y).mulVec X := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := fun h => hy (dual T hs ht hp hr hy0 (hz ▸ h))
  let K : Submodule ℝ (Fin 16 → ℝ) :=
    (LinearMap.ker (kmap T X y)).map (LinearMap.ker (T X X).mulVecLin).subtype
  have hK : ∀ κ ∈ K, (T X X).mulVec κ = 0 ∧ (T y κ).mulVec X = 0 := by
    rintro _ ⟨κ, h1, rfl⟩
    exact ⟨κ.2, h1⟩
  have hd : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (kmap T X y)) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).finrank_eq.symm
  have h10 : Module.finrank ℝ (LinearMap.ker (T X X).mulVecLin) = 10 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T X X).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = 6 := hr X hX
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have h11 := LinearMap.finrank_range_add_finrank_ker (kmap T X y)
  rw [h10, ← hd] at h11
  suffices Module.finrank ℝ K ≤ 3 by omega
  -- the line κ + e y
  have hw : ∀ κ ∈ K, ∀ e : ℝ, (T (κ + e • y) (κ + e • y)).mulVec X = (e * e) • z := by
    intro κ hκ e
    obtain ⟨h1, h2⟩ := hK κ hκ
    rw [pencil_expand T hs, add_mulVec, add_mulVec, dual T hs ht hp hr hX h1, smul_mulVec,
      hs κ y, h2, smul_zero, smul_mulVec, ← hz, zero_add, zero_add]
  have hq : ∀ κ ∈ K, ∀ e : ℝ, e ≠ 0 →
      (T (κ + e • y) (κ + e • y)).mulVec ((T (κ + e • y) (κ + e • y)).mulVec z) =
        (s1 * ((κ + e • y) ⬝ᵥ (κ + e • y))) • (T (κ + e • y) (κ + e • y)).mulVec z -
          (s2 * ((κ + e • y) ⬝ᵥ (κ + e • y)) ^ 2) • z := by
    intro κ hκ e he
    have h1 := hcub (κ + e • y) X
    rw [hw κ hκ e] at h1
    simp only [mulVec_smul] at h1
    rw [smul_comm _ (e * e), smul_comm _ (e * e), ← smul_sub] at h1
    exact smul_right_injective _ (mul_ne_zero he he) h1
  have hc1 : ∀ κ, Continuous fun e : ℝ => T (κ + e • y) (κ + e • y) := fun κ => pencil_cont T hs κ y
  have hc2 : ∀ κ : Fin 16 → ℝ, Continuous fun e : ℝ => (κ + e • y) ⬝ᵥ (κ + e • y) := fun κ => by
    fun_prop
  have hq0 : ∀ κ ∈ K, (T κ κ).mulVec ((T κ κ).mulVec z) =
        (s1 * (κ ⬝ᵥ κ)) • (T κ κ).mulVec z - (s2 * (κ ⬝ᵥ κ) ^ 2) • z := by
    intro κ hκ
    have c1 := hc1 κ
    have c2 := hc2 κ
    have c3 := cmv c1 (continuous_const (y := z))
    have c4 := cmv c1 c3
    have h2 := at0 (f := fun e : ℝ => (T (κ + e • y) (κ + e • y)).mulVec
      ((T (κ + e • y) (κ + e • y)).mulVec z)) (g := fun e : ℝ =>
        (s1 * ((κ + e • y) ⬝ᵥ (κ + e • y))) • (T (κ + e • y) (κ + e • y)).mulVec z -
          (s2 * ((κ + e • y) ⬝ᵥ (κ + e • y)) ^ 2) • z) c4
      (((continuous_const.mul c2).smul c3).sub ((continuous_const.mul (c2.pow 2)).smul continuous_const))
      (hq κ hκ)
    simpa only [zero_smul, add_zero] using h2
  refine hI z hz0 K ?_ ?_
  · intro κ hκ h0 h1
    have h2 := hq0 κ hκ
    rw [dual T hs ht hp hr hz0 h1, mulVec_zero, smul_zero, zero_sub, eq_comm, neg_eq_zero] at h2
    exact smul_ne_zero (mul_ne_zero hs2 (pow_ne_zero 2 fun h => h0 (dotProduct_self_eq_zero.1 h)))
      hz0 h2
  · intro κ hκ
    by_cases h0 : κ = 0
    · simp [h0]
    -- pair the cubic relation with X
    have hz1 : ∀ e : ℝ, e ≠ 0 → (e * e) * ((T (κ + e • y) (κ + e • y)).mulVec z ⬝ᵥ z -
        s1 * ((κ + e • y) ⬝ᵥ (κ + e • y)) * (z ⬝ᵥ z)) =
          -(s2 * ((κ + e • y) ⬝ᵥ (κ + e • y)) ^ 2 * (z ⬝ᵥ X)) := by
      intro e he
      have h1 := congrArg (fun v => v ⬝ᵥ X) (hq κ hκ e he)
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1
      have h3 : ∀ v, (T (κ + e • y) (κ + e • y)).mulVec v ⬝ᵥ X = (e * e) * (v ⬝ᵥ z) := by
        intro v
        rw [sym_dot (ht _ _), hw κ hκ e, dotProduct_smul, smul_eq_mul]
      rw [h3, h3] at h1
      linear_combination h1
    have c1 := hc1 κ
    have c2 := hc2 κ
    have c3 := cmv c1 (continuous_const (y := z))
    have c5 : Continuous fun e : ℝ => (T (κ + e • y) (κ + e • y)).mulVec z ⬝ᵥ z :=
      c3.dotProduct continuous_const
    have hz2 : z ⬝ᵥ X = 0 := by
      have h2 := at0 (f := fun e : ℝ => (e * e) * ((T (κ + e • y) (κ + e • y)).mulVec z ⬝ᵥ z -
        s1 * ((κ + e • y) ⬝ᵥ (κ + e • y)) * (z ⬝ᵥ z))) (g := fun e : ℝ =>
          -(s2 * ((κ + e • y) ⬝ᵥ (κ + e • y)) ^ 2 * (z ⬝ᵥ X)))
          ((continuous_id.mul continuous_id).mul (c5.sub ((continuous_const.mul c2).mul continuous_const)))
          (((continuous_const.mul (c2.pow 2)).mul continuous_const).neg) hz1
      simp only [zero_smul, add_zero, zero_mul] at h2
      have h3 := neg_eq_zero.1 h2.symm
      exact (mul_eq_zero.1 h3).resolve_left
        (mul_ne_zero hs2 (pow_ne_zero 2 fun h => h0 (dotProduct_self_eq_zero.1 h)))
    have h2 := at0 (f := fun e : ℝ => (T (κ + e • y) (κ + e • y)).mulVec z ⬝ᵥ z)
      (g := fun e : ℝ => s1 * ((κ + e • y) ⬝ᵥ (κ + e • y)) * (z ⬝ᵥ z)) c5
      ((continuous_const.mul c2).mul continuous_const)
      (fun e he => by
        have h2 := hz1 e he
        rw [hz2, mul_zero, neg_zero] at h2
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero he he)))
    simp only [zero_smul, add_zero] at h2
    rw [hp] at h2
    rw [h2]
    ring

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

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

/-- Global linear factorization, for eigenvalues of any sign. -/
theorem global (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
    (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
    (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
    (hr : ∀ u, u ≠ 0 → (T u u).rank = 6)
    (h7 : ∀ X, X ≠ 0 → ∀ y, (T X X).mulVec y ≠ 0 →
      7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y))) :
    ∃ (D : Matrix (Fin 6) (Fin 6) ℝ) (m : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 6) ℝ),
      D.transpose = D ∧ IsUnit D.det ∧ ∀ u, T u u = m u * D * (m u).transpose := by
  have hn : 2 * 6 < 16 := by norm_num
  obtain ⟨X, hX⟩ : ∃ X : Fin 16 → ℝ, X ≠ 0 :=
    ⟨Pi.single 0 1, fun h => by
      have := congrFun h 0
      simp at this⟩
  obtain ⟨D, C, hD, hU, h0⟩ : ∃ (D : Matrix (Fin 6) (Fin 6) ℝ) (C : Matrix (Fin 16) (Fin 6) ℝ),
      D.transpose = D ∧ IsUnit D.det ∧ T X X = C * D * C.transpose := by
    obtain ⟨w, hw, hw1, -⟩ := common2 hn (hr X hX) (hr X hX)
    have hwX := dual T hs ht hp hr hX hw1
    obtain ⟨D, m, x, hD, hD', -, hm⟩ := local_factor T hs ht hp hr hw
    exact ⟨D, m X, hD, hD', halve (hm X X hwX hwX)⟩
  obtain ⟨b0, h1, h2, h3⟩ := reg_basis T hs ht hp hr hX (h7 X hX) 16 le_rfl
  let b := basisOfLinearIndependentOfCardEqFinrank h1 (by simp)
  have hb : ∀ i, b i = b0 i := fun i => by simp [b]
  choose M hM1 hM2 using fun i => ext_factor T hs ht hp hr hn hX hU h0 (h1.ne_zero i)
  have hpair : ∀ i j, (2 : ℝ) • T (b0 i) (b0 j) =
      M i * D * (M j).transpose + M j * D * (M i).transpose := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hM1, two_smul]
    · exact pair_add T hs ht hp hr hn (by norm_num) hX hU hD h0 (h1.ne_zero i) (h1.ne_zero j)
        (h3 i j hij) (h2 j) (hM1 i) (hM1 j) (hM2 i) (hM2 j)
  let m : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 6) ℝ := b.constr ℝ M
  have hm : ∀ i, m (b i) = M i := fun i => b.constr_basis ℝ M i
  let F : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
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
    show (2 : ℝ) • T (b i) (b j) = m (b i) * D * (m (b j)).transpose + m (b j) * D * (m (b i)).transpose
    rw [hm, hm, hb, hb, hpair]
  exact ⟨D, m, hD, hU, fun u => halve (LinearMap.congr_fun (LinearMap.congr_fun hF u) u)⟩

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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.Alg

/-- Two orthogonal projections of rank three. -/
structure Two (a1 a2 : ℝ) (J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s1 : P1.transpose = P1
  s2 : P2.transpose = P2
  i1 : P1 * P1 = P1
  i2 : P2 * P2 = P2
  r1 : P1.rank = 3
  r2 : P2.rank = 3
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

lemma rank (h : Two a1 a2 J P1 P2) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) : J.rank = 6 := by
  have hQ : (P1 + P2).rank = 6 := by
    have e := rank_proj (W := P1 + P2) (by rw [transpose_add, h.s1, h.s2]) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.i1, h.i2, h.o12, h.o21, add_zero, zero_add])
    rw [trace_add, ← rank_proj h.s1 h.i1, ← rank_proj h.s2 h.i2, h.r1, h.r2] at e
    have : ((P1 + P2).rank : ℝ) = ((6 : ℕ) : ℝ) := by rw [e]; norm_num
    exact_mod_cast this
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

/-- The factorization of the first projection. -/
theorem spectral {a1 a2 : ℝ} (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) (h12 : a1 ≠ a2)
    (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)
    (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
    (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
    (P1 P2 : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hT : ∀ u, u ⬝ᵥ u = 1 → Two a1 a2 (T u u) (P1 u) (P2 u))
    (h0 : ∀ u, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0) :
    ∃ (k : Fin 6 → ℝ) (J : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ), ∀ u, u ⬝ᵥ u = 1 →
      P1 u = ∑ s, k s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  have hTs : ∀ (r : ℝ) v, T (r • v) (r • v) = (r * r) • T v v := fun r v => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  have hr : ∀ u, u ≠ 0 → (T u u).rank = 6 := by
    intro u hu
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
    rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (hT v hv).rank h1 h2]
  have hnn : ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → (r • v) ⬝ᵥ (r • v) = r * r := by
    intro r v hv
    rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
  have hcub : ∀ w v, (T w w).mulVec ((T w w).mulVec ((T w w).mulVec v)) =
      ((a1 + a2) * (w ⬝ᵥ w)) • (T w w).mulVec ((T w w).mulVec v) -
        ((a1 * a2) * (w ⬝ᵥ w) ^ 2) • (T w w).mulVec v := by
    intro w x
    by_cases hw : w = 0
    · subst hw
      simp
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
    have e := congrArg (fun Q => Q.mulVec x) (hT v hv).cube
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec] at e
    rw [hTs, hnn r v hv]
    simp only [smul_mulVec, mulVec_smul, e]
    module
  have hI : ∀ z, z ≠ 0 → ∀ K : Submodule ℝ (Fin 16 → ℝ),
      (∀ κ ∈ K, κ ≠ 0 → (T z z).mulVec κ ≠ 0) →
      (∀ κ ∈ K, (T z z).mulVec κ ⬝ᵥ κ = (a1 + a2) * (z ⬝ᵥ z) * (κ ⬝ᵥ κ)) →
        Module.finrank ℝ K ≤ 3 := by
    intro z hz K k1 k2
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hz
    have hrr := mul_ne_zero hr0 hr0
    have k1' : ∀ κ ∈ K, κ ≠ 0 → (T v v).mulVec κ ≠ 0 := by
      intro κ hκ h3 h4
      exact k1 κ hκ h3 (by rw [hTs, smul_mulVec, h4, smul_zero])
    have k2' : ∀ κ ∈ K, (T v v).mulVec κ ⬝ᵥ κ = (a1 + a2) * (κ ⬝ᵥ κ) := by
      intro κ hκ
      have h3 := k2 κ hκ
      rw [hTs, hnn r v hv, smul_mulVec, smul_dotProduct, smul_eq_mul] at h3
      exact mul_left_cancel₀ hrr (by linear_combination h3)
    have H := hT v hv
    by_cases hsg : 0 ≤ a2 * (a1 + a2)
    · exact index H.hJ H.s1 H.i1 H.r2.le h2 hsg K k1' k2'
    · refine index (a1 := a2) (a2 := a1) (H.hJ.trans (add_comm _ _)) H.s2 H.i2 H.r1.le h1 ?_ K k1' ?_
      · nlinarith [mul_self_nonneg (a1 + a2)]
      · intro κ hκ
        rw [k2' κ hκ, add_comm a1 a2]
  have h7 : ∀ X, X ≠ 0 → ∀ y, (T X X).mulVec y ≠ 0 →
      7 ≤ Module.finrank ℝ (LinearMap.range (kmap T X y)) := fun X hX y hy =>
    rank_seven T hs ht hp hr (mul_ne_zero h1 h2) hcub hI hX y hy
  obtain ⟨D, m, hD, hU, hm⟩ := global T hs ht hp hr h7
  let M : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ := fun s => Matrix.of fun i j => m (Pi.single j 1) i s
  have hM : ∀ u, mm M u = m u := by
    intro u
    have e : m u = ∑ j, u j • m (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul]
      congr 1
      ext i
      simp [Pi.single_apply]
    ext i s
    rw [e, Matrix.sum_apply]
    simp only [mm, M, of_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hL : ∀ u, (∑ s, ∑ t, D s t • vecMulVec ((M s).mulVec u) ((M t).mulVec u)) = T u u := by
    intro u
    rw [mm_eq, hM, hm]
  obtain ⟨e, he⟩ : ∃ e : Fin 16 → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨c, J, -, hJ2, hJ3⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.diagonal 16 6 (by norm_num) D M (T e e).charpoly
    hD hU (fun u hu => by rw [hL]; exact (hT u hu).rank h1 h2)
    (fun u hu => by
      have H := hT u hu
      have G := hT e he
      rw [hL, H.hJ, G.hJ]
      exact two_charpoly h1 h2 H.o12 G.o12 (proj_charpoly H.s1 H.i1 G.s1 G.i1 (H.r1.trans G.r1.symm))
        (proj_charpoly H.s2 H.i2 G.s2 G.i2 (H.r2.trans G.r2.symm)))
    (fun u hu => by rw [hL]; exact h0 u hu)
  have h3 : a1 * (a1 - a2) ≠ 0 := mul_ne_zero h1 (sub_ne_zero.2 h12)
  refine ⟨fun s => (a1 * (a1 - a2))⁻¹ * (c s * c s - a2 * c s), J, fun u hu => ?_⟩
  have H := hT u hu
  have e1 : T u u = ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    rw [← hL]; exact hJ3 u hu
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
  have e3 : P1 u = (a1 * (a1 - a2))⁻¹ • (T u u * T u u - a2 • T u u) := by
    rw [eq_inv_smul_iff₀ h3, H.sq, H.hJ]
    module
  rw [e3, e2, e1, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  module

theorem final (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (hc : σ.card = 3) (h9 : ∃ t ∈ σ, m t = 9 ∧ ∀ s ∈ σ, s ≠ t → m s = 3) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨α, hα, -, hm⟩ := h9
  obtain ⟨β, γ, hβγ, herase⟩ := Finset.card_eq_two.1
    (show (σ.erase α).card = 2 by have := Finset.card_erase_add_one hα; omega)
  have hβ' : β ∈ σ.erase α := by rw [herase]; simp
  have hγ' : γ ∈ σ.erase α := by rw [herase]; simp
  have hβα : β ≠ α := Finset.ne_of_mem_erase hβ'
  have hγα : γ ≠ α := Finset.ne_of_mem_erase hγ'
  have hβ := Finset.mem_of_mem_erase hβ'
  have hγ := Finset.mem_of_mem_erase hγ'
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ a b, I a b = I b a := fun a b => congrFun (congrFun
    (transpose_one (n := Fin 16) (α := ℝ)).symm a) b
  let R' : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    R i j k l - α * (I l i * I j k - I l j * I i k)
  obtain ⟨T, hTu, hs, ht, hp⟩ := bil (R := R')
    (fun i j k l => by
      show R i j k l - α * (I l i * I j k - I l j * I i k) =
        -(R j i k l - α * (I l j * I i k - I l i * I j k))
      linear_combination hR1 i j k l)
    (fun i j k l => by
      show R i j k l - α * (I l i * I j k - I l j * I i k) =
        -(R i j l k - α * (I k i * I j l - I k j * I i l))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination hR2 i j k l)
    (fun i j k l => by
      show R i j k l - α * (I l i * I j k - I l j * I i k) +
        (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination hR3 i j k l)
  -- the shifted Jacobi operator
  have hsh : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → T u u =
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u) := by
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
    have e3 : ∑ j, ∑ k, u j * u k * R' i j k l = (∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (R i j k l - α * (I l i * I j k - I l j * I i k)) = _
      ring
    rw [e3, e1, e2, mul_one]
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + f γ) := by
    intro f
    rw [← Finset.add_sum_erase σ f hα, herase, Finset.sum_pair hβγ]
  have hrk : ∀ t ∈ σ, t ≠ α → ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).rank = 3 := by
    intro t htσ htα u hu
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t htσ
    have e := rank_proj k1 k2
    rw [k3, hm t htσ htα] at e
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
  have hTwo : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → Two (β - α) (γ - α) (T u u) (E β u) (E γ u) := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 β hβ).2.1, (k1 γ hγ).2.1, hrk β hβ hβα u hu,
      hrk γ hγ hγα u hu, k2 β hβ γ hγ hβγ, k2 γ hγ β hβ hβγ.symm, ?_⟩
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
  obtain ⟨k, J, hJ⟩ := spectral (sub_ne_zero.2 hβα) (sub_ne_zero.2 hγα)
    (fun h => hβγ (sub_left_injective h)) T hs ht hp (E β) (E γ) hTwo (fun u hu => by
      rw [(hTwo u hu).hJ, add_mulVec, smul_mulVec, smul_mulVec, hE0 β hβ u hu, hE0 γ hγ u hu,
        smul_zero, smul_zero, add_zero])
  refine ⟨β, hβ, fun i l j n => ∑ s, k s * (J s l j * J s i n), fun u hu => ?_⟩
  rw [hJ u hu]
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
  simp only [e]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro R σ m E hR h hc _ h9
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.K.B.final R σ m E hR h hc h9
