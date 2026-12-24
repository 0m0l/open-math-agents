import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-
Dimension 16, three tangent Jacobi eigenvalues, and an eigenvalue of multiplicity seven lies strictly
between the other two. The proof has no analysis of poles.

1. Shift by the middle eigenvalue. The operators A(u) = T(u,u) get constant rank eight with eigenvalues
   a < 0 < b of multiplicities p + q = 8, and one of them is at most four.
2. Rigidity (`Dat.rigid`). For a unit vector u and w in ker A(u) let L(w) y = 2 T(u,y) w. The cubic relation
   gives a quadratic equation for the Gram matrix S(w) = L(w) L(w)^T. Compare it at w = c u + x for all c. The
   part linear in x gives a family y(x) with four rows and a quadratic companion s(x), with y s^T and y^T s skew
   and s^T s = 4 R (R + |x|^2), R = y^T y. On four variables such a family is zero (`key`): if det y y^T is not
   zero, a Pfaffian has a fourth root that is a quadratic form, and the theorem of Cassels on sums of three
   squares together with connectedness gives a zero of a positive determinant. If the determinant is zero, a
   definite quadratic form in four variables is a sum of three squares, again against Cassels.
   So S(w) = |w|^2 A(u)^2, and |A(w) y|^2 = 4 |w|^2 |T(u,y) w|^2.
3. Extend this identity to complex vectors. If u.u = 1, w.w = 0 and A(u) w = 0, then A(w)^2 = 0.
4. Null cone (`CD.null`). Let w be a null vector with A(w) of maximal rank. If ker A(w) is isotropic, then
   A(w)^2 = 0 by a dimension count. If not, take u in ker A(w) with u.u = 1. First and second order terms
   along the cone give A(u) w = l w, and a nonzero l is impossible by a rank count. So l = 0 and step 3 applies.
   Conics on the cone extend A(w)^2 = 0 to every null vector.
5. So the squared norm divides each entry of A(u)^2, and the eigenprojections are quadratic on the sphere.

The lemmas in the namespace Cas are adapted from the merged proof of
PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2 by @lettucrisp.
-/
-- Credit: @bigdegenenergy, @lettucrisp

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K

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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.Alg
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.diagonal :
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

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.G.Cas

open Polynomial Finset

/-- Rational functions in several variables. -/
abbrev MvRatFunc (σ R : Type) [CommRing R] : Type := FractionRing (MvPolynomial σ R)

/-- The element x is a sum of m squares. -/
def IsSumSqOfLength {K : Type*} [Field K] (m : ℕ) (x : K) : Prop := ∃ f : Fin m → K, x = ∑ i, f i * f i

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

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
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
    {m : ℕ} {c : K} (hc : ¬ IsSumSqOfLength m c) :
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

/-- The sum of the squares of k + 1 variables is not a sum of k squares of rational functions. -/
theorem cassels :
    ∀ n : ℕ, ¬ IsSumSqOfLength n (algebraMap (MvPolynomial (Fin (n + 1)) ℝ) (MvRatFunc (Fin (n + 1)) ℝ)
      (∑ i, MvPolynomial.X i * MvPolynomial.X i))
  | 0 => by
    rintro ⟨f, hf⟩
    rw [Fin.sum_univ_zero, Fin.sum_univ_one] at hf
    have h := IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
      (hf.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 1) (mul_self_eq_zero.1 h)
  | k + 1 => by
    intro hsum
    have ih := cassels k
    set K := MvRatFunc (Fin (k + 1)) ℝ
    set ιK : MvPolynomial (Fin (k + 1)) ℝ →+* K :=
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
    set ιKX : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
    -- Build the injective ring homomorphism MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X]
    let e := MvPolynomial.finSuccEquiv ℝ (k + 1)
    let φPoly : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* K[X] :=
      (Polynomial.mapRingHom ιK).comp e.toAlgHom.toRingHom
    have hφPoly_inj : Function.Injective φPoly := by
      have hιK_inj : Function.Injective ιK :=
        IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) K
      exact (Polynomial.map_injective ιK hιK_inj).comp e.injective
    let φ : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] := ιKX.comp φPoly
    have hφ_inj : Function.Injective φ :=
      (IsFractionRing.injective K[X] (FractionRing K[X])).comp hφPoly_inj
    let Φ : MvRatFunc (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] :=
      IsFractionRing.lift hφ_inj
    -- Compute the image of 1 + ∑ i : Fin (k + 1), X i * X i under φPoly
    set c : K := ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)
    have himg : φPoly (∑ i : Fin (k + 1 + 1), MvPolynomial.X i * MvPolynomial.X i) =
        Polynomial.C c + Polynomial.X ^ 2 := by
      have hX0 : φPoly (MvPolynomial.X 0) = Polynomial.X := by
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_zero]
      have hXs : ∀ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ) = Polynomial.C (ιK (MvPolynomial.X i)) := by
        intro i
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_succ]
      rw [Fin.sum_univ_succ, map_add, map_mul, hX0, map_sum]
      have hsum_eq : ∑ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ * MvPolynomial.X i.succ) =
          Polynomial.C (ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hXs i, ← map_mul, ← map_mul]
      rw [hsum_eq]
      simp only [c]
      ring
    obtain ⟨g, hg⟩ := hsum
    have hΦg : ιKX (Polynomial.C c + Polynomial.X ^ 2) = ∑ i : Fin (k + 1), (Φ (g i)) ^ 2 := by
      have := congr_arg Φ hg
      rw [IsFractionRing.lift_algebraMap] at this
      rw [show φ = ιKX.comp φPoly from rfl, RingHom.comp_apply, himg] at this
      simp only [map_sum, map_mul] at this
      simpa [sq] using this
    obtain ⟨q, p, hq, hspec⟩ := clear_denom (fun i => Φ (g i))
    have hpoly_eq : (Polynomial.C c + Polynomial.X ^ 2) * q ^ 2 = ∑ i : Fin (k + 1), p i ^ 2 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      rw [map_mul, map_pow, map_sum, hΦg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_comm, mul_pow]
    have hpoly_sum := cassels_lemma (anisotropic_mvRatFunc (k + 1))
      (Polynomial.C c + Polynomial.X ^ 2) q.natDegree q p hq le_rfl hpoly_eq
    exact not_sum_sq_poly_add_X_sq (anisotropic_mvRatFunc (k + 1)) ih hpoly_sum

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.G.Cas

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.OQ

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k1
abbrev R4 := MvPolynomial (Fin 4) ℝ

/-- A definite quadratic form in four variables is not a sum of three squares of rational functions. -/
lemma no3 (f D : R4) (B : Fin 4 → Fin 4 → ℝ) (hB : ∀ x, MvPolynomial.eval x f = ∑ j, ∑ k, x j * x k * B j k)
    (hD : D ≠ 0) (g : Fin 3 → R4) (h : ∑ i, g i * g i = 2 * D ^ 2 * f) : ∃ x, x ≠ 0 ∧ MvPolynomial.eval x f ≤ 0 := by
  by_contra hh
  push Not at hh
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j k => (B j k + B k j) / 2
  have Ft : F.transpose = F := by ext j k; simp [F, add_comm]
  have hF : ∀ x, MvPolynomial.eval x f = F *ᵥ x ⬝ᵥ x := by
    intro x
    rw [hB]
    have e1 : F *ᵥ x ⬝ᵥ x = ∑ j, ∑ k, (x j * x k * B j k + x k * x j * B k j) / 2 := by
      simp only [dotProduct, mulVec, F, of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    simp only [add_div, Finset.sum_add_distrib]
    have e2 : ∑ j, ∑ k, x k * x j * B k j / 2 = ∑ j, ∑ k, x j * x k * B j k / 2 := Finset.sum_comm
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec Ft
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have he : ∀ i, 0 < e i := by
    intro i
    have := hh (x i) (hx i)
    rw [hF, h2, smul_dotProduct, h1, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  let c : Fin 4 → ℝ := fun i => (Real.sqrt (e i))⁻¹
  have hc : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (Real.sqrt_pos.2 (he i)).ne'
  have hce : ∀ i, c i * c i * e i = 1 := by
    intro i
    have := Real.mul_self_sqrt (he i).le
    have h0 := (Real.sqrt_pos.2 (he i)).ne'
    simp only [c]
    rw [← mul_inv, this, inv_mul_cancel₀ (he i).ne']
  let L : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun t => ∑ i, (t i * c i) • x i
  let θ : R4 →ₐ[ℝ] R4 := MvPolynomial.aeval fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i
  have hθ : ∀ (p : R4) (t : Fin 4 → ℝ), MvPolynomial.eval t (θ p) = MvPolynomial.eval (L t) p := by
    intro p t
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i)
      (MvPolynomial.aeval t : R4 →ₐ[ℝ] ℝ) p
    rw [show MvPolynomial.eval t (θ p) = MvPolynomial.aeval t (θ p) from rfl, this]
    show MvPolynomial.eval _ p = _
    congr 2
    ext a
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.algHom_C, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hLf : ∀ t, MvPolynomial.eval (L t) f = ∑ i, t i * t i := by
    intro t
    rw [hF]
    have e1 : F *ᵥ L t = ∑ i, (t i * c i * e i) • x i := by
      simp only [L, mulVec_sum, mulVec_smul, h2, smul_smul]
    rw [e1, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L, dotProduct_sum, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]; linear_combination (t i * t i) * hce i
    · intro j _ hj; rw [if_neg hj.symm]; ring
    · simp
  have hθf : θ f = ∑ i, MvPolynomial.X i * MvPolynomial.X i := by
    refine MvPolynomial.funext fun t => ?_
    rw [hθ, hLf]; simp
  have hθD : θ D ≠ 0 := by
    intro h0
    apply hD
    refine MvPolynomial.funext fun v => ?_
    have := hθ D (fun i => (c i)⁻¹ * (x i ⬝ᵥ v))
    rw [h0, map_zero] at this
    rw [map_zero, this]
    congr 2
    simp only [L]
    conv_lhs => rw [h3 v]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have := hc i
    field_simp
  let ι := algebraMap R4 (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.G.Cas.MvRatFunc (Fin 4) ℝ)
  have ιi : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (Real.sqrt 2) ≠ 0 := by positivity
  let G : R4 := MvPolynomial.C (Real.sqrt 2) * θ D
  have hG : ι G ≠ 0 := by
    intro h0
    have := ιi (h0.trans (map_zero ι).symm)
    exact mul_ne_zero (fun h => hs (MvPolynomial.C_injective (Fin 4) ℝ (h.trans (map_zero MvPolynomial.C).symm))) hθD this
  have hG2 : G * G = 2 * θ D ^ 2 := by
    have : (MvPolynomial.C (Real.sqrt 2) : R4) * MvPolynomial.C (Real.sqrt 2) = 2 := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]; exact map_ofNat _ 2
    simp only [G]
    linear_combination (θ D ^ 2) * this
  refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.G.Cas.cassels 3 ⟨fun i => ι (θ (g i)) / ι G, ?_⟩
  have k := congrArg (fun p => ι (θ p)) h
  simp only [map_sum, map_mul, map_pow, map_ofNat] at k
  rw [hθf] at k
  have k2 : ι G * ι G = 2 * ι (θ D) ^ 2 := by rw [← map_mul, hG2, map_mul, map_pow, map_ofNat]
  rw [← k2] at k
  have k3 : ∑ i, ι (θ (g i)) / ι G * (ι (θ (g i)) / ι G) = (∑ i, ι (θ (g i)) * ι (θ (g i))) / (ι G * ι G) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  rw [k3, k, mul_div_cancel_left₀ _ (mul_ne_zero hG hG)]

lemma deg_two {n : ℕ} [NeZero n] (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u p = ∑ j, ∑ k, u j * u k * B j k := by
  have h : ∀ d ∈ p.support, ∃ j k, d = Finsupp.single j 1 + Finsupp.single k 1 := by
    intro d hd
    have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at h1
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h1' : d.degree = 2 := h1
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd0
    have e1 : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
    obtain ⟨c, rfl⟩ := exists_add_of_le e1
    rw [map_add, Finsupp.degree_single] at h1'
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hc0
    have e2 : Finsupp.single k 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    obtain ⟨c', rfl⟩ := exists_add_of_le e2
    rw [map_add, Finsupp.degree_single] at h1'
    have : c' = 0 := (Finsupp.degree_eq_zero_iff c').1 (by omega)
    exact ⟨j, k, by rw [this, add_zero]⟩
  haveI : Nonempty (Fin n) := ⟨0⟩
  choose! f g hfg using h
  refine ⟨fun j k => ∑ d ∈ p.support, if j = f d ∧ k = g d then p.coeff d else 0, fun u => ?_⟩
  rw [MvPolynomial.eval_eq']
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single (f d), Finset.sum_eq_single (g d)]
  · rw [if_pos ⟨rfl, rfl⟩, mul_comm]
    congr 1
    conv_lhs => rw [hfg d hd]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite,
      pow_one, pow_zero, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · intro k _ hk
    rw [if_neg fun h => hk h.2, mul_zero]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg fun h => hj h.1, mul_zero]
  · simp

lemma hom_eval {k n : ℕ} {p : MvPolynomial (Fin k) ℝ} (hp : p.IsHomogeneous n) (r : ℝ)
    (u : Fin k → ℝ) : MvPolynomial.eval (r • u) p = r ^ n * MvPolynomial.eval u p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ d.support, d i = n from h1]
  ring

/-- A polynomial function that is homogeneous of degree two is a quadratic form. -/
lemma quad_of_hom {n : ℕ} [NeZero n] (c : MvPolynomial (Fin n) ℝ)
    (hc : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u c = ∑ j, ∑ k, u j * u k * B j k := by
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [← hB]
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have _ : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

/-- A fourth root of a form of degree eight is a form of degree two. -/
lemma root_hom {n : ℕ} (τ δ : MvPolynomial (Fin n) ℝ) (h : τ ^ 4 = δ)
    (hδ : ∀ (r : ℝ) x, MvPolynomial.eval (r • x) δ = r ^ 8 * MvPolynomial.eval x δ) (r : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (r • x) τ = r ^ 2 * MvPolynomial.eval x τ := by
  let T : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) τ
  have hT : ∀ r, T.eval r = MvPolynomial.eval (r • x) τ := by
    intro r
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun i => Polynomial.C (x i) * Polynomial.X) (Polynomial.aeval (R := ℝ) r) τ
    simp only [Polynomial.coe_aeval_eq_eval] at this
    rw [this]
    show MvPolynomial.eval _ τ = _
    congr 2
    ext i; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨c, hc⟩ : ∃ c, c = MvPolynomial.eval x τ := ⟨_, rfl⟩
  let S : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ 2
  have h4 : T ^ 4 = S ^ 4 := by
    refine Polynomial.funext fun r => ?_
    rw [Polynomial.eval_pow, hT, ← map_pow, h, hδ, ← h, map_pow, ← hc]
    simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have T1 : T.eval 1 = c := by rw [hT, one_smul, hc]
  have S1 : S.eval 1 = c := by simp [S]
  have main : T = S := by
    have k : (T ^ 2 - S ^ 2) * (T ^ 2 + S ^ 2) = 0 := by linear_combination h4
    have k2 : (T - S) * (T + S) = 0 := by
      rcases mul_eq_zero.1 k with k | k
      · linear_combination k
      · have : T = 0 := by
          refine Polynomial.funext fun r => ?_
          have := congrArg (Polynomial.eval r) k
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero] at this ⊢
          nlinarith [sq_nonneg (T.eval r), sq_nonneg (S.eval r)]
        rw [this] at k ⊢
        linear_combination -k
    rcases mul_eq_zero.1 k2 with k | k
    · exact sub_eq_zero.1 k
    · have := congrArg (Polynomial.eval 1) k
      rw [Polynomial.eval_add, T1, S1, Polynomial.eval_zero] at this
      have c0 : c = 0 := by linarith
      have : S = 0 := by simp [S, c0]
      rw [this, add_zero] at k
      rw [k, this]
  rw [← hT, main, ← hc]
  simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring
end k1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k2

variable {A : Type} [CommRing A]

def pf (V : Matrix (Fin 4) (Fin 4) A) : A := V 0 1 * V 2 3 - V 0 2 * V 1 3 + V 0 3 * V 1 2
def nn (V : Matrix (Fin 4) (Fin 4) A) : A := V 0 1 ^ 2 + V 0 2 ^ 2 + V 0 3 ^ 2 + V 1 2 ^ 2 + V 1 3 ^ 2 + V 2 3 ^ 2

/-- A skew matrix of size four in coordinates. -/
lemma sk_form [IsDomain A] [CharZero A] {V : Matrix (Fin 4) (Fin 4) A} (h : Vᵀ = -V) :
    V = !![0, V 0 1, V 0 2, V 0 3; -V 0 1, 0, V 1 2, V 1 3; -V 0 2, -V 1 2, 0, V 2 3; -V 0 3, -V 1 3, -V 2 3, 0] := by
  have k : ∀ i j, V j i = -V i j := fun i j => congrFun (congrFun h i) j
  have d : ∀ i, V i i = 0 := fun i => self_eq_neg.1 (k i i)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d] <;> exact k _ _

lemma sk_det [IsDomain A] [CharZero A] {V : Matrix (Fin 4) (Fin 4) A} (h : Vᵀ = -V) : V.det = pf V ^ 2 := by
  rw [sk_form h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pf, Fin.succAbove]
  ring

lemma sk_trace [IsDomain A] [CharZero A] {V : Matrix (Fin 4) (Fin 4) A} (h : Vᵀ = -V) : (V * V).trace = -(2 * nn V) := by
  rw [sk_form h]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, nn]
  ring

lemma sk_quart [IsDomain A] [CharZero A] {V : Matrix (Fin 4) (Fin 4) A} (h : Vᵀ = -V) (h0 : pf V = 0) :
    V * V * (V * V) = -(nn V • (V * V)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = V 0 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = V 0 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = V 0 3 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = V 1 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ a, a = V 1 3 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ a, a = V 2 3 := ⟨_, rfl⟩
  have k := sk_form h
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf] at k
  rw [pf, ← ha, ← hb, ← hc, ← hd, ← he, ← hf] at h0
  have n : nn V = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 := by rw [nn, ← ha, ← hb, ← hc, ← hd, ← he, ← hf]
  rw [n, k]
  have h1 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) A) *
      !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] =
      !![-(a^2+b^2+c^2), -(b*d+c*e), a*d-c*f, a*e+b*f; -(b*d+c*e), -(a^2+d^2+e^2), -(a*b+e*f), -(a*c)+d*f;
        a*d-c*f, -(a*b+e*f), -(b^2+d^2+f^2), -(b*c+d*e); a*e+b*f, -(a*c)+d*f, -(b*c+d*e), -(c^2+e^2+f^2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination (-(a * f - b * e + c * d)) * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination (-(a * f - b * e + c * d)) * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination (-(a * f - b * e + c * d)) * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination 0 * h0
  · linear_combination (-(a * f - b * e + c * d)) * h0

def g1 (V : Matrix (Fin 4) (Fin 4) A) : Fin 3 → A := ![V 0 1 + V 2 3, V 0 2 - V 1 3, V 0 3 + V 1 2]
def g2 (V : Matrix (Fin 4) (Fin 4) A) : Fin 3 → A := ![V 0 1 - V 2 3, V 0 2 + V 1 3, V 0 3 - V 1 2]
lemma g1s (V : Matrix (Fin 4) (Fin 4) A) : ∑ i, g1 V i * g1 V i = nn V + 2 * pf V := by
  simp [Fin.sum_univ_three, g1, nn, pf]; ring
lemma g2s (V : Matrix (Fin 4) (Fin 4) A) : ∑ i, g2 V i * g2 V i = nn V - 2 * pf V := by
  simp [Fin.sum_univ_three, g2, nn, pf]; ring

/-- The full rank case. -/
lemma full {n : ℕ} {V M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin n) ℝ)} {D : MvPolynomial (Fin n) ℝ} (hD : D ≠ 0) (h : Vᵀ = -V)
    (h2 : V * V = -((4 * D ^ 2) • M)) :
    ∃ τ, τ ^ 4 = M.det ∧ ∑ i, g1 V i * g1 V i = 2 * D ^ 2 * (M.trace + 4 * τ) ∧
      ∑ i, g2 V i * g2 V i = 2 * D ^ 2 * (M.trace - 4 * τ) := by
  have d4 : (4 * D ^ 2 : MvPolynomial (Fin n) ℝ) ≠ 0 := mul_ne_zero (by exact_mod_cast (four_ne_zero : (4:ℕ) ≠ 0)) (pow_ne_zero 2 hD)
  have e1 : pf V ^ 4 = (4 * D ^ 2) ^ 4 * M.det := by
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, sk_det h, Matrix.det_neg, Matrix.det_smul, Fintype.card_fin] at this
    linear_combination this
  obtain ⟨τ, hτ⟩ : (4 * D ^ 2) ∣ pf V := by
    have e1' : (4 * D ^ 2) ^ 4 ∣ pf V ^ 4 := Dvd.intro _ e1.symm
    exact (IsIntegrallyClosed.pow_dvd_pow_iff (by norm_num)).1 e1'
  have e2 : nn V = 2 * D ^ 2 * M.trace := by
    have := congrArg Matrix.trace h2
    rw [sk_trace h, trace_neg, trace_smul, smul_eq_mul] at this
    refine mul_left_cancel₀ (two_ne_zero (α := MvPolynomial (Fin n) ℝ)) ?_
    linear_combination -this
  refine ⟨τ, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ (pow_ne_zero 4 d4) ?_
    rw [← e1, hτ]; ring
  · rw [g1s, e2, hτ]; ring
  · rw [g2s, e2, hτ]; ring

lemma mono_inj {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (h : a ^ 2 * (a + r) = b ^ 2 * (b + r)) : a = b := by
  by_contra hne
  have k : (a - b) * (a ^ 2 + a * b + b ^ 2 + r * (a + b)) = 0 := by linear_combination h
  have k2 := (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 hne)
  have : a + b = 0 := by nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b, mul_nonneg hr.le (add_nonneg ha hb)]
  exact hne (by linarith)

/-- The degenerate case, at a point. -/
lemma degen {W P : Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ} (hr : 0 < r) (hW : Wᵀ = -W) (hP : Pᵀ = P) (pos : ∀ v, 0 ≤ P *ᵥ v ⬝ᵥ v)
    (h : W * W = -((4 : ℝ) • (P * P * (P + r • 1)))) (h0 : P.det = 0) :
    nn W + 2 * pf W = 2 * (P.trace / 2) ^ 2 * (P.trace + 2 * r) := by
  have p0 : pf W = 0 := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, sk_det hW, Matrix.det_neg, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, h0] at this
    simp at this
    exact this
  have q := sk_quart hW p0
  obtain ⟨n, hn⟩ : ∃ n, n = nn W := ⟨_, rfl⟩
  have tr := sk_trace hW
  rw [← hn] at q tr ⊢
  rw [p0, mul_zero, add_zero]
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec hP
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have e0 : ∀ i, 0 ≤ e i := by
    intro i
    have := pos (x i)
    rwa [h2, smul_dotProduct, h1, if_pos rfl, smul_eq_mul, mul_one] at this
  have hWx : ∀ i, (W * W) *ᵥ x i = (-(4 * (e i ^ 2 * (e i + r)))) • x i := by
    intro i
    rw [h, neg_mulVec, smul_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, h2, ← mulVec_mulVec]
    simp only [mulVec_add, mulVec_smul, h2]
    module
  have al : ∀ i, e i = 0 ∨ 4 * (e i ^ 2 * (e i + r)) = n := by
    intro i
    have := congrArg (fun M => M *ᵥ x i) q
    simp only [neg_mulVec, smul_mulVec] at this
    rw [← mulVec_mulVec (x i) (W * W) (W * W), hWx, mulVec_smul, hWx] at this
    have k : (4 * (e i ^ 2 * (e i + r)) * (4 * (e i ^ 2 * (e i + r)) - n)) • x i = 0 := by
      linear_combination (norm := module) this
    rcases mul_eq_zero.1 ((smul_eq_zero.1 k).resolve_right (hx i)) with k | k
    · left
      have : e i ^ 2 * (e i + r) = 0 := by linarith
      rcases mul_eq_zero.1 this with k | k
      · exact pow_eq_zero_iff two_ne_zero |>.1 k
      · have := e0 i; linarith
    · right; linarith
  have trc : ∀ (Q : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ), (∀ i, Q *ᵥ x i = c i • x i) → Q.trace = ∑ i, c i := by
    intro Q c hc
    let O : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a i => x i a
    have o1 : Oᵀ * O = 1 := by
      ext i j
      rw [Matrix.one_apply, ← h1 i j]; rfl
    have o2 := mul_eq_one_comm.1 o1
    have o3 : Q * O = O * diagonal c := by
      ext a i
      rw [mul_diagonal]
      have := congrFun (hc i) a
      rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
      exact this
    calc Q.trace = (Q * O * Oᵀ).trace := by rw [Matrix.mul_assoc, o2, Matrix.mul_one]
      _ = (Oᵀ * (Q * O)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [o3, ← Matrix.mul_assoc, o1, Matrix.one_mul, trace_diagonal]
  have t1 := trc P e h2
  have t2 := trc (W * W) _ hWx
  rw [tr] at t2
  by_cases hz : ∀ i, e i = 0
  · have : n = 0 := by simp [hz] at t2; linarith
    rw [t1, this]; simp [hz]
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  have hs : ∀ i, e i = 0 ∨ e i = e i0 := by
    intro i
    rcases al i with k | k
    · exact Or.inl k
    · right
      have k0 := (al i0).resolve_left hi0
      exact mono_inj (e0 i) (e0 i0) hr (by linarith)
  have k0 := (al i0).resolve_left hi0
  obtain ⟨z, hzz⟩ : ∃ z, z = e i0 := ⟨_, rfl⟩
  rw [← hzz] at hs k0 hi0
  have npos : 0 < n := by
    have : 0 < z := lt_of_le_of_ne (hzz ▸ e0 i0) (Ne.symm hi0)
    rw [← k0]; positivity
  let δ : Fin 4 → ℝ := fun i => if e i = 0 then 0 else 1
  have d1 : ∀ i, e i = z * δ i := by
    intro i
    by_cases h : e i = 0
    · simp [δ, h]
    · simp [δ, h]; exact (hs i).resolve_left h
  have d2 : ∀ i, -(4 * (e i ^ 2 * (e i + r))) = -(n * δ i) := by
    intro i
    by_cases h : e i = 0
    · simp [δ, h]
    · simp only [δ, h, if_false, mul_one]
      rw [(al i).resolve_left h]
  simp only [d2, Finset.sum_neg_distrib, ← Finset.mul_sum] at t2
  simp only [d1, ← Finset.mul_sum] at t1
  have : ∑ i, δ i = 2 := by
    refine mul_left_cancel₀ npos.ne' ?_
    linarith
  rw [t1, this, ← k0]; ring
end k2
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k4

lemma posR {x : Fin 4 → ℝ} (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h' => h (dotProduct_self_eq_zero.1 h'.symm)

/-- A linear matrix family with a quadratic companion is zero. -/
lemma key {m : ℕ} (Y : Matrix (Fin 4) (Fin m) R4) (S : Matrix (Fin 4) (Fin m) R4)
    (hY : ∀ (r : ℝ) x, Y.map (MvPolynomial.eval (r • x)) = r • Y.map (MvPolynomial.eval x))
    (h1 : ∀ x, Y.map (MvPolynomial.eval x) * (S.map (MvPolynomial.eval x)).transpose = -(S.map (MvPolynomial.eval x) * (Y.map (MvPolynomial.eval x)).transpose))
    (h3 : ∀ x, (Y.map (MvPolynomial.eval x)).transpose * S.map (MvPolynomial.eval x) = -((S.map (MvPolynomial.eval x)).transpose * Y.map (MvPolynomial.eval x)))
    (h2 : ∀ x, (S.map (MvPolynomial.eval x)).transpose * S.map (MvPolynomial.eval x) = (4 : ℝ) • ((Y.map (MvPolynomial.eval x)).transpose * Y.map (MvPolynomial.eval x) *
      ((Y.map (MvPolynomial.eval x)).transpose * Y.map (MvPolynomial.eval x) + (x ⬝ᵥ x) • 1))) :
    ∀ x, Y.map (MvPolynomial.eval x) = 0 := by
  let y : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin m) ℝ := fun x => Y.map (MvPolynomial.eval x)
  let s : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin m) ℝ := fun x => S.map (MvPolynomial.eval x)
  let P : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => y x * (y x).transpose
  let W : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => y x * (s x).transpose
  obtain ⟨PP, hPP⟩ : ∃ PP : Matrix (Fin 4) (Fin 4) R4, PP = Y * Y.transpose := ⟨_, rfl⟩
  obtain ⟨WW, hWW⟩ : ∃ WW : Matrix (Fin 4) (Fin 4) R4, WW = Y * S.transpose := ⟨_, rfl⟩
  let ρ : R4 := ∑ i, MvPolynomial.X i * MvPolynomial.X i
  have eP : ∀ x, PP.map (MvPolynomial.eval x) = P x := fun x => by rw [hPP, Matrix.map_mul, transpose_map]
  have eW : ∀ x, WW.map (MvPolynomial.eval x) = W x := fun x => by rw [hWW, Matrix.map_mul, transpose_map]
  have eρ : ∀ x, MvPolynomial.eval x ρ = x ⬝ᵥ x := fun x => by simp [ρ, dotProduct]
  have Pt : ∀ x, (P x).transpose = P x := fun x => by simp only [P, transpose_mul, transpose_transpose]
  have Wt : ∀ x, (W x).transpose = -W x := fun x => by
    simp only [W, transpose_mul, transpose_transpose]
    rw [h1 x, neg_neg]
  have WP : ∀ x, W x * P x = P x * W x := fun x => by
    have a1 : (s x).transpose * y x = -((y x).transpose * s x) := by rw [h3 x, neg_neg]
    have a2 : s x * (y x).transpose = -(y x * (s x).transpose) := by rw [h1 x, neg_neg]
    calc W x * P x = y x * ((s x).transpose * y x) * (y x).transpose := by simp only [W, P, Matrix.mul_assoc]
      _ = -(y x * (y x).transpose * (s x * (y x).transpose)) := by
        rw [a1, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2, Matrix.mul_neg, neg_neg]
  have W2 : ∀ x, W x * W x = -((4 : ℝ) • (P x * P x * (P x + (x ⬝ᵥ x) • 1))) := fun x => by
    have a2 : W x = -(s x * (y x).transpose) := h1 x
    calc W x * W x = -(y x * ((s x).transpose * s x) * (y x).transpose) := by
          conv_lhs => rw [a2]
          conv_lhs => arg 1; rw [← a2]
          simp only [W, Matrix.mul_neg, Matrix.mul_assoc]
      _ = _ := by
        rw [h2 x]
        simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, smul_add]
        rfl
  have pos : ∀ x v, 0 ≤ P x *ᵥ v ⬝ᵥ v := fun x v => by
    have : P x *ᵥ v ⬝ᵥ v = ((y x).transpose *ᵥ v) ⬝ᵥ ((y x).transpose *ᵥ v) := by
      simp only [P]
      rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [this]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have Phom : ∀ (r : ℝ) x, P (r • x) = r ^ 2 • P x := fun r x => by
    simp only [P, y, hY, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have ρhom : ∀ (r : ℝ) (x : Fin 4 → ℝ), (r • x) ⬝ᵥ (r • x) = r ^ 2 * (x ⬝ᵥ x) := fun r x => by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have etr : ∀ x, MvPolynomial.eval x PP.trace = (P x).trace := fun x => by
    rw [← eP]; simp [Matrix.trace]
  have trn : ∀ x, 0 ≤ (P x).trace := fun x => by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have tr0 : ∀ x, (P x).trace = 0 → y x = 0 := fun x h => by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.mul_apply, transpose_apply] at h
    ext i j
    have k := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)).1 h i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).1 k j (Finset.mem_univ j))
  by_cases hd : PP.det = 0
  · by_contra hne
    push Not at hne
    obtain ⟨x0, hx0⟩ := hne
    let D : R4 := MvPolynomial.C (1 / 2) * PP.trace
    let f : R4 := PP.trace + 2 * ρ
    have eD : ∀ x, MvPolynomial.eval x D = (P x).trace / 2 := fun x => by simp only [D, map_mul, MvPolynomial.eval_C, etr]; ring
    have ef : ∀ x, MvPolynomial.eval x f = (P x).trace + 2 * (x ⬝ᵥ x) := fun x => by
      simp only [f, map_add, map_mul, map_ofNat, etr, eρ]
    obtain ⟨B, hB⟩ := quad_of_hom f fun r x => by
      rw [ef, ef, Phom, ρhom, trace_smul, smul_eq_mul]; ring
    obtain ⟨x, hx, hfx⟩ := no3 f D B hB (by
      intro h0
      have := eD x0
      rw [h0, map_zero] at this
      exact hx0 (tr0 x0 (by linarith))) (g1 WW) (by
      refine MvPolynomial.funext fun x => ?_
      have e1 : ∀ i j, MvPolynomial.eval x (WW i j) = W x i j := fun i j => congrFun (congrFun (eW x) i) j
      have e2 : MvPolynomial.eval x (∑ i, g1 WW i * g1 WW i) = nn (W x) + 2 * pf (W x) := by
        rw [g1s]; simp only [nn, pf, map_add, map_sub, map_mul, map_pow, map_ofNat, e1]
      rw [e2, map_mul, map_mul, map_pow, map_ofNat, eD, ef]
      by_cases hx : x = 0
      · have y0 : y x = 0 := by
          have := hY 0 x
          rw [zero_smul, zero_smul, ← hx] at this
          exact this
        have w0 : W x = 0 := by simp only [W, y0, Matrix.zero_mul]
        have p0 : P x = 0 := by simp only [P, y0, Matrix.zero_mul]
        rw [w0, p0]; simp [nn, pf]
      · refine degen (posR hx) (Wt x) (Pt x) (pos x) (W2 x) ?_
        rw [← eP]
        have := congrArg (MvPolynomial.eval x) hd
        rw [RingHom.map_det, map_zero] at this
        exact this)
    rw [ef] at hfx
    have := trn x
    have := posR hx
    linarith
  · exfalso
    let V : Matrix (Fin 4) (Fin 4) R4 := PP.adjugate * WW
    let M : Matrix (Fin 4) (Fin 4) R4 := PP + ρ • 1
    have pe : ∀ {k l : ℕ} {A B : Matrix (Fin k) (Fin l) R4}, (∀ x, A.map (MvPolynomial.eval x) = B.map (MvPolynomial.eval x)) → A = B := by
      intro k l A B h
      ext1 i j
      exact MvPolynomial.funext fun x => congrFun (congrFun (h x) i) j
    have c1 : WW * PP = PP * WW := pe fun x => by rw [Matrix.map_mul, Matrix.map_mul, eP, eW, WP]
    have c2 : WW.transpose = -WW := pe fun x => by
      rw [transpose_map, eW, Wt, ← eW]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
    have c3 : PP.transpose = PP := by rw [hPP, transpose_mul, transpose_transpose]
    have eM : ∀ x, M.map (MvPolynomial.eval x) = P x + (x ⬝ᵥ x) • 1 := fun x => by
      ext i j
      have := congrFun (congrFun (eP x) i) j
      rw [Matrix.map_apply] at this
      simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eρ, this]
      by_cases h : i = j
      · subst h; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne h, map_zero]
    have c4 : WW * WW = -((4 : R4) • (PP * PP * M)) := pe fun x => by
      have : (-((4 : R4) • (PP * PP * M))).map (MvPolynomial.eval x) = -((4 : ℝ) • ((PP * PP * M).map (MvPolynomial.eval x))) := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, map_neg, map_mul, map_ofNat]
      rw [this, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eW, eP, eM, W2]
    have c5 : WW * PP.adjugate = PP.adjugate * WW := by
      have a1 : PP.det • (WW * PP.adjugate) = PP.det • (PP.adjugate * WW) := by
        calc PP.det • (WW * PP.adjugate) = (PP.det • (1 : Matrix (Fin 4) (Fin 4) R4)) * (WW * PP.adjugate) := by rw [Matrix.smul_mul, Matrix.one_mul]
          _ = PP.adjugate * (WW * PP) * PP.adjugate := by rw [← adjugate_mul, c1]; simp only [Matrix.mul_assoc]
          _ = PP.adjugate * WW * (PP * PP.adjugate) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      refine Matrix.ext fun i j => ?_
      have := congrFun (congrFun a1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hd this
    have Vt : V.transpose = -V := by
      simp only [V]
      rw [transpose_mul, c2, adjugate_transpose, c3, Matrix.neg_mul, c5]
    have V2 : V * V = -((4 * PP.det ^ 2) • M) := by
      calc V * V = PP.adjugate * (WW * PP.adjugate) * WW := by simp only [V, Matrix.mul_assoc]
        _ = PP.adjugate * (PP.adjugate * (WW * WW)) := by rw [c5]; simp only [Matrix.mul_assoc]
        _ = -((4 : R4) • (PP.adjugate * ((PP.adjugate * PP) * (PP * M)))) := by
          rw [c4]; simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]
        _ = -((4 : R4) • (PP.det • ((PP.adjugate * PP) * M))) := by
          rw [adjugate_mul]; simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
          rw [← Matrix.mul_assoc, adjugate_mul]; simp only [Matrix.smul_mul, Matrix.one_mul]
        _ = _ := by rw [adjugate_mul]; simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]; ring_nf
    obtain ⟨τ, t1, t2, t3⟩ := full hd Vt V2
    have edet : ∀ x, MvPolynomial.eval x M.det = (P x + (x ⬝ᵥ x) • 1).det := fun x => by
      rw [RingHom.map_det, ← eM]; rfl
    have Mhom : ∀ (r : ℝ) x, P (r • x) + ((r • x) ⬝ᵥ (r • x)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = r ^ 2 • (P x + (x ⬝ᵥ x) • 1) := fun r x => by
      rw [Phom, ρhom, smul_add, smul_smul]
    have τh := root_hom τ M.det t1 fun r x => by
      rw [edet, edet, Mhom, det_smul, Fintype.card_fin]; ring
    have etM : ∀ x, MvPolynomial.eval x M.trace = (P x).trace + 4 * (x ⬝ᵥ x) := fun x => by
      have : MvPolynomial.eval x M.trace = (M.map (MvPolynomial.eval x)).trace := by simp [Matrix.trace]
      rw [this, eM, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; ring
    have F : ∀ (ε : ℝ) (g : Fin 3 → R4), ∑ i, g i * g i = 2 * PP.det ^ 2 * (M.trace + MvPolynomial.C ε * τ) →
        ∃ x, x ≠ 0 ∧ ε * MvPolynomial.eval x τ < 0 := by
      intro ε g hg
      obtain ⟨B, hB⟩ := quad_of_hom (M.trace + MvPolynomial.C ε * τ) fun r x => by
        simp only [map_add, map_mul, MvPolynomial.eval_C, etM, τh, Phom, ρhom, trace_smul, smul_eq_mul]; ring
      obtain ⟨x, hx, hfx⟩ := no3 _ _ B hB hd g hg
      refine ⟨x, hx, ?_⟩
      rw [map_add, map_mul, MvPolynomial.eval_C, etM] at hfx
      have := trn x
      have := posR hx
      linarith
    obtain ⟨x1, n1, k1⟩ := F 4 (g1 V) (by rw [t2]; congr 2)
    obtain ⟨x2, n2, k2⟩ := F (-4) (g2 V) (by rw [t3, sub_eq_add_neg, map_neg, neg_mul]; congr 2)
    have cn : IsPreconnected ({0}ᶜ : Set (Fin 4 → ℝ)) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    have ct : Continuous fun x : Fin 4 → ℝ => MvPolynomial.eval x τ := MvPolynomial.continuous_eval τ
    obtain ⟨x, hx, h0⟩ := cn.intermediate_value (a := x1) (b := x2) n1 n2 ct.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    have hx' : x ≠ 0 := hx
    have h0' : MvPolynomial.eval x τ = 0 := h0
    have dz := edet x
    rw [← t1, map_pow, h0', zero_pow four_ne_zero] at dz
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dz.symm
    have e := congrArg (fun z => z ⬝ᵥ v) hv
    simp only [add_mulVec, add_dotProduct, smul_mulVec, one_mulVec, smul_dotProduct, zero_dotProduct, smul_eq_mul] at e
    have := pos x v
    have := mul_pos (posR hx') (posR v0)
    linarith
end k4
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
/-- Rigidity of the kernel. If T(u,u) has the two nonzero eigenvalues a and b with multiplicities p + q = 8, then the
square of T(w,w) for w in the kernel of T(u,u) is the squared norm of w times an explicit quadratic form. -/
def H1 : Prop :=
  ∀ (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ) (a b : ℝ) (p q : ℕ)
    (P Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ), a < 0 → 0 < b → p + q = 8 → 3 ≤ p → 3 ≤ q →
    (∀ u v, T u v = T v u) → (∀ u v, (T u v).transpose = T u v) →
    (∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v) →
    (∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ P u * P u = P u ∧
      Q u * Q u = Q u ∧ P u * Q u = 0 ∧ Q u * P u = 0 ∧ (P u).trace = (p : ℝ) ∧ (Q u).trace = (q : ℝ) ∧
      T u u = a • P u + b • Q u ∧ (T u u).mulVec u = 0) →
    ∀ u w y : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y =
        4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))

/-- The null cone step. Under the rigidity identity the squared norm divides each entry of the square of T(u,u). -/
def H2 : Prop :=
  ∀ (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ) (a b : ℝ) (p q : ℕ)
    (P Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ), a < 0 → 0 < b → p + q = 8 → 3 ≤ p → 3 ≤ q →
    (∀ u v, T u v = T v u) → (∀ u v, (T u v).transpose = T u v) →
    (∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v) →
    (∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ P u * P u = P u ∧
      Q u * Q u = Q u ∧ P u * Q u = 0 ∧ Q u * P u = 0 ∧ (P u).trace = (p : ℝ) ∧ (Q u).trace = (q : ℝ) ∧
      T u u = a • P u + b • Q u ∧ (T u u).mulVec u = 0) →
    (∀ u w y : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y =
        4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) →
    ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∀ l i,
      (T u u * T u u) l i = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B l i j k

section k3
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

end Two

theorem finalA (r1 : H1) (r2 : H2) (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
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
    (m8 : m β + m γ = 8) (mb : 3 ≤ m β) (mg : 3 ≤ m γ) {ε : ℝ} (e1 : ε * (β - α) < 0) (e2 : 0 < ε * (γ - α)) :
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
  have hall : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E β u).transpose = E β u ∧ (E γ u).transpose = E γ u ∧ E β u * E β u = E β u ∧
      E γ u * E γ u = E γ u ∧ E β u * E γ u = 0 ∧ E γ u * E β u = 0 ∧ (E β u).trace = (m β : ℝ) ∧ (E γ u).trace = (m γ : ℝ) ∧
      T u u = a1 • E β u + a2 • E γ u ∧ (T u u).mulVec u = 0 := fun u hu =>
    have H := hTwo u hu
    ⟨H.s1, H.s2, H.i1, H.i2, H.o12, H.o21, ((h u hu).1 β hβ).2.2.1, ((h u hu).1 γ hγ).2.2.1, H.hJ, hker u hu⟩
  obtain ⟨B, hB⟩ := r2 T a1 a2 (m β) (m γ) (E β) (E γ) h1 h2 m8 mb mg hs ht hp hall
    (r1 T a1 a2 (m β) (m γ) (E β) (E γ) h1 h2 m8 mb mg hs ht hp hall)
  have hne : a1 * (a1 - a2) ≠ 0 := mul_ne_zero h1.ne (sub_ne_zero.2 h12)
  refine ⟨β, hβ, fun i l j k => (a1 * (a1 - a2))⁻¹ * (B l i j k - a2 * R' i j k l), fun u hu => ?_⟩
  have H := hTwo u hu
  have e3 : E β u = (a1 * (a1 - a2))⁻¹ • (T u u * T u u - a2 • T u u) := by
    rw [eq_inv_smul_iff₀ hne, H.sq, H.hJ]
    module
  have hu' : u ⬝ᵥ u = 1 := hu
  ext l i
  rw [e3, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, hB, hu', hTu]
  simp only [of_apply, smul_eq_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem finalB (r1 : H1) (r2 : H2) (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (hc : σ.card = 3) (hm : ∀ t ∈ σ, 3 ≤ m t ∧ m t ≤ 8)
    (h8 : ∃ α ∈ σ, m α = 7 ∧ (∃ β ∈ σ, β < α) ∧ ∃ γ ∈ σ, α < γ) :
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
  exact finalA r1 r2 R σ m E hR h hα hβ hγ hβα.ne hαγ.ne' hβγ hsum (by omega) b3 g3 (ε := 1) (by linarith) (by linarith)
end k3
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k6
abbrev Mt := Matrix (Fin 16) (Fin 16) ℝ

lemma quart0 {E0 E1 E2 E3 : Mt} (h : ∀ c : ℝ, (c ^ 3) • E3 + (c ^ 2) • E2 + c • E1 + E0 = 0) : E0 = 0 ∧ E1 = 0 ∧ E2 = 0 ∧ E3 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have e0 : E0 = 0 := by linear_combination (norm := module) h0
  have e2 : E2 = 0 := by linear_combination (norm := module) (1 / 2 : ℝ) • h1 + (1 / 2 : ℝ) • h2 - e0
  have e3 : E3 = 0 := by linear_combination (norm := module) (1 / 6 : ℝ) • h3 - (1 / 3 : ℝ) • h1 - (1 / 3 : ℝ) • e2 + (1 / 6 : ℝ) • e0
  have e1 : E1 = 0 := by linear_combination (norm := module) h1 - e0 - e2 - e3
  exact ⟨e0, e1, e2, e3⟩

/-- The block relations. -/
lemma blocks {P Q S1 S2 : Mt} {a b ρ : ℝ} (ha : a < 0) (hb : 0 < b) (p1 : P * P = P) (q1 : Q * Q = Q) (pq : P * Q = 0) (qp : Q * P = 0)
    (l1 : (P + Q) * S1 = S1) (l1' : S1 * (P + Q) = S1) (l2 : (P + Q) * S2 = S2) (l2' : S2 * (P + Q) = S2)
    (h : ∀ c : ℝ, ((c ^ 2) • ((a • P + b • Q) * (a • P + b • Q)) + c • S1 + S2) * (a⁻¹ • P + b⁻¹ • Q) * ((c ^ 2) • ((a • P + b • Q) * (a • P + b • Q)) + c • S1 + S2) =
      ((a + b) * (c ^ 2 + ρ)) • ((c ^ 2) • ((a • P + b • Q) * (a • P + b • Q)) + c • S1 + S2) - ((a * b) * (c ^ 2 + ρ) ^ 2) • (a • P + b • Q)) :
    P * S1 * P = 0 ∧ Q * S1 * Q = 0 ∧ P * S1 * Q * S2 * P = -(P * S2 * Q * S1 * P) ∧ Q * S1 * P * S2 * Q = -(Q * S2 * P * S1 * Q) ∧
      Q * S2 * P * S2 * Q = ρ • (Q * S1 * P * S1 * Q) + ((-(a * b) * (b - a) ^ 2)⁻¹) • (Q * S1 * P * S1 * Q * S1 * P * S1 * Q) ∧
      P * S2 * P = (ρ * a ^ 2) • P + ((b * (b - a))⁻¹) • (P * S1 * Q * S1 * P) ∧
      Q * S2 * Q = (ρ * b ^ 2) • Q + ((-a * (b - a))⁻¹) • (Q * S1 * P * S1 * Q) := by
  have a0 := ha.ne
  have b0 := hb.ne'
  have ab : b - a ≠ 0 := by linarith
  have ab' : a - b ≠ 0 := by linarith
  have p2 : ∀ X, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, p1]
  have q2 : ∀ X, Q * (Q * X) = Q * X := fun X => by rw [← Matrix.mul_assoc, q1]
  have pq2 : ∀ X, P * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, pq, Matrix.zero_mul]
  have qp2 : ∀ X, Q * (P * X) = 0 := fun X => by rw [← Matrix.mul_assoc, qp, Matrix.zero_mul]
  have A2 : (a • P + b • Q) * (a • P + b • Q) = (a ^ 2) • P + (b ^ 2) • Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p1, q1, pq, qp, smul_zero, add_zero, zero_add, smul_smul, sq]
  rw [A2] at h
  have g1 : ((a ^ 2) • P + (b ^ 2) • Q) * (a⁻¹ • P + b⁻¹ • Q) = a • P + b • Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p1, q1, pq, qp, smul_zero, add_zero, zero_add, smul_smul]
    match_scalars <;> field_simp
  have g2 : (a⁻¹ • P + b⁻¹ • Q) * ((a ^ 2) • P + (b ^ 2) • Q) = a • P + b • Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p1, q1, pq, qp, smul_zero, add_zero, zero_add, smul_smul]
    match_scalars <;> field_simp
  have g3 : (a • P + b • Q) * ((a ^ 2) • P + (b ^ 2) • Q) = (a ^ 3) • P + (b ^ 3) • Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p1, q1, pq, qp, smul_zero, add_zero, zero_add, smul_smul]
    module
  have g4 : ((a ^ 2) • P + (b ^ 2) • Q) * (a • P + b • Q) = (a • P + b • Q) * ((a ^ 2) • P + (b ^ 2) • Q) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, p1, q1, pq, qp, smul_zero, add_zero, zero_add, smul_smul]
    module
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P + b⁻¹ • Q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = a • P + b • Q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (a ^ 2) • P + (b ^ 2) • Q := ⟨_, rfl⟩
  rw [← hB, ← hG, ← hA] at h
  rw [← hB, ← hG, ← hA] at g1 g2
  rw [← hA, ← hB] at g3 g4
  obtain ⟨E0, E1, E2, E3⟩ := quart0 (E0 := S2 * G * S2 - ((a + b) * ρ) • S2 + (a * b * ρ ^ 2) • A)
    (E1 := S1 * G * S2 + S2 * G * S1 - ((a + b) * ρ) • S1)
    (E2 := A * S2 + S2 * A + S1 * G * S1 - (a + b) • S2 - ((a + b) * ρ) • B + (2 * (a * b) * ρ) • A)
    (E3 := A * S1 + S1 * A - (a + b) • S1) (by
      intro c
      have e := h c
      have t : ((c ^ 2) • B + c • S1 + S2) * G * ((c ^ 2) • B + c • S1 + S2) = (c ^ 4) • ((a ^ 3) • P + (b ^ 3) • Q) + (c ^ 3) • (A * S1 + S1 * A) +
          (c ^ 2) • (A * S2 + S2 * A + S1 * G * S1) + c • (S1 * G * S2 + S2 * G * S1) + S2 * G * S2 := by
        have k1 : ∀ X, B * (G * X) = A * X := fun X => by rw [← Matrix.mul_assoc, g1]
        rw [← g3]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc, k1, g2, g4]
        module
      rw [t] at e
      simp only [hA, hB] at e ⊢
      linear_combination (norm := module) e)
  have nf : ∀ X Y : Mt, X = 0 → Y * X * Y = 0 := fun X Y h => by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := nf _ P E3
  have c2 := nf _ Q E3
  have c3 := nf _ P E1
  have c4 := nf _ Q E1
  have c5 := nf _ P E2
  have c6 := nf _ Q E2
  have c7 := nf _ Q E0
  simp only [hG, hA, hB, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, q1, pq, qp, p2, q2, pq2, qp2,
    smul_zero, add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub] at c1 c2 c3 c4 c5 c6 c7
  have z1 : P * (S1 * P) = 0 := by
    have : (a - b) • (P * (S1 * P)) = 0 := by linear_combination (norm := module) c1
    exact (smul_eq_zero.1 this).resolve_left ab'
  have z2 : Q * (S1 * Q) = 0 := by
    have : (b - a) • (Q * (S1 * Q)) = 0 := by linear_combination (norm := module) c2
    exact (smul_eq_zero.1 this).resolve_left ab
  have z1' : ∀ X, P * (S1 * (P * X)) = 0 := fun X => by rw [← Matrix.mul_assoc S1, ← Matrix.mul_assoc, z1, Matrix.zero_mul]
  have z2' : ∀ X, Q * (S1 * (Q * X)) = 0 := fun X => by rw [← Matrix.mul_assoc S1, ← Matrix.mul_assoc, z2, Matrix.zero_mul]
  simp only [z1, z2, z1', z2', smul_zero, add_zero, zero_add, Matrix.mul_zero, sub_zero] at c3 c4 c5 c6 c7
  have d3 : P * (S1 * (Q * (S2 * P))) + P * (S2 * (Q * (S1 * P))) = 0 := by
    have : S2 * P = P * (S2 * P) + Q * (S2 * P) := by conv_lhs => rw [← l2, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have k := congrArg (fun M => b • M) c3
    simp only [smul_zero, smul_add, smul_smul, mul_inv_cancel₀ b0, one_smul] at k
    exact k
  have d4 : Q * (S1 * (P * (S2 * Q))) + Q * (S2 * (P * (S1 * Q))) = 0 := by
    have k := congrArg (fun M => a • M) c4
    simp only [smul_zero, smul_add, smul_smul, mul_inv_cancel₀ a0, one_smul] at k
    exact k
  have d5 : P * (S2 * P) = (ρ * a ^ 2) • P + ((b * (b - a))⁻¹) • (P * (S1 * (Q * (S1 * P)))) := by
    refine smul_right_injective _ ab' ?_
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) c5
  have d6 : Q * (S2 * Q) = (ρ * b ^ 2) • Q + ((-a * (b - a))⁻¹) • (Q * (S1 * (P * (S1 * Q)))) := by
    refine smul_right_injective _ ab ?_
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) c6
  have d7 : Q * (S2 * (Q * (S2 * Q))) = (Q * (S2 * Q)) * (Q * (S2 * Q)) := by simp only [Matrix.mul_assoc, q2]
  rw [d7, d6] at c7
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, q1, q2] at c7
  simp only [Matrix.mul_assoc]
  refine ⟨z1, z2, eq_neg_of_add_eq_zero_left d3, eq_neg_of_add_eq_zero_left d4, ?_, d5, d6⟩
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) a • c7
end k6
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k7

/-- The rigidity lemma for a linear family and a quadratic companion. -/
lemma key2 {m : ℕ} (Yi : Fin 4 → Matrix (Fin 4) (Fin m) ℝ) (Si : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin m) ℝ)
    (y s : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin m) ℝ) (hy : ∀ x, y x = ∑ i, x i • Yi i) (hs : ∀ x, s x = ∑ i, ∑ k, (x i * x k) • Si i k)
    (h1 : ∀ x, y x * (s x).transpose = -(s x * (y x).transpose)) (h3 : ∀ x, (y x).transpose * s x = -((s x).transpose * y x))
    (h2 : ∀ x, (s x).transpose * s x = (4 : ℝ) • ((y x).transpose * y x * ((y x).transpose * y x + (x ⬝ᵥ x) • 1))) : ∀ x, y x = 0 := by
  let Y : Matrix (Fin 4) (Fin m) R4 := Matrix.of fun r j => ∑ i, MvPolynomial.C (Yi i r j) * MvPolynomial.X i
  let S : Matrix (Fin 4) (Fin m) R4 := Matrix.of fun r j => ∑ i, ∑ k, MvPolynomial.C (Si i k r j) * (MvPolynomial.X i * MvPolynomial.X k)
  have eY : ∀ x, Y.map (MvPolynomial.eval x) = y x := fun x => by
    ext r j; simp [Y, hy, Matrix.sum_apply, mul_comm]
  have eS : ∀ x, S.map (MvPolynomial.eval x) = s x := fun x => by
    ext r j; simp [S, hs, Matrix.sum_apply, mul_comm]
  have := key Y S (fun r x => by
    rw [eY, eY, hy, hy, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul]) (by simpa only [eY, eS] using h1)
    (by simpa only [eY, eS] using h3) (by simpa only [eY, eS] using h2)
  intro x
  rw [← eY, this]

/-- One more orthonormal vector in the kernel. -/
lemma snoc {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = A) (hr : A.rank ≤ 8) {k : ℕ} (hk : k ≤ 7) (e : Fin k → Fin 16 → ℝ)
    (h1 : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (h2 : ∀ i, A *ᵥ e i = 0) :
    ∃ e' : Fin (k + 1) → Fin 16 → ℝ, (∀ i j, e' i ⬝ᵥ e' j = if i = j then 1 else 0) ∧ (∀ i, A *ᵥ e' i = 0) ∧ ∀ i : Fin k, e' i.castSucc = e i := by
  let O : Matrix (Fin 16) (Fin k) ℝ := Matrix.of fun a i => e i a
  have hd : (A + O * O.transpose).det = 0 := by
    by_contra hne
    have r1 : (A + O * O.transpose).rank = 16 := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)), Fintype.card_fin]
    have r2 : (A + O * O.transpose).rank ≤ A.rank + (O * O.transpose).rank := by
      rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have r3 := Matrix.rank_mul_le_left O O.transpose
    have r4 := Matrix.rank_le_width O
    omega
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hO : ∀ v, O.transpose *ᵥ v = fun i => e i ⬝ᵥ v := fun v => rfl
  have hO2 : ∀ c : Fin k → ℝ, O *ᵥ c = ∑ i, c i • e i := fun c => by
    ext a; simp [O, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [add_mulVec, ← mulVec_mulVec, hO, hO2] at hz
  have o : ∀ j, e j ⬝ᵥ z = 0 := by
    intro j
    have := congrArg (fun v => v ⬝ᵥ e j) hz
    simp only [add_dotProduct, zero_dotProduct, sum_dotProduct, smul_dotProduct, h1, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [sym_dot hA, h2, dotProduct_zero, zero_add, Finset.sum_ite_eq' Finset.univ j] at this
    simpa using this
  have Az : A *ᵥ z = 0 := by simpa [o] using hz
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize z0
  have o' : ∀ j, e j ⬝ᵥ v = 0 := fun j => by
    have := o j
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  have Av : A *ᵥ v = 0 := by
    rw [mulVec_smul] at Az
    exact (smul_eq_zero.1 Az).resolve_left hr0
  refine ⟨Fin.snoc e v, ?_, ?_, fun i => by simp⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [hv]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [dotProduct_comm, o', if_neg (Fin.castSucc_lt_last j).ne']
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [o', if_neg (Fin.castSucc_lt_last i).ne]
    · simp only [Fin.snoc_castSucc, h1, Fin.castSucc_inj]
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, Av]
    · simp only [Fin.snoc_castSucc, h2]

/-- A square root of a projection of rank at most four with four columns. -/
lemma cols {P : Matrix (Fin 16) (Fin 16) ℝ} (h1 : P.transpose = P) (h2 : P * P = P) (hr : P.rank ≤ 4) :
    ∃ C : Matrix (Fin 16) (Fin 4) ℝ, C * C.transpose = P ∧ P * C = C := by
  obtain ⟨x, e, k1, k2, k3, k4⟩ := spec h1
  have he : ∀ i, e i ≠ 0 → e i = 1 := by
    intro i hi
    have a1 := congrArg (fun M => M *ᵥ x i ⬝ᵥ x i) h2
    simp only [← mulVec_mulVec, k2, mulVec_smul, smul_dotProduct, k1, if_true, smul_eq_mul, mul_one] at a1
    exact mul_left_cancel₀ hi (by rw [a1, mul_one])
  rw [k4] at hr
  obtain ⟨f⟩ : Nonempty ({i // e i ≠ 0} ↪ Fin 4) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]; exact hr
  classical
  let C : Matrix (Fin 16) (Fin 4) ℝ := Matrix.of fun a s => ∑ i : {i // e i ≠ 0}, if f i = s then x i a else 0
  have hC : C * C.transpose = P := by
    have e1 : ∀ a b, (C * C.transpose) a b = ∑ i : {i // e i ≠ 0}, x i a * x i b := by
      intro a b
      simp only [Matrix.mul_apply, C, transpose_apply, of_apply, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases h : f i = s
        · rw [if_neg (show ¬ f j = s from fun h' => hj (f.injective (h'.trans h.symm))), mul_zero]
        · rw [if_neg h, zero_mul]
      · simp
    ext a b
    rw [e1]
    have e2 : P a b = ∑ i, (x i b) * (e i * x i a) := by
      have := congrFun (congrArg (fun v => P *ᵥ v) (k3 (Pi.single b 1))) a
      simp only [mulVec_sum, mulVec_smul, k2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one, mulVec_single_one] at this
      exact this
    rw [e2, ← Fintype.sum_subtype_add_sum_subtype (fun i => e i ≠ 0)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ e i ≠ 0})) (fun i _ => by rw [not_not.1 i.2]; ring), add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [he i i.2]; ring
  refine ⟨C, hC, ?_⟩
  have z : (P * C - C) * (P * C - C).transpose = 0 := by
    have hC2 : ∀ X : Matrix (Fin 16) (Fin 16) ℝ, C * (C.transpose * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hC]
    simp only [transpose_sub, transpose_mul, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hC, hC2, h2, sub_self]
  have z' : (P * C - C) * (P * C - C).conjTranspose = 0 := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact z
  have := Matrix.self_mul_conjTranspose_eq_zero.1 z'
  exact sub_eq_zero.1 this
end k7
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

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
section k8
abbrev M16 := Matrix (Fin 16) (Fin 16) ℝ
abbrev V16 := Fin 16 → ℝ

lemma mext {M M' : M16} (h : ∀ y, M *ᵥ y = M' *ᵥ y) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by rw [toLin'_apply, toLin'_apply, h])

lemma gramA {L R N G A : M16} {s n : ℝ} (c : L.transpose * G * L * (L.transpose * G * L * (L.transpose * G * L)) =
      s • (L.transpose * G * L * (L.transpose * G * L)) - n • (L.transpose * G * L)) (NL : N * L = L) (AG : A * G = N) (GA : G * A = N)
    (NA : N * A = A) (AN : A * N = A) (Nt : N.transpose = N) (hR : L * R = N) :
    (L * L.transpose) * G * (L * L.transpose) = s • (L * L.transpose) - n • A := by
  have hR' : R.transpose * L.transpose = N := by rw [← transpose_mul, hR, Nt]
  have LN : L.transpose * N = L.transpose := by
    have := congrArg Matrix.transpose NL
    rwa [transpose_mul, Nt] at this
  have l1 : ∀ X : M16, A * (R.transpose * (L.transpose * (G * X))) = N * X := fun X => by
    rw [← Matrix.mul_assoc R.transpose, hR', ← Matrix.mul_assoc A, AN, ← Matrix.mul_assoc, AG]
  have l2 : G * (L * (R * A)) = N := by rw [← Matrix.mul_assoc L, hR, NA, GA]
  have l3 : ∀ X : M16, N * (L * X) = L * X := fun X => by rw [← Matrix.mul_assoc, NL]
  have k := congrArg (fun M => A * (R.transpose * (M * (R * A)))) c
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, l1, l2, l3, LN] at k
  rw [hR', AN] at k
  simpa only [Matrix.mul_assoc] using k

/-- The bilinear data with two eigenvalues. -/
structure Dat (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b : ℝ) (p q : ℕ) (P Q : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  pq : p + q = 8
  hp3 : 3 ≤ p
  hq3 : 3 ≤ q
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  h : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ P u * P u = P u ∧
      Q u * Q u = Q u ∧ P u * Q u = 0 ∧ Q u * P u = 0 ∧ (P u).trace = (p : ℝ) ∧ (Q u).trace = (q : ℝ) ∧
      T u u = a • P u + b • Q u ∧ (T u u).mulVec u = 0

namespace Dat
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma two {u : V16} (hu : u ⬝ᵥ u = 1) : Two a b (T u u) (P u) (Q u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, -⟩ := D.h u hu
  exact ⟨h1, h2, h3, h4, h5, h6, h9⟩

lemma rP {u : V16} (hu : u ⬝ᵥ u = 1) : (P u).rank = p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h1 h3
  rw [h7] at this; exact_mod_cast this

lemma rQ {u : V16} (hu : u ⬝ᵥ u = 1) : (Q u).rank = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h2 h4
  rw [h8] at this; exact_mod_cast this

omit D in
lemma hTs (r : ℝ) (v : V16) : T (r • v) (r • v) = (r * r) • T v v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

omit D in
lemma hnn (r : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : (r • v) ⬝ᵥ (r • v) = r * r := by
  rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 8 := by
  intro u hu
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
  rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.two hv).rank D.ha.ne D.hb.ne', D.rP hv, D.rQ hv, D.pq]

lemma hcub : ∀ w, T w w * (T w w * T w w) = ((a + b) * (w ⬝ᵥ w)) • (T w w * T w w) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T w w := by
  intro w
  by_cases hw : w = 0
  · subst hw
    simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  rw [hTs, hnn r hv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.two hv).cube]
  module

lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [hTs, smul_mulVec, mulVec_smul, h10, smul_zero, smul_zero]

/-- The polarized kernel identity. -/
lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

omit D in
variable (T) in
/-- The derivative of the Jacobi operator applied to a kernel vector. -/
def Lm (u : V16) : V16 →ₗ[ℝ] M16 where
  toFun w := Matrix.of fun i j => 2 * (T u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by ext i j; simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit D in
lemma Lspec (u w y : V16) : Lm T u w *ᵥ y = (2 : ℝ) • (T u y *ᵥ w) := by
  have e : T u y = ∑ i, y i • T u (Pi.single i 1) := by
    have : y = ∑ j, y j • (Pi.single j 1 : V16) := by funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul]
  rw [e]
  ext i
  simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma u0 : u ≠ 0 := by rintro rfl; simp at hu

lemma NA : (P u + Q u) * T u u = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AN : T u u * (P u + Q u) = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AG : T u u * (a⁻¹ • P u + b⁻¹ • Q u) = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma GA : (a⁻¹ • P u + b⁻¹ • Q u) * T u u = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma Nt : (P u + Q u).transpose = P u + Q u := by
  rw [transpose_add, (D.two hu).s1, (D.two hu).s2]

lemma NN : (P u + Q u) * (P u + Q u) = P u + Q u := by
  have t := D.two hu
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.o12, t.o21, add_zero, zero_add]

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma NL : (P u + Q u) * Lm T u w = Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, D.NA hu]

lemma TL : T w w = (Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u) * Lm T u w := by
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by rw [hG, transpose_add, transpose_smul, transpose_smul, (D.two hu).s1, (D.two hu).s2]
  rw [← hG]
  refine eq_of_quad (D.ht w w) (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 8 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Lm T u w).transpose * G * Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG, D.GA hu,
      smul_dotProduct, dotProduct_smul, sym_dot (D.Nt hu), mulVec_mulVec, D.NA hu, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

lemma Rinv (w0 : w ≠ 0) : ∃ R : M16, Lm T u w * R = P u + Q u := by
  have r1 : 8 ≤ (Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u).rank ≤ 8 := by
    rw [← D.hr u (D.u0 hu), ← D.AG hu]; exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Lm T u w).mulVecLin ≤ LinearMap.range (P u + Q u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Lm T u w *ᵥ r = (P u + Q u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Lm T u w).mulVecLin := by rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

/-- The quadratic relation of the Gram matrix. -/
lemma gram : (Lm T u w * (Lm T u w).transpose) * (a⁻¹ • P u + b⁻¹ • Q u) * (Lm T u w * (Lm T u w).transpose) =
    ((a + b) * (w ⬝ᵥ w)) • (Lm T u w * (Lm T u w).transpose) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T u u := by
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨R, hR⟩ := D.Rinv hu hw w0
  have c := D.hcub w
  rw [D.TL hu hw] at c
  exact gramA c (D.NL hu hw) (D.AG hu) (D.GA hu) (D.NA hu) (D.AN hu) (D.Nt hu) hR
end Dat
end k8
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section k9
namespace Dat
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

/-- The Gram matrix of the derivative is constant on the kernel. -/
lemma rigid (hp4 : p ≤ 4) {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) :
    Lm T u w * (Lm T u w).transpose = (w ⬝ᵥ w) • (T u u * T u u) := by
  have t := D.two hu
  obtain ⟨A, hA⟩ : ∃ A, A = T u u := ⟨_, rfl⟩
  have At : A.transpose = A := by rw [hA, D.ht]
  have Lu : Lm T u u = -A := mext fun y => by rw [Lspec, D.bianchi, hA, neg_mulVec]
  have Au : A *ᵥ u = 0 := by rw [hA, D.self0]
  let S1 : V16 → M16 := fun x => -(A * (Lm T u x).transpose + Lm T u x * A)
  let S2 : V16 → M16 := fun x => Lm T u x * (Lm T u x).transpose
  have S1t : ∀ x, (S1 x).transpose = S1 x := fun x => by
    simp only [S1, transpose_neg, transpose_add, transpose_mul, transpose_transpose, At]; rw [add_comm]
  have S2t : ∀ x, (S2 x).transpose = S2 x := fun x => by simp only [S2, transpose_mul, transpose_transpose]
  have exp : ∀ (c : ℝ) x, Lm T u (c • u + x) * (Lm T u (c • u + x)).transpose = (c ^ 2) • (A * A) + c • S1 x + S2 x := fun c x => by
    simp only [map_add, map_smul, Lu, transpose_add, transpose_smul, transpose_neg, At, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.mul_neg, S1, S2]
    module
  have nrm : ∀ (c : ℝ) (x : V16), u ⬝ᵥ x = 0 → (c • u + x) ⬝ᵥ (c • u + x) = c ^ 2 + x ⬝ᵥ x := fun c x hx => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu, hx, dotProduct_comm x u, smul_eq_mul]; ring
  have Nl : ∀ x, A *ᵥ x = 0 → (P u + Q u) * Lm T u x = Lm T u x := fun x hx => D.NL hu (by rw [← hA]; exact hx)
  have Nr : ∀ x, A *ᵥ x = 0 → (Lm T u x).transpose * (P u + Q u) = (Lm T u x).transpose := fun x hx => by
    have := congrArg Matrix.transpose (Nl x hx)
    rwa [transpose_mul, D.Nt hu] at this
  have NA : (P u + Q u) * A = A := by rw [hA]; exact D.NA hu
  have AN : A * (P u + Q u) = A := by rw [hA]; exact D.AN hu
  have n1 : ∀ x, A *ᵥ x = 0 → (P u + Q u) * S1 x = S1 x := fun x hx => by
    simp only [S1, Matrix.mul_neg]; rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, NA, Nl x hx]
  have n1' : ∀ x, A *ᵥ x = 0 → S1 x * (P u + Q u) = S1 x := fun x hx => by
    simp only [S1, Matrix.neg_mul]; rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, AN, Nr x hx]
  have n2 : ∀ x, A *ᵥ x = 0 → (P u + Q u) * S2 x = S2 x := fun x hx => by
    simp only [S2]; rw [← Matrix.mul_assoc, Nl x hx]
  have n2' : ∀ x, A *ᵥ x = 0 → S2 x * (P u + Q u) = S2 x := fun x hx => by
    simp only [S2]; rw [Matrix.mul_assoc, Nr x hx]
  have AJ : A = a • P u + b • Q u := by rw [hA]; exact t.hJ
  have bl := fun x (hx : A *ᵥ x = 0) (hux : u ⬝ᵥ x = 0) => blocks (S1 := S1 x) (S2 := S2 x) (ρ := x ⬝ᵥ x) D.ha D.hb t.i1 t.i2 t.o12 t.o21
    (n1 x hx) (n1' x hx) (n2 x hx) (n2' x hx) (fun c => by
      have h0 : T u u *ᵥ (c • u + x) = 0 := by rw [← hA, mulVec_add, mulVec_smul, Au, hx, smul_zero, add_zero]
      have := D.gram hu h0
      rw [exp, nrm c x hux, ← hA] at this
      rw [← AJ]
      exact this)
  -- the part of w orthogonal to u
  obtain ⟨c, hc⟩ : ∃ c, c = u ⬝ᵥ w := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = w - c • u := ⟨_, rfl⟩
  have wx : w = c • u + x0 := by rw [hx0]; module
  have Ax0 : A *ᵥ x0 = 0 := by rw [hx0, mulVec_sub, mulVec_smul, Au, hA, hw, smul_zero, sub_zero]
  have ux0 : u ⬝ᵥ x0 = 0 := by rw [hx0, dotProduct_sub, dotProduct_smul, hu, ← hc, smul_eq_mul, mul_one, sub_self]
  suffices hz : S1 x0 = 0 ∧ S2 x0 = (x0 ⬝ᵥ x0) • (A * A) by
    rw [wx, exp, nrm c x0 ux0, hz.1, hz.2, ← hA]; module
  suffices hy : P u * S1 x0 * Q u = 0 by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bl x0 Ax0 ux0
    have hy' : Q u * S1 x0 * P u = 0 := by
      have := congrArg Matrix.transpose hy
      rwa [transpose_mul, transpose_mul, S1t, t.s1, t.s2, transpose_zero, ← Matrix.mul_assoc] at this
    rw [hy', Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero, smul_zero, add_zero] at b5
    rw [hy, Matrix.zero_mul, Matrix.zero_mul, smul_zero, add_zero] at b6
    rw [hy', Matrix.zero_mul, Matrix.zero_mul, smul_zero, add_zero] at b7
    have z : P u * S2 x0 * Q u = 0 := by
      have e : (P u * S2 x0 * Q u).conjTranspose * (P u * S2 x0 * Q u) = 0 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, S2t, t.s1, t.s2, ← b5]
        have : ∀ X, P u * (P u * X) = P u * X := fun X => by rw [← Matrix.mul_assoc, t.i1]
        simp only [Matrix.mul_assoc, this]
      exact Matrix.conjTranspose_mul_self_eq_zero.1 e
    have z' : Q u * S2 x0 * P u = 0 := by
      have := congrArg Matrix.transpose z
      rwa [transpose_mul, transpose_mul, S2t, t.s1, t.s2, transpose_zero, ← Matrix.mul_assoc] at this
    have full : ∀ X : M16, (P u + Q u) * X = X → X * (P u + Q u) = X → X = P u * X * P u + P u * X * Q u + Q u * X * P u + Q u * X * Q u := by
      intro X h1 h2
      conv_lhs => rw [← h2, ← h1]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    constructor
    · rw [full _ (n1 x0 Ax0) (n1' x0 Ax0), b1, b2, hy, hy']; simp
    · rw [full _ (n2 x0 Ax0) (n2' x0 Ax0), b6, b7, z, z', AJ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21]
      module
  by_cases x00 : x0 = 0
  · rw [x00]; simp only [S1, map_zero, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_zero]
  -- four orthonormal vectors
  obtain ⟨r, v, hr0, hv, hrv⟩ := normalize x00
  have Av : A *ᵥ v = 0 := by
    rw [hrv, mulVec_smul] at Ax0; exact (smul_eq_zero.1 Ax0).resolve_left hr0
  have uv : u ⬝ᵥ v = 0 := by
    rw [hrv, dotProduct_smul, smul_eq_mul] at ux0; exact (mul_eq_zero.1 ux0).resolve_left hr0
  have rA : A.rank ≤ 8 := by rw [hA, D.hr u (D.u0 hu)]
  obtain ⟨e3, f1, f2, f3⟩ := snoc At rA (k := 2) (by norm_num) ![u, v] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv, uv, dotProduct_comm v u]) (by
    intro i
    fin_cases i
    · exact Au
    · exact Av)
  obtain ⟨e4, g1, g2, g3⟩ := snoc At rA (k := 3) (by norm_num) e3 f1 f2
  obtain ⟨e5, h1, h2, h3⟩ := snoc At rA (k := 4) (by norm_num) e4 g1 g2
  have e50 : e5 0 = u := (h3 0).trans ((g3 0).trans (f3 0))
  have e51 : e5 1 = v := (h3 1).trans ((g3 1).trans (f3 1))
  let X : (Fin 4 → ℝ) → V16 := fun ξ => ∑ i, ξ i • e5 i.succ
  have AX : ∀ ξ, A *ᵥ X ξ = 0 := fun ξ => by
    simp only [X, mulVec_sum, mulVec_smul, h2, smul_zero, Finset.sum_const_zero]
  have uX : ∀ ξ, u ⬝ᵥ X ξ = 0 := fun ξ => by
    simp only [X, dotProduct_sum, dotProduct_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← e50, h1, if_neg (Fin.succ_ne_zero i).symm, smul_zero]
  have XX : ∀ ξ, X ξ ⬝ᵥ X ξ = ξ ⬝ᵥ ξ := fun ξ => by
    simp only [X, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, h1, smul_eq_mul, Fin.succ_inj, mul_ite, mul_one, mul_zero]
    simp [dotProduct]
  obtain ⟨C, hC, hPC⟩ := cols t.s1 t.i1 (by rw [D.rP hu]; exact hp4)
  have hCP : C.transpose * P u = C.transpose := by
    have := congrArg Matrix.transpose hPC
    rwa [transpose_mul, t.s1] at this
  have kpos : 0 < (-(a * b) * (b - a) ^ 2)⁻¹ := by
    have := D.ha; have := D.hb
    refine inv_pos.2 (mul_pos (by nlinarith) (pow_pos (by linarith) 2))
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sqrt ((-(a * b) * (b - a) ^ 2)⁻¹) := ⟨_, rfl⟩
  have τ2 : τ * τ = (-(a * b) * (b - a) ^ 2)⁻¹ := by rw [hτ, Real.mul_self_sqrt kpos.le]
  have τ0 : τ ≠ 0 := by rw [hτ]; exact (Real.sqrt_pos.2 kpos).ne'
  have K := key2 (fun i => τ • (C.transpose * S1 (e5 i.succ) * Q u)) (fun i k => (2 * τ) • (C.transpose * (Lm T u (e5 i.succ) * (Lm T u (e5 k.succ)).transpose) * Q u))
    (fun ξ => τ • (C.transpose * S1 (X ξ) * Q u)) (fun ξ => (2 * τ) • (C.transpose * S2 (X ξ) * Q u))
    (fun ξ => by
      have : S1 (X ξ) = ∑ i, ξ i • S1 (e5 i.succ) := by
        simp only [S1, X, map_sum, map_smul, transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, smul_neg, smul_add]
      simp only [this, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
    (fun ξ => by
      have : S2 (X ξ) = ∑ i, ∑ k, (ξ i * ξ k) • (Lm T u (e5 i.succ) * (Lm T u (e5 k.succ)).transpose) := by
        simp only [S2, X, map_sum, map_smul, transpose_sum, transpose_smul, Finset.sum_mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      simp only [this, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _)
    (fun ξ => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bl _ (AX ξ) (uX ξ)
      have k := congrArg (fun M => C.transpose * (M * C)) b3
      have q2 : ∀ Y : Matrix (Fin 16) (Fin 4) ℝ, Q u * (Q u * Y) = Q u * Y := fun Y => by rw [← Matrix.mul_assoc, t.i2]
      have c1 : ∀ Y : Matrix (Fin 16) (Fin 4) ℝ, C.transpose * (P u * Y) = C.transpose * Y := fun Y => by rw [← Matrix.mul_assoc, hCP]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hPC, c1] at k
      simp only [transpose_smul, transpose_mul, transpose_transpose, S1t, S2t, t.s2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, q2, k, smul_smul, smul_neg]
      ring_nf)
    (fun ξ => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bl _ (AX ξ) (uX ξ)
      have c1 : ∀ Y : M16, C * (C.transpose * Y) = P u * Y := fun Y => by rw [← Matrix.mul_assoc, hC]
      simp only [Matrix.mul_assoc] at b4
      simp only [transpose_smul, transpose_mul, transpose_transpose, S1t, S2t, t.s2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, c1, b4, smul_smul, smul_neg]
      ring_nf)
    (fun ξ => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bl _ (AX ξ) (uX ξ)
      have c1 : ∀ Y : M16, C * (C.transpose * Y) = P u * Y := fun Y => by rw [← Matrix.mul_assoc, hC]
      have q2 : ∀ Y : M16, Q u * (Q u * Y) = Q u * Y := fun Y => by rw [← Matrix.mul_assoc, t.i2]
      rw [XX] at b5
      simp only [Matrix.mul_assoc] at b5
      simp only [transpose_smul, transpose_mul, transpose_transpose, S1t, S2t, t.s2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, c1, b5, smul_smul, q2,
        Matrix.mul_add, Matrix.mul_one, smul_add]
      rw [← τ2]
      module)
  have fin := K (Pi.single 0 r)
  have X0 : X (Pi.single 0 r) = x0 := by
    simp only [X, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hrv, ← e51]; rfl
  simp only [X0] at fin
  have fin2 := congrArg (fun M => C * M) ((smul_eq_zero.1 fin).resolve_left τ0)
  simp only [Matrix.mul_zero] at fin2
  rw [← fin2, ← hC]; simp only [Matrix.mul_assoc]
end Dat

/-- Exchange of the two eigenvalues. -/
lemma Dat.neg {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q) :
    Dat (-T) (-b) (-a) q p Q P := by
  refine ⟨by linarith [D.hb], by linarith [D.ha], by have := D.pq; omega, D.hq3, D.hp3, fun u v => ?_, fun u v => ?_, fun u v x y => ?_, fun u hu => ?_⟩
  · simp only [LinearMap.neg_apply, D.hs u v]
  · simp only [LinearMap.neg_apply, transpose_neg, D.ht u v]
  · simp only [LinearMap.neg_apply, neg_mulVec, neg_dotProduct, D.hp u v x y]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h u hu
    refine ⟨h2, h1, h4, h3, h6, h5, h8, h7, ?_, ?_⟩
    · simp only [LinearMap.neg_apply, h9]; module
    · simp only [LinearMap.neg_apply, neg_mulVec, h10, neg_zero]

theorem r1a {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q) (hp4 : p ≤ 4) :
    ∀ u w y : V16, u ⬝ᵥ u = 1 → T u u *ᵥ w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w)) := by
  intro u w y hu hw
  have e := D.rigid hp4 hu hw
  have TL := D.TL hu hw
  have sq : T w w * T w w = (w ⬝ᵥ w) • ((Dat.Lm T u w).transpose * Dat.Lm T u w) := by
    obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u := ⟨_, rfl⟩
    have GA := D.GA hu
    have AG := D.AG hu
    rw [← hG] at GA AG
    rw [TL, ← hG]
    calc _ = (Dat.Lm T u w).transpose * G * (Dat.Lm T u w * (Dat.Lm T u w).transpose) * G * Dat.Lm T u w := by simp only [Matrix.mul_assoc]
      _ = (w ⬝ᵥ w) • ((Dat.Lm T u w).transpose * ((G * T u u) * ((T u u * G) * Dat.Lm T u w))) := by
        rw [e]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [GA, AG, D.NL hu hw, D.NL hu hw]
  have nl : (P u + Q u) *ᵥ (T u y *ᵥ w) = T u y *ᵥ w := by
    have := congrArg (fun M => M *ᵥ y) (D.NL hu hw)
    simp only [← mulVec_mulVec, Dat.Lspec, mulVec_smul] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  rw [nl, ← sym_dot (D.ht w w), mulVec_mulVec, sq, smul_mulVec, smul_dotProduct, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Dat.Lspec,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem h1 : H1 := by
  intro T a b p q P Q ha hb pq hp3 hq3 hs ht hp h u w y hu hw
  have D : Dat T a b p q P Q := ⟨ha, hb, pq, hp3, hq3, hs, ht, hp, h⟩
  by_cases hp4 : p ≤ 4
  · exact r1a D hp4 u w y hu hw
  · have := r1a D.neg (by omega) u w y hu (by simp only [LinearMap.neg_apply, neg_mulVec, hw, neg_zero])
    simpa only [LinearMap.neg_apply, neg_mulVec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, add_comm (Q u)] using this
end k9
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section n1

/-- Extension of the bilinear operator to a commutative algebra. -/
def TR (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (R : Type) [CommRing R] [Algebra ℝ R] :
    (Fin 16 → R) →ₗ[R] (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R :=
  LinearMap.mk₂ R (fun u v => Matrix.of fun l m => ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m))
    (fun u u' v => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)

variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

lemma TRa (R : Type) [CommRing R] [Algebra ℝ R] (u v : Fin 16 → R) (l m) :
    TR T R u v l m = ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m) := rfl

lemma TRn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) (l m) :
    φ (TR T R u v l m) = TR T S (φ ∘ u) (φ ∘ v) l m := by
  simp only [TRa, map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

lemma TRr (u v : V16) : TR T ℝ u v = T u v := by
  ext l m
  have e : ∀ y : V16, y = ∑ j, y j • (Pi.single j 1 : V16) := fun y => by funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e u, e v]
  simp only [TRa, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- A polynomial identity extends from the reals to the complex numbers. -/
lemma trans {ι : Type} (f : ∀ (R : Type) [CommRing R] [Algebra ℝ R], (ι → R) → R)
    (nat : ∀ (R S : Type) [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (x : ι → R), φ (f R x) = f S (φ ∘ x))
    (h : ∀ x : ι → ℝ, f ℝ x = 0) (z : ι → ℂ) : f ℂ z = 0 := by
  have h0 : f (MvPolynomial ι ℝ) MvPolynomial.X = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have := nat (MvPolynomial ι ℝ) ℝ (MvPolynomial.aeval x) MvPolynomial.X
    rw [show (MvPolynomial.aeval x : MvPolynomial ι ℝ →ₐ[ℝ] ℝ) ∘ MvPolynomial.X = x from funext fun i => MvPolynomial.aeval_X x i, h] at this
    rw [map_zero]; exact this
  have := nat (MvPolynomial ι ℝ) ℂ (MvPolynomial.aeval z) MvPolynomial.X
  rw [show (MvPolynomial.aeval z : MvPolynomial ι ℝ →ₐ[ℝ] ℂ) ∘ MvPolynomial.X = z from funext fun i => MvPolynomial.aeval_X z i, h0, map_zero] at this
  exact this.symm

abbrev VC := Fin 16 → ℂ
abbrev MC := Matrix (Fin 16) (Fin 16) ℂ

/-- The complex extension with the facts that are used on the null cone. -/
structure CD (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, TC u u * (TC u u * TC u u) = ((a + b) * (u ⬝ᵥ u)) • (TC u u * TC u u) - ((a * b) * (u ⬝ᵥ u) ^ 2) • TC u u
  rk : ∀ u, (TC u u).rank ≤ 8
  rg : ∀ u w, u ⬝ᵥ u = 1 → w ⬝ᵥ w = 0 → TC u u *ᵥ w = 0 → TC w w * TC w w = 0
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank

lemma minor9 (N : MC) (h : 9 ≤ N.rank) :
    ∃ (L : Matrix (Fin 9) (Fin 16) ℂ) (Q : Matrix (Fin 16) (Fin 9) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 16) (Fin 9) ℂ := Matrix.of fun j i => r i j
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

/-- The rank of an idempotent complex matrix is its trace. -/
lemma rk_idem {E : MC} (h : E * E = E) {p : ℕ} (ht : E.trace = (p : ℂ)) : E.rank = p := by
  have hi : IsIdempotentElem (Matrix.toLin' E) := by
    show Matrix.toLin' E * Matrix.toLin' E = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq, ht] at this
  exact_mod_cast this.symm

/-- Lower bound of the rank after a shift by an eigenvalue. -/
lemma shift_rank {A : MC} {a b : ℂ} (a0 : a ≠ 0) (ab : a - b ≠ 0) (hc : A * (A * A) = (a + b) • (A * A) - (a * b) • A) {p : ℕ} (hp : p ≤ 5)
    (ht : ((a * (a - b))⁻¹ • (A * A - b • A)).trace = (p : ℂ)) : 11 ≤ (A - a • 1).rank := by
  obtain ⟨E, hE⟩ : ∃ E, E = (a * (a - b))⁻¹ • (A * A - b • A) := ⟨_, rfl⟩
  have h4 : A * (A * (A * A)) = (a + b) • ((a + b) • (A * A) - (a * b) • A) - (a * b) • (A * A) := by
    rw [hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hc]
  have hi : E * E = E := by
    rw [hE]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h4, hc]
    match_scalars <;> field_simp <;> ring
  rw [← hE] at ht
  have r1 := rk_idem hi ht
  have k : (1 : MC) - E = (A - a • 1) * ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1) := by
    rw [hE]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    match_scalars <;> field_simp <;> ring
  have r2 : (1 : MC).rank ≤ ((1 : MC) - E).rank + E.rank := by
    conv_lhs => rw [show (1 : MC) = (1 - E) + E by abel]
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.rank_one, Fintype.card_fin, r1, k] at r2
  have := Matrix.rank_mul_le_left (A - a • 1) ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1)
  omega
end n1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B Topology Filter
section n2
/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_rangeC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (y : ℝ → Fin n → ℂ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℂ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℂ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℂ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℂ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lowerC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℂ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℂ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

abbrev WC := Fin 16 → ℂ
abbrev NC := Matrix (Fin 16) (Fin 16) ℂ

lemma sdC {A : NC} (hA : A.transpose = A) (x y : WC) : A *ᵥ x ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma rn (A : NC) : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 16 := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [Module.finrank_fin_fun] at this

/-- An isotropic kernel of dimension at least eight makes the square zero. -/
lemma iso_sq {A : NC} (hA : A.transpose = A) (hr : A.rank ≤ 8) (h : ∀ x, A *ᵥ x = 0 → x ⬝ᵥ x = 0) : A * A = 0 := by
  have h2 : ∀ x y, A *ᵥ x = 0 → A *ᵥ y = 0 → x ⬝ᵥ y = 0 := fun x y hx hy => by
    have := h (x + y) (by rw [mulVec_add, hx, hy, add_zero])
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h x hx, h y hy, dotProduct_comm y x] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨N, hN⟩ : ∃ N : NC, LinearMap.range N.mulVecLin = LinearMap.ker A.mulVecLin := by
    obtain ⟨f, hf⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
    refine ⟨LinearMap.toMatrix' ((LinearMap.ker A.mulVecLin).subtype ∘ₗ Submodule.linearProjOfIsCompl _ f hf), ?_⟩
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact Subtype.property _
    · have := Submodule.linearProjOfIsCompl_apply_left hf ⟨v, hv⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg Subtype.val this
  have rN : N.rank = Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by rw [← hN]; rfl
  have r1 := rn A
  have r2 := rn N.transpose
  rw [Matrix.rank_transpose] at r2
  have ker : ∀ v, A *ᵥ (N *ᵥ v) = 0 := fun v => by
    have : N *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN]; exact ⟨v, rfl⟩
    exact this
  have o : ∀ z, (∀ v, N *ᵥ v ⬝ᵥ z = 0) → z ∈ LinearMap.ker N.transpose.mulVecLin := fun z hz => by
    show N.transpose *ᵥ z = 0
    refine dotProduct_eq_zero _ fun v => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]; exact hz v
  have i1 : LinearMap.range A.mulVecLin ≤ LinearMap.ker N.transpose.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine o _ fun v => ?_
    show N *ᵥ v ⬝ᵥ A *ᵥ x = 0
    rw [← sdC hA, ker, zero_dotProduct]
  have e1 := Submodule.eq_of_le_of_finrank_le i1 (by show _ ≤ A.rank; omega)
  have i2 : LinearMap.range N.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [e1]
    rintro _ ⟨x, rfl⟩
    exact o _ fun v => h2 _ _ (ker v) (ker x)
  have e2 := Submodule.eq_of_le_of_finrank_le i2 (by show A.rank ≤ N.rank; omega)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
  have : A *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN, e2]; exact ⟨v, rfl⟩
  exact this

variable {TC : WC →ₗ[ℂ] WC →ₗ[ℂ] NC}

/-- The expansion of the Jacobi operator along a curve of degree two. -/
lemma cexp (hs : ∀ u v, TC u v = TC v u) (w y z : WC) (t : ℂ) : TC (w + t • y + (t * t) • z) (w + t • y + (t * t) • z) =
    TC w w + (2 * t) • TC w y + (t * t) • (TC y y + (2 : ℂ) • TC w z) + (2 * (t * t * t)) • TC y z + (t * t * t * t) • TC z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs y w, hs z w, hs z y]
  module

/-- First and second order on the null cone at a vector of maximal rank. -/
lemma cone2 (hs : ∀ u v, TC u v = TC v u) (ht : ∀ u v, (TC u v).transpose = TC u v) (hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v)
    {w : WC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) {u : WC} (hu : TC w w *ᵥ u = 0) {y z : WC}
    (hwy : w ⬝ᵥ y = 0) (hyz : y ⬝ᵥ z = 0) (hzz : z ⬝ᵥ z = 0) (hq : y ⬝ᵥ y + 2 * (w ⬝ᵥ z) = 0) :
    ∃ x, TC w w *ᵥ x = (2 : ℂ) • (TC w y *ᵥ u) ∧ TC u u *ᵥ y ⬝ᵥ y + 2 * (TC u u *ᵥ w ⬝ᵥ z) = x ⬝ᵥ TC w w *ᵥ x := by
  let γ : ℝ → WC := fun t => w + (t : ℂ) • y + ((t : ℂ) * t) • z
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, hwy, hyz, hzz, dotProduct_comm y w, dotProduct_comm z w, dotProduct_comm z y,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * hq
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp hs]
    fun_prop
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have rkk : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (TC (γ t) (γ t)).rank ≤ (TC (γ 0) (γ 0)).rank := Eventually.of_forall fun t => by rw [A0]; exact hmax _ (g0 t)
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨x, hx⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (2 : ℂ) • (TC w y *ᵥ u) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ u) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ u) + ((t : ℂ) * t * t) • (TC z z *ᵥ u)) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨(t : ℂ)⁻¹ • u, ?_⟩
    simp only [γ, cexp hs, mulVec_smul, add_mulVec, smul_mulVec, hu]
    match_scalars <;> field_simp)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx
  obtain ⟨x', hx'⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (TC y y + (2 : ℂ) • TC w z) *ᵥ u +
      (2 * (t : ℂ)) • (TC y z *ᵥ u) + ((t : ℂ) * t) • (TC z z *ᵥ u) - ((2 : ℂ) • (TC w y *ᵥ x) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ x) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ x) + ((t : ℂ) * t * t) • (TC z z *ᵥ x))) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • u - (t : ℂ)⁻¹ • x, ?_⟩
    simp only [γ, cexp hs, mulVec_sub, mulVec_smul, add_mulVec, smul_mulVec, hu, hx]
    match_scalars <;> field_simp <;> ring)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx'
  refine ⟨x, hx, ?_⟩
  have k := congrArg (fun v => v ⬝ᵥ u) hx'
  simp only [sub_dotProduct, add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct, smul_eq_mul] at k
  rw [sdC (ht w w), hu, dotProduct_zero, hp y y, hp w z, sdC (ht w y) x u] at k
  have k2 : x ⬝ᵥ TC w w *ᵥ x = 2 * (x ⬝ᵥ TC w y *ᵥ u) := by rw [hx, dotProduct_smul, smul_eq_mul]
  rw [k2]
  linear_combination -k
end n2
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section n3
abbrev R16 := MvPolynomial (Fin 16) ℝ
noncomputable def q16 : R16 := ∑ i, MvPolynomial.X i * MvPolynomial.X i
noncomputable def d15 : MvPolynomial (Fin 15) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

/-- A real polynomial that vanishes at the complex null vectors is a multiple of the squared norm. -/
lemma null_dvd (p : R16) (h : ∀ z : Fin 16 → ℂ, z ⬝ᵥ z = 0 → MvPolynomial.aeval z p = 0) : ∃ c, p = q16 * c := by
  let e := MvPolynomial.finSuccEquiv ℝ 15
  let g : Polynomial (MvPolynomial (Fin 15) ℝ) := Polynomial.X ^ 2 + Polynomial.C d15
  have hg : g.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hq : e q16 = g := by
    simp only [q16, Fin.sum_univ_succ (n := 15), map_add, map_mul, map_sum, e, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, g, d15, sq]
  let ψ : (Fin 15 → ℝ) → Polynomial (MvPolynomial (Fin 15) ℝ) →+* ℂ := fun x =>
    Polynomial.eval₂RingHom (Complex.ofRealHom.comp (MvPolynomial.eval x)) (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ))
  have hψ : ∀ x r, ψ x (e r) = MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) r := by
    intro x r
    have : (ψ x).comp e.toAlgHom.toRingHom = (MvPolynomial.aeval (R := ℝ) (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · have h1 : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := e.commutes r
        change ψ x (e (MvPolynomial.C r)) = MvPolynomial.aeval _ (MvPolynomial.C r)
        rw [h1]
        simp [ψ, MvPolynomial.algHom_C]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_succ]
    exact DFunLike.congr_fun this r
  have nul : ∀ x : Fin 15 → ℝ, (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) ⬝ᵥ
      (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) = 0 := by
    intro x
    have hs : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have hs' : ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) = ∑ i, (x i : ℂ) * x i := by
      rw [← Complex.ofReal_mul, hs]; simp [dotProduct]
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hs']
    linear_combination ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) * Complex.I_mul_I
  have hd := Polynomial.modByMonic_add_div (e p) g
  obtain ⟨r, hr⟩ : ∃ r, r = e p %ₘ g := ⟨_, rfl⟩
  rw [← hr] at hd
  have hdeg : r.natDegree < 2 := by
    rw [hr]
    have := Polynomial.natDegree_modByMonic_lt (e p) hg (by
      intro h1
      have := congrArg Polynomial.natDegree h1
      simp [g] at this)
    simpa [g] using this
  have hr0 : ∀ x, ψ x r = 0 := by
    intro x
    have h1 := congrArg (ψ x) hd
    rw [map_add, map_mul, hψ x p, h _ (nul x), ← hq, hψ] at h1
    have : MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) q16 = 0 := by
      rw [← nul x]; simp only [q16, map_sum, map_mul, MvPolynomial.aeval_X, dotProduct]
    rw [this, zero_mul, add_zero] at h1
    exact h1
  have hr1 : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range' r 2 hdeg]
    simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hr2 : ∀ x, MvPolynomial.eval x (r.coeff 0) = 0 ∧ MvPolynomial.eval x (r.coeff 1) * Real.sqrt (x ⬝ᵥ x) = 0 := by
    intro x
    have h1 := hr0 x
    rw [hr1] at h1
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe] at h1
    have a1 := congrArg Complex.re h1
    have a2 := congrArg Complex.im h1
    simp at a1 a2
    refine ⟨a1, ?_⟩
    rcases a2 with a2 | a2
    · rw [a2, zero_mul]
    · rw [a2, mul_zero]
  have k0 : r.coeff 0 = 0 := MvPolynomial.funext fun x => by rw [(hr2 x).1, map_zero]
  have k1 : r.coeff 1 = 0 := by
    have : r.coeff 1 * d15 = 0 := MvPolynomial.funext fun x => by
      have nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have nm := Real.mul_self_sqrt nn
      have ed : MvPolynomial.eval x d15 = x ⬝ᵥ x := by simp [d15, dotProduct]
      rw [map_mul, map_zero, ed]
      linear_combination (-(MvPolynomial.eval x (r.coeff 1))) * nm + Real.sqrt (x ⬝ᵥ x) * (hr2 x).2
    refine (mul_eq_zero.1 this).resolve_right fun h0 => ?_
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) h0
    simp [d15] at this
  rw [k0, k1, map_zero, zero_mul, add_zero] at hr1
  refine ⟨e.symm (e p /ₘ g), e.injective ?_⟩
  rw [map_mul, hq, AlgEquiv.apply_symm_apply]
  rw [hr1, zero_add] at hd
  exact hd.symm

/-- Exact division by the squared norm. -/
lemma quartic (p c : MvPolynomial (Fin 16) ℝ) (h : p = q16 * c)
    (h4 : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) p = r ^ 4 * MvPolynomial.eval u p) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u,
      MvPolynomial.eval u p = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
  have hq : ∀ u : Fin 16 → ℝ, MvPolynomial.eval u q16 = u ⬝ᵥ u := by
    intro u
    simp [q16, dotProduct]
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [h, map_mul, hq, ← hB]
  by_cases hu : u ⬝ᵥ u = 0
  · rw [hu, zero_mul, zero_mul]
  congr 1
  have hc : ∀ r : ℝ, r ≠ 0 → MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c := by
    intro r hr
    have h1 := h4 r u
    rw [h, map_mul, map_mul, hq, hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hr) hu) ?_
    linear_combination h1
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have hr0 : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r hr0]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

end n3
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B Topology Filter
open scoped ComplexOrder
section n4

/-- A vector orthogonal to a hyperbolic complement. -/
lemma dec {v w z : VC} (hw : w ⬝ᵥ w = 0) (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) (h : ∀ y, w ⬝ᵥ y = 0 → z ⬝ᵥ y = 0 → v ⬝ᵥ y = 0) (hv : v ⬝ᵥ w = 0) :
    v = ((v ⬝ᵥ z) / (w ⬝ᵥ z)) • w := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun y => ?_)
  have hzw : z ⬝ᵥ w = w ⬝ᵥ z := dotProduct_comm _ _
  have k := h (y - ((z ⬝ᵥ y) / (w ⬝ᵥ z)) • w - ((w ⬝ᵥ y) / (w ⬝ᵥ z)) • z)
    (by simp only [dotProduct_sub, dotProduct_smul, hw, smul_eq_mul]; field_simp; ring)
    (by simp only [dotProduct_sub, dotProduct_smul, hz, hzw, smul_eq_mul]; field_simp; ring)
  simp only [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, mul_zero, sub_zero] at k
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination k

lemma two_ker (w z : VC) : 14 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.of ![w, z]).mulVecLin) := by
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.of ![w, z]).mulVecLin
  rw [Module.finrank_fin_fun] at this
  have h2 : (Matrix.of ![w, z]).rank ≤ 2 := Matrix.rank_le_height _
  have h3 : Module.finrank ℂ (LinearMap.range (Matrix.of ![w, z]).mulVecLin) = (Matrix.of ![w, z]).rank := rfl
  omega

lemma mem_two {w z y : VC} : y ∈ LinearMap.ker (Matrix.of ![w, z]).mulVecLin ↔ w ⬝ᵥ y = 0 ∧ z ⬝ᵥ y = 0 := by
  constructor
  · intro h
    have h' : (Matrix.of ![w, z]) *ᵥ y = 0 := h
    exact ⟨congrFun h' 0, congrFun h' 1⟩
  · rintro ⟨h1, h2⟩
    show (Matrix.of ![w, z]) *ᵥ y = 0
    ext i
    fin_cases i
    · exact h1
    · exact h2

namespace CD
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b : ℂ} (C : CD TC a b)
include C

/-- The eigenvalue of w under the operator at u cannot be a nonzero eigenvalue. -/
lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu1 : u ⬝ᵥ u = 1) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (m0 : μ ≠ 0) (m1 : 2 * μ - a - b ≠ 0) (m2 : μ * (a + b - μ) = a * b) (hμ : TC u u *ᵥ w = μ • w)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧ TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm], dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    have cb := congrArg (fun Q => Q *ᵥ y) (C.cub u)
    simp only [hu1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    have a1 : TC u u *ᵥ y = d + μ • y := by rw [dd]; abel
    simp only [a1, mulVec_add, mulVec_smul, Ad] at cb
    have : (μ * (2 * μ - a - b)) • d = 0 := by
      have m2' := congrArg (fun c => c • d) m2
      have m3 := congrArg (fun c => (c * μ) • y) m2
      linear_combination (norm := module) cb + m2' + m3
    exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero m0 m1)
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

lemma max_case (hab : a ≠ b) {w : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) : TC w w * TC w w = 0 := by
  by_cases hiso : ∀ x, TC w w *ᵥ x = 0 → x ⬝ᵥ x = 0
  · exact iso_sq (C.ht w w) (C.rk w) hiso
  push Not at hiso
  obtain ⟨x, hx, hxx⟩ := hiso
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k) (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have cb := congrArg (fun Q => Q *ᵥ w) (C.cub u)
  simp only [u1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec, e, mulVec_smul] at cb
  have cb2 : (l * ((l - a) * (l - b))) • w = 0 := by linear_combination (norm := module) cb
  have ab : a - b ≠ 0 := sub_ne_zero.2 hab
  rcases mul_eq_zero.1 ((smul_eq_zero.1 cb2).resolve_right w0) with h | h
  · rw [h, zero_smul] at e
    exact C.rg u w u1 hw e
  exfalso
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.a0 (fun h => ab (by linear_combination h)) (by ring) e (C.ea u u1)
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.b0 (fun h => ab (by linear_combination -h)) (by ring) e (C.eb u u1)

/-- The square of the operator vanishes on the null cone. -/
lemma null (hab : a ≠ b) (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : TC w0 w0 * TC w0 w0 = 0 := by
  obtain ⟨⟨w, hw⟩, -, hm⟩ := (measure fun v : {v : VC // v ⬝ᵥ v = 0} => 16 - (TC v v).rank).wf.has_min Set.univ ⟨⟨0, by simp⟩, trivial⟩
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv⟩ trivial
    have := C.rk v
    have := C.rk w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
        intro h
        have := two_ker w w0
        rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y') (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2, dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y)) (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero], by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]; field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0, dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp C.hs]
    fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have van : ∀ᶠ t in 𝓝 (0 : ℝ), TC (γ t) (γ t) * TC (γ t) (γ t) = 0 := by
    filter_upwards [ev] with t ht
    rw [A0] at ht
    exact C.max_case hab (g0 t) fun v hv => (hmax v hv).trans ht
  let p : Fin 16 → Fin 16 → Polynomial ℂ := fun i j => Polynomial.C (TC w w i j) + Polynomial.C (2 * TC w e i j) * Polynomial.X +
    Polynomial.C (TC e e i j + 2 * TC w w0 i j) * Polynomial.X ^ 2 + Polynomial.C (2 * TC e w0 i j) * Polynomial.X ^ 3 + Polynomial.C (TC w0 w0 i j) * Polynomial.X ^ 4
  have pe : ∀ (t : ℝ) i j, (p i j).eval (t : ℂ) = TC (γ t) (γ t) i j := fun t i j => by
    simp only [γ, cexp C.hs, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have pd : ∀ i j, (p i j).natDegree ≤ 4 := fun i j => by simp only [p]; compute_degree
  have pc : ∀ i j, (p i j).coeff 4 = TC w0 w0 i j := fun i j => by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  ext i j
  have z : ∑ l, p i l * p l j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (((infinite_of_mem_nhds (0 : ℝ) van).image Complex.ofReal_injective.injOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, pe]
    exact congrFun (congrFun ht i) j
  have := congrArg (fun q => Polynomial.coeff q (4 + 4)) z
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_add_eq_of_natDegree_le (pd _ _) (pd _ _), pc, Polynomial.coeff_zero] at this
  exact this
end CD
end n4
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section n5
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

/-- The kernel component of a vector. -/
def wv (R : Type) [CommRing R] [Algebra ℝ R] (s r : ℝ) (u z : Fin 16 → R) : Fin 16 → R := fun i =>
  (TR T R u u *ᵥ (TR T R u u *ᵥ z)) i - algebraMap ℝ R s * (u ⬝ᵥ u) * (TR T R u u *ᵥ z) i + algebraMap ℝ R r * (u ⬝ᵥ u) ^ 2 * z i

lemma mvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v z : Fin 16 → R) :
    φ ∘ (TR T R u v *ᵥ z) = TR T S (φ ∘ u) (φ ∘ v) *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, TRn]

lemma dpn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    φ (u ⬝ᵥ v) = (φ ∘ u) ⬝ᵥ (φ ∘ v) := by
  simp only [dotProduct, map_sum, map_mul, Function.comp_apply]

lemma wvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (s r : ℝ) (u z : Fin 16 → R) :
    φ ∘ wv T R s r u z = wv T S s r (φ ∘ u) (φ ∘ z) := by
  ext i
  have h1 := congrFun (mvn T φ u u z) i
  have h2 := congrFun (mvn T φ u u (TR T R u u *ᵥ z)) i
  rw [show φ ∘ (TR T R u u *ᵥ z) = _ from mvn T φ u u z] at h2
  simp only [Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, wv, map_add, map_sub, map_mul, map_pow, AlgHom.commutes, h1, h2, dpn]

variable {T} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma trA (u : V16) : (T u u).trace = (a * p + b * q) * (u ⬝ᵥ u) := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, h9, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]; simp only [smul_eq_mul]; ring

lemma trA2 (u : V16) : (T u u * T u u).trace = (a ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, Matrix.smul_mul, Matrix.mul_smul, (D.two hv).sq, trace_smul, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]
  simp only [smul_eq_mul]; ring

lemma rgR (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) (u z y : V16) :
    (u ⬝ᵥ u) * ((T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y) ⬝ᵥ (T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y)) -
      4 * (wv T ℝ (a + b) (a * b) u z ⬝ᵥ wv T ℝ (a + b) (a * b) u z) * ((T u y *ᵥ wv T ℝ (a + b) (a * b) u z) ⬝ᵥ (T u y *ᵥ wv T ℝ (a + b) (a * b) u z)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = wv T ℝ (a + b) (a * b) u z := ⟨_, rfl⟩
  have we : w = T u u *ᵥ (T u u *ᵥ z) - ((a + b) * (u ⬝ᵥ u)) • (T u u *ᵥ z) + (a * b * (u ⬝ᵥ u) ^ 2) • z := by
    rw [hw]; ext i
    simp only [wv, TRr, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  by_cases h0 : u = 0
  · have : w = 0 := by rw [we, h0]; simp
    rw [this, h0]; simp
  have kw : T u u *ᵥ w = 0 := by
    have cb := congrArg (fun M => M *ᵥ z) (D.hcub u)
    simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    rw [we, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, cb]; module
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize h0
  have kv : T v v *ᵥ w = 0 := by
    rw [Dat.hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have nl : (P v + Q v) *ᵥ (T v y *ᵥ w) = T v y *ᵥ w := by
    have := congrArg (fun M => M *ᵥ y) (D.NL hv kv)
    simp only [← mulVec_mulVec, Dat.Lspec, mulVec_smul] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  have k := rig v w y hv kv
  rw [nl] at k
  rw [k, Dat.hnn r hv, map_smul, LinearMap.smul_apply, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma mkCD (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) :
    CD (TR T ℂ) (a : ℂ) (b : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cub : ∀ u, TR T ℂ u u * (TR T ℂ u u * TR T ℂ u u) = (((a : ℂ) + b) * (u ⬝ᵥ u)) • (TR T ℂ u u * TR T ℂ u u) - (((a : ℂ) * b) * (u ⬝ᵥ u) ^ 2) • TR T ℂ u u := by
    intro u
    ext l m
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * (TR T R x x * TR T R x x)) l m -
        ((algebraMap ℝ R (a + b) * (x ⬝ᵥ x)) * (TR T R x x * TR T R x x) l m - (algebraMap ℝ R (a * b) * (x ⬝ᵥ x) ^ 2) * TR T R x x l m))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by
        have := congrFun (congrFun (D.hcub x) l) m
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
        simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]
        rw [this]; ring) u
    simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have t1 : ∀ u, (TR T ℂ u u).trace = ((a : ℂ) * p + b * q) * (u ⬝ᵥ u) := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x).trace - algebraMap ℝ R (a * p + b * q) * (x ⬝ᵥ x))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, map_sub, map_mul, map_sum, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have t2 : ∀ u, (TR T ℂ u u * TR T ℂ u u).trace = ((a : ℂ) ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * TR T R x x).trace - algebraMap ℝ R (a ^ 2 * p + b ^ 2 * q) * (x ⬝ᵥ x) ^ 2)
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA2 D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have pq := D.pq
  have hp3 := D.hp3
  have hq3 := D.hq3
  refine ⟨ha, hb, fun u v => ?_, ht, fun u v x y => ?_, cub, fun u => ?_, fun u w hu hw hk => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16) (fun R _ _ x => (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self]) (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · by_contra hh
    obtain ⟨L, K, hLK⟩ := minor9 (TR T ℂ u u) (by omega)
    apply hLK
    exact trans (ι := Fin 16 ⊕ ((Fin 9 × Fin 16) ⊕ (Fin 16 × Fin 9))) (fun R _ _ x =>
        ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) * TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
          (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 9) (Fin 9) R).det)
      (fun R S _ _ _ _ φ x => by
        rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, TRn, of_apply]
        rfl)
      (fun x => by
        simp only [TRr]
        by_contra hd
        have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
        rw [Fintype.card_fin] at h1
        have h2 := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 9) (Fin 16) ℝ)
          (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
        by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
        · rw [h0] at h2; simp at h2
        · rw [D.hr _ h0] at h2; omega)
      (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))
  · have ab0 : (a : ℂ) * b ≠ 0 := mul_ne_zero ha hb
    obtain ⟨z, hz⟩ : ∃ z, z = ((a : ℂ) * b)⁻¹ • w := ⟨_, rfl⟩
    have wz : wv T ℂ (a + b) (a * b) u z = w := by
      have : TR T ℂ u u *ᵥ z = 0 := by rw [hz, mulVec_smul, hk, smul_zero]
      ext i
      simp only [wv, this, mulVec_zero, Pi.zero_apply, hu, Complex.coe_algebraMap]
      rw [hz, Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp; ring
    have k : ∀ y, (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y) = 0 := by
      intro y
      have := trans (ι := Fin 3 × Fin 16) (fun R _ _ x => ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) *
          ((TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i))) ⬝ᵥ
           (TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i)))) -
          4 * (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *
          ((TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) ⬝ᵥ
           (TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)))))
        (fun R S _ _ _ _ φ x => by simp only [map_sub, map_mul, map_ofNat, dpn, mvn, wvn]; rfl)
        (fun x => by simp only [TRr]; exact rgR D rig _ _ _) (fun i => (![u, z, y] : Fin 3 → VC) i.1 i.2)
      have e0 : (fun i => (![u, z, y] : Fin 3 → VC) 0 i) = u := rfl
      have e1 : (fun i => (![u, z, y] : Fin 3 → VC) 1 i) = z := rfl
      have e2 : (fun i => (![u, z, y] : Fin 3 → VC) 2 i) = y := rfl
      simp only [e0, e1, e2, wz, hu, hw] at this
      linear_combination this
    have sq : ∀ y y', (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y') = 0 := fun y y' => by
      have := k (y + y')
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, k y, k y', dotProduct_comm (TR T ℂ w w *ᵥ y')] at this
      linear_combination (1 / 2 : ℂ) * this
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    refine dotProduct_eq_zero _ fun y' => ?_
    have := sq y y'
    rwa [dotProduct_mulVec, ← mulVec_transpose, ht] at this
  · refine shift_rank ha hab ?_ (p := p) (by omega) ?_
    · have := cub u; rw [hu] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
  · have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
    refine shift_rank hb hba (b := (a : ℂ)) ?_ (p := q) (by omega) ?_
    · have := cub u; rw [hu, add_comm (a : ℂ) b, mul_comm (a : ℂ) b] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
end n5
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.K.B
section n6

theorem h2 : H2 := by
  intro T a b p q P Q ha hb pq hp3 hq3 hs ht hp h rig
  have D : Dat T a b p q P Q := ⟨ha, hb, pq, hp3, hq3, hs, ht, hp, h⟩
  have C := mkCD D rig
  have hab : (a : ℂ) ≠ b := by exact_mod_cast (ha.trans hb).ne
  have ex : ∀ l i, ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u : V16, (T u u * T u u) l i = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
    intro l i
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 16) ℝ, f = (TR T (MvPolynomial (Fin 16) ℝ) MvPolynomial.X MvPolynomial.X * TR T (MvPolynomial (Fin 16) ℝ) MvPolynomial.X MvPolynomial.X) l i :=
      ⟨_, rfl⟩
    have ev : ∀ {S : Type} [CommRing S] [Algebra ℝ S] (z : Fin 16 → S), MvPolynomial.aeval z f = (TR T S z z * TR T S z z) l i := by
      intro S _ _ z
      have e : (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] S) ∘ MvPolynomial.X = z := funext fun i => MvPolynomial.aeval_X z i
      rw [hf]
      simp only [Matrix.mul_apply, map_sum, map_mul, TRn, e]
    have er : ∀ u : V16, MvPolynomial.eval u f = (T u u * T u u) l i := fun u => by
      have := ev u
      rw [TRr] at this
      exact this
    obtain ⟨c, hc⟩ := null_dvd f fun z hz => by rw [ev, C.null hab z hz]; rfl
    obtain ⟨B, hB⟩ := quartic f c hc fun r u => by
      rw [er, er, Dat.hTs, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    exact ⟨B, fun u => by rw [← er, hB]⟩
  choose B hB using ex
  exact ⟨B, fun u l i => hB l i u⟩
end n6
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.OQ

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro R σ m E hR h hc hm h7
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.OQ.finalB OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.OQ.h1 OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.OQ.h2 R σ m E hR h hc hm h7
