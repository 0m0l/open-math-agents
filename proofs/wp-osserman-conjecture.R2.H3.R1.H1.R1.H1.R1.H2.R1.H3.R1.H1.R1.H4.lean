import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
Two complex structures in the kernel of the rank 7 Jacobi projections: the complement of both and of u
has rank 6 and factors linearly, so there are eight complex structures.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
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
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six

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

open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

open scoped MatrixOrder ComplexOrder in
lemma psd_square {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ} (h1 : L.transpose = L)
    (h2 : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ L.mulVec x) :
    ∃ K : Matrix (Fin p) (Fin p) ℝ, L = K * K.transpose := by
  have h : L.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨herm h1, fun x => by simpa using h2 x⟩
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨B.transpose, ?_⟩
  rw [hB, transpose_transpose, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.Alg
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

lemma quad3 {t1 t2 t3 a b x l0 l1 k : ℝ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ t, t = t1 ∨ t = t2 ∨ t = t3 →
      (a + t * b) ^ 2 * x = (a + t * b) * (l0 + t * l1) + t * k) : k = 0 := by
  have e1 := h t1 (Or.inl rfl)
  have e2 := h t2 (Or.inr (Or.inl rfl))
  have e3 := h t3 (Or.inr (Or.inr rfl))
  have d1 : t1 - t2 ≠ 0 := sub_ne_zero.2 h12
  have d2 : t1 - t3 ≠ 0 := sub_ne_zero.2 h13
  have d3 : t2 - t3 ≠ 0 := sub_ne_zero.2 h23
  obtain ⟨c0, hc0⟩ : ∃ c, c = a * (a * x - l0) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = 2 * a * b * x - a * l1 - b * l0 - k := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = b * (b * x - l1) := ⟨_, rfl⟩
  have f1 : c0 + c1 * t1 + c2 * t1 ^ 2 = 0 := by rw [hc0, hc1, hc2]; linear_combination e1
  have f2 : c0 + c1 * t2 + c2 * t2 ^ 2 = 0 := by rw [hc0, hc1, hc2]; linear_combination e2
  have f3 : c0 + c1 * t3 + c2 * t3 ^ 2 = 0 := by rw [hc0, hc1, hc2]; linear_combination e3
  have g1 : c1 + c2 * (t1 + t2) = 0 := mul_left_cancel₀ d1 (by linear_combination f1 - f2)
  have g2 : c1 + c2 * (t1 + t3) = 0 := mul_left_cancel₀ d2 (by linear_combination f1 - f3)
  have g3 : c2 = 0 := mul_left_cancel₀ d3 (by linear_combination g1 - g2)
  have g4 : c1 = 0 := by rw [g3] at g1; linarith
  have g5 : c0 = 0 := by rw [g3, g4] at f1; linarith
  have k0 : a * x - l0 = 0 := (mul_eq_zero.1 (hc0.symm.trans g5)).resolve_left ha
  have k2 : b * x - l1 = 0 := (mul_eq_zero.1 (hc2.symm.trans g3)).resolve_left hb
  linear_combination hc1 - g4 + a * k2 + b * k0

/-- The defect of additivity vanishes. -/
lemma triple {n p : ℕ} (hnp : 3 * p ≤ n + 2) {C Y Z : Matrix (Fin n) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {C' Y' Z' : Matrix (Fin p) (Fin n) ℝ}
    (hC : C' * C = 1) (hY : Y' * Y = 1) (hZ : Z' * Z = 1) (hE : E.transpose = E)
    (hB : ∀ v, Y.transpose.mulVec v = 0 → E.mulVec v ⬝ᵥ v = 0)
    (hAB : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ C.transpose.mulVec a = 0 ∧ Y.transpose.mulVec b = 0)
    (hAC : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ C.transpose.mulVec a = 0 ∧ Z.transpose.mulVec b = 0)
    (hABC : ∀ v, C.transpose.mulVec v = 0 → Y.transpose.mulVec v = 0 → Z.transpose.mulVec v = 0 →
      v = 0) {G : Set ℝ} (hG : G.Infinite)
    (h : ∀ t ∈ G, t ≠ 0 ∧ ∃ S : Matrix (Fin p) (Fin p) ℝ, S.transpose = -S ∧
      t • E = (Y + t • Z) * S.transpose * C.transpose + C * S * (Y + t • Z).transpose +
        C * S * S.transpose * C.transpose) : E = 0 := by
  choose! ht S hS hSE using h
  -- the common kernel
  let K : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.ker (Y.transpose.mulVecLin.prod Z.transpose.mulVecLin)
  have hK : ∀ v ∈ K, Y.transpose.mulVec v = 0 ∧ Z.transpose.mulVec v = 0 := fun v hv => by
    have h1 : (Y.transpose.mulVecLin.prod Z.transpose.mulVecLin) v = 0 := hv
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hKn : n ≤ Module.finrank ℝ K + 2 * p := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (Y.transpose.mulVecLin.prod Z.transpose.mulVecLin)
    have h2 := Submodule.finrank_le (LinearMap.range
      (Y.transpose.mulVecLin.prod Z.transpose.mulVecLin))
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
    rw [Module.finrank_fin_fun] at h1
    show n ≤ Module.finrank ℝ (LinearMap.ker _) + 2 * p
    omega
  let W : Submodule ℝ (Fin p → ℝ) := LinearMap.range (C.transpose.mulVecLin.comp K.subtype)
  have hW : p ≤ Module.finrank ℝ W + 2 := by
    have : Module.finrank ℝ W = Module.finrank ℝ K := by
      refine LinearMap.finrank_range_of_inj ?_
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      exact Subtype.ext (hABC v.1 hv (hK v.1 v.2).1 (hK v.1 v.2).2)
    omega
  have tr : ∀ (t : ℝ) (v : Fin n → ℝ), (Y + t • Z).transpose.mulVec v =
      Y.transpose.mulVec v + t • Z.transpose.mulVec v := by
    intro t v
    rw [transpose_add, transpose_smul, add_mulVec, smul_mulVec]
  have hSW : ∀ t ∈ G, ∀ w ∈ W, (S t).mulVec w = 0 := by
    rintro t htG w ⟨v, rfl⟩
    obtain ⟨k1, k2⟩ := hK v.1 v.2
    have e := congrArg (fun R => R.mulVec v.1 ⬝ᵥ v.1) (hSE t htG)
    have e0 : (Y + t • Z).transpose.mulVec v.1 = 0 := by rw [tr, k1, k2, smul_zero, add_zero]
    have c1 : ((Y + t • Z) * (S t).transpose * C.transpose).mulVec v.1 ⬝ᵥ v.1 = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, adj, e0, dotProduct_zero]
    have c2 : (C * S t * (Y + t • Z).transpose).mulVec v.1 = 0 := by
      rw [← mulVec_mulVec, e0, mulVec_zero]
    have c3 : (C * S t * (S t).transpose * C.transpose).mulVec v.1 ⬝ᵥ v.1 =
        (S t).transpose.mulVec (C.transpose.mulVec v.1) ⬝ᵥ
          (S t).transpose.mulVec (C.transpose.mulVec v.1) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, adj, adj]
    simp only [add_mulVec _ _ v.1, add_dotProduct, c1, c2, c3, smul_mulVec, smul_dotProduct,
      hB _ k1, smul_zero, zero_dotProduct, zero_add] at e
    have e1 := dotProduct_self_eq_zero.1 e.symm
    rw [hS t htG, neg_mulVec, neg_eq_zero] at e1
    exact e1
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
    refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B.eq_of_quad hE transpose_zero fun v => ?_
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
  have surj : ∀ {F : Matrix (Fin n) (Fin p) ℝ} {F' : Matrix (Fin p) (Fin n) ℝ}, F' * F = 1 →
      (∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ C.transpose.mulVec a = 0 ∧ F.transpose.mulVec b = 0) →
      ∃ a, C.transpose.mulVec a = 0 ∧ F.transpose.mulVec a = y := by
    intro F F' hF hd
    obtain ⟨a, b, hab, ha, hb⟩ := hd (F'.transpose.mulVec y)
    refine ⟨a, ha, ?_⟩
    have e := congrArg (fun z => F.transpose.mulVec z) hab
    simp only [mulVec_add, hb, add_zero, mulVec_mulVec] at e
    rw [← e, ← transpose_mul, hF, transpose_one, one_mulVec]
  obtain ⟨v1, hv1, hv1'⟩ := surj hY hAB
  obtain ⟨v2, hv2, hv2'⟩ := surj hZ hAC
  have α0 : α ≠ 0 := fun h0 => hy (by rw [← hv1', ep v1 hv1, h0, zero_smul])
  have β0 : β ≠ 0 := fun h0 => hy (by rw [← hv2', eq v2 hv2, h0, zero_smul])
  have e0 : C'.mulVec (E.mulVec v2) ≠ 0 := fun h0 => hy (by rw [← hv2', eq v2 hv2, h0, smul_zero])
  have hst : ∀ t ∈ G, t = s t * (α + t * β) := by
    intro t htG
    have e := eB t htG v2 hv2
    rw [ep v2 hv2, eq v2 hv2, smul_smul, ← add_smul] at e
    have e' := smul_left_injective ℝ e0 e
    rw [← e', mul_div_cancel₀ _ (s0 t htG)]
  have key : ∀ i j, (C * ω * ω.transpose * C.transpose) i j = 0 := by
    intro i j
    refine quad3 (Ne.symm h2) (Ne.symm h3.1) (Ne.symm h3.2) α0 β0 (x := E i j)
      (l0 := (Y * ω.transpose * C.transpose + C * ω * Y.transpose) i j)
      (l1 := (Z * ω.transpose * C.transpose + C * ω * Z.transpose) i j) ?_
    intro t h'
    have htG : t ∈ G := by rcases h' with rfl | rfl | rfl <;> assumption
    have e := congrFun (congrFun (hSE t htG) i) j
    rw [hs t htG] at e
    have e' : t * E i j = s t * ((Y * ω.transpose * C.transpose + C * ω * Y.transpose) i j +
        t * (Z * ω.transpose * C.transpose + C * ω * Z.transpose) i j) +
        s t * s t * (C * ω * ω.transpose * C.transpose) i j := by
      rw [← smul_eq_mul, ← Matrix.smul_apply, e]
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have q := hst t htG
    refine mul_left_cancel₀ (ht t htG) ?_
    obtain ⟨g, hg⟩ : ∃ g, g = α + t * β := ⟨_, rfl⟩
    rw [← hg] at q ⊢
    calc t * (g ^ 2 * E i j) = g ^ 2 * (t * E i j) := by ring
      _ = (s t * g) * (g * ((Y * ω.transpose * C.transpose + C * ω * Y.transpose) i j +
        t * (Z * ω.transpose * C.transpose + C * ω * Z.transpose) i j)) +
        (s t * g) * (s t * g) * (C * ω * ω.transpose * C.transpose) i j := by rw [e']; ring
      _ = _ := by rw [← q]; ring
  have k0 : C * ω * ω.transpose * C.transpose = 0 := Matrix.ext key
  have hC' : C.transpose * C'.transpose = 1 := by rw [← transpose_mul, hC, transpose_one]
  have k1 : ω * ω.transpose = 0 := by
    calc ω * ω.transpose = (C' * C) * ω * ω.transpose * (C.transpose * C'.transpose) := by
          rw [hC, hC', Matrix.one_mul, Matrix.mul_one]
      _ = C' * (C * ω * ω.transpose * C.transpose) * C'.transpose := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [k0, Matrix.mul_zero, Matrix.zero_mul]
  refine hy (dotProduct_self_eq_zero.1 ?_)
  have : ω * ω = 0 := by rw [w1, Matrix.mul_neg, neg_eq_zero] at k1; exact k1
  rw [adj, w1, neg_mulVec, mulVec_mulVec, this, zero_mulVec, neg_zero, dotProduct_zero]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
open Matrix Topology Filter OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.Alg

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

section Glue6
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)

include hs ht hp hr in
/-- The points whose kernel is transversal to the kernel at X span the space. -/
lemma good_span (hn : 2 * ν < n) {X : Fin n → ℝ} (hX : X ≠ 0) :
    ⊤ ≤ Submodule.span ℝ {Y : Fin n → ℝ | Y ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧
      (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0} := by
  -- a matrix whose range is the kernel at X
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℝ, (∀ v, (T X X).mulVec (Q.mulVec v) = 0) ∧
      ∀ v, (T X X).mulVec v = 0 → Q.mulVec v = v := by
    obtain ⟨w, hw, hw1, -⟩ := common2 hn (hr X hX) (hr X hX)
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
    obtain ⟨w, hw, hwX, hwY⟩ := common2 hn (hr X hX) (hr Y hY)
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



include hs hr in
/-- Transversality to the kernel at X is an open condition. -/
lemma good_near {X Y : Fin n → ℝ} (hY : Y ≠ 0) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : ∀ v, (T X X).mulVec (Q.mulVec v) = 0)
    (hQ2 : ∀ v, (T X X).mulVec v = 0 → Q.mulVec v = v)
    (hg : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0)
    (Z : Fin n → ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Y + t • Z ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧
      (T X X).mulVec a = 0 ∧ (T (Y + t • Z) (Y + t • Z)).mulVec b = 0 := by
  have h0 : ν ≤ (T Y Y * Q).rank := by
    rw [← hr Y hY]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := hg v
    refine ⟨a, ?_⟩
    show (T Y Y * Q).mulVec a = (T Y Y).mulVec (a + b)
    rw [← mulVec_mulVec, hQ2 a ha, mulVec_add, hb, add_zero]
  have h1 := rank_lower (fun t => T (Y + t • Z) (Y + t • Z) * Q)
    ((pencil_cont T hs Y Z).matrix_mul continuous_const)
  simp only [zero_smul, add_zero] at h1
  filter_upwards [(line_ne (Y := Z) hY).filter_mono nhdsWithin_le_nhds,
    h1.filter_mono nhdsWithin_le_nhds] with t b c
  refine ⟨b, fun v => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Y + t • Z := ⟨_, rfl⟩
  rw [← hu] at b c ⊢
  have h2 : LinearMap.range (T u u * Q).mulVecLin = LinearMap.range (T u u).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨Q.mulVec v, by simp [mulVec_mulVec]⟩
    · show (T u u).rank ≤ (T u u * Q).rank
      rw [hr u b]
      exact h0.trans c
  have h3 : (T u u).mulVec v ∈ LinearMap.range (T u u * Q).mulVecLin := by
    rw [h2]
    exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h3
  have hw' : (T u u).mulVec (Q.mulVec w) = (T u u).mulVec v := by
    rw [mulVec_mulVec]
    exact hw
  exact ⟨Q.mulVec w, v - Q.mulVec w, by abel, hQ1 _, by rw [mulVec_sub, hw', sub_self]⟩

lemma halve {A B : Matrix (Fin n) (Fin n) ℝ} (h : (2 : ℝ) • A = B + B) : A = B := by
  rw [← two_smul ℝ] at h
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

include hs ht hp hr

/-- Extension of the factor at X to one more point. -/
lemma ext_factor (hn : 2 * ν < n) {X : Fin n → ℝ} (hX : X ≠ 0) {C : Matrix (Fin n) (Fin ν) ℝ}
    (h0 : T X X = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose) {Y : Fin n → ℝ} (hY : Y ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin ν) ℝ, T Y Y = M * (1 : Matrix (Fin ν) (Fin ν) ℝ) * M.transpose ∧
      (2 : ℝ) • T X Y = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * M.transpose + M * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose := by
  obtain ⟨w, hw, hw1, hw2⟩ := common2 hn (hr X hX) (hr Y hY)
  have k1 := dual T hs ht hp hr hX hw1
  have k2 := dual T hs ht hp hr hY hw2
  obtain ⟨m, hm1, hm2⟩ := local_norm T hs ht hp hr hX (D := (1 : Matrix (Fin ν) (Fin ν) ℝ)) (by simp) h0 hw k1
  refine ⟨m Y, halve (hm2 _ _ k2 k2), ?_⟩
  rw [hm2 _ _ k1 k2, hm1]

/-- Additivity on a pair of points, also when the three kernels have no common vector. -/
lemma pair_add (hn : 2 * ν < n) (hn' : 3 * ν ≤ n + 2) {X : Fin n → ℝ} (hX : X ≠ 0)
    {C : Matrix (Fin n) (Fin ν) ℝ} (h0 : T X X = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose) {Y Z : Fin n → ℝ}
    (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (gY : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Y Y).mulVec b = 0)
    (gZ : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ (T X X).mulVec a = 0 ∧ (T Z Z).mulVec b = 0)
    {M N : Matrix (Fin n) (Fin ν) ℝ} (hM : T Y Y = M * (1 : Matrix (Fin ν) (Fin ν) ℝ) * M.transpose)
    (hN : T Z Z = N * (1 : Matrix (Fin ν) (Fin ν) ℝ) * N.transpose)
    (hM2 : (2 : ℝ) • T X Y = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * M.transpose + M * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose)
    (hN2 : (2 : ℝ) • T X Z = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * N.transpose + N * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose) :
    (2 : ℝ) • T Y Z = M * (1 : Matrix (Fin ν) (Fin ν) ℝ) * N.transpose + N * (1 : Matrix (Fin ν) (Fin ν) ℝ) * M.transpose := by
  have hU : IsUnit (1 : Matrix (Fin ν) (Fin ν) ℝ).det := by simp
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
  obtain ⟨M', hM'⟩ := fac_inj (hr Y hY) hM
  obtain ⟨N', hN'⟩ := fac_inj (hr Z hZ) hN
  have hCt : C.transpose * C'.transpose = 1 := by rw [← transpose_mul, hC, transpose_one]
  have kX : ∀ {v}, (T X X).mulVec v = 0 → C.transpose.mulVec v = 0 :=
    fun h => fac_ker (hr X hX) hU h0 h
  have kY : ∀ {v}, (T Y Y).mulVec v = 0 → M.transpose.mulVec v = 0 :=
    fun h => fac_ker (hr Y hY) hU hM h
  have kZ : ∀ {v}, (T Z Z).mulVec v = 0 → N.transpose.mulVec v = 0 :=
    fun h => fac_ker (hr Z hZ) hU hN h
  have kX' : ∀ {v}, C.transpose.mulVec v = 0 → (T X X).mulVec v = 0 :=
    fun h => by rw [h0, ← mulVec_mulVec, h, mulVec_zero]
  have kY' : ∀ {v}, M.transpose.mulVec v = 0 → (T Y Y).mulVec v = 0 :=
    fun h => by rw [hM, ← mulVec_mulVec, h, mulVec_zero]
  have kZ' : ∀ {v}, N.transpose.mulVec v = 0 → (T Z Z).mulVec v = 0 :=
    fun h => by rw [hN, ← mulVec_mulVec, h, mulVec_zero]
  simp only [Matrix.mul_one] at h0 hM hN hM2 hN2 ⊢
  -- the projection onto the kernel at X along the range of C'
  have hQ1 : ∀ v, (T X X).mulVec ((1 - C'.transpose * C.transpose).mulVec v) = 0 := by
    intro v
    refine kX' ?_
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hCt, Matrix.one_mul,
      sub_self, zero_mulVec]
  have hQ2 : ∀ v, (T X X).mulVec v = 0 → (1 - C'.transpose * C.transpose).mulVec v = v := by
    intro v hv
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, kX hv, mulVec_zero, sub_zero]
  have near := good_near T hs hr hY hQ1 hQ2 gY Z
  have hG : {t : ℝ | t ≠ 0 ∧ Y + t • Z ≠ 0}.Infinite := by
    have h1 : {t : ℝ | t ≠ 0 ∧ Y + t • Z ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, near] with t a b
      exact ⟨a, b.1⟩
    intro hf
    exact infinite_of_mem_nhds (0 : ℝ) (insert_mem_nhds_iff.2 h1) (hf.insert 0)
  suffices hE : (2 : ℝ) • T Y Z - (M * N.transpose + N * M.transpose) = 0 from sub_eq_zero.1 hE
  refine triple hn' hC hM' hN' ?_ ?_ ?_ ?_ ?_ hG ?_
  · simp only [transpose_sub, transpose_smul, ht, transpose_add, transpose_mul,
      transpose_transpose]
    rw [add_comm (N * M.transpose)]
  · intro v hv
    have k := dual T hs ht hp hr hY (kY' hv)
    have e1 : (T Y Z).mulVec v ⬝ᵥ v = 0 := by rw [hp, k, zero_dotProduct]
    rw [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      add_zero, sub_dotProduct, smul_dotProduct, e1, adj M, hv, dotProduct_zero, smul_zero, sub_zero]
  · intro v
    obtain ⟨a, b, h, ha, hb⟩ := gY v
    exact ⟨a, b, h, kX ha, kY hb⟩
  · intro v
    obtain ⟨a, b, h, ha, hb⟩ := gZ v
    exact ⟨a, b, h, kX ha, kZ hb⟩
  · intro v h1 h2 h3
    by_contra hv
    exact hc ⟨v, hv, kX' h1, kY' h2, kZ' h3⟩
  rintro t ⟨t0, tu⟩
  refine ⟨t0, ?_⟩
  obtain ⟨F, hF1, hF2⟩ := ext_factor T hs ht hp hr hn hX (by rw [Matrix.mul_one]; exact h0) tu
  simp only [Matrix.mul_one] at hF1 hF2
  obtain ⟨P, hP⟩ : ∃ P, P = F - (M + t • N) := ⟨_, rfl⟩
  have hFP : F = M + t • N + P := by rw [hP]; abel
  have e1 : C * P.transpose + P * C.transpose = 0 := by
    have e2 : (2 : ℝ) • T X (Y + t • Z) = (2 : ℝ) • T X Y + t • ((2 : ℝ) • T X Z) := by
      rw [map_add, map_smul, smul_add, smul_comm]
    rw [hF2, hM2, hN2, hFP] at e2
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add] at e2
    rw [← sub_eq_zero] at e2
    rw [← e2]
    abel
  obtain ⟨S, hS⟩ : ∃ S, S = -(P.transpose * C'.transpose) := ⟨_, rfl⟩
  have hPS : P = C * S := by
    have e2 := congrArg (fun R => R * C'.transpose) e1
    simp only [Matrix.add_mul, Matrix.mul_assoc, hCt, Matrix.mul_one, Matrix.zero_mul] at e2
    rw [hS, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_right e2
  have hSS : S.transpose = -S := by
    rw [hPS, transpose_mul] at e1
    have e2 := congrArg (fun R => C' * R * C'.transpose) e1
    have e3 : C' * (C * (S.transpose * C.transpose) + C * S * C.transpose) * C'.transpose =
        (C' * C) * S.transpose * (C.transpose * C'.transpose) +
          (C' * C) * S * (C.transpose * C'.transpose) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [e3, hC, hCt, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at e2
    exact eq_neg_of_add_eq_zero_left e2
  refine ⟨S, hSS, ?_⟩
  have e4 : t • ((2 : ℝ) • T Y Z) = F * F.transpose - M * M.transpose -
      (t * t) • (N * N.transpose) := by
    rw [← hF1, pencil_expand T hs, ← hM, ← hN, smul_smul, mul_comm t 2]
    abel
  rw [smul_sub, e4, hFP, hPS]
  simp only [transpose_add, transpose_smul, transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
  abel

/-- Global linear factorization with three factors in special position allowed. -/
theorem global6 (hn : 2 * ν < n) (hn' : 3 * ν ≤ n + 2)
    (hpos : ∀ u y, 0 ≤ (T u u).mulVec y ⬝ᵥ y) :
    ∃ m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ, ∀ u, T u u = m u * (m u).transpose := by
  obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ, X ≠ 0 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp at this⟩
  have hU : IsUnit (1 : Matrix (Fin ν) (Fin ν) ℝ).det := by simp
  obtain ⟨C, h0⟩ : ∃ C : Matrix (Fin n) (Fin ν) ℝ, T X X = C * (1 : Matrix (Fin ν) (Fin ν) ℝ) * C.transpose := by
    obtain ⟨w, hw, hw1, -⟩ := common2 hn (hr X hX) (hr X hX)
    have hwX := dual T hs ht hp hr hX hw1
    obtain ⟨D, m, x, hD, hD', -, hm⟩ := local_factor T hs ht hp hr hw
    have h1 := halve (hm X X hwX hwX)
    obtain ⟨E, hE⟩ := fac_inj (hr X hX) h1
    have hE' : (m X).transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
    have h2 : D = E * T X X * E.transpose := by
      calc D = (E * m X) * D * ((m X).transpose * E.transpose) := by
            rw [hE, hE', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
    obtain ⟨K, hK⟩ := psd_square hD fun x => by
      rw [h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, adj]
      exact hpos _ _
    refine ⟨m X * K, ?_⟩
    rw [h1, hK, transpose_mul]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  let b := Module.Basis.ofSpan (good_span T hs ht hp hr hn hX)
  have hb : ∀ i, b i ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ a c, v = a + c ∧
      (T X X).mulVec a = 0 ∧ (T (b i) (b i)).mulVec c = 0 := fun i =>
    Module.Basis.ofSpan_subset (good_span T hs ht hp hr hn hX) ⟨i, rfl⟩
  choose M hM1 hM2 using fun i => ext_factor T hs ht hp hr hn hX h0 (hb i).1
  have hpair : ∀ i j, (2 : ℝ) • T (b i) (b j) =
      M i * (1 : Matrix (Fin ν) (Fin ν) ℝ) * (M j).transpose + M j * (1 : Matrix (Fin ν) (Fin ν) ℝ) * (M i).transpose := fun i j =>
    pair_add T hs ht hp hr hn hn' hX h0 (hb i).1 (hb j).1 (hb i).2 (hb j).2 (hM1 i) (hM1 j)
      (hM2 i) (hM2 j)
  let m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ := b.constr ℝ M
  have hm : ∀ i, m (b i) = M i := fun i => b.constr_basis ℝ M i
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mk₂ ℝ (fun u v => m u * (m v).transpose + m v * (m u).transpose)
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
    show (2 : ℝ) • T (b i) (b j) = m (b i) * (m (b j)).transpose + m (b j) * (m (b i)).transpose
    rw [hm, hm, hpair, Matrix.mul_one, Matrix.mul_one]
  exact ⟨m, fun u => halve (LinearMap.congr_fun (LinearMap.congr_fun hF u) u)⟩

end Glue6
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B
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

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B Matrix in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.factorization :
  ∀ n ν : ℕ, 2 * ν < n → 3 * ν ≤ n + 2 → ∀ R : Fin n → Fin n → Fin n → Fin n → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).rank = ν) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → ∀ y,
      0 ≤ (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec y ⬝ᵥ y) →
    ∃ M : Fin ν → Matrix (Fin n) (Fin n) ℝ, ∀ u : Fin n → ℝ,
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
          ∑ s, Matrix.vecMulVec ((M s).mulVec u) ((M s).mulVec u) := by
  intro n ν hn hn' R h1 h2 h3 hrk hps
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
  have hpos : ∀ u y, 0 ≤ (T u u).mulVec y ⬝ᵥ y := by
    intro u y
    by_cases hu : u = 0
    · rw [hu, map_zero, zero_mulVec, zero_dotProduct]
    obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
    have : T (r • v) (r • v) = (r * r) • T v v := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [this, smul_mulVec, smul_dotProduct, hTu, smul_eq_mul]
    exact mul_nonneg (mul_self_nonneg r) (hps v hv y)
  obtain ⟨m, hm⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B.global6 T hs ht hp hr hn hn' hpos
  refine ⟨fun s => Matrix.of fun i j => m (Pi.single j 1) i s, fun u => ?_⟩
  have : mm (fun s => Matrix.of fun i j => m (Pi.single j 1) i s) u = m u := by
    ext i s
    have h5 : u = ∑ j, u j • (Pi.single j 1 : Fin n → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h5]
    rw [map_sum, Matrix.sum_apply]
    simp only [mm, mulVec, dotProduct, of_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e : ∑ s, vecMulVec ((Matrix.of fun i j => m (Pi.single j 1) i s).mulVec u)
      ((Matrix.of fun i j => m (Pi.single j 1) i s).mulVec u) =
      mm (fun s => Matrix.of fun i j => m (Pi.single j 1) i s) u *
        (mm (fun s => Matrix.of fun i j => m (Pi.single j 1) i s) u).transpose := by
    ext i j
    simp only [mul_apply, transpose_apply, mm, of_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [e, this, ← hTu, hm]

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.B OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.Alg Matrix in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.sol :
  ∀ (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ), 
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 6) →
    ∃ M : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, Matrix.vecMulVec ((M s).mulVec u) ((M s).mulVec u) := by
  intro S hS hP
  have hsym : ∀ u : Fin 16 → ℝ, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).transpose = (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) := by
    intro u
    have h4 := pair_symm' hS.1 hS.2.1 hS.2.2
    ext l i
    rw [transpose_apply, of_apply, of_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h4 l k j i, hS.1 j i l k, hS.2.1 i j l k]
    ring
  obtain ⟨M, hM⟩ := factorization 16 6 (by norm_num) (by norm_num) S hS.1 hS.2.1 hS.2.2
    (fun u hu => by
      have h := rank_proj (hsym u) (hP u hu).1
      rw [(hP u hu).2] at h
      exact_mod_cast h)
    (fun u hu y => by
      rw [← (hP u hu).1, ← mulVec_mulVec, adj, hsym u]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact ⟨M, fun u _ => hM u⟩

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4
open scoped BigOperators
section Extra

variable {n : ℕ}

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

open Matrix

lemma skew_dot {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (x y : Fin 16 → ℝ) :
    A.mulVec x ⬝ᵥ y = -(x ⬝ᵥ A.mulVec y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, neg_neg]

/-- Skew matrices with orthogonal values anticommute. -/
lemma anti {A B : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (hB : B.transpose = -B)
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → A.mulVec u ⬝ᵥ B.mulVec u = 0) :
    A * B = -(B * A) := by
  have h0 : ∀ u : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec u = 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    have hr := (Real.sqrt_pos.2 hp).ne'
    have h1 := h ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) (by
      change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne'])
    rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hi := inv_ne_zero hr
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hi)).resolve_left hi
  have h2 : ∀ u v : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec v + A.mulVec v ⬝ᵥ B.mulVec u = 0 := by
    intro u v
    have := h0 (u + v)
    rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h0 u, h0 v] at this
    linarith
  ext i j
  have h3 := h2 (Pi.single i 1) (Pi.single j 1)
  have a1 : ∀ x y, A x y = -A y x := fun x y => by
    have := congrFun (congrFun hA y) x; simpa using this
  have b1 : ∀ x y, B x y = -B y x := fun x y => by
    have := congrFun (congrFun hB y) x; simpa using this
  simp only [mulVec_single_one, dotProduct, col_apply] at h3
  rw [Matrix.neg_apply, mul_apply, mul_apply]
  have e1 : ∑ x, A i x * B x j = -∑ x, A x i * B x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [a1 i x]; ring
  have e2 : ∑ x, B i x * A x j = -∑ x, A x j * B x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [b1 i x]; ring
  rw [e1, e2]; linarith

end Extra

open Matrix in
theorem cliff6 :
  ∀ (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ),
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 6) →
    ∃ J : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, S i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  intro S hS hP
  obtain ⟨M, hM⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.Six.sol S hS hP
  -- orthonormal values
  have gram : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ s t,
      (M s).mulVec u ⬝ᵥ (M t).mulVec u = if s = t then 1 else 0 := by
    intro u hu
    obtain ⟨p1, p2⟩ := hP u hu
    rw [hM u hu] at p1 p2
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 16) (Fin 6) ℝ, B = Matrix.of fun i s => (M s).mulVec u i :=
      ⟨_, rfl⟩
    have e : ∑ s, vecMulVec ((M s).mulVec u) ((M s).mulVec u) = B * B.transpose := by
      ext i j
      simp only [Matrix.sum_apply, vecMulVec_apply, mul_apply, transpose_apply, hB, of_apply]
    rw [e] at p1 p2
    -- the Gram matrix G has G * G * G = G * G and trace m, so the norm of 1 - G is zero
    obtain ⟨G, hG⟩ : ∃ G, G = B.transpose * B := ⟨_, rfl⟩
    have g1 : G.transpose = G := by rw [hG, transpose_mul, transpose_transpose]
    have g2 : G * G * G = G * G := by
      have := congrArg (fun X => B.transpose * X * B) p1
      simp only [Matrix.mul_assoc] at this
      rw [hG]; simp only [Matrix.mul_assoc]; exact this
    have g3 : G.trace = 6 := by rw [hG, trace_mul_comm]; exact p2
    have g4 : (G * G).trace = 6 := by
      rw [← p2, ← p1, hG]
      rw [show B.transpose * B * (B.transpose * B) = B.transpose * (B * B.transpose * B) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have g5 : ((1 - G) * (1 - G).transpose).trace = 0 := by
      have e2 : (1 - G) * (1 - G) = 1 - G - G + G * G := by noncomm_ring
      rw [transpose_sub, transpose_one, g1, e2, trace_add, trace_sub, trace_sub, trace_one, g3, g4,
        Fintype.card_fin]
      ring
    have g6 : ∀ s t, (1 - G) s t = 0 := by
      intro s t
      simp only [trace, diag_apply, mul_apply, transpose_apply] at g5
      have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg ((1 - G) i j)).1 g5 s (Finset.mem_univ s)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_self_nonneg ((1 - G) s j)).1 a1 t (Finset.mem_univ t))
    intro s t
    have := g6 s t
    rw [Matrix.sub_apply, one_apply, hG, mul_apply] at this
    simp only [transpose_apply, hB, of_apply] at this
    simp only [dotProduct]
    linarith
  have scale : ∀ u : Fin 16 → ℝ, u ≠ 0 → ∃ (r : ℝ) (v : Fin 16 → ℝ), r ≠ 0 ∧
      ∑ i, v i * v i = 1 ∧ u = r • v := by
    intro u hu
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
    · change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have skew0 : ∀ s (u : Fin 16 → ℝ), ∑ i, u i * u i = 1 → (M s).mulVec u ⬝ᵥ u = 0 := by
    intro s u hu
    have hz : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec u = 0 := by
      ext l
      simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, Finset.sum_mul]
      have e : ∑ i, ∑ j, ∑ k, u j * u k * S i j k l * u i =
          -∑ i, ∑ j, ∑ k, u j * u k * S i j k l * u i := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [hS.1 j i k l]
        ring
      linarith
    rw [hM u hu, sum_mulVec] at hz
    have h1 := congrArg (fun x => (M s).mulVec u ⬝ᵥ x) hz
    simp only [vecMulVec_mulVec, dotProduct_sum, dotProduct_zero, op_smul_eq_smul,
      dotProduct_smul, gram u hu, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact h1
  have skewA : ∀ s (u : Fin 16 → ℝ), (M s).mulVec u ⬝ᵥ u = 0 := by
    intro s u
    by_cases hu : u = 0
    · subst hu; simp
    obtain ⟨r, v, -, hv, rfl⟩ := scale u hu
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, skew0 s v hv, smul_zero, smul_zero]
  have hsk : ∀ s, (M s).transpose = -M s := by
    intro s
    ext i j
    have a := skewA s (Pi.single i 1 + Pi.single j 1)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, skewA, skewA] at a
    simp at a
    rw [transpose_apply, Matrix.neg_apply]
    linarith
  have hsq : ∀ s, M s * M s = -1 := by
    intro s
    have key : ∀ x y : Fin 16 → ℝ, (M s).mulVec x ⬝ᵥ (M s).mulVec y = x ⬝ᵥ y := by
      have q : ∀ u : Fin 16 → ℝ, (M s).mulVec u ⬝ᵥ (M s).mulVec u = u ⬝ᵥ u := by
        intro u
        by_cases hu : u = 0
        · subst hu; simp
        obtain ⟨r, v, -, hv, rfl⟩ := scale u hu
        have hv' : v ⬝ᵥ v = 1 := hv
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, gram v hv, if_pos rfl, smul_dotProduct,
          dotProduct_smul, hv']
      intro x y
      have a := q (x + y)
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
        dotProduct_add, dotProduct_add, q x, q y, dotProduct_comm ((M s).mulVec y),
        dotProduct_comm y x] at a
      linarith
    ext i j
    have a := key (Pi.single i 1) (Pi.single j 1)
    rw [skew_dot (hsk s), mulVec_mulVec] at a
    simp [Pi.single_apply] at a
    rw [Matrix.neg_apply, one_apply]
    simp only [eq_comm (a := i) (b := j)] at a ⊢
    linarith
  have hac : ∀ s t, s ≠ t → M s * M t = -(M t * M s) := fun s t hst =>
    anti (hsk s) (hsk t) fun u hu => by rw [gram u hu, if_neg hst]
  refine ⟨M, hsk, hsq, hac, fun i j k l => ?_⟩
  obtain ⟨CT, hCT⟩ : ∃ CT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, CT i j k l =
      0 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) + ∑ s, 1 / 3 * (M s i l * M s j k - M s j l * M s i k - 2 * (M s i j * M s k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have e0 : S i j k l = CT i j k l := by
    refine sub_eq_zero.1 (zero_of_jacobi_zero (D := fun p q r s => S p q r s - CT p q r s)
      (fun p q r s => by
        linarith [hS.1 p q r s, cliffTensor_skew1 0 (fun _ => 1 / 3) M hCT hsk p q r s])
      (fun p q r s => by
        linarith [hS.2.2 p q r s, cliffTensor_bianchi 0 (fun _ => 1 / 3) M hCT hsk p q r s])
      (fun u hu p s => ?_) i j k l)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 := congrFun (congrFun (hM u hu) s) p
    have e2 := cliffTensor_jacobi 0 (fun _ => 1 / 3) M hCT hsk hu s p
    rw [Matrix.of_apply] at e1
    rw [e1, e2]
    simp
  rw [e0, hCT, ← Finset.mul_sum]
  ring


open Matrix

lemma tK_sym {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K) :
    (∀ i j k l, (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) =
      -(K j l * K i k - K i l * K j k - 2 * (K j i * K k l))) ∧
    (∀ i j k l, (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) =
      -(K i k * K j l - K j k * K i l - 2 * (K i j * K l k))) ∧
    (∀ i j k l, (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) +
      (K j l * K k i - K k l * K j i - 2 * (K j k * K i l)) +
      (K k l * K i j - K i l * K k j - 2 * (K k i * K j l)) = 0) := by
  have hs : ∀ x y, K y x = -K x y := fun x y => by
    have := congrFun (congrFun hK x) y
    simpa using this
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · rw [hs i j]; ring
  · rw [hs k l]; ring
  · rw [hs i k, hs i j, hs j k]; ring

lemma tK_jac {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K) {u : Fin 16 → ℝ}
    (hu : ∑ i, u i * u i = 1) (l i : Fin 16) :
    ∑ j, ∑ k, u j * u k * (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) =
      3 * (K.mulVec u l * K.mulVec u i) := by
  have := cliffTensor_jacobi (n := 16) (m := 1) 0 (fun _ => 1) (fun _ => K)
    (CT := fun i j k l => K i l * K j k - K j l * K i k - 2 * (K i j * K k l))
    (fun i j k l => by simp) (fun _ => hK) hu l i
  rw [this]
  simp [Matrix.vecMulVec_apply]

lemma t0_jac {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) (l i : Fin 16) :
    ∑ j, ∑ k, u j * u k * (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      (1 : Matrix (Fin 16) (Fin 16) ℝ) l i - u l * u i := by
  have := cliffTensor_jacobi (n := 16) (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    (CT := fun i j k l => ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))) (fun i j k l => by simp)
    (fun s => s.elim0) hu l i
  rw [this]
  simp [Matrix.vecMulVec_apply]

lemma t0_sym :
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      -((if j = l then 1 else 0) * (if i = k then 1 else 0) -
      (if i = l then 1 else 0) * (if j = k then 1 else 0))) ∧
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      -((if i = k then 1 else 0) * (if j = l then 1 else 0) -
      (if j = k then 1 else 0) * (if i = l then 1 else 0))) ∧
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) +
      ((if j = l then 1 else 0) * (if k = i then 1 else 0) -
      (if k = l then 1 else 0) * (if j = i then 1 else 0)) +
      ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if i = l then 1 else 0) * (if k = j then 1 else 0)) = 0) := by
  refine ⟨fun i j k l => by ring, fun i j k l => by ring, fun i j k l => ?_⟩
  simp only [eq_comm (a := k) (b := i), eq_comm (a := j) (b := i), eq_comm (a := k) (b := j)]
  ring

/-- The Jacobi matrix of a curvature tensor is symmetric and kills u. -/
lemma jac_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (u : Fin 16 → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).transpose =
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) := by
  have h4 : ∀ i j k l, R i j k l = R k l i j := by
    intro i j k l
    linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
      r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
      r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
      r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]
  ext l i
  rw [transpose_apply, of_apply, of_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h4 l k j i, r1 j i l k, r2 i j l k]
  ring

lemma jac_self {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
  ext l
  simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, Finset.sum_mul]
  have e : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i =
      -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [r1 j i k l]
    ring
  linarith

/-- Remove one unit vector from the image of an orthogonal projection. -/
lemma sub_proj {Q : Matrix (Fin 16) (Fin 16) ℝ} {x : Fin 16 → ℝ} (q1 : Q.transpose = Q)
    (q2 : Q * Q = Q) (hx : Q.mulVec x = x) (hn : x ⬝ᵥ x = 1) :
    (Q - vecMulVec x x).transpose = Q - vecMulVec x x ∧
    (Q - vecMulVec x x) * (Q - vecMulVec x x) = Q - vecMulVec x x ∧
    (Q - vecMulVec x x).trace = Q.trace - 1 ∧
    ∀ y, Q.mulVec y = y → x ⬝ᵥ y = 0 → (Q - vecMulVec x x).mulVec y = y := by
  have hv : vecMul x Q = x := by rw [← mulVec_transpose, q1, hx]
  refine ⟨?_, ?_, ?_, fun y hy hxy => ?_⟩
  · rw [transpose_sub, q1, transpose_vecMulVec]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, q2, mul_vecMulVec, hx, vecMulVec_mul, hv,
      vecMulVec_mul_vecMulVec, hn, one_smul]
    abel
  · rw [trace_sub, trace_vecMulVec, hn]
  · rw [sub_mulVec, hy, vecMulVec_mulVec, hxy]
    simp

lemma unit_K {K : Matrix (Fin 16) (Fin 16) ℝ} (k1 : K.transpose = -K) (k2 : K * K = -1)
    {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    K.mulVec u ⬝ᵥ K.mulVec u = 1 ∧ u ⬝ᵥ K.mulVec u = 0 := by
  constructor
  · rw [skew_dot k1, mulVec_mulVec, k2, neg_mulVec, one_mulVec, dotProduct_neg, neg_neg]
    exact hu
  · have a := skew_dot k1 u u
    rw [dotProduct_comm] at a
    linarith

/-- If the span of the J_s u is orthogonal to K u, then K anticommutes with all J_s. -/
lemma perp6 {J : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ} {K : Matrix (Fin 16) (Fin 16) ℝ}
    (hJ : ∀ s, (J s).transpose = -J s) (hK : K.transpose = -K)
    {S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (hS : ∀ i j k l, S i j k l =
      1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec (K.mulVec u) = 0) (s : Fin 6) :
    J s * K = -(K * J s) := by
  refine anti (hJ s) hK fun u hu => ?_
  have hz := h u hu
  have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
      ∑ s, vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    ext l i
    have := cliffTensor_jacobi 0 (fun _ => 1 / 3) J (CT := S)
      (fun i j k l => by rw [hS, Finset.mul_sum]; ring) hJ hu l i
    rw [of_apply, this]
    simp
  rw [e, sum_mulVec] at hz
  have h5 := congrArg (fun x => K.mulVec u ⬝ᵥ x) hz
  simp only [vecMulVec_mulVec, dotProduct_sum, dotProduct_zero, op_smul_eq_smul,
    dotProduct_smul, smul_eq_mul] at h5
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
    rw [dotProduct_comm]; exact mul_self_nonneg _)).1 h5 s (Finset.mem_univ s)
  rw [dotProduct_comm (K.mulVec u)] at h6
  exact mul_self_eq_zero.1 h6

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4 Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  rintro R r1 r2 r3 hP ⟨K, L, k1, k2, l1, l2, hKL, hK⟩
  obtain ⟨t1, t2, t3⟩ := tK_sym k1
  obtain ⟨p1, p2, p3⟩ := tK_sym l1
  obtain ⟨z1, z2, z3⟩ := t0_sym
  obtain ⟨S, hS⟩ : ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, S i j k l =
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) - R i j k l -
        1 / 3 * (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) -
        1 / 3 * (L i l * L j k - L j l * L i k - 2 * (L i j * L k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hSJ : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        1 - (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - vecMulVec u u -
          vecMulVec (K.mulVec u) (K.mulVec u) - vecMulVec (L.mulVec u) (L.mulVec u) := by
    intro u hu
    ext l i
    have e := tK_jac k1 hu l i
    have e' := tK_jac l1 hu l i
    have e0 := t0_jac hu l i
    have e2 : ∑ j, ∑ k, u j * u k * S i j k l =
        ∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
        ∑ j, ∑ k, u j * u k * R i j k l -
        1 / 3 * ∑ j, ∑ k, u j * u k * (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) -
        1 / 3 * ∑ j, ∑ k, u j * u k * (L i l * L j k - L j l * L i k - 2 * (L i j * L k l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hS]; ring
    rw [of_apply, e2, e, e', e0]
    simp only [Matrix.sub_apply, of_apply, vecMulVec_apply]
    ring
  have hKLu : ∀ u : Fin 16 → ℝ, K.mulVec u ⬝ᵥ L.mulVec u = 0 := by
    intro u
    have a : K.mulVec u ⬝ᵥ L.mulVec u = -(u ⬝ᵥ (K * L).mulVec u) := by
      rw [skew_dot k1, mulVec_mulVec]
    have b : L.mulVec u ⬝ᵥ K.mulVec u = -(u ⬝ᵥ (L * K).mulVec u) := by
      rw [skew_dot l1, mulVec_mulVec]
    rw [hKL, neg_mulVec, dotProduct_neg] at a
    rw [dotProduct_comm] at b
    linarith
  have key : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 6 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec (K.mulVec u) = 0 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec (L.mulVec u) = 0 := by
    intro u hu
    rw [hSJ u hu]
    obtain ⟨n1, n2⟩ := unit_K k1 k2 hu
    obtain ⟨n3, n4⟩ := unit_K l1 l2 hu
    have hPs := jac_symm r1 r2 r3 u
    have hPu := jac_self r1 u
    obtain ⟨a1, a2⟩ := hP u hu
    obtain ⟨b1, b2⟩ := hK u hu
    generalize (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = P at *
    have q1 : (1 - P).transpose = 1 - P := by rw [transpose_sub, transpose_one, hPs]
    have q2 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a1]; simp
    have q3 : ∀ y, P.mulVec y = 0 → (1 - P).mulVec y = y := fun y hy => by
      rw [sub_mulVec, hy]; simp
    obtain ⟨c1, c2, c3, c4⟩ := sub_proj q1 q2 (q3 u hPu) hu
    obtain ⟨d1, d2, d3, d4⟩ := sub_proj c1 c2 (c4 _ (q3 _ b1) n2) n1
    obtain ⟨e1, e2, e3, e4⟩ := sub_proj d1 d2 (d4 _ (c4 _ (q3 _ b2) n4) (hKLu u)) n3
    refine ⟨e2, ?_, ?_, ?_⟩
    · rw [e3, d3, c3, trace_sub, a2, trace_one, Fintype.card_fin]; norm_num
    · rw [sub_mulVec, sub_mulVec, c4 _ (q3 _ b1) n2, vecMulVec_mulVec, vecMulVec_mulVec, n1,
        dotProduct_comm, hKLu u]
      simp
    · rw [sub_mulVec, d4 _ (c4 _ (q3 _ b2) n4) (hKLu u), vecMulVec_mulVec, n3]
      simp
  obtain ⟨J, j1, j2, j3, j4⟩ := cliff6 S
    ⟨fun i j k l => by
        rw [hS, hS]; linarith [r1 i j k l, t1 i j k l, p1 i j k l, z1 i j k l],
      fun i j k l => by
        rw [hS, hS]; linarith [r2 i j k l, t2 i j k l, p2 i j k l, z2 i j k l],
      fun i j k l => by
        rw [hS, hS, hS]; linarith [r3 i j k l, t3 i j k l, p3 i j k l, z3 i j k l]⟩
    (fun u hu => ⟨(key u hu).1, (key u hu).2.1⟩)
  have hac := perp6 j1 k1 j4 fun u hu => (key u hu).2.2.1
  have hbc := perp6 j1 l1 j4 fun u hu => (key u hu).2.2.2
  refine ⟨Fin.cons K (Fin.cons L J), ?_, ?_, ?_, fun i j k l => ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ fun s => ?_)
    · simpa using k1
    · simpa using l1
    · simpa using j1 s
  · refine Fin.cases ?_ (Fin.cases ?_ fun s => ?_)
    · simpa using k2
    · simpa using l2
    · simpa using j2 s
  · refine Fin.cases ?_ (Fin.cases ?_ fun s => ?_)
    · refine Fin.cases (fun h => absurd rfl h) (Fin.cases (fun _ => ?_) fun t _ => ?_)
      · simpa using hKL
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hac t, neg_neg]
    · refine Fin.cases (fun _ => ?_) (Fin.cases (fun h => absurd rfl h) fun t _ => ?_)
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hKL, neg_neg]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hbc t, neg_neg]
    · refine Fin.cases (fun _ => ?_) (Fin.cases (fun _ => ?_) fun t h => ?_)
      · simpa using hac s
      · simpa using hbc s
      · simpa using j3 s t fun h' => h (by rw [h'])
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, mul_add, ← j4, hS]
    ring
