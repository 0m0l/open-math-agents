import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3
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
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro n ν hν L M P hL _ hrk hP hu
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hν
    · exact h
  simp only [mm_eq] at hrk hP hu ⊢
  obtain ⟨c, J, h1, h2, -, h3⟩ := factor hn0 ν hν L M P hL hrk hP hu
  exact ⟨c, J, h1, h2, h3⟩
