import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2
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
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2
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
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2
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
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2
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

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2 Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  obtain ⟨D, m, hD, hD', hm⟩ := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H2.global T hs ht hp hr (by omega)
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
