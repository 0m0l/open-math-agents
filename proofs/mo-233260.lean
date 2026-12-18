import OMAStatements.S_mo_233260

/-!
# Disproof of `OMA.S_mo_233260.main`

We disprove the claim `∀ n, invariants n = Algebra.adjoin ℂ (centers n)` at `n = 5`.
First, every element of `centers 5` pairwise commutes (since `left` and `right` of
`center (U 5)` lie in `center (T 5)`, and `diagonal` preserves commutativity), so
`Algebra.adjoin ℂ (centers 5)` is commutative.

Next, using the elementary skew-symmetric generators `x i j = generator 5 (X i j)` of
`U 5`, we construct two explicit invariants in `invariants 5`:
* `elemC = ∑ i j k l, (x i j * x k l) ⊗ₜ (x j k * x l i)`
* `elemD = ∑ i j k l, (x i j * x j k) ⊗ₜ (x k l * x l i)`

Finally, via the `so(5)` representation `Φ : T 5 →ₐ[ℂ] Matrix Idx5 Idx5 ℂ` on
`(ℂ⁵)⊗² ⊗ (ℂ⁵)⊗³`, we show that `⟨w₀, Φ (elemC * elemD) v₀⟩ = 168` while
`⟨w₀, Φ (elemD * elemC) v₀⟩ = 152` for explicit basis vectors `v₀, w₀`. Hence
`elemC * elemD ≠ elemD * elemC`, contradicting the commutativity of
`Algebra.adjoin ℂ (centers 5)`.
-/

namespace OMA.P_mo_233260

open scoped TensorProduct Matrix
open OMA.S_mo_233260

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

/-! ### Part 1: `Algebra.adjoin ℂ (centers 5)` is commutative -/

private lemma left_mem_center {u : U 5} (hu : u ∈ Subalgebra.center ℂ (U 5))
    (t : T 5) : left 5 u * t = t * left 5 u := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    change (u ⊗ₜ[ℂ] (1 : U 5)) * (p ⊗ₜ[ℂ] q) = (p ⊗ₜ[ℂ] q) * (u ⊗ₜ[ℂ] (1 : U 5))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Subalgebra.mem_center_iff.mp hu p]
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy]

private lemma right_mem_center {u : U 5} (hu : u ∈ Subalgebra.center ℂ (U 5))
    (t : T 5) : right 5 u * t = t * right 5 u := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    change ((1 : U 5) ⊗ₜ[ℂ] u) * (p ⊗ₜ[ℂ] q) = (p ⊗ₜ[ℂ] q) * ((1 : U 5) ⊗ₜ[ℂ] u)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Subalgebra.mem_center_iff.mp hu q]
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy]

private lemma centers_pairwise_comm {a b : T 5} (ha : a ∈ centers 5) (hb : b ∈ centers 5) :
    a * b = b * a := by
  rcases ha with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · exact left_mem_center hu b
  · exact right_mem_center hu b
  · rcases hb with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · exact (left_mem_center hv (diagonal 5 u)).symm
    · exact (right_mem_center hv (diagonal 5 u)).symm
    · rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hu v]

private lemma adjoin_centers_comm {x y : T 5}
    (hx : x ∈ Algebra.adjoin ℂ (centers 5))
    (hy : y ∈ Algebra.adjoin ℂ (centers 5)) : x * y = y * x := by
  have hx_gen : ∀ b ∈ centers 5, x * b = b * x := by
    intro b hb
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact centers_pairwise_comm hz hb
    | algebraMap c => exact Algebra.commutes c b
    | add u v _ _ hu hv => simp only [add_mul, mul_add, hu, hv]
    | mul u v _ _ hu hv => rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
  induction hy using Algebra.adjoin_induction with
  | mem b hb => exact hx_gen b hb
  | algebraMap c => exact (Algebra.commutes c x).symm
  | add u v _ _ hu hv => simp only [mul_add, add_mul, hu, hv]
  | mul u v _ _ hu hv => rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]

/-! ### Part 2: Elementary generators of `so(5)` and two explicit invariants -/

private def matX (i j : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun r s => (if r = i ∧ s = j then 1 else 0) - (if r = j ∧ s = i then 1 else 0)

private lemma matX_transpose (i j : Fin 5) : (matX i j)ᵀ = -matX i j := by
  ext r s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, matX, Matrix.of_apply, and_comm]
  ring

private lemma matX_mem_so (i j : Fin 5) :
    matX i j ∈ LieAlgebra.Orthogonal.so (Fin 5) ℂ := by
  change matX i j ∈ skewAdjointMatricesSubmodule (1 : Matrix (Fin 5) (Fin 5) ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, matX_transpose]

private lemma so_coe_transpose (g : Orthogonal 5) : (g : Matrix (Fin 5) (Fin 5) ℂ)ᵀ = -g := by
  have hg : (g : Matrix (Fin 5) (Fin 5) ℂ) ∈
      skewAdjointMatricesSubmodule (1 : Matrix (Fin 5) (Fin 5) ℂ) := g.2
  rw [mem_skewAdjointMatricesSubmodule] at hg
  simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, eq_neg_iff_add_eq_zero] using hg

private noncomputable def X (i j : Fin 5) : Orthogonal 5 :=
  ⟨matX i j, matX_mem_so i j⟩

private noncomputable def x (i j : Fin 5) : U 5 :=
  generator 5 (X i j)

private lemma bracket_X (g : Orthogonal 5) (i j : Fin 5) :
    ⁅g, X i j⁆ = ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r i • X r j) +
      ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r j • X i r) := by
  apply Subtype.ext
  ext a b
  have hskew : ∀ u v : Fin 5,
      (g : Matrix (Fin 5) (Fin 5) ℂ) u v = -(g : Matrix (Fin 5) (Fin 5) ℂ) v u := by
    intro u v
    have ht := congrFun (congrFun (so_coe_transpose g) v) u
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using ht
  change ((g : Matrix (Fin 5) (Fin 5) ℂ) * matX i j -
      matX i j * (g : Matrix (Fin 5) (Fin 5) ℂ)) a b =
    (∑ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) r i • matX r j +
      ∑ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • matX i r) a b
  have hL1 : ∑ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) a r * matX i j r b =
      (if b = j then (g : Matrix (Fin 5) (Fin 5) ℂ) a i else 0) -
        (if b = i then (g : Matrix (Fin 5) (Fin 5) ℂ) a j else 0) := by
    by_cases hij : i = j
    · subst hij; simp [matX]
    · by_cases hbj : b = j <;> by_cases hbi : b = i <;>
        simp [matX, hij, Ne.symm hij, hbj, hbi]
  have hL2 : ∑ r : Fin 5, matX i j a r * (g : Matrix (Fin 5) (Fin 5) ℂ) r b =
      (if a = i then (g : Matrix (Fin 5) (Fin 5) ℂ) j b else 0) -
        (if a = j then (g : Matrix (Fin 5) (Fin 5) ℂ) i b else 0) := by
    by_cases hij : i = j
    · subst hij; simp [matX]
    · by_cases hai : a = i <;> by_cases haj : a = j <;>
        simp [matX, hij, Ne.symm hij, hai, haj]
  have hR1 : ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r i • matX r j) a b =
      (if b = j then (g : Matrix (Fin 5) (Fin 5) ℂ) a i else 0) -
        (if a = j then (g : Matrix (Fin 5) (Fin 5) ℂ) b i else 0) := by
    by_cases hij : i = j
    · subst hij
      have hm : ∀ r : Fin 5, matX r i a b = (if a = r ∧ b = i then 1 else 0) -
          (if a = i ∧ b = r then 1 else 0) := fun r => by simp [matX]
      simp only [Matrix.smul_apply, smul_eq_mul, hm, mul_sub, Finset.sum_sub_distrib]
      by_cases hbi : b = i <;> by_cases hai : a = i <;> simp [hbi, hai]
    · have hm : ∀ r : Fin 5, matX r j a b = (if a = r ∧ b = j then 1 else 0) -
          (if a = j ∧ b = r then 1 else 0) := fun r => by simp [matX]
      simp only [Matrix.smul_apply, smul_eq_mul, hm, mul_sub, Finset.sum_sub_distrib]
      by_cases hbj : b = j <;> by_cases haj : a = j <;> simp [hbj, haj]
  have hR2 : ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r j • matX i r) a b =
      (if a = i then (g : Matrix (Fin 5) (Fin 5) ℂ) b j else 0) -
        (if b = i then (g : Matrix (Fin 5) (Fin 5) ℂ) a j else 0) := by
    have hm : ∀ r : Fin 5, matX i r a b = (if a = i ∧ b = r then 1 else 0) -
        (if a = r ∧ b = i then 1 else 0) := fun r => by simp [matX]
    simp only [Matrix.smul_apply, smul_eq_mul, hm, mul_sub, Finset.sum_sub_distrib]
    by_cases hai : a = i <;> by_cases hbi : b = i <;> simp [hai, hbi]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply,
    hL1, hL2, hR1, hR2, hskew b i, hskew b j]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hai : a = i <;> by_cases haj : a = j <;>
      simp [hai, haj, hij, Ne.symm hij] <;> try ring

private lemma deriv_left_x (g : Orthogonal 5) (i j : Fin 5) :
    generator 5 g * x i j - x i j * generator 5 g =
      ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r i • x r j) +
        ∑ r : Fin 5, ((g : Matrix (Fin 5) (Fin 5) ℂ) r j • x i r) := by
  have h := (generator 5).map_lie g (X i j)
  rw [bracket_X] at h
  simp only [map_add, map_sum, map_smul, Ring.lie_def] at h
  exact h.symm

private lemma diag_comm_tmul (g : Orthogonal 5) (u v : U 5) :
    diagonalLie 5 g * (u ⊗ₜ[ℂ] v) - (u ⊗ₜ[ℂ] v) * diagonalLie 5 g =
      (generator 5 g * u - u * generator 5 g) ⊗ₜ[ℂ] v +
        u ⊗ₜ[ℂ] (generator 5 g * v - v * generator 5 g) := by
  change ((generator 5 g) ⊗ₜ[ℂ] (1 : U 5) + (1 : U 5) ⊗ₜ[ℂ] (generator 5 g)) * (u ⊗ₜ[ℂ] v) -
      (u ⊗ₜ[ℂ] v) * ((generator 5 g) ⊗ₜ[ℂ] (1 : U 5) + (1 : U 5) ⊗ₜ[ℂ] (generator 5 g)) =
    (generator 5 g * u - u * generator 5 g) ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] (generator 5 g * v - v * generator 5 g)
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma comm_mul (a b c : U 5) :
    a * (b * c) - (b * c) * a = (a * b - b * a) * c + b * (a * c - c * a) := by
  noncomm_ring

private lemma skew_cancel (g : Orthogonal 5) (F : Fin 5 → Fin 5 → T 5) :
    (∑ p : Fin 5, ∑ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • F r p) +
      (∑ p : Fin 5, ∑ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • F p r) = 0 := by
  have hskew : ∀ u v : Fin 5,
      (g : Matrix (Fin 5) (Fin 5) ℂ) v u = -(g : Matrix (Fin 5) (Fin 5) ℂ) u v := by
    intro u v
    have ht := congrFun (congrFun (so_coe_transpose g) u) v
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using ht
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p r => (g : Matrix (Fin 5) (Fin 5) ℂ) r p • F p r)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r _
  rw [hskew r p, neg_smul, add_neg_cancel]

private noncomputable def elemC : T 5 :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
    (x i j * x k l) ⊗ₜ[ℂ] (x j k * x l i)

private noncomputable def elemD : T 5 :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
    (x i j * x j k) ⊗ₜ[ℂ] (x k l * x l i)

private lemma mem_invariants_of_comm (t : T 5)
    (ht : ∀ g : Orthogonal 5, diagonalLie 5 g * t - t * diagonalLie 5 g = 0) :
    t ∈ invariants 5 := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro a ⟨g, rfl⟩
  exact sub_eq_zero.mp (ht g)

private lemma quad_comm_expand (g : Orthogonal 5) (a b c d : Fin 5) :
    diagonalLie 5 g * ((x a b * x c d) ⊗ₜ[ℂ] (x b c * x d a)) -
      ((x a b * x c d) ⊗ₜ[ℂ] (x b c * x d a)) * diagonalLie 5 g =
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r a • ((x r b * x c d) ⊗ₜ[ℂ] (x b c * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r a • ((x a b * x c d) ⊗ₜ[ℂ] (x b c * x d r)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r b • ((x a r * x c d) ⊗ₜ[ℂ] (x b c * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r b • ((x a b * x c d) ⊗ₜ[ℂ] (x r c * x d a)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r c • ((x a b * x r d) ⊗ₜ[ℂ] (x b c * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r c • ((x a b * x c d) ⊗ₜ[ℂ] (x b r * x d a)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r d • ((x a b * x c r) ⊗ₜ[ℂ] (x b c * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r d • ((x a b * x c d) ⊗ₜ[ℂ] (x b c * x r a)))) := by
  rw [diag_comm_tmul, comm_mul, comm_mul, deriv_left_x, deriv_left_x, deriv_left_x, deriv_left_x]
  simp only [Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  abel

private lemma quad_comm_expandD (g : Orthogonal 5) (a b c d : Fin 5) :
    diagonalLie 5 g * ((x a b * x b c) ⊗ₜ[ℂ] (x c d * x d a)) -
      ((x a b * x b c) ⊗ₜ[ℂ] (x c d * x d a)) * diagonalLie 5 g =
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r a • ((x r b * x b c) ⊗ₜ[ℂ] (x c d * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r a • ((x a b * x b c) ⊗ₜ[ℂ] (x c d * x d r)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r b • ((x a r * x b c) ⊗ₜ[ℂ] (x c d * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r b • ((x a b * x r c) ⊗ₜ[ℂ] (x c d * x d a)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r c • ((x a b * x b r) ⊗ₜ[ℂ] (x c d * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r c • ((x a b * x b c) ⊗ₜ[ℂ] (x r d * x d a)))) +
    ((∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r d • ((x a b * x b c) ⊗ₜ[ℂ] (x c r * x d a))) +
     (∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r d • ((x a b * x b c) ⊗ₜ[ℂ] (x c d * x r a)))) := by
  rw [diag_comm_tmul, comm_mul, comm_mul, deriv_left_x, deriv_left_x, deriv_left_x, deriv_left_x]
  simp only [Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  abel

private lemma sum4_swap_12 {M : Type*} [AddCommMonoid M] (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ j, ∑ i, ∑ k, ∑ l, f i j k l :=
  Finset.sum_comm

private lemma sum4_swap_13 {M : Type*} [AddCommMonoid M] (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := by
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
    apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
  rw [h1]
  exact Finset.sum_comm

private lemma sum4_swap_14 {M : Type*} [AddCommMonoid M] (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := by
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact Finset.sum_comm
  rw [h1]
  exact sum4_swap_13 (fun i j l k => f i j k l)

private lemma skew_cancel_4 (g : Orthogonal 5) (H : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → T 5) :
    (∑ p, ∑ u, ∑ v, ∑ w, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • H r u v w p) +
      (∑ p, ∑ u, ∑ v, ∑ w, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • H p u v w r) = 0 := by
  have hpull : ∀ K : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → T 5,
      (∑ p, ∑ u, ∑ v, ∑ w, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r) =
        ∑ p, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • ∑ u, ∑ v, ∑ w, K p u v w r := by
    intro K
    apply Finset.sum_congr rfl; intro p _
    have h1 : (∑ u, ∑ v, ∑ w, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r) =
        ∑ u, ∑ v, ∑ r, ∑ w, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      exact Finset.sum_comm
    have h2 : (∑ u, ∑ v, ∑ r, ∑ w, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r) =
        ∑ r, ∑ u, ∑ v, ∑ w, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r := by
      have h2a : (∑ u, ∑ v, ∑ r, ∑ w, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r) =
          ∑ u, ∑ r, ∑ v, ∑ w, (g : Matrix (Fin 5) (Fin 5) ℂ) r p • K p u v w r := by
        apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      rw [h2a]
      exact Finset.sum_comm
    rw [h1, h2]
    apply Finset.sum_congr rfl; intro r _
    simp only [← Finset.smul_sum]
  rw [hpull (fun p u v w r => H r u v w p), hpull H]
  exact skew_cancel g (fun a b => ∑ u, ∑ v, ∑ w, H a u v w b)

private lemma elemC_mem_invariants : elemC ∈ invariants 5 := by
  apply mem_invariants_of_comm
  intro g
  simp only [elemC, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [quad_comm_expand, Finset.sum_add_distrib]
  have h1 := skew_cancel_4 g (fun a j k l b => (x a j * x k l) ⊗ₜ[ℂ] (x j k * x l b))
  have h2 := skew_cancel_4 g (fun a i k l b => (x i a * x k l) ⊗ₜ[ℂ] (x b k * x l i))
  have h3 := skew_cancel_4 g (fun a i j l b => (x i j * x a l) ⊗ₜ[ℂ] (x j b * x l i))
  have h4 := skew_cancel_4 g (fun a i j k b => (x i j * x k a) ⊗ₜ[ℂ] (x j k * x b i))
  rw [← sum4_swap_12 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i r * x k l) ⊗ₜ[ℂ] (x j k * x l i))),
      ← sum4_swap_12 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i j * x k l) ⊗ₜ[ℂ] (x r k * x l i)))] at h2
  rw [← sum4_swap_13 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x r l) ⊗ₜ[ℂ] (x j k * x l i))),
      ← sum4_swap_13 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x k l) ⊗ₜ[ℂ] (x j r * x l i)))] at h3
  rw [← sum4_swap_14 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x k r) ⊗ₜ[ℂ] (x j k * x l i))),
      ← sum4_swap_14 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x k l) ⊗ₜ[ℂ] (x j k * x r i)))] at h4
  have hsum :
      ((∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r i • ((x r j * x k l) ⊗ₜ[ℂ] (x j k * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r i • ((x i j * x k l) ⊗ₜ[ℂ] (x j k * x l r))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i r * x k l) ⊗ₜ[ℂ] (x j k * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i j * x k l) ⊗ₜ[ℂ] (x r k * x l i))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x r l) ⊗ₜ[ℂ] (x j k * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x k l) ⊗ₜ[ℂ] (x j r * x l i))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x k r) ⊗ₜ[ℂ] (x j k * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x k l) ⊗ₜ[ℂ] (x j k * x r i)))) = 0 := by
    rw [h1, h2, h3, h4]; abel
  rw [← hsum]

private lemma elemD_mem_invariants : elemD ∈ invariants 5 := by
  apply mem_invariants_of_comm
  intro g
  simp only [elemD, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [quad_comm_expandD, Finset.sum_add_distrib]
  have h1 := skew_cancel_4 g (fun a j k l b => (x a j * x j k) ⊗ₜ[ℂ] (x k l * x l b))
  have h2 := skew_cancel_4 g (fun a i k l b => (x i a * x b k) ⊗ₜ[ℂ] (x k l * x l i))
  have h3 := skew_cancel_4 g (fun a i j l b => (x i j * x j a) ⊗ₜ[ℂ] (x b l * x l i))
  have h4 := skew_cancel_4 g (fun a i j k b => (x i j * x j k) ⊗ₜ[ℂ] (x k a * x b i))
  rw [← sum4_swap_12 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i r * x j k) ⊗ₜ[ℂ] (x k l * x l i))),
      ← sum4_swap_12 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i j * x r k) ⊗ₜ[ℂ] (x k l * x l i)))] at h2
  rw [← sum4_swap_13 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x j r) ⊗ₜ[ℂ] (x k l * x l i))),
      ← sum4_swap_13 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x j k) ⊗ₜ[ℂ] (x r l * x l i)))] at h3
  rw [← sum4_swap_14 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x j k) ⊗ₜ[ℂ] (x k r * x l i))),
      ← sum4_swap_14 (f := fun i j k l => ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x j k) ⊗ₜ[ℂ] (x k l * x r i)))] at h4
  have hsum :
      ((∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r i • ((x r j * x j k) ⊗ₜ[ℂ] (x k l * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r i • ((x i j * x j k) ⊗ₜ[ℂ] (x k l * x l r))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i r * x j k) ⊗ₜ[ℂ] (x k l * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r j • ((x i j * x r k) ⊗ₜ[ℂ] (x k l * x l i))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x j r) ⊗ₜ[ℂ] (x k l * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r k • ((x i j * x j k) ⊗ₜ[ℂ] (x r l * x l i))) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x j k) ⊗ₜ[ℂ] (x k r * x l i)) +
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (g : Matrix (Fin 5) (Fin 5) ℂ) r l • ((x i j * x j k) ⊗ₜ[ℂ] (x k l * x r i)))) = 0 := by
    rw [h1, h2, h3, h4]; abel
  rw [← hsum]

/-! ### Part 3: Tensor representation of `T 5` on `(ℂ⁵)⊗² ⊗ (ℂ⁵)⊗³` -/

private abbrev Idx2 := Fin 5 × Fin 5
private abbrev Idx3 := Fin 5 × Fin 5 × Fin 5
private abbrev Idx5 := Idx2 × Idx3

private def lift2a : Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℂ] Matrix Idx2 Idx2 ℂ where
  toFun M := Matrix.of fun ⟨a, b⟩ ⟨a', b'⟩ => if b = b' then M a a' else 0
  map_one' := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' M N := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h <;> simp [h]
  map_zero' := by ext ⟨a, b⟩ ⟨a', b'⟩; simp
  map_add' M N := by ext ⟨a, b⟩ ⟨a', b'⟩; simp; split_ifs <;> simp
  commutes' c := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private def lift2b : Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℂ] Matrix Idx2 Idx2 ℂ where
  toFun M := Matrix.of fun ⟨a, b⟩ ⟨a', b'⟩ => if a = a' then M b b' else 0
  map_one' := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' M N := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h <;> simp [h]
  map_zero' := by ext ⟨a, b⟩ ⟨a', b'⟩; simp
  map_add' M N := by ext ⟨a, b⟩ ⟨a', b'⟩; simp; split_ifs <;> simp
  commutes' c := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private lemma sum_sum_ite_ite {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid M]
    (a : α) (b : β) (f : α → β → M) :
    (∑ x : α, ∑ y : β, if x = a then if b = y then f x y else 0 else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma lift2_comm (M N : Matrix (Fin 5) (Fin 5) ℂ) :
    lift2a M * lift2b N = lift2b N * lift2a M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [lift2a, lift2b, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
    ite_self]
  rw [sum_sum_ite_ite a' b (fun x y => M a x * N y b')]
  rw [Finset.sum_comm]
  rw [sum_sum_ite_ite b' a (fun y x => N b y * M x a')]
  ring

private def lift3a : Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℂ] Matrix Idx3 Idx3 ℂ where
  toFun M := Matrix.of fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => if b = b' ∧ c = c' then M a a' else 0
  map_one' := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' M N := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp_all
  map_zero' := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp
  map_add' M N := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp; split_ifs <;> simp
  commutes' r := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private def lift3b : Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℂ] Matrix Idx3 Idx3 ℂ where
  toFun M := Matrix.of fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => if a = a' ∧ c = c' then M b b' else 0
  map_one' := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' M N := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    split_ifs <;> simp_all
  map_zero' := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp
  map_add' M N := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp; split_ifs <;> simp
  commutes' r := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private def lift3c : Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℂ] Matrix Idx3 Idx3 ℂ where
  toFun M := Matrix.of fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => if a = a' ∧ b = b' then M c c' else 0
  map_one' := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' M N := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp_all
  map_zero' := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp
  map_add' M N := by ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp; split_ifs <;> simp
  commutes' r := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private lemma lift3_ab (M N : Matrix (Fin 5) (Fin 5) ℂ) :
    lift3a M * lift3b N = lift3b N * lift3a M := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [lift3a, lift3b, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hc : c = c' <;> simp [hc, mul_comm]

private lemma lift3_ac (M N : Matrix (Fin 5) (Fin 5) ℂ) :
    lift3a M * lift3c N = lift3c N * lift3a M := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [lift3a, lift3c, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hb : b = b' <;> simp [hb, mul_comm]

private lemma lift3_bc (M N : Matrix (Fin 5) (Fin 5) ℂ) :
    lift3b M * lift3c N = lift3c N * lift3b M := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [lift3b, lift3c, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases ha : a = a' <;> simp [ha, mul_comm]

private def rep2Lie : Orthogonal 5 →ₗ⁅ℂ⁆ Matrix Idx2 Idx2 ℂ where
  toFun g := lift2a g.1 + lift2b g.1
  map_add' g h := by simp [map_add]; abel
  map_smul' c g := by simp [map_smul]
  map_lie' {g h} := by
    change lift2a (g.1 * h.1 - h.1 * g.1) + lift2b (g.1 * h.1 - h.1 * g.1) =
      (lift2a g.1 + lift2b g.1) * (lift2a h.1 + lift2b h.1) -
        (lift2a h.1 + lift2b h.1) * (lift2a g.1 + lift2b g.1)
    simp only [map_sub, map_mul]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      lift2_comm g.1 h.1, lift2_comm h.1 g.1]
    abel

private def rep3Lie : Orthogonal 5 →ₗ⁅ℂ⁆ Matrix Idx3 Idx3 ℂ where
  toFun g := lift3a g.1 + lift3b g.1 + lift3c g.1
  map_add' g h := by simp [map_add]; abel
  map_smul' c g := by simp [map_smul]
  map_lie' {g h} := by
    change lift3a (g.1 * h.1 - h.1 * g.1) + lift3b (g.1 * h.1 - h.1 * g.1) +
        lift3c (g.1 * h.1 - h.1 * g.1) =
      (lift3a g.1 + lift3b g.1 + lift3c g.1) * (lift3a h.1 + lift3b h.1 + lift3c h.1) -
        (lift3a h.1 + lift3b h.1 + lift3c h.1) * (lift3a g.1 + lift3b g.1 + lift3c g.1)
    simp only [map_sub, map_mul]
    simp only [add_mul, mul_add, lift3_ab, lift3_ac, lift3_bc]
    abel

private noncomputable def rep2 : U 5 →ₐ[ℂ] Matrix Idx2 Idx2 ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ rep2Lie

private noncomputable def rep3 : U 5 →ₐ[ℂ] Matrix Idx3 Idx3 ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ rep3Lie

private def kronL : Matrix Idx2 Idx2 ℂ →ₐ[ℂ] Matrix Idx5 Idx5 ℂ where
  toFun A := Matrix.of fun ⟨p, q⟩ ⟨p', q'⟩ => if q = q' then A p p' else 0
  map_one' := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' A B := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h <;> simp [h]
  map_zero' := by ext ⟨p, q⟩ ⟨p', q'⟩; simp
  map_add' A B := by ext ⟨p, q⟩ ⟨p', q'⟩; simp; split_ifs <;> simp
  commutes' r := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private def kronR : Matrix Idx3 Idx3 ℂ →ₐ[ℂ] Matrix Idx5 Idx5 ℂ where
  toFun B := Matrix.of fun ⟨p, q⟩ ⟨p', q'⟩ => if p = p' then B q q' else 0
  map_one' := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' A B := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h <;> simp [h]
  map_zero' := by ext ⟨p, q⟩ ⟨p', q'⟩; simp
  map_add' A B := by ext ⟨p, q⟩ ⟨p', q'⟩; simp; split_ifs <;> simp
  commutes' r := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

private lemma kron_comm (A : Matrix Idx2 Idx2 ℂ) (B : Matrix Idx3 Idx3 ℂ) :
    kronL A * kronR B = kronR B * kronL A := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  dsimp only [kronL, kronR, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero, ite_self, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_comm]

private noncomputable def Φ : T 5 →ₐ[ℂ] Matrix Idx5 Idx5 ℂ :=
  Algebra.TensorProduct.lift (kronL.comp rep2) (kronR.comp rep3)
    fun u v => kron_comm (rep2 u) (rep3 v)

private lemma lift2a_transpose (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (lift2a M)ᵀ = lift2a Mᵀ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases h : b = b' <;> simp [lift2a, h, eq_comm]

private lemma lift2b_transpose (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (lift2b M)ᵀ = lift2b Mᵀ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases h : a = a' <;> simp [lift2b, h, eq_comm]

private lemma lift3a_transpose (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (lift3a M)ᵀ = lift3a Mᵀ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [lift3a, hb, hc, eq_comm]

private lemma lift3b_transpose (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (lift3b M)ᵀ = lift3b Mᵀ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [lift3b, ha, hc, eq_comm]

private lemma lift3c_transpose (M : Matrix (Fin 5) (Fin 5) ℂ) :
    (lift3c M)ᵀ = lift3c Mᵀ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [lift3c, ha, hb, eq_comm]

private lemma rep2_x_transpose (i j : Fin 5) : (rep2 (x i j))ᵀ = -rep2 (x i j) := by
  have h : rep2 (x i j) = rep2Lie (X i j) := by simp [rep2, x, generator]
  rw [h]
  change (lift2a (matX i j) + lift2b (matX i j))ᵀ = -(lift2a (matX i j) + lift2b (matX i j))
  rw [Matrix.transpose_add, lift2a_transpose, lift2b_transpose, matX_transpose, map_neg, map_neg]
  abel

private lemma rep3_x_transpose (i j : Fin 5) : (rep3 (x i j))ᵀ = -rep3 (x i j) := by
  have h : rep3 (x i j) = rep3Lie (X i j) := by simp [rep3, x, generator]
  rw [h]
  change (lift3a (matX i j) + lift3b (matX i j) + lift3c (matX i j))ᵀ =
    -(lift3a (matX i j) + lift3b (matX i j) + lift3c (matX i j))
  rw [Matrix.transpose_add, Matrix.transpose_add, lift3a_transpose, lift3b_transpose,
    lift3c_transpose, matX_transpose, map_neg, map_neg, map_neg]
  abel

private lemma kronL_transpose (A : Matrix Idx2 Idx2 ℂ) : (kronL A)ᵀ = kronL Aᵀ := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  by_cases h : q = q' <;> simp [kronL, Matrix.transpose_apply, h, eq_comm]

private lemma kronR_transpose (B : Matrix Idx3 Idx3 ℂ) : (kronR B)ᵀ = kronR Bᵀ := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  by_cases h : p = p' <;> simp [kronR, Matrix.transpose_apply, h, eq_comm]

private noncomputable def elemCrev : T 5 :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
    (x k l * x i j) ⊗ₜ[ℂ] (x l i * x j k)

private noncomputable def elemDrev : T 5 :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
    (x j k * x i j) ⊗ₜ[ℂ] (x l i * x k l)

private lemma phi_tmul_pair (a b c d : U 5) :
    Φ ((a * b) ⊗ₜ[ℂ] (c * d)) = kronL (rep2 a * rep2 b) * kronR (rep3 c * rep3 d) := by
  change (Algebra.TensorProduct.lift (kronL.comp rep2) (kronR.comp rep3) _)
      ((a * b) ⊗ₜ[ℂ] (c * d)) = _
  erw [Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.comp_apply, map_mul]

private lemma phi_elemC_transpose : (Φ elemC)ᵀ = Φ elemCrev := by
  simp only [elemC, elemCrev, map_sum, Matrix.transpose_sum, phi_tmul_pair]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.transpose_mul, kronR_transpose, kronL_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, rep2_x_transpose, rep2_x_transpose, rep3_x_transpose,
    rep3_x_transpose, neg_mul_neg, neg_mul_neg, kron_comm]

private lemma phi_elemD_transpose : (Φ elemD)ᵀ = Φ elemDrev := by
  simp only [elemD, elemDrev, map_sum, Matrix.transpose_sum, phi_tmul_pair]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.transpose_mul, kronR_transpose, kronL_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, rep2_x_transpose, rep2_x_transpose, rep3_x_transpose,
    rep3_x_transpose, neg_mul_neg, neg_mul_neg, kron_comm]

/-! ### Part 4: Coalescing sparse integer evaluation of `Φ` -/

private def addEntry {κ : Type} [DecidableEq κ] (k : κ) (v : ℤ) :
    List (κ × ℤ) → List (κ × ℤ)
  | [] => if v = 0 then [] else [(k, v)]
  | (k', v') :: t =>
    if k = k' then
      let s := v' + v
      if s = 0 then t else (k', s) :: t
    else (k', v') :: addEntry k v t

private def addAll {κ : Type} [DecidableEq κ] (l acc : List (κ × ℤ)) : List (κ × ℤ) :=
  l.foldl (fun a (k, v) => addEntry k v a) acc

private def normL {κ : Type} [DecidableEq κ] (l : List (κ × ℤ)) : List (κ × ℤ) :=
  addAll l []

private def valL {κ : Type} [DecidableEq κ] (l : List (κ × ℤ)) (q : κ) : ℤ :=
  (l.map fun (k, v) => if k = q then v else 0).sum

private lemma valL_nil {κ : Type} [DecidableEq κ] (q : κ) : valL ([] : List (κ × ℤ)) q = 0 := by
  simp [valL]

private lemma valL_cons {κ : Type} [DecidableEq κ] (k q : κ) (v : ℤ) (t : List (κ × ℤ)) :
    valL ((k, v) :: t) q = (if k = q then v else 0) + valL t q := by
  simp [valL]

private lemma valL_append {κ : Type} [DecidableEq κ] (l1 l2 : List (κ × ℤ)) (q : κ) :
    valL (l1 ++ l2) q = valL l1 q + valL l2 q := by
  simp [valL, List.map_append, List.sum_append]

private lemma valL_addEntry {κ : Type} [DecidableEq κ] (k q : κ) (v : ℤ)
    (l : List (κ × ℤ)) :
    valL (addEntry k v l) q = (if k = q then v else 0) + valL l q := by
  induction l with
  | nil =>
    simp only [addEntry, valL_nil, add_zero]
    by_cases hv : v = 0 <;> by_cases hkq : k = q <;> simp [hv, hkq, valL]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [addEntry]
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte]
      by_cases hs : v' + v = 0
      · simp only [hs, ↓reduceIte, valL_cons]
        by_cases hq : k = q <;> simp [hq] <;> omega
      · simp only [hs, ↓reduceIte, valL_cons]
        by_cases hq : k = q <;> simp [hq] <;> omega
    · simp only [hk, ↓reduceIte, valL_cons, ih]
      omega

private lemma valL_addAll {κ : Type} [DecidableEq κ] (l acc : List (κ × ℤ)) (q : κ) :
    valL (addAll l acc) q = valL l q + valL acc q := by
  rw [addAll]
  induction l generalizing acc with
  | nil => simp [valL_nil]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.foldl_cons, valL_cons]
    rw [ih, valL_addEntry]
    ring

private lemma valL_normL {κ : Type} [DecidableEq κ] (l : List (κ × ℤ)) (q : κ) :
    valL (normL l) q = valL l q := by
  simp [normL, valL_addAll, valL_nil]

private abbrev Sparse2 := List (Idx2 × ℤ)
private abbrev Sparse3 := List (Idx3 × ℤ)
private abbrev Sparse5 := List (Idx5 × ℤ)

private def act1Pt (i j : Fin 5) : Idx2 × ℤ → Sparse2
  | ((a, b), c) =>
    if i = j ∨ c = 0 then []
    else (if a = j then [((i, b), c)] else []) ++
         (if a = i then [((j, b), -c)] else []) ++
         (if b = j then [((a, i), c)] else []) ++
         (if b = i then [((a, j), -c)] else [])

private def act1List (i j : Fin 5) (l : Sparse2) : Sparse2 :=
  normL (l.flatMap (act1Pt i j))

private def act2Pt (i j : Fin 5) : Idx3 × ℤ → Sparse3
  | ((x, y, z), c) =>
    if i = j ∨ c = 0 then []
    else (if x = j then [((i, y, z), c)] else []) ++
         (if x = i then [((j, y, z), -c)] else []) ++
         (if y = j then [((x, i, z), c)] else []) ++
         (if y = i then [((x, j, z), -c)] else []) ++
         (if z = j then [((x, y, i), c)] else []) ++
         (if z = i then [((x, y, j), -c)] else [])

private def act2List (i j : Fin 5) (l : Sparse3) : Sparse3 :=
  normL (l.flatMap (act2Pt i j))

private def toW2 (l : Sparse2) : Idx2 → ℂ := fun p => (valL l p : ℂ)
private def toW3 (l : Sparse3) : Idx3 → ℂ := fun p => (valL l p : ℂ)
private def toW5 (l : Sparse5) : Idx5 → ℂ := fun p => (valL l p : ℂ)

private def outer23 (l2 : Sparse2) (l3 : Sparse3) : Sparse5 :=
  l2.flatMap fun (p, c1) => l3.map fun (q, c2) => ((p, q), c1 * c2)

private lemma toW2_nil : toW2 [] = 0 := by ext p; simp [toW2, valL_nil]
private lemma toW3_nil : toW3 [] = 0 := by ext p; simp [toW3, valL_nil]
private lemma toW5_nil : toW5 [] = 0 := by ext p; simp [toW5, valL_nil]

private lemma toW2_append (l1 l2 : Sparse2) : toW2 (l1 ++ l2) = toW2 l1 + toW2 l2 := by
  ext p; simp [toW2, valL_append]

private lemma toW3_append (l1 l2 : Sparse3) : toW3 (l1 ++ l2) = toW3 l1 + toW3 l2 := by
  ext p; simp [toW3, valL_append]

private lemma toW5_append (l1 l2 : Sparse5) : toW5 (l1 ++ l2) = toW5 l1 + toW5 l2 := by
  ext p; simp [toW5, valL_append]

private lemma toW2_normL (l : Sparse2) : toW2 (normL l) = toW2 l := by
  ext p; simp [toW2, valL_normL]

private lemma toW3_normL (l : Sparse3) : toW3 (normL l) = toW3 l := by
  ext p; simp [toW3, valL_normL]

private lemma valL_outer_pair (p' p : Idx2) (q : Idx3) (c1 : ℤ) (l3 : Sparse3) :
    valL (l3.map fun (q', c2) => ((p', q'), c1 * c2)) (p, q) =
      (if p' = p then c1 else 0) * valL l3 q := by
  induction l3 with
  | nil => simp [valL_nil]
  | cons hd tl ih =>
    rcases hd with ⟨q', c2⟩
    simp only [List.map_cons, valL_cons, ih, mul_add]
    by_cases hp : p' = p <;> by_cases hq : q' = q <;> simp [hp, hq]

private lemma toW5_outer23 (l2 : Sparse2) (l3 : Sparse3) :
    toW5 (outer23 l2 l3) = fun (p, q) => toW2 l2 p * toW3 l3 q := by
  ext ⟨p, q⟩
  simp only [toW5, toW2, toW3, outer23]
  induction l2 with
  | nil => simp [valL_nil]
  | cons hd tl ih =>
    rcases hd with ⟨p', c1⟩
    rw [List.flatMap_cons, valL_append, valL_outer_pair, valL_cons, Int.cast_add, ih,
      Int.cast_add, add_mul, Int.cast_mul]

private lemma toW2_flatMap {α : Type*} (l : List α) (f : α → Sparse2) :
    toW2 (l.flatMap f) = (l.map fun a => toW2 (f a)).sum := by
  induction l with
  | nil => simp [toW2_nil]
  | cons a t ih => simp [List.flatMap_cons, toW2_append, ih]

private lemma toW3_flatMap {α : Type*} (l : List α) (f : α → Sparse3) :
    toW3 (l.flatMap f) = (l.map fun a => toW3 (f a)).sum := by
  induction l with
  | nil => simp [toW3_nil]
  | cons a t ih => simp [List.flatMap_cons, toW3_append, ih]

private lemma toW5_flatMap {α : Type*} (l : List α) (f : α → Sparse5) :
    toW5 (l.flatMap f) = (l.map fun a => toW5 (f a)).sum := by
  induction l with
  | nil => simp [toW5_nil]
  | cons a t ih => simp [List.flatMap_cons, toW5_append, ih]

private lemma single_pair_match (i j a0 a : Fin 5) (hij : i ≠ j) (v0 : ℂ) :
    (if a0 = j then (if i = a then v0 else 0) else 0) +
      (if a0 = i then (if j = a then -v0 else 0) else 0) =
      ((if a = i ∧ a0 = j then 1 else 0) - (if a = j ∧ a0 = i then 1 else 0)) * v0 := by
  by_cases ha : a = i <;> by_cases hb : a = j <;>
    by_cases hc : a0 = i <;> by_cases hd : a0 = j <;>
    simp_all [eq_comm] <;>
    exact absurd (ha.symm.trans hb) hij

private lemma valL_ite_singleton {κ : Type} [DecidableEq κ] (p : Prop) [Decidable p]
    (k q : κ) (v : ℤ) :
    valL (if p then [(k, v)] else []) q = if p then (if k = q then v else 0) else 0 := by
  by_cases hp : p <;> simp [hp, valL_cons, valL_nil]

private lemma ite_prod2_fst (a i b b0 : Fin 5) (v : ℂ) :
    (if (i, b0) = (a, b) then v else 0) = if b = b0 then (if i = a then v else 0) else 0 := by
  by_cases h : b = b0
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma ite_prod2_snd (a a0 b i : Fin 5) (v : ℂ) :
    (if (a0, i) = (a, b) then v else 0) = if a = a0 then (if i = b then v else 0) else 0 := by
  by_cases h : a = a0
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma ite_prod3_fst (a i b b0 c c0 : Fin 5) (v : ℂ) :
    (if (i, b0, c0) = (a, b, c) then v else 0) =
      if b = b0 ∧ c = c0 then (if i = a then v else 0) else 0 := by
  by_cases hb : b = b0 <;> by_cases hc : c = c0
  · subst hb; subst hc; simp
  · subst hb; simp [hc, Ne.symm hc]
  · subst hc; simp [hb, Ne.symm hb]
  · simp [hb, Ne.symm hb]

private lemma ite_prod3_snd (a a0 b i c c0 : Fin 5) (v : ℂ) :
    (if (a0, i, c0) = (a, b, c) then v else 0) =
      if a = a0 ∧ c = c0 then (if i = b then v else 0) else 0 := by
  by_cases ha : a = a0 <;> by_cases hc : c = c0
  · subst ha; subst hc; simp
  · subst ha; simp [hc, Ne.symm hc]
  · subst hc; simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

private lemma ite_prod3_thd (a a0 b b0 c i : Fin 5) (v : ℂ) :
    (if (a0, b0, i) = (a, b, c) then v else 0) =
      if a = a0 ∧ b = b0 then (if i = c then v else 0) else 0 := by
  by_cases ha : a = a0 <;> by_cases hb : b = b0
  · subst ha; subst hb; simp
  · subst ha; simp [hb, Ne.symm hb]
  · subst hb; simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

private lemma ite_push (p q : Prop) [Decidable p] [Decidable q] (v : ℂ) :
    (if p then if q then v else 0 else 0) = if q then if p then v else 0 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma toW2_act1Pt (i j a0 b0 : Fin 5) (c0 : ℤ) :
    toW2 (act1Pt i j ((a0, b0), c0)) = rep2 (x i j) *ᵥ toW2 [((a0, b0), c0)] := by
  have hrep : rep2 (x i j) = rep2Lie (X i j) := by simp [rep2, x, generator]
  rw [hrep]
  ext ⟨a, b⟩
  have hmul : (rep2Lie (X i j) *ᵥ toW2 [((a0, b0), c0)]) (a, b) =
      rep2Lie (X i j) (a, b) (a0, b0) * (c0 : ℂ) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (a0, b0)]
    · simp [toW2, valL_cons, valL_nil]
    · intro r _ hr
      simp [toW2, valL_cons, valL_nil, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ (a0, b0)) h
  rw [hmul]
  dsimp only [toW2]
  by_cases hij : i = j <;> by_cases hc : c0 = 0
  · subst hij
    simp [act1Pt, hc, valL_nil, rep2Lie, X, lift2a, lift2b, matX]
  · subst hij
    simp only [act1Pt, true_or, ↓reduceIte, valL_nil, Int.cast_zero, rep2Lie, LieHom.coe_mk, X,
      lift2a, lift2b, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, matX,
      Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> ring
  · simp [act1Pt, hc, valL_nil]
  · simp only [act1Pt, hij, hc, or_self, ↓reduceIte, valL_append, valL_ite_singleton]
    push_cast
    rw [ite_prod2_fst a i b b0, ite_prod2_fst a j b b0, ite_prod2_snd a a0 b i,
      ite_prod2_snd a a0 b j]
    rw [ite_push (a0 = j), ite_push (a0 = i), ite_push (b0 = j), ite_push (b0 = i)]
    have hsplit : ∀ (p q : Prop) [Decidable p] [Decidable q] (u1 u2 v1 v2 : ℂ),
        (((if q then u1 else 0) + (if q then u2 else 0)) +
          (if p then v1 else 0)) + (if p then v2 else 0) =
        (if q then u1 + u2 else 0) + (if p then v1 + v2 else 0) := by
      intro p q _ _ u1 u2 v1 v2; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> try ring
    rw [hsplit (a = a0) (b = b0), single_pair_match i j a0 a hij (c0 : ℂ),
      single_pair_match i j b0 b hij (c0 : ℂ)]
    simp only [rep2Lie, LieHom.coe_mk, X, lift2a, lift2b, RingHom.coe_mk, AlgHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, matX, Matrix.add_apply, Matrix.of_apply, add_mul,
      ite_mul, zero_mul]

private lemma toW2_act1List (i j : Fin 5) (l : Sparse2) :
    toW2 (act1List i j l) = rep2 (x i j) *ᵥ toW2 l := by
  rw [act1List, toW2_normL]
  induction l with
  | nil => simp [toW2_nil]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, b0⟩, c0⟩
    have hsplit : toW2 (List.flatMap (act1Pt i j) (((a0, b0), c0) :: tl)) =
        toW2 (act1Pt i j ((a0, b0), c0)) + toW2 (List.flatMap (act1Pt i j) tl) := by
      ext p; simp [toW2, valL_append]
    have hvec : toW2 (((a0, b0), c0) :: tl) = toW2 [((a0, b0), c0)] + toW2 tl := by
      ext p; simp [toW2, valL_cons, valL_nil]
    rw [hsplit, hvec, Matrix.mulVec_add, toW2_act1Pt, ih]

private lemma toW3_act2Pt (i j a0 b0 c0 : Fin 5) (v0 : ℤ) :
    toW3 (act2Pt i j ((a0, b0, c0), v0)) = rep3 (x i j) *ᵥ toW3 [((a0, b0, c0), v0)] := by
  have hrep : rep3 (x i j) = rep3Lie (X i j) := by simp [rep3, x, generator]
  rw [hrep]
  ext ⟨a, b, c⟩
  have hmul : (rep3Lie (X i j) *ᵥ toW3 [((a0, b0, c0), v0)]) (a, b, c) =
      rep3Lie (X i j) (a, b, c) (a0, b0, c0) * (v0 : ℂ) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (a0, b0, c0)]
    · simp [toW3, valL_cons, valL_nil]
    · intro r _ hr
      simp [toW3, valL_cons, valL_nil, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ (a0, b0, c0)) h
  rw [hmul]
  dsimp only [toW3]
  by_cases hij : i = j <;> by_cases hv : v0 = 0
  · subst hij
    simp [act2Pt, hv, valL_nil, rep3Lie, X, lift3a, lift3b, lift3c, matX]
  · subst hij
    simp only [act2Pt, true_or, ↓reduceIte, valL_nil, Int.cast_zero, rep3Lie, LieHom.coe_mk, X,
      lift3a, lift3b, lift3c, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      matX, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> ring
  · simp [act2Pt, hv, valL_nil]
  · simp only [act2Pt, hij, hv, or_self, ↓reduceIte, valL_append, valL_ite_singleton]
    push_cast
    rw [ite_prod3_fst a i b b0 c c0, ite_prod3_fst a j b b0 c c0,
      ite_prod3_snd a a0 b i c c0, ite_prod3_snd a a0 b j c c0,
      ite_prod3_thd a a0 b b0 c i, ite_prod3_thd a a0 b b0 c j]
    rw [ite_push (a0 = j), ite_push (a0 = i), ite_push (b0 = j), ite_push (b0 = i),
      ite_push (c0 = j), ite_push (c0 = i)]
    have hsplit3 : ∀ (p1 p2 p3 : Prop) [Decidable p1] [Decidable p2] [Decidable p3]
        (u1 u2 v1 v2 w1 w2 : ℂ),
        ((((if p1 then u1 else 0) + (if p1 then u2 else 0)) +
          (if p2 then v1 else 0)) + (if p2 then v2 else 0)) +
          (if p3 then w1 else 0) + (if p3 then w2 else 0) =
        (if p1 then u1 + u2 else 0) + (if p2 then v1 + v2 else 0) + (if p3 then w1 + w2 else 0) := by
      intro p1 p2 p3 _ _ _ u1 u2 v1 v2 w1 w2
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
        simp [h1, h2, h3] <;> try ring
    rw [hsplit3, single_pair_match i j a0 a hij (v0 : ℂ),
      single_pair_match i j b0 b hij (v0 : ℂ), single_pair_match i j c0 c hij (v0 : ℂ)]
    simp only [rep3Lie, LieHom.coe_mk, X, lift3a, lift3b, lift3c, RingHom.coe_mk, AlgHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, matX, Matrix.add_apply, Matrix.of_apply, add_mul,
      ite_mul, zero_mul]

private lemma toW3_act2List (i j : Fin 5) (l : Sparse3) :
    toW3 (act2List i j l) = rep3 (x i j) *ᵥ toW3 l := by
  rw [act2List, toW3_normL]
  induction l with
  | nil => simp [toW3_nil]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, b0, c0⟩, v0⟩
    have hsplit : toW3 (List.flatMap (act2Pt i j) (((a0, b0, c0), v0) :: tl)) =
        toW3 (act2Pt i j ((a0, b0, c0), v0)) + toW3 (List.flatMap (act2Pt i j) tl) := by
      ext p; simp [toW3, valL_append]
    have hvec : toW3 (((a0, b0, c0), v0) :: tl) = toW3 [((a0, b0, c0), v0)] + toW3 tl := by
      ext p; simp [toW3, valL_cons, valL_nil]
    rw [hsplit, hvec, Matrix.mulVec_add, toW3_act2Pt, ih]

private lemma kron_mulVec_prod (A : Matrix Idx2 Idx2 ℂ) (B : Matrix Idx3 Idx3 ℂ)
    (f : Idx2 → ℂ) (g : Idx3 → ℂ) :
    (kronL A * kronR B) *ᵥ (fun (p, q) => f p * g q) =
      fun (p, q) => (A *ᵥ f) p * (B *ᵥ g) q := by
  ext ⟨p, q⟩
  dsimp only [kronL, kronR, RingHom.coe_mk, AlgHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsplit5 : ∀ F : Idx5 → ℂ, (∑ r : Idx5, F r) = ∑ p' : Idx2, ∑ q' : Idx3, F (p', q') :=
    fun F => Fintype.sum_prod_type F
  rw [hsplit5]
  simp_rw [hsplit5]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ite_self]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [sum_sum_ite_ite p' q (fun x y => A p x * B y q')]
  ring

private def fin5List : List (Fin 5) := [0, 1, 2, 3, 4]

private def guardedOuter (lhs : Sparse2) (rhs : Sparse3) : Sparse5 :=
  if lhs.isEmpty then [] else if rhs.isEmpty then [] else outer23 lhs rhs

private lemma outer23_nil_right (l2 : Sparse2) : outer23 l2 [] = [] := by
  induction l2 <;> simp [outer23, *]

private lemma toW5_guardedOuter (lhs : Sparse2) (rhs : Sparse3) :
    toW5 (guardedOuter lhs rhs) = toW5 (outer23 lhs rhs) := by
  unfold guardedOuter
  cases h1 : lhs with
  | nil => simp [outer23, toW5_nil]
  | cons _ _ =>
    cases h2 : rhs with
    | nil => simp [outer23_nil_right, toW5_nil]
    | cons => simp

private def compC_row (i : Fin 5) (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.map fun j =>
    fin5List.flatMap fun k => fin5List.flatMap fun l =>
      let lhs := act1List i j (act1List k l A)
      if lhs.isEmpty then [] else
        let rhs := act2List j k (act2List l i B)
        if rhs.isEmpty then [] else outer23 lhs rhs

private def compCrev_row (i : Fin 5) (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.map fun j =>
    fin5List.flatMap fun k => fin5List.flatMap fun l =>
      let lhs := act1List k l (act1List i j A)
      if lhs.isEmpty then [] else
        let rhs := act2List l i (act2List j k B)
        if rhs.isEmpty then [] else outer23 lhs rhs

private def compD_row (i : Fin 5) (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.map fun k =>
    let lhs := normL (fin5List.flatMap fun j => act1List i j (act1List j k A))
    if lhs.isEmpty then [] else
      let rhs := normL (fin5List.flatMap fun l => act2List k l (act2List l i B))
      if rhs.isEmpty then [] else outer23 lhs rhs

private def compDrev_row (i : Fin 5) (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.map fun k =>
    let lhs := normL (fin5List.flatMap fun j => act1List j k (act1List i j A))
    if lhs.isEmpty then [] else
      let rhs := normL (fin5List.flatMap fun l => act2List l i (act2List k l B))
      if rhs.isEmpty then [] else outer23 lhs rhs

private def compC_chunks (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.flatMap fun i => compC_row i A B

private def compCrev_chunks (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.flatMap fun i => compCrev_row i A B

private def compD_chunks (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.flatMap fun i => compD_row i A B

private def compDrev_chunks (A : Sparse2) (B : Sparse3) : List Sparse5 :=
  fin5List.flatMap fun i => compDrev_row i A B

private lemma sum_fin5List {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    (fin5List.map f).sum = ∑ i : Fin 5, f i := by
  simp [fin5List, Fin.sum_univ_five, add_assoc]

private lemma sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma toW5_compC_chunks (A : Sparse2) (B : Sparse3) :
    ((compC_chunks A B).map toW5).sum = Φ elemC *ᵥ toW5 (outer23 A B) := by
  simp only [compC_chunks, compC_row, sum_flatMap, List.map_map, Function.comp_def, toW5_flatMap,
    sum_fin5List, elemC, map_sum, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  change toW5 (guardedOuter _ _) = _
  rw [toW5_guardedOuter, phi_tmul_pair, toW5_outer23, toW5_outer23, kron_mulVec_prod,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← toW2_act1List, ← toW2_act1List, ← toW3_act2List, ← toW3_act2List]

private lemma toW5_compCrev_chunks (A : Sparse2) (B : Sparse3) :
    ((compCrev_chunks A B).map toW5).sum = Φ elemCrev *ᵥ toW5 (outer23 A B) := by
  simp only [compCrev_chunks, compCrev_row, sum_flatMap, List.map_map, Function.comp_def,
    toW5_flatMap, sum_fin5List, elemCrev, map_sum, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  change toW5 (guardedOuter _ _) = _
  rw [toW5_guardedOuter, phi_tmul_pair, toW5_outer23, toW5_outer23, kron_mulVec_prod,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← toW2_act1List, ← toW2_act1List, ← toW3_act2List, ← toW3_act2List]

private lemma toW5_compD_chunks (A : Sparse2) (B : Sparse3) :
    ((compD_chunks A B).map toW5).sum = Φ elemD *ᵥ toW5 (outer23 A B) := by
  simp only [compD_chunks, compD_row, sum_flatMap, List.map_map, Function.comp_def,
    sum_fin5List, elemD, map_sum, Matrix.sum_mulVec]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  change toW5 (guardedOuter _ _) = _
  rw [toW5_guardedOuter, toW5_outer23, toW5_outer23, toW2_normL, toW3_normL,
    toW2_flatMap, toW3_flatMap, sum_fin5List, sum_fin5List]
  ext ⟨p, q⟩
  simp only [Finset.sum_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  have h1 := congrFun (kron_mulVec_prod (rep2 (x i j * x j k)) (rep3 (x k l * x l i))
    (toW2 A) (toW3 B)) (p, q)
  simp only [phi_tmul_pair, map_mul, ← Matrix.mulVec_mulVec] at h1 ⊢
  rw [h1, ← toW2_act1List, ← toW2_act1List, ← toW3_act2List, ← toW3_act2List]

private lemma toW5_compDrev_chunks (A : Sparse2) (B : Sparse3) :
    ((compDrev_chunks A B).map toW5).sum = Φ elemDrev *ᵥ toW5 (outer23 A B) := by
  simp only [compDrev_chunks, compDrev_row, sum_flatMap, List.map_map, Function.comp_def,
    sum_fin5List, elemDrev, map_sum, Matrix.sum_mulVec]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  change toW5 (guardedOuter _ _) = _
  rw [toW5_guardedOuter, toW5_outer23, toW5_outer23, toW2_normL, toW3_normL,
    toW2_flatMap, toW3_flatMap, sum_fin5List, sum_fin5List]
  ext ⟨p, q⟩
  simp only [Finset.sum_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  have h1 := congrFun (kron_mulVec_prod (rep2 (x j k * x i j)) (rep3 (x l i * x k l))
    (toW2 A) (toW3 B)) (p, q)
  simp only [phi_tmul_pair, map_mul, ← Matrix.mulVec_mulVec] at h1 ⊢
  rw [h1, ← toW2_act1List, ← toW2_act1List, ← toW3_act2List, ← toW3_act2List]

private def dotPairs (l1 l2 : Sparse5) : ℤ :=
  l1.foldl (fun acc (p1, c1) =>
    acc + l2.foldl (fun acc2 (p2, c2) => if p1 == p2 then acc2 + c1 * c2 else acc2) 0) 0

private def dotChunks (cs1 cs2 : List Sparse5) : ℤ :=
  cs1.foldl (fun acc c1 =>
    acc + cs2.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0) 0

private lemma val5_dot_eq (l1 l2 : Sparse5) :
    (∑ p : Idx5, valL l1 p * valL l2 p) = dotPairs l1 l2 := by
  have hd2 : ∀ (p1 : Idx5) (c1 : ℤ) (init : ℤ),
      l2.foldl (fun acc2 (p2, c2) => if p1 == p2 then acc2 + c1 * c2 else acc2) init =
        init + (l2.map fun (p2, c2) => if p1 = p2 then c1 * c2 else 0).sum := by
    intro p1 c1 init
    induction l2 generalizing init with
    | nil => simp
    | cons h2 t2 ih2 =>
      rcases h2 with ⟨p2, c2⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases heq : p1 = p2
      · rw [if_pos (beq_iff_eq.mpr heq), if_pos heq, ih2]; ring
      · rw [if_neg (fun h => heq (beq_iff_eq.mp h)), if_neg heq, ih2]; ring
  have hd1 : dotPairs l1 l2 =
      (l1.map fun (p1, c1) =>
        (l2.map fun (p2, c2) => if p1 = p2 then c1 * c2 else 0).sum).sum := by
    have hstep : ∀ init,
        l1.foldl (fun acc (p1, c1) =>
          acc + (l2.map fun (p2, c2) => if p1 = p2 then c1 * c2 else 0).sum) init =
        init + (l1.map fun (p1, c1) =>
          (l2.map fun (p2, c2) => if p1 = p2 then c1 * c2 else 0).sum).sum := by
      intro init
      induction l1 generalizing init with
      | nil => simp
      | cons h1 t1 ih1 =>
        rcases h1 with ⟨p1, c1⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih1]
        ring
    have hcongr : ∀ init,
        l1.foldl (fun acc (p1, c1) =>
          acc + l2.foldl (fun acc2 (p2, c2) => if p1 == p2 then acc2 + c1 * c2 else acc2) 0) init =
        l1.foldl (fun acc (p1, c1) =>
          acc + (l2.map fun (p2, c2) => if p1 = p2 then c1 * c2 else 0).sum) init := by
      intro init; congr 2; funext acc ⟨p1, c1⟩; dsimp only; rw [hd2, zero_add]
    dsimp only [dotPairs]
    rw [hcongr 0, hstep 0, zero_add]
  rw [hd1]
  clear hd1 hd2
  simp only [valL]
  induction l1 with
  | nil => simp
  | cons h1 t1 ih =>
    rcases h1 with ⟨p1, c1⟩
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    clear ih
    induction l2 with
    | nil => simp
    | cons h2 t2 ih2 =>
      rcases h2 with ⟨p2, c2⟩
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [ih2]
      congr 1
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma dotProduct_toW5 (l1 l2 : Sparse5) :
    toW5 l1 ⬝ᵥ toW5 l2 = (dotPairs l1 l2 : ℂ) := by
  simp only [dotProduct, toW5]
  rw [← val5_dot_eq]
  push_cast
  rfl

private lemma dotProduct_chunks (cs1 cs2 : List Sparse5) :
    (cs1.map toW5).sum ⬝ᵥ (cs2.map toW5).sum = (dotChunks cs1 cs2 : ℂ) := by
  have hd2 : ∀ (c1 : Sparse5) (init : ℤ),
      cs2.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) init =
        init + (cs2.map fun c2 => dotPairs c1 c2).sum := by
    intro c1 init
    induction cs2 generalizing init with
    | nil => simp
    | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hd1 : dotChunks cs1 cs2 =
      (cs1.map fun c1 => (cs2.map fun c2 => dotPairs c1 c2).sum).sum := by
    have hstep : ∀ init,
        cs1.foldl (fun acc c1 => acc + (cs2.map fun c2 => dotPairs c1 c2).sum) init =
          init + (cs1.map fun c1 => (cs2.map fun c2 => dotPairs c1 c2).sum).sum := by
      intro init
      induction cs1 generalizing init with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        ring
    have hcongr : ∀ init,
        cs1.foldl (fun acc c1 => acc + cs2.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0) init =
        cs1.foldl (fun acc c1 => acc + (cs2.map fun c2 => dotPairs c1 c2).sum) init := by
      intro init; congr 2; funext acc c1; rw [hd2, zero_add]
    dsimp only [dotChunks]
    rw [hcongr 0, hstep 0, zero_add]
  rw [hd1]
  clear hd1 hd2
  induction cs1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_dotProduct, Int.cast_add]
    rw [ih]
    congr 1
    clear ih
    induction cs2 with
    | nil => simp
    | cons b s ih2 =>
      simp only [List.map_cons, List.sum_cons, dotProduct_add, Int.cast_add, dotProduct_toW5]
      rw [ih2]

private lemma dotChunks_append_left (a b c : List Sparse5) :
    dotChunks (a ++ b) c = dotChunks a c + dotChunks b c := by
  have h1 : ∀ init,
      (a ++ b).foldl (fun acc c1 => acc + c.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0)
        init =
      init + dotChunks a c + dotChunks b c := by
    intro init
    rw [List.foldl_append]
    have hfold : ∀ (l : List Sparse5) (s : ℤ),
        l.foldl (fun acc c1 => acc + c.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0) s =
          s + dotChunks l c := by
      intro l
      induction l with
      | nil => intro s; simp [dotChunks]
      | cons x t ih =>
        intro s
        simp only [dotChunks, List.foldl_cons, zero_add] at ih ⊢
        rw [ih, ih (c.foldl (fun acc2 c2 => acc2 + dotPairs x c2) 0)]
        ring
    rw [hfold b, hfold a]
  simpa [dotChunks] using h1 0

private lemma dotChunks_append_right (a b c : List Sparse5) :
    dotChunks a (b ++ c) = dotChunks a b + dotChunks a c := by
  have hfold : ∀ (c1 : Sparse5) (l : List Sparse5) (init : ℤ),
      l.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) init =
        init + l.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0 := by
    intro c1 l
    induction l with
    | nil => intro init; simp
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih, ih (dotPairs c1 x)]
      ring
  have hmain : ∀ (init1 init2 : ℤ),
      a.foldl (fun acc c1 => acc + (b ++ c).foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0)
        (init1 + init2) =
      a.foldl (fun acc c1 => acc + b.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0) init1 +
      a.foldl (fun acc c1 => acc + c.foldl (fun acc2 c2 => acc2 + dotPairs c1 c2) 0) init2 := by
    induction a with
    | nil => intro i1 i2; simp
    | cons x t ih =>
      intro i1 i2
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_append, hfold x c]
      rw [show i1 + i2 + (b.foldl (fun acc2 c2 => acc2 + dotPairs x c2) 0 +
          c.foldl (fun acc2 c2 => acc2 + dotPairs x c2) 0) =
          (i1 + b.foldl (fun acc2 c2 => acc2 + dotPairs x c2) 0) +
          (i2 + c.foldl (fun acc2 c2 => acc2 + dotPairs x c2) 0) by ring]
      exact ih _ _
  simpa [dotChunks] using hmain 0 0

private def A0 : Sparse2 := [((0, 1), 1)]
private def B0 : Sparse3 := [((0, 1, 2), 1)]
private def A1 : Sparse2 := [((0, 2), 1)]
private def B1 : Sparse3 := [((1, 0, 1), 1)]


private def cr_0 : List Sparse5 :=
  [[],
   [(((0, 2), (1, 0, 1)), 3), (((0, 2), (0, 1, 1)), 2), (((0, 2), (0, 0, 0)), -2), (((0, 2), (1, 1, 0)), 2), (((1, 0), (2, 0, 1)), 1), (((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1), (((1, 0), (1, 0, 2)), 1), (((2, 2), (2, 1, 1)), 1), (((2, 2), (2, 0, 0)), -1), (((2, 2), (0, 0, 2)), -1), (((2, 2), (1, 1, 2)), 1), (((1, 1), (2, 1, 1)), -1), (((1, 1), (2, 0, 0)), 1), (((1, 1), (0, 0, 2)), 1), (((1, 1), (1, 1, 2)), -1), (((1, 3), (2, 3, 1)), -1), (((1, 3), (1, 3, 2)), -1), (((1, 4), (2, 4, 1)), -1), (((1, 4), (1, 4, 2)), -1), (((3, 2), (3, 1, 1)), 1), (((3, 2), (3, 0, 0)), -1), (((3, 2), (0, 0, 3)), -1), (((3, 2), (1, 1, 3)), 1), (((1, 3), (3, 2, 1)), 1), (((1, 3), (1, 2, 3)), 1), (((4, 2), (4, 1, 1)), 1), (((4, 2), (4, 0, 0)), -1), (((4, 2), (0, 0, 4)), -1), (((4, 2), (1, 1, 4)), 1), (((1, 4), (4, 2, 1)), 1), (((1, 4), (1, 2, 4)), 1)],
   [(((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1), (((0, 1), (0, 2, 1)), 1), (((0, 1), (1, 2, 0)), 1), (((0, 2), (1, 0, 1)), 2), (((2, 0), (1, 0, 1)), 2), (((1, 2), (0, 0, 1)), 1), (((1, 2), (2, 2, 1)), -1), (((1, 2), (1, 2, 2)), -1), (((1, 2), (1, 0, 0)), 1), (((2, 1), (0, 0, 1)), 1), (((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 2, 2)), -1), (((2, 1), (1, 0, 0)), 1)],
   [(((0, 2), (1, 0, 1)), 1), (((3, 1), (3, 2, 1)), -1), (((3, 1), (1, 2, 3)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (3, 3, 1)), -1), (((1, 2), (1, 3, 3)), -1), (((1, 2), (1, 0, 0)), 1)],
   [(((0, 2), (1, 0, 1)), 1), (((4, 1), (4, 2, 1)), -1), (((4, 1), (1, 2, 4)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (4, 4, 1)), -1), (((1, 2), (1, 4, 4)), -1), (((1, 2), (1, 0, 0)), 1)]]

private def cr_1 : List Sparse5 :=
  [[(((0, 2), (1, 0, 1)), 3), (((0, 2), (0, 1, 1)), 2), (((0, 2), (0, 0, 0)), -2), (((0, 2), (1, 1, 0)), 2), (((2, 2), (0, 0, 2)), -1), (((2, 2), (2, 1, 1)), 1), (((2, 2), (1, 2, 1)), 1), (((2, 2), (1, 1, 2)), 1), (((2, 2), (2, 0, 0)), -1), (((1, 1), (0, 0, 2)), 1), (((1, 1), (2, 1, 1)), -1), (((1, 1), (1, 2, 1)), -1), (((1, 1), (1, 1, 2)), -1), (((1, 1), (2, 0, 0)), 1), (((3, 2), (0, 0, 3)), -1), (((3, 2), (3, 1, 1)), 1), (((3, 2), (1, 3, 1)), 1), (((3, 2), (1, 1, 3)), 1), (((3, 2), (3, 0, 0)), -1), (((4, 2), (0, 0, 4)), -1), (((4, 2), (4, 1, 1)), 1), (((4, 2), (1, 4, 1)), 1), (((4, 2), (1, 1, 4)), 1), (((4, 2), (4, 0, 0)), -1), (((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1), (((1, 3), (3, 2, 1)), 1), (((1, 3), (1, 2, 3)), 1), (((1, 4), (4, 2, 1)), 1), (((1, 4), (1, 2, 4)), 1), (((1, 3), (2, 3, 1)), -1), (((1, 3), (1, 3, 2)), -1), (((1, 4), (2, 4, 1)), -1), (((1, 4), (1, 4, 2)), -1)],
   [],
   [(((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 1, 1)), 1), (((2, 1), (1, 2, 2)), -1), (((3, 1), (3, 2, 1)), -1), (((3, 1), (1, 2, 3)), -1), (((4, 1), (4, 2, 1)), -1), (((4, 1), (1, 2, 4)), -1), (((1, 1), (2, 1, 1)), -1), (((1, 1), (2, 0, 0)), 1), (((1, 1), (0, 0, 2)), 1), (((1, 1), (1, 1, 2)), -1), (((0, 0), (2, 1, 1)), 1), (((0, 0), (2, 0, 0)), -1), (((0, 0), (0, 0, 2)), -1), (((0, 0), (1, 1, 2)), 1), (((0, 2), (1, 0, 1)), 2), (((0, 2), (2, 0, 2)), -2), (((0, 3), (2, 0, 3)), -1), (((0, 3), (3, 0, 2)), -1), (((0, 4), (2, 0, 4)), -1), (((0, 4), (4, 0, 2)), -1)],
   [],
   []]

private def cr_2 : List Sparse5 :=
  [[(((1, 0), (2, 0, 1)), 1), (((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1), (((1, 0), (1, 0, 2)), 1), (((0, 1), (2, 0, 1)), 1), (((0, 1), (0, 2, 1)), 1), (((0, 1), (1, 2, 0)), 1), (((0, 1), (1, 0, 2)), 1), (((0, 2), (1, 0, 1)), 2), (((2, 0), (1, 0, 1)), 2), (((1, 2), (2, 2, 1)), -1), (((1, 2), (1, 1, 1)), 1), (((1, 2), (1, 2, 2)), -1), (((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 1, 1)), 1), (((2, 1), (1, 2, 2)), -1), (((3, 2), (1, 3, 1)), 1), (((2, 3), (1, 3, 1)), 1), (((4, 2), (1, 4, 1)), 1), (((2, 4), (1, 4, 1)), 1)],
   [(((1, 1), (0, 0, 2)), 1), (((1, 1), (2, 1, 1)), -1), (((1, 1), (1, 2, 1)), -1), (((1, 1), (1, 1, 2)), -1), (((1, 1), (2, 0, 0)), 1), (((0, 0), (0, 0, 2)), -1), (((0, 0), (2, 1, 1)), 1), (((0, 0), (1, 2, 1)), 1), (((0, 0), (1, 1, 2)), 1), (((0, 0), (2, 0, 0)), -1), (((2, 1), (0, 0, 1)), 1), (((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 2, 2)), -1), (((2, 1), (1, 0, 0)), 1), (((0, 2), (1, 0, 1)), 2), (((0, 2), (2, 0, 2)), -2), (((3, 1), (3, 2, 1)), -1), (((3, 1), (1, 2, 3)), -1), (((0, 3), (3, 0, 2)), -1), (((0, 3), (2, 0, 3)), -1), (((4, 1), (4, 2, 1)), -1), (((4, 1), (1, 2, 4)), -1), (((0, 4), (4, 0, 2)), -1), (((0, 4), (2, 0, 4)), -1)],
   [],
   [(((1, 3), (2, 3, 1)), -1), (((1, 3), (1, 3, 2)), -1), (((3, 3), (1, 2, 1)), -1), (((0, 0), (1, 2, 1)), 1), (((1, 3), (3, 2, 1)), 1), (((1, 3), (1, 2, 3)), 1), (((0, 1), (2, 0, 1)), 1), (((0, 1), (1, 0, 2)), 1)],
   [(((1, 4), (2, 4, 1)), -1), (((1, 4), (1, 4, 2)), -1), (((4, 4), (1, 2, 1)), -1), (((0, 0), (1, 2, 1)), 1), (((1, 4), (4, 2, 1)), 1), (((1, 4), (1, 2, 4)), 1), (((0, 1), (2, 0, 1)), 1), (((0, 1), (1, 0, 2)), 1)]]

private def cr_3 : List Sparse5 :=
  [[(((3, 1), (3, 2, 1)), -1), (((3, 1), (1, 2, 3)), -1), (((0, 2), (1, 0, 1)), 1), (((1, 2), (3, 3, 1)), -1), (((1, 2), (1, 1, 1)), 1), (((1, 2), (1, 3, 3)), -1), (((2, 2), (1, 2, 1)), 1), (((3, 3), (1, 2, 1)), -1), (((4, 2), (1, 4, 1)), 1)],
   [],
   [(((1, 3), (3, 2, 1)), 1), (((1, 3), (1, 2, 3)), 1), (((2, 3), (1, 3, 1)), 1), (((1, 3), (2, 3, 1)), -1), (((1, 3), (1, 3, 2)), -1)],
   [],
   []]

private def cr_4 : List Sparse5 :=
  [[(((4, 1), (4, 2, 1)), -1), (((4, 1), (1, 2, 4)), -1), (((0, 2), (1, 0, 1)), 1), (((1, 2), (4, 4, 1)), -1), (((1, 2), (1, 1, 1)), 1), (((1, 2), (1, 4, 4)), -1), (((2, 2), (1, 2, 1)), 1), (((4, 4), (1, 2, 1)), -1), (((3, 2), (1, 3, 1)), 1)],
   [],
   [(((1, 4), (4, 2, 1)), 1), (((1, 4), (1, 2, 4)), 1), (((2, 4), (1, 4, 1)), 1), (((1, 4), (2, 4, 1)), -1), (((1, 4), (1, 4, 2)), -1)],
   [],
   []]

private def d0_0 : List Sparse5 :=
  [[(((0, 1), (0, 1, 2)), 30), (((0, 1), (1, 0, 2)), 10), (((0, 1), (2, 1, 0)), 10), (((1, 0), (0, 1, 2)), 12), (((1, 0), (1, 0, 2)), 4), (((1, 0), (2, 1, 0)), 4)],
   [(((2, 2), (1, 1, 2)), -3), (((2, 2), (2, 2, 2)), 1), (((2, 2), (2, 1, 1)), -1), (((2, 2), (0, 2, 0)), -1), (((2, 2), (3, 3, 2)), 1), (((2, 2), (4, 4, 2)), 1), (((0, 0), (1, 1, 2)), 9), (((0, 0), (2, 2, 2)), -3), (((0, 0), (2, 1, 1)), 3), (((0, 0), (0, 2, 0)), 3), (((0, 0), (3, 3, 2)), -3), (((0, 0), (4, 4, 2)), -3), (((3, 3), (1, 1, 2)), -3), (((3, 3), (2, 2, 2)), 1), (((3, 3), (2, 1, 1)), -1), (((3, 3), (0, 2, 0)), -1), (((3, 3), (3, 3, 2)), 1), (((3, 3), (4, 4, 2)), 1), (((4, 4), (1, 1, 2)), -3), (((4, 4), (2, 2, 2)), 1), (((4, 4), (2, 1, 1)), -1), (((4, 4), (0, 2, 0)), -1), (((4, 4), (3, 3, 2)), 1), (((4, 4), (4, 4, 2)), 1)],
   [(((1, 2), (2, 1, 2)), 3), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (3, 1, 3)), -1), (((1, 2), (4, 1, 4)), -1)],
   [(((1, 3), (3, 1, 2)), 3), (((1, 3), (1, 3, 2)), 1), (((1, 3), (2, 1, 3)), 1)],
   [(((1, 4), (4, 1, 2)), 3), (((1, 4), (1, 4, 2)), 1), (((1, 4), (2, 1, 4)), 1)]]

private def d0_1 : List Sparse5 :=
  [[(((1, 1), (2, 2, 2)), -3), (((1, 1), (0, 0, 2)), 9), (((1, 1), (0, 2, 0)), 3), (((1, 1), (2, 1, 1)), 3), (((1, 1), (3, 3, 2)), -3), (((1, 1), (4, 4, 2)), -3), (((2, 2), (2, 2, 2)), 1), (((2, 2), (0, 0, 2)), -3), (((2, 2), (0, 2, 0)), -1), (((2, 2), (2, 1, 1)), -1), (((2, 2), (3, 3, 2)), 1), (((2, 2), (4, 4, 2)), 1), (((3, 3), (2, 2, 2)), 1), (((3, 3), (0, 0, 2)), -3), (((3, 3), (0, 2, 0)), -1), (((3, 3), (2, 1, 1)), -1), (((3, 3), (3, 3, 2)), 1), (((3, 3), (4, 4, 2)), 1), (((4, 4), (2, 2, 2)), 1), (((4, 4), (0, 0, 2)), -3), (((4, 4), (0, 2, 0)), -1), (((4, 4), (2, 1, 1)), -1), (((4, 4), (3, 3, 2)), 1), (((4, 4), (4, 4, 2)), 1)],
   [(((0, 1), (0, 1, 2)), 30), (((0, 1), (1, 0, 2)), 10), (((0, 1), (0, 2, 1)), 10), (((1, 0), (0, 1, 2)), 12), (((1, 0), (1, 0, 2)), 4), (((1, 0), (0, 2, 1)), 4)],
   [(((2, 0), (1, 1, 0)), 1), (((2, 0), (2, 0, 2)), 1), (((2, 0), (0, 2, 2)), 3), (((2, 0), (0, 0, 0)), -1), (((2, 0), (0, 3, 3)), -1), (((2, 0), (0, 4, 4)), -1)],
   [(((3, 0), (3, 0, 2)), 1), (((3, 0), (0, 3, 2)), 3), (((3, 0), (0, 2, 3)), 1)],
   [(((4, 0), (4, 0, 2)), 1), (((4, 0), (0, 4, 2)), 3), (((4, 0), (0, 2, 4)), 1)]]

private def d0_2 : List Sparse5 :=
  [[(((2, 1), (1, 2, 2)), 3), (((2, 1), (1, 1, 1)), -3), (((2, 1), (0, 0, 1)), 3), (((2, 1), (0, 1, 0)), 9), (((2, 1), (3, 1, 3)), -3), (((2, 1), (4, 1, 4)), -3), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (0, 1, 0)), 3), (((1, 2), (3, 1, 3)), -1), (((1, 2), (4, 1, 4)), -1)],
   [(((2, 0), (2, 0, 2)), 1), (((2, 0), (1, 1, 0)), 1), (((2, 0), (0, 0, 0)), -1), (((2, 0), (0, 1, 1)), 3), (((2, 0), (0, 3, 3)), -1), (((2, 0), (0, 4, 4)), -1), (((0, 2), (2, 0, 2)), 3), (((0, 2), (1, 1, 0)), 3), (((0, 2), (0, 0, 0)), -3), (((0, 2), (0, 1, 1)), 9), (((0, 2), (0, 3, 3)), -3), (((0, 2), (0, 4, 4)), -3)],
   [(((0, 1), (0, 1, 2)), 12), (((0, 1), (2, 1, 0)), 4), (((0, 1), (0, 2, 1)), 4)],
   [],
   []]

private def d0_3 : List Sparse5 :=
  [[(((3, 1), (1, 3, 2)), 3), (((3, 1), (2, 1, 3)), 3), (((1, 3), (1, 3, 2)), 1), (((1, 3), (2, 1, 3)), 1)],
   [(((3, 0), (3, 0, 2)), 1), (((3, 0), (0, 2, 3)), 1), (((0, 3), (3, 0, 2)), 3), (((0, 3), (0, 2, 3)), 3)],
   [],
   [(((0, 1), (0, 1, 2)), 6)],
   []]

private def d0_4 : List Sparse5 :=
  [[(((4, 1), (1, 4, 2)), 3), (((4, 1), (2, 1, 4)), 3), (((1, 4), (1, 4, 2)), 1), (((1, 4), (2, 1, 4)), 1)],
   [(((4, 0), (4, 0, 2)), 1), (((4, 0), (0, 2, 4)), 1), (((0, 4), (4, 0, 2)), 3), (((0, 4), (0, 2, 4)), 3)],
   [],
   [],
   [(((0, 1), (0, 1, 2)), 6)]]

private def dr_0 : List Sparse5 :=
  [[(((0, 2), (1, 0, 1)), 30), (((0, 2), (0, 1, 1)), 10), (((0, 2), (0, 0, 0)), -10), (((0, 2), (1, 1, 0)), 10), (((2, 0), (1, 0, 1)), 12), (((2, 0), (0, 1, 1)), 4), (((2, 0), (0, 0, 0)), -4), (((2, 0), (1, 1, 0)), 4)],
   [(((1, 2), (0, 0, 1)), 9), (((1, 2), (2, 2, 1)), -3), (((1, 2), (1, 2, 2)), -3), (((1, 2), (1, 0, 0)), 9), (((1, 2), (3, 3, 1)), -3), (((1, 2), (1, 3, 3)), -3), (((1, 2), (4, 4, 1)), -3), (((1, 2), (1, 4, 4)), -3), (((2, 1), (0, 0, 1)), 3), (((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 2, 2)), -1), (((2, 1), (1, 0, 0)), 3), (((2, 1), (3, 3, 1)), -1), (((2, 1), (1, 3, 3)), -1), (((2, 1), (4, 4, 1)), -1), (((2, 1), (1, 4, 4)), -1)],
   [(((2, 2), (2, 1, 1)), 3), (((2, 2), (2, 0, 0)), -3), (((2, 2), (0, 0, 2)), -3), (((2, 2), (1, 1, 2)), 3), (((1, 1), (2, 1, 1)), -1), (((1, 1), (2, 0, 0)), 1), (((1, 1), (0, 0, 2)), 1), (((1, 1), (1, 1, 2)), -1), (((3, 3), (2, 1, 1)), -1), (((3, 3), (2, 0, 0)), 1), (((3, 3), (0, 0, 2)), 1), (((3, 3), (1, 1, 2)), -1), (((4, 4), (2, 1, 1)), -1), (((4, 4), (2, 0, 0)), 1), (((4, 4), (0, 0, 2)), 1), (((4, 4), (1, 1, 2)), -1)],
   [(((3, 2), (3, 1, 1)), 3), (((3, 2), (3, 0, 0)), -3), (((3, 2), (0, 0, 3)), -3), (((3, 2), (1, 1, 3)), 3), (((2, 3), (3, 1, 1)), 1), (((2, 3), (3, 0, 0)), -1), (((2, 3), (0, 0, 3)), -1), (((2, 3), (1, 1, 3)), 1)],
   [(((4, 2), (4, 1, 1)), 3), (((4, 2), (4, 0, 0)), -3), (((4, 2), (0, 0, 4)), -3), (((4, 2), (1, 1, 4)), 3), (((2, 4), (4, 1, 1)), 1), (((2, 4), (4, 0, 0)), -1), (((2, 4), (0, 0, 4)), -1), (((2, 4), (1, 1, 4)), 1)]]

private def dr_1 : List Sparse5 :=
  [[(((2, 1), (2, 2, 1)), -1), (((2, 1), (1, 1, 1)), 3), (((2, 1), (1, 2, 2)), -1), (((2, 1), (3, 3, 1)), -1), (((2, 1), (1, 3, 3)), -1), (((2, 1), (4, 4, 1)), -1), (((2, 1), (1, 4, 4)), -1)],
   [(((0, 2), (1, 0, 1)), 18), (((0, 2), (0, 1, 1)), 4), (((0, 2), (0, 0, 0)), -4), (((0, 2), (1, 1, 0)), 4), (((0, 2), (2, 0, 2)), -4), (((0, 2), (3, 0, 3)), -4), (((0, 2), (4, 0, 4)), -4)],
   [(((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1)],
   [],
   []]

private def dr_2 : List Sparse5 :=
  [[(((1, 1), (0, 0, 2)), 1), (((1, 1), (2, 1, 1)), -1), (((1, 1), (1, 2, 1)), -3), (((1, 1), (1, 1, 2)), -1), (((1, 1), (2, 0, 0)), 1), (((0, 0), (0, 0, 2)), -3), (((0, 0), (2, 1, 1)), 3), (((0, 0), (1, 2, 1)), 9), (((0, 0), (1, 1, 2)), 3), (((0, 0), (2, 0, 0)), -3), (((3, 3), (0, 0, 2)), 1), (((3, 3), (2, 1, 1)), -1), (((3, 3), (1, 2, 1)), -3), (((3, 3), (1, 1, 2)), -1), (((3, 3), (2, 0, 0)), 1), (((4, 4), (0, 0, 2)), 1), (((4, 4), (2, 1, 1)), -1), (((4, 4), (1, 2, 1)), -3), (((4, 4), (1, 1, 2)), -1), (((4, 4), (2, 0, 0)), 1)],
   [(((1, 0), (2, 0, 1)), 3), (((1, 0), (0, 2, 1)), 1), (((1, 0), (1, 2, 0)), 1), (((1, 0), (1, 0, 2)), 3), (((0, 1), (2, 0, 1)), 9), (((0, 1), (0, 2, 1)), 3), (((0, 1), (1, 2, 0)), 3), (((0, 1), (1, 0, 2)), 9)],
   [(((0, 2), (1, 0, 1)), 15), (((0, 2), (2, 0, 2)), -10), (((2, 0), (1, 0, 1)), 6), (((2, 0), (2, 0, 2)), -4)],
   [(((3, 0), (3, 0, 2)), -1), (((3, 0), (2, 0, 3)), -1), (((0, 3), (3, 0, 2)), -3), (((0, 3), (2, 0, 3)), -3)],
   [(((4, 0), (4, 0, 2)), -1), (((4, 0), (2, 0, 4)), -1), (((0, 4), (4, 0, 2)), -3), (((0, 4), (2, 0, 4)), -3)]]

private def dr_3 : List Sparse5 :=
  [[(((2, 3), (0, 0, 3)), -1), (((2, 3), (3, 1, 1)), 1), (((2, 3), (1, 3, 1)), 3), (((2, 3), (1, 1, 3)), 1), (((2, 3), (3, 0, 0)), -1)],
   [],
   [(((3, 0), (2, 0, 3)), -1), (((3, 0), (3, 0, 2)), -1)],
   [(((0, 2), (1, 0, 1)), 6), (((0, 2), (3, 0, 3)), -4)],
   []]

private def dr_4 : List Sparse5 :=
  [[(((2, 4), (0, 0, 4)), -1), (((2, 4), (4, 1, 1)), 1), (((2, 4), (1, 4, 1)), 3), (((2, 4), (1, 1, 4)), 1), (((2, 4), (4, 0, 0)), -1)],
   [],
   [(((4, 0), (2, 0, 4)), -1), (((4, 0), (4, 0, 2)), -1)],
   [],
   [(((0, 2), (1, 0, 1)), 6), (((0, 2), (4, 0, 4)), -4)]]

private def c0_0 : List Sparse5 :=
  [[],
   [(((0, 1), (0, 1, 2)), 4), (((0, 1), (1, 0, 2)), 4), (((1, 0), (0, 1, 2)), 4), (((1, 0), (1, 0, 2)), 4), (((2, 0), (2, 0, 2)), 1), (((2, 0), (1, 1, 0)), 1), (((2, 0), (0, 0, 0)), -1), (((2, 0), (0, 1, 1)), 1), (((3, 0), (3, 0, 2)), 1), (((4, 0), (4, 0, 2)), 1), (((1, 2), (2, 1, 2)), 1), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 3), (3, 1, 2)), 1), (((1, 3), (1, 3, 2)), 1), (((1, 4), (4, 1, 2)), 1), (((1, 4), (1, 4, 2)), 1)],
   [(((2, 0), (1, 1, 0)), 1), (((2, 0), (2, 0, 2)), 1), (((2, 0), (0, 2, 2)), 1), (((2, 0), (0, 0, 0)), -1), (((0, 2), (1, 1, 0)), 1), (((0, 2), (2, 0, 2)), 1), (((0, 2), (0, 2, 2)), 1), (((0, 2), (0, 0, 0)), -1), (((0, 1), (0, 1, 2)), 2), (((0, 1), (2, 1, 0)), 2), (((2, 2), (1, 1, 2)), -1), (((2, 2), (2, 2, 2)), 1), (((2, 2), (2, 1, 1)), -1), (((2, 2), (0, 2, 0)), -1), (((0, 0), (1, 1, 2)), 1), (((0, 0), (2, 2, 2)), -1), (((0, 0), (2, 1, 1)), 1), (((0, 0), (0, 2, 0)), 1), (((2, 3), (3, 2, 2)), 1), (((2, 3), (3, 1, 1)), -1), (((2, 4), (4, 2, 2)), 1), (((2, 4), (4, 1, 1)), -1), (((2, 3), (1, 1, 3)), 1), (((2, 3), (0, 0, 3)), -1), (((2, 4), (1, 1, 4)), 1), (((2, 4), (0, 0, 4)), -1)],
   [(((3, 0), (3, 0, 2)), 1), (((3, 0), (0, 3, 2)), 1), (((0, 3), (3, 0, 2)), 1), (((0, 3), (0, 3, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((3, 2), (2, 3, 2)), 1), (((3, 2), (0, 3, 0)), -1), (((3, 3), (1, 1, 2)), -1), (((3, 3), (3, 3, 2)), 1), (((0, 0), (1, 1, 2)), 1), (((0, 0), (3, 3, 2)), -1), (((3, 4), (4, 3, 2)), 1), (((3, 2), (1, 1, 3)), -1), (((3, 2), (0, 0, 3)), 1)],
   [(((4, 0), (4, 0, 2)), 1), (((4, 0), (0, 4, 2)), 1), (((0, 4), (4, 0, 2)), 1), (((0, 4), (0, 4, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((4, 2), (2, 4, 2)), 1), (((4, 2), (0, 4, 0)), -1), (((4, 3), (3, 4, 2)), 1), (((4, 4), (1, 1, 2)), -1), (((4, 4), (4, 4, 2)), 1), (((0, 0), (1, 1, 2)), 1), (((0, 0), (4, 4, 2)), -1), (((4, 2), (1, 1, 4)), -1), (((4, 2), (0, 0, 4)), 1)]]

private def c0_1 : List Sparse5 :=
  [[(((0, 1), (0, 1, 2)), 4), (((0, 1), (1, 0, 2)), 4), (((1, 0), (0, 1, 2)), 4), (((1, 0), (1, 0, 2)), 4), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (0, 1, 0)), 1), (((1, 3), (1, 3, 2)), 1), (((1, 4), (1, 4, 2)), 1), (((2, 0), (1, 1, 0)), 1), (((2, 0), (2, 0, 2)), 1), (((2, 0), (0, 2, 2)), 1), (((2, 0), (0, 0, 0)), -1), (((3, 0), (3, 0, 2)), 1), (((3, 0), (0, 3, 2)), 1), (((4, 0), (4, 0, 2)), 1), (((4, 0), (0, 4, 2)), 1)],
   [],
   [(((1, 1), (2, 2, 2)), -1), (((1, 1), (0, 0, 2)), 1), (((1, 1), (0, 2, 0)), 1), (((1, 1), (2, 1, 1)), 1), (((2, 2), (2, 2, 2)), 1), (((2, 2), (0, 0, 2)), -1), (((2, 2), (0, 2, 0)), -1), (((2, 2), (2, 1, 1)), -1), (((3, 2), (2, 3, 2)), 1), (((3, 2), (0, 3, 0)), -1), (((4, 2), (2, 4, 2)), 1), (((4, 2), (0, 4, 0)), -1), (((2, 1), (2, 1, 2)), 1), (((2, 1), (1, 2, 2)), 1), (((2, 1), (1, 1, 1)), -1), (((2, 1), (0, 0, 1)), 1), (((1, 2), (2, 1, 2)), 1), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((0, 1), (0, 1, 2)), 2), (((0, 1), (0, 2, 1)), 2), (((3, 2), (1, 1, 3)), -1), (((3, 2), (0, 0, 3)), 1), (((4, 2), (1, 1, 4)), -1), (((4, 2), (0, 0, 4)), 1)],
   [(((2, 3), (3, 2, 2)), 1), (((2, 3), (3, 1, 1)), -1), (((1, 1), (3, 3, 2)), -1), (((1, 1), (0, 0, 2)), 1), (((3, 3), (3, 3, 2)), 1), (((3, 3), (0, 0, 2)), -1), (((4, 3), (3, 4, 2)), 1), (((3, 1), (3, 1, 2)), 1), (((3, 1), (1, 3, 2)), 1), (((1, 3), (3, 1, 2)), 1), (((1, 3), (1, 3, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((2, 3), (1, 1, 3)), 1), (((2, 3), (0, 0, 3)), -1)],
   [(((2, 4), (4, 2, 2)), 1), (((2, 4), (4, 1, 1)), -1), (((3, 4), (4, 3, 2)), 1), (((1, 1), (4, 4, 2)), -1), (((1, 1), (0, 0, 2)), 1), (((4, 4), (4, 4, 2)), 1), (((4, 4), (0, 0, 2)), -1), (((4, 1), (4, 1, 2)), 1), (((4, 1), (1, 4, 2)), 1), (((1, 4), (4, 1, 2)), 1), (((1, 4), (1, 4, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((2, 4), (1, 1, 4)), 1), (((2, 4), (0, 0, 4)), -1)]]

private def c0_2 : List Sparse5 :=
  [[(((2, 0), (2, 0, 2)), 1), (((2, 0), (1, 1, 0)), 1), (((2, 0), (0, 0, 0)), -1), (((2, 0), (0, 1, 1)), 1), (((0, 2), (2, 0, 2)), 1), (((0, 2), (1, 1, 0)), 1), (((0, 2), (0, 0, 0)), -1), (((0, 2), (0, 1, 1)), 1), (((2, 3), (1, 1, 3)), 1), (((2, 3), (0, 0, 3)), -1), (((2, 4), (1, 1, 4)), 1), (((2, 4), (0, 0, 4)), -1), (((0, 1), (0, 1, 2)), 2), (((0, 1), (2, 1, 0)), 2), (((2, 2), (2, 2, 2)), 1), (((2, 2), (0, 0, 2)), -1), (((2, 2), (0, 2, 0)), -1), (((2, 2), (2, 1, 1)), -1), (((0, 0), (2, 2, 2)), -1), (((0, 0), (0, 0, 2)), 1), (((0, 0), (0, 2, 0)), 1), (((0, 0), (2, 1, 1)), 1), (((2, 3), (3, 2, 2)), 1), (((2, 3), (3, 1, 1)), -1), (((2, 4), (4, 2, 2)), 1), (((2, 4), (4, 1, 1)), -1)],
   [(((2, 1), (1, 2, 2)), 1), (((2, 1), (1, 1, 1)), -1), (((2, 1), (0, 0, 1)), 1), (((2, 1), (0, 1, 0)), 1), (((1, 2), (1, 2, 2)), 1), (((1, 2), (1, 1, 1)), -1), (((1, 2), (0, 0, 1)), 1), (((1, 2), (0, 1, 0)), 1), (((3, 2), (1, 1, 3)), -1), (((3, 2), (0, 0, 3)), 1), (((4, 2), (1, 1, 4)), -1), (((4, 2), (0, 0, 4)), 1), (((1, 1), (1, 1, 2)), 1), (((1, 1), (2, 2, 2)), -1), (((1, 1), (2, 1, 1)), 1), (((1, 1), (0, 2, 0)), 1), (((2, 2), (1, 1, 2)), -1), (((2, 2), (2, 2, 2)), 1), (((2, 2), (2, 1, 1)), -1), (((2, 2), (0, 2, 0)), -1), (((0, 1), (0, 1, 2)), 2), (((0, 1), (0, 2, 1)), 2), (((3, 2), (2, 3, 2)), 1), (((3, 2), (0, 3, 0)), -1), (((4, 2), (2, 4, 2)), 1), (((4, 2), (0, 4, 0)), -1)],
   [],
   [(((2, 1), (3, 1, 3)), -1), (((2, 1), (0, 1, 0)), 1), (((0, 2), (0, 3, 3)), -1), (((0, 2), (0, 1, 1)), 1), (((3, 1), (3, 1, 2)), 1), (((3, 1), (2, 1, 3)), 1), (((0, 3), (0, 3, 2)), 1), (((0, 3), (0, 2, 3)), 1)],
   [(((2, 1), (4, 1, 4)), -1), (((2, 1), (0, 1, 0)), 1), (((0, 2), (0, 4, 4)), -1), (((0, 2), (0, 1, 1)), 1), (((4, 1), (4, 1, 2)), 1), (((4, 1), (2, 1, 4)), 1), (((0, 4), (0, 4, 2)), 1), (((0, 4), (0, 2, 4)), 1)]]

private def c0_3 : List Sparse5 :=
  [[(((3, 0), (3, 0, 2)), 1), (((0, 3), (3, 0, 2)), 1), (((3, 2), (1, 1, 3)), -1), (((3, 2), (0, 0, 3)), 1), (((3, 2), (2, 3, 2)), 1), (((3, 2), (0, 3, 0)), -1), (((0, 1), (0, 1, 2)), 1), (((3, 3), (3, 3, 2)), 1), (((3, 3), (0, 0, 2)), -1), (((0, 0), (3, 3, 2)), -1), (((0, 0), (0, 0, 2)), 1), (((3, 4), (4, 3, 2)), 1)],
   [(((3, 1), (1, 3, 2)), 1), (((1, 3), (1, 3, 2)), 1), (((2, 3), (1, 1, 3)), 1), (((2, 3), (0, 0, 3)), -1), (((2, 3), (3, 2, 2)), 1), (((2, 3), (3, 1, 1)), -1), (((1, 1), (1, 1, 2)), 1), (((1, 1), (3, 3, 2)), -1), (((3, 3), (1, 1, 2)), -1), (((3, 3), (3, 3, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((4, 3), (3, 4, 2)), 1)],
   [(((3, 1), (2, 1, 3)), 1), (((0, 3), (0, 2, 3)), 1), (((2, 1), (2, 1, 2)), 1), (((2, 1), (3, 1, 3)), -1), (((0, 2), (0, 2, 2)), 1), (((0, 2), (0, 3, 3)), -1)],
   [],
   [(((4, 1), (4, 1, 2)), 1), (((0, 4), (0, 4, 2)), 1)]]

private def c0_4 : List Sparse5 :=
  [[(((4, 0), (4, 0, 2)), 1), (((0, 4), (4, 0, 2)), 1), (((4, 2), (1, 1, 4)), -1), (((4, 2), (0, 0, 4)), 1), (((4, 2), (2, 4, 2)), 1), (((4, 2), (0, 4, 0)), -1), (((4, 3), (3, 4, 2)), 1), (((0, 1), (0, 1, 2)), 1), (((4, 4), (4, 4, 2)), 1), (((4, 4), (0, 0, 2)), -1), (((0, 0), (4, 4, 2)), -1), (((0, 0), (0, 0, 2)), 1)],
   [(((4, 1), (1, 4, 2)), 1), (((1, 4), (1, 4, 2)), 1), (((2, 4), (1, 1, 4)), 1), (((2, 4), (0, 0, 4)), -1), (((2, 4), (4, 2, 2)), 1), (((2, 4), (4, 1, 1)), -1), (((3, 4), (4, 3, 2)), 1), (((1, 1), (1, 1, 2)), 1), (((1, 1), (4, 4, 2)), -1), (((4, 4), (1, 1, 2)), -1), (((4, 4), (4, 4, 2)), 1), (((0, 1), (0, 1, 2)), 1)],
   [(((4, 1), (2, 1, 4)), 1), (((0, 4), (0, 2, 4)), 1), (((2, 1), (2, 1, 2)), 1), (((2, 1), (4, 1, 4)), -1), (((0, 2), (0, 2, 2)), 1), (((0, 2), (0, 4, 4)), -1)],
   [(((3, 1), (3, 1, 2)), 1), (((0, 3), (0, 3, 2)), 1)],
   []]

private lemma cr_eq_0 : compCrev_row 0 A1 B1 = cr_0 := by rfl
private lemma cr_eq_1 : compCrev_row 1 A1 B1 = cr_1 := by rfl
private lemma cr_eq_2 : compCrev_row 2 A1 B1 = cr_2 := by rfl
private lemma cr_eq_3 : compCrev_row 3 A1 B1 = cr_3 := by rfl
private lemma cr_eq_4 : compCrev_row 4 A1 B1 = cr_4 := by rfl
private lemma d0_eq_0 : compD_row 0 A0 B0 = d0_0 := by rfl
private lemma d0_eq_1 : compD_row 1 A0 B0 = d0_1 := by rfl
private lemma d0_eq_2 : compD_row 2 A0 B0 = d0_2 := by rfl
private lemma d0_eq_3 : compD_row 3 A0 B0 = d0_3 := by rfl
private lemma d0_eq_4 : compD_row 4 A0 B0 = d0_4 := by rfl
private lemma dr_eq_0 : compDrev_row 0 A1 B1 = dr_0 := by rfl
private lemma dr_eq_1 : compDrev_row 1 A1 B1 = dr_1 := by rfl
private lemma dr_eq_2 : compDrev_row 2 A1 B1 = dr_2 := by rfl
private lemma dr_eq_3 : compDrev_row 3 A1 B1 = dr_3 := by rfl
private lemma dr_eq_4 : compDrev_row 4 A1 B1 = dr_4 := by rfl
private lemma c0_eq_0 : compC_row 0 A0 B0 = c0_0 := by rfl
private lemma c0_eq_1 : compC_row 1 A0 B0 = c0_1 := by rfl
private lemma c0_eq_2 : compC_row 2 A0 B0 = c0_2 := by rfl
private lemma c0_eq_3 : compC_row 3 A0 B0 = c0_3 := by rfl
private lemma c0_eq_4 : compC_row 4 A0 B0 = c0_4 := by rfl

private lemma compCrev_chunks_eq :
    compCrev_chunks A1 B1 = cr_0 ++ cr_1 ++ cr_2 ++ cr_3 ++ cr_4 := by
  simp only [compCrev_chunks, fin5List, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cr_eq_0, cr_eq_1, cr_eq_2, cr_eq_3, cr_eq_4, List.append_assoc]

private lemma compD_chunks_eq :
    compD_chunks A0 B0 = d0_0 ++ d0_1 ++ d0_2 ++ d0_3 ++ d0_4 := by
  simp only [compD_chunks, fin5List, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    d0_eq_0, d0_eq_1, d0_eq_2, d0_eq_3, d0_eq_4, List.append_assoc]

private lemma compDrev_chunks_eq :
    compDrev_chunks A1 B1 = dr_0 ++ dr_1 ++ dr_2 ++ dr_3 ++ dr_4 := by
  simp only [compDrev_chunks, fin5List, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    dr_eq_0, dr_eq_1, dr_eq_2, dr_eq_3, dr_eq_4, List.append_assoc]

private lemma compC_chunks_eq :
    compC_chunks A0 B0 = c0_0 ++ c0_1 ++ c0_2 ++ c0_3 ++ c0_4 := by
  simp only [compC_chunks, fin5List, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    c0_eq_0, c0_eq_1, c0_eq_2, c0_eq_3, c0_eq_4, List.append_assoc]

private lemma dotChunks_split5_right (a b0 b1 b2 b3 b4 : List Sparse5) :
    dotChunks a (b0 ++ b1 ++ b2 ++ b3 ++ b4) =
      dotChunks a b0 + dotChunks a b1 + dotChunks a b2 + dotChunks a b3 + dotChunks a b4 := by
  simp only [dotChunks_append_right, add_assoc]

private lemma dotChunks_split5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : List Sparse5) :
    dotChunks (a0 ++ a1 ++ a2 ++ a3 ++ a4) (b0 ++ b1 ++ b2 ++ b3 ++ b4) =
      (dotChunks a0 b0 + dotChunks a0 b1 + dotChunks a0 b2 + dotChunks a0 b3 + dotChunks a0 b4) +
      (dotChunks a1 b0 + dotChunks a1 b1 + dotChunks a1 b2 + dotChunks a1 b3 + dotChunks a1 b4) +
      (dotChunks a2 b0 + dotChunks a2 b1 + dotChunks a2 b2 + dotChunks a2 b3 + dotChunks a2 b4) +
      (dotChunks a3 b0 + dotChunks a3 b1 + dotChunks a3 b2 + dotChunks a3 b3 + dotChunks a3 b4) +
      (dotChunks a4 b0 + dotChunks a4 b1 + dotChunks a4 b2 + dotChunks a4 b3 + dotChunks a4 b4) := by
  simp only [dotChunks_append_left, dotChunks_split5_right]
  abel

private lemma dot1_0_0 : dotChunks cr_0 d0_0 = 0 := by rfl
private lemma dot1_0_1 : dotChunks cr_0 d0_1 = 30 := by rfl
private lemma dot1_0_2 : dotChunks cr_0 d0_2 = 36 := by rfl
private lemma dot1_0_3 : dotChunks cr_0 d0_3 = -1 := by rfl
private lemma dot1_0_4 : dotChunks cr_0 d0_4 = -1 := by rfl
private lemma dot1_1_0 : dotChunks cr_1 d0_0 = 6 := by rfl
private lemma dot1_1_1 : dotChunks cr_1 d0_1 = 18 := by rfl
private lemma dot1_1_2 : dotChunks cr_1 d0_2 = 18 := by rfl
private lemma dot1_1_3 : dotChunks cr_1 d0_3 = -4 := by rfl
private lemma dot1_1_4 : dotChunks cr_1 d0_4 = -4 := by rfl
private lemma dot1_2_0 : dotChunks cr_2 d0_0 = 42 := by rfl
private lemma dot1_2_1 : dotChunks cr_2 d0_1 = 54 := by rfl
private lemma dot1_2_2 : dotChunks cr_2 d0_2 = -10 := by rfl
private lemma dot1_2_3 : dotChunks cr_2 d0_3 = -4 := by rfl
private lemma dot1_2_4 : dotChunks cr_2 d0_4 = -4 := by rfl
private lemma dot1_3_0 : dotChunks cr_3 d0_0 = -2 := by rfl
private lemma dot1_3_1 : dotChunks cr_3 d0_1 = 0 := by rfl
private lemma dot1_3_2 : dotChunks cr_3 d0_2 = -1 := by rfl
private lemma dot1_3_3 : dotChunks cr_3 d0_3 = -1 := by rfl
private lemma dot1_3_4 : dotChunks cr_3 d0_4 = 0 := by rfl
private lemma dot1_4_0 : dotChunks cr_4 d0_0 = -2 := by rfl
private lemma dot1_4_1 : dotChunks cr_4 d0_1 = 0 := by rfl
private lemma dot1_4_2 : dotChunks cr_4 d0_2 = -1 := by rfl
private lemma dot1_4_3 : dotChunks cr_4 d0_3 = 0 := by rfl
private lemma dot1_4_4 : dotChunks cr_4 d0_4 = -1 := by rfl
private lemma dot2_0_0 : dotChunks dr_0 c0_0 = 32 := by rfl
private lemma dot2_0_1 : dotChunks dr_0 c0_1 = 12 := by rfl
private lemma dot2_0_2 : dotChunks dr_0 c0_2 = 52 := by rfl
private lemma dot2_0_3 : dotChunks dr_0 c0_3 = -6 := by rfl
private lemma dot2_0_4 : dotChunks dr_0 c0_4 = -6 := by rfl
private lemma dot2_1_0 : dotChunks dr_1 c0_0 = 4 := by rfl
private lemma dot2_1_1 : dotChunks dr_1 c0_1 = -4 := by rfl
private lemma dot2_1_2 : dotChunks dr_1 c0_2 = 12 := by rfl
private lemma dot2_1_3 : dotChunks dr_1 c0_3 = 0 := by rfl
private lemma dot2_1_4 : dotChunks dr_1 c0_4 = 0 := by rfl
private lemma dot2_2_0 : dotChunks dr_2 c0_0 = 34 := by rfl
private lemma dot2_2_1 : dotChunks dr_2 c0_1 = 48 := by rfl
private lemma dot2_2_2 : dotChunks dr_2 c0_2 = -10 := by rfl
private lemma dot2_2_3 : dotChunks dr_2 c0_3 = -8 := by rfl
private lemma dot2_2_4 : dotChunks dr_2 c0_4 = -8 := by rfl
private lemma dot2_3_0 : dotChunks dr_3 c0_0 = -1 := by rfl
private lemma dot2_3_1 : dotChunks dr_3 c0_1 = 0 := by rfl
private lemma dot2_3_2 : dotChunks dr_3 c0_2 = 1 := by rfl
private lemma dot2_3_3 : dotChunks dr_3 c0_3 = 0 := by rfl
private lemma dot2_3_4 : dotChunks dr_3 c0_4 = 0 := by rfl
private lemma dot2_4_0 : dotChunks dr_4 c0_0 = -1 := by rfl
private lemma dot2_4_1 : dotChunks dr_4 c0_1 = 0 := by rfl
private lemma dot2_4_2 : dotChunks dr_4 c0_2 = 1 := by rfl
private lemma dot2_4_3 : dotChunks dr_4 c0_3 = 0 := by rfl
private lemma dot2_4_4 : dotChunks dr_4 c0_4 = 0 := by rfl

private lemma dot1_val :
    dotChunks (compCrev_chunks A1 B1) (compD_chunks A0 B0) = 168 := by
  rw [compCrev_chunks_eq, compD_chunks_eq, dotChunks_split5]
  rw [dot1_0_0, dot1_0_1, dot1_0_2, dot1_0_3, dot1_0_4, dot1_1_0, dot1_1_1, dot1_1_2, dot1_1_3, dot1_1_4, dot1_2_0, dot1_2_1, dot1_2_2, dot1_2_3, dot1_2_4, dot1_3_0, dot1_3_1, dot1_3_2, dot1_3_3, dot1_3_4, dot1_4_0, dot1_4_1, dot1_4_2, dot1_4_3, dot1_4_4]
  norm_num

private lemma dot2_val :
    dotChunks (compDrev_chunks A1 B1) (compC_chunks A0 B0) = 152 := by
  rw [compDrev_chunks_eq, compC_chunks_eq, dotChunks_split5]
  rw [dot2_0_0, dot2_0_1, dot2_0_2, dot2_0_3, dot2_0_4, dot2_1_0, dot2_1_1, dot2_1_2, dot2_1_3, dot2_1_4, dot2_2_0, dot2_2_1, dot2_2_2, dot2_2_3, dot2_2_4, dot2_3_0, dot2_3_1, dot2_3_2, dot2_3_3, dot2_3_4, dot2_4_0, dot2_4_1, dot2_4_2, dot2_4_3, dot2_4_4]
  norm_num

private lemma dotProduct_mulVec_transpose (u v : Idx5 → ℂ) (M : Matrix Idx5 Idx5 ℂ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma witness_ne : elemC * elemD ≠ elemD * elemC := by
  intro h
  have hphi := congrArg (fun t => toW5 (outer23 A1 B1) ⬝ᵥ (Φ t *ᵥ toW5 (outer23 A0 B0))) h
  simp only [map_mul, ← Matrix.mulVec_mulVec] at hphi
  rw [dotProduct_mulVec_transpose _ _ (Φ elemC), phi_elemC_transpose,
    ← toW5_compCrev_chunks, ← toW5_compD_chunks, dotProduct_chunks, dot1_val] at hphi
  rw [dotProduct_mulVec_transpose _ _ (Φ elemD), phi_elemD_transpose,
    ← toW5_compDrev_chunks, ← toW5_compC_chunks, dotProduct_chunks, dot2_val] at hphi
  norm_num at hphi

private lemma disproof_main : ¬ (∀ n : ℕ, invariants n = Algebra.adjoin ℂ (centers n)) := by
  intro h
  have h5 := h 5
  have hC : elemC ∈ Algebra.adjoin ℂ (centers 5) := h5 ▸ elemC_mem_invariants
  have hD : elemD ∈ Algebra.adjoin ℂ (centers 5) := h5 ▸ elemD_mem_invariants
  exact witness_ne (adjoin_centers_comm hC hD)

end OMA.P_mo_233260

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233260.main) :=
  OMA.P_mo_233260.disproof_main
