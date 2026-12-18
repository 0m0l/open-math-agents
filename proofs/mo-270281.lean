import OMAStatements.S_mo_270281
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

private lemma det_mul_eq_sum_fun {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).det = ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i : Fin k, B (f i) i := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      ∏ i : Fin k, (A * B) (σ i) i =
        ∑ f : Fin k → Fin n, ∏ i : Fin k, (A (σ i) (f i) * B (f i) i) := by
    intro σ
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun i j => A (σ i) j * B j i)
  simp_rw [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Matrix.det_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, smul_mul_assoc]
  rfl

private lemma cauchy_binet {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).det =
      ∑ I : {s : Finset (Fin n) // s.card = k},
        (A.submatrix id (I.1.orderEmbOfFin I.2)).det *
        (B.submatrix (I.1.orderEmbOfFin I.2) id).det := by
  classical
  rw [det_mul_eq_sum_fun]
  have hzero : ∀ f : Fin k → Fin n, ¬ Function.Injective f →
      (A.submatrix id f).det * ∏ i : Fin k, B (f i) i = 0 := by
    intro f hni
    have hex : ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
      by_contra hall
      push Not at hall
      exact hni fun i j hij => by_contra fun hne => hall i j hne hij
    obtain ⟨i, j, hij, hfeq⟩ := hex
    have hdet : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hij (fun r => by simp [Matrix.submatrix, hfeq])
    rw [hdet, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra hni
    exact hf (hzero f hni))]
  let φ : {s : Finset (Fin n) // s.card = k} × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
    fun p i => p.1.1.orderEmbOfFin p.1.2 (p.2 i)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨s₁, hs₁⟩, τ₁⟩ ⟨⟨s₂, hs₂⟩, τ₂⟩ hEq
    have himg : s₁ = s₂ := by
      have hset : Set.range (φ (⟨s₁, hs₁⟩, τ₁)) = Set.range (φ (⟨s₂, hs₂⟩, τ₂)) :=
        congrArg Set.range hEq
      have hr : ∀ (s : Finset (Fin n)) (hs : s.card = k) (τ : Equiv.Perm (Fin k)),
          Set.range (fun i => s.orderEmbOfFin hs (τ i)) = (s : Set (Fin n)) := by
        intro s hs τ
        change Set.range ((s.orderEmbOfFin hs) ∘ τ) = (s : Set (Fin n))
        rw [Set.range_comp, τ.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
      rw [hr s₁ hs₁ τ₁, hr s₂ hs₂ τ₂] at hset
      exact Finset.coe_inj.mp hset
    subst himg
    congr 1
    exact Equiv.ext fun i => (s₁.orderEmbOfFin hs₁).injective (congrFun hEq i)
  have hφ_mem : ∀ p, φ p ∈ Finset.univ.filter Function.Injective := by
    rintro ⟨⟨s, hs⟩, τ⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (s.orderEmbOfFin hs).injective.comp τ.injective⟩
  have hφ_surj : ∀ f ∈ Finset.univ.filter Function.Injective, ∃ p, φ p = f := by
    intro f hf
    have hfi : Function.Injective f := (Finset.mem_filter.mp hf).2
    let s : Finset (Fin n) := Finset.univ.image f
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ hfi, Finset.card_fin]
    have hbij : Function.Bijective
        (fun i : Fin k => (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : s)) := by
      constructor
      · intro i j hij
        exact hfi (congrArg Subtype.val hij)
      · rintro ⟨x, hx⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩
    let τ : Equiv.Perm (Fin k) :=
      (Equiv.ofBijective _ hbij).trans (s.orderIsoOfFin hs).toEquiv.symm
    refine ⟨(⟨s, hs⟩, τ), ?_⟩
    funext i
    change ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm ⟨f i, _⟩) : Fin n) = f i
    simp
  have hbij_sum :
      ∑ f ∈ Finset.univ.filter Function.Injective,
          (A.submatrix id f).det * ∏ i : Fin k, B (f i) i =
        ∑ p : {s : Finset (Fin n) // s.card = k} × Equiv.Perm (Fin k),
          (A.submatrix id (φ p)).det * ∏ i : Fin k, B (φ p i) i := by
    symm
    refine Finset.sum_nbij φ (fun p _ => hφ_mem p) (fun p _ q _ h => hφ_inj h)
      (fun f hf => ?_) (fun _ _ => rfl)
    obtain ⟨p, hp⟩ := hφ_surj f hf
    exact ⟨p, Finset.mem_univ p, hp⟩
  rw [hbij_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I _
  rw [Matrix.det_apply (B.submatrix (I.1.orderEmbOfFin I.2) id), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hperm : (A.submatrix id (fun i => I.1.orderEmbOfFin I.2 (τ i))).det =
      Equiv.Perm.sign τ • (A.submatrix id (I.1.orderEmbOfFin I.2)).det := by
    have hsub : A.submatrix id (fun i => I.1.orderEmbOfFin I.2 (τ i)) =
        (A.submatrix id (I.1.orderEmbOfFin I.2)).submatrix id τ := by
      ext r c; rfl
    rw [hsub, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
  change (A.submatrix id (fun i => I.1.orderEmbOfFin I.2 (τ i))).det *
      ∏ i : Fin k, B (I.1.orderEmbOfFin I.2 (τ i)) i =
    (A.submatrix id (I.1.orderEmbOfFin I.2)).det *
      (Equiv.Perm.sign τ • ∏ i : Fin k, B (I.1.orderEmbOfFin I.2 (τ i)) i)
  rw [hperm, smul_mul_assoc, mul_smul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_270281.main := by
  intro k m n A Z hA_nn ⟨I₀, hI₀⟩ hZ_pos J
  have hsub : (A * Z.transpose).submatrix id J = A * (Z.submatrix J id).transpose := by
    ext r c
    simp [Matrix.mul_apply, Matrix.submatrix, Matrix.transpose]
  rw [hsub, cauchy_binet]
  have hterm_nn : ∀ I ∈ (Finset.univ : Finset {s : Finset (Fin n) // s.card = k}),
      0 ≤ (A.submatrix id (I.1.orderEmbOfFin I.2)).det *
          ((Z.submatrix J id).transpose.submatrix (I.1.orderEmbOfFin I.2) id).det := by
    intro I _
    have hZeq : ((Z.submatrix J id).transpose.submatrix (I.1.orderEmbOfFin I.2) id).det =
        (Z.submatrix J (I.1.orderEmbOfFin I.2)).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [hZeq]
    exact mul_nonneg (hA_nn (I.1.orderEmbOfFin I.2))
      (le_of_lt (hZ_pos J (I.1.orderEmbOfFin I.2)))
  let s₀ : Finset (Fin n) := Finset.univ.image I₀
  have hs₀ : s₀.card = k := by
    rw [Finset.card_image_of_injective _ I₀.injective, Finset.card_fin]
  have hemb_eq : s₀.orderEmbOfFin hs₀ = I₀ :=
    DFunLike.ext _ _ fun i => congrFun (Finset.orderEmbOfFin_unique hs₀
      (fun j => Finset.mem_image_of_mem I₀ (Finset.mem_univ j)) I₀.strictMono).symm i
  apply Finset.sum_pos' hterm_nn
  refine ⟨⟨s₀, hs₀⟩, Finset.mem_univ _, ?_⟩
  have hZeq : ((Z.submatrix J id).transpose.submatrix (s₀.orderEmbOfFin hs₀) id).det =
      (Z.submatrix J I₀).det := by
    rw [hemb_eq, ← Matrix.det_transpose]
    rfl
  rw [hZeq, hemb_eq]
  exact mul_pos hI₀ (hZ_pos J I₀)
