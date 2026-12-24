import OMAStatements.S_mo_258179

namespace OMA.P_mo_258179

open Matrix OMA.S_mo_258179

/-! ### Section 1: Plücker Indices, Compound Matrices, and Cauchy-Binet -/

lemma pluckerIdx_strictMono {m n : ℕ} (I : PluckerIdx m n) : StrictMono I.1 :=
  fun _ _ h => I.2 _ _ h

lemma pluckerIdx_injective {m n : ℕ} (I : PluckerIdx m n) : Function.Injective I.1 :=
  (pluckerIdx_strictMono I).injective

lemma fin_natAdd_eq_iff {m n : ℕ} {b₁ b₂ : Fin n} :
    (Fin.natAdd m b₁ : Fin (m + n)) = Fin.natAdd m b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
  · rintro rfl; rfl

lemma castAdd_ne_natAdd {m n : ℕ} (a : Fin m) (b : Fin n) :
    (Fin.castAdd n a : Fin (m + n)) ≠ Fin.natAdd m b := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

lemma pluckerIdx_eq_of_image_eq {m n : ℕ} {I J : PluckerIdx m n}
    (h : Finset.univ.image I.1 = Finset.univ.image J.1) : I = J := by
  have hI : (Finset.univ.image I.1).card = m := by
    rw [Finset.card_image_of_injective _ (pluckerIdx_injective I), Finset.card_fin]
  have hJ : (Finset.univ.image J.1).card = m := by
    rw [Finset.card_image_of_injective _ (pluckerIdx_injective J), Finset.card_fin]
  have eI : OrderEmbedding.ofStrictMono I.1 (pluckerIdx_strictMono I) =
      (Finset.univ.image I.1).orderEmbOfFin hI := by
    apply Finset.orderEmbOfFin_unique'
    intro i; exact Finset.mem_image_of_mem I.1 (Finset.mem_univ i)
  have eJ : OrderEmbedding.ofStrictMono J.1 (pluckerIdx_strictMono J) =
      (Finset.univ.image J.1).orderEmbOfFin hJ := by
    apply Finset.orderEmbOfFin_unique'
    intro i; exact Finset.mem_image_of_mem J.1 (Finset.mem_univ i)
  apply Subtype.ext
  funext i
  have h1 : I.1 i = ((Finset.univ.image I.1).orderEmbOfFin hI) i := by rw [← eI]; rfl
  have h2 : J.1 i = ((Finset.univ.image J.1).orderEmbOfFin hJ) i := by rw [← eJ]; rfl
  rw [h1, h2]
  have hord : ∀ (s t : Finset (Fin (m + n))) (hs : s.card = m) (ht : t.card = m),
      s = t → s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
    rintro s _ hs ht rfl; rfl
  exact hord _ _ hI hJ h

lemma card_image_inj {m n : ℕ} {f : Fin m → Fin (m + n)} (hf : Function.Injective f) :
    (Finset.univ.image f).card = m := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_fin]

noncomputable def injEquivPluckerPerm (m n : ℕ) :
    { f : Fin m → Fin (m + n) // Function.Injective f } ≃
      PluckerIdx m n × Equiv.Perm (Fin m) where
  toFun := fun ⟨f, hf⟩ =>
    let s : Finset (Fin (m + n)) := Finset.univ.image f
    let e := s.orderIsoOfFin (card_image_inj hf)
    let K : PluckerIdx m n := ⟨fun i => (e i).1, fun _ _ h => e.strictMono h⟩
    let g : Fin m → Fin m := fun i => e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    have hg : Function.Injective g := by
      intro i j hij
      have h1 := congrArg (fun x => (e x).1) hij
      simp only [g, OrderIso.apply_symm_apply] at h1
      exact hf h1
    (K, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
  invFun := fun ⟨K, τ⟩ =>
    ⟨fun i => K.1 (τ i), (pluckerIdx_injective K).comp τ.injective⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext i
    dsimp
    exact congrArg Subtype.val
      (((Finset.univ.image f).orderIsoOfFin (card_image_inj hf)).apply_symm_apply
        ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
  right_inv := by
    rintro ⟨K, τ⟩
    have hcomp : Function.Injective (fun j : Fin m => K.1 (τ j)) :=
      (pluckerIdx_injective K).comp τ.injective
    have himg : Finset.univ.image (fun i => K.1 (τ i)) = Finset.univ.image K.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨τ i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨τ.symm i, by simp⟩
    let e := (Finset.univ.image (fun j : Fin m => K.1 (τ j))).orderIsoOfFin (card_image_inj hcomp)
    let K' : PluckerIdx m n := ⟨fun i => (e i).1, fun _ _ h => e.strictMono h⟩
    have hK : K' = K := by
      apply pluckerIdx_eq_of_image_eq
      rw [← himg]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, K']
      constructor
      · rintro ⟨i, rfl⟩
        rcases Finset.mem_image.mp (e i).2 with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        have hmem : K.1 (τ j) ∈ Finset.univ.image (fun l : Fin m => K.1 (τ l)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j)
        refine ⟨e.symm ⟨K.1 (τ j), hmem⟩, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨K.1 (τ j), hmem⟩)
    apply Prod.ext
    · exact hK
    · ext i
      dsimp only
      apply congrArg Fin.val
      apply pluckerIdx_injective K
      have h1 : ∀ x, K.1 x = K'.1 x := fun x => congrFun (congrArg Subtype.val hK.symm) x
      rw [h1]
      exact congrArg Subtype.val
        (e.apply_symm_apply ⟨K.1 (τ i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

lemma compoundMatrix_one {m n : ℕ} :
    compoundMatrix (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1 := by
  ext I J
  by_cases h : I = J
  · subst h
    simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply_eq]
    have hm : ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).submatrix I.1 I.1) = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, (pluckerIdx_injective I).eq_iff]
    rw [hm, Matrix.det_one]
  · simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply_ne h]
    have hne : Finset.univ.image I.1 ≠ Finset.univ.image J.1 :=
      fun heq => h (pluckerIdx_eq_of_image_eq heq)
    have hnot : ¬ Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
      intro hsub
      apply hne
      apply Finset.eq_of_subset_of_card_le hsub
      rw [card_image_inj (pluckerIdx_injective I), card_image_inj (pluckerIdx_injective J)]
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hxI, hxJ⟩
    rcases Finset.mem_image.mp hxI with ⟨i₀, _, rfl⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i₀
    intro j
    have hij : I.1 i₀ ≠ J.1 j := fun heq =>
      hxJ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    simp [Matrix.submatrix_apply, hij]

lemma compoundMatrix_transpose {m n : ℕ} (A : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    compoundMatrix Aᵀ = (compoundMatrix A)ᵀ := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.transpose_apply]
  rw [← Matrix.det_transpose (A.submatrix J.1 I.1)]
  rfl

/-- Cauchy-Binet formula for `m`-th compound matrices. -/
lemma compoundMatrix_mul {m n : ℕ} (A B : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    compoundMatrix (A * B) = compoundMatrix A * compoundMatrix B := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.mul_apply]
  have h1 : Matrix.det ((A * B).submatrix I.1 J.1) =
      ∑ f : Fin m → Fin (m + n),
        Matrix.det (A.submatrix I.1 f) * ∏ j : Fin m, B (f j) (J.1 j) := by
    rw [Matrix.det_apply']
    calc
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin m, ((A * B).submatrix I.1 J.1) (σ j) j
          = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
              ∑ f : Fin m → Fin (m + n), ∏ j : Fin m, (A (I.1 (σ j)) (f j) * B (f j) (J.1 j)) := by
            congr 1; ext σ
            simp only [Matrix.submatrix_apply, Matrix.mul_apply]
            rw [Fintype.prod_sum]
      _ = ∑ f : Fin m → Fin (m + n),
            (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
              ∏ j : Fin m, A (I.1 (σ j)) (f j)) * ∏ j : Fin m, B (f j) (J.1 j) := by
            simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
            rw [Finset.sum_comm]
            congr 1; ext f
            rw [Finset.sum_mul]
            congr 1; ext σ; ring
      _ = ∑ f : Fin m → Fin (m + n),
            Matrix.det (A.submatrix I.1 f) * ∏ j : Fin m, B (f j) (J.1 j) := by
            congr 1; ext f; rw [Matrix.det_apply']; rfl
  rw [h1]
  have h2 : ∑ f : Fin m → Fin (m + n),
        Matrix.det (A.submatrix I.1 f) * ∏ j : Fin m, B (f j) (J.1 j) =
      ∑ f : { f : Fin m → Fin (m + n) // Function.Injective f },
        Matrix.det (A.submatrix I.1 f.1) * ∏ j : Fin m, B (f.1 j) (J.1 j) := by
    classical
    have hsub := Fintype.sum_subtype_add_sum_subtype
      (fun f : Fin m → Fin (m + n) => Function.Injective f)
      (fun f => Matrix.det (A.submatrix I.1 f) * ∏ j : Fin m, B (f j) (J.1 j))
    have hzero : ∑ f : { f : Fin m → Fin (m + n) // ¬ Function.Injective f },
        Matrix.det (A.submatrix I.1 f.1) * ∏ j : Fin m, B (f.1 j) (J.1 j) = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      have hnot := f.2
      simp only [Function.Injective, not_forall] at hnot
      rcases hnot with ⟨j₁, j₂, hfeq, hjne⟩
      have hdet : Matrix.det (A.submatrix I.1 f.1) = 0 := by
        apply Matrix.det_zero_of_column_eq hjne
        intro i; simp [Matrix.submatrix_apply, hfeq]
      rw [hdet, zero_mul]
    rw [← hsub, hzero, add_zero]
  rw [h2]
  rw [Fintype.sum_equiv (injEquivPluckerPerm m n) _
    (fun p : PluckerIdx m n × Equiv.Perm (Fin m) =>
      Matrix.det (A.submatrix I.1 (fun j => p.1.1 (p.2 j))) *
        ∏ j : Fin m, B (p.1.1 (p.2 j)) (J.1 j))]
  · rw [Fintype.sum_prod_type]
    congr 1; ext K
    have hperm : ∀ τ : Equiv.Perm (Fin m),
        Matrix.det (A.submatrix I.1 (fun j => K.1 (τ j))) =
          (Equiv.Perm.sign τ : ℝ) * Matrix.det (A.submatrix I.1 K.1) := by
      intro τ
      rw [← Matrix.det_transpose (A.submatrix I.1 (fun j => K.1 (τ j)))]
      rw [← Matrix.det_transpose (A.submatrix I.1 K.1)]
      have hsub : (A.submatrix I.1 (fun j => K.1 (τ j)))ᵀ =
          ((A.submatrix I.1 K.1)ᵀ).submatrix τ id := by
        ext j i; rfl
      rw [hsub, Matrix.det_permute]
    simp_rw [hperm]
    rw [Matrix.det_apply' (B.submatrix K.1 J.1)]
    rw [Finset.mul_sum]
    congr 1; ext τ
    simp only [Matrix.submatrix_apply]
    ring
  · intro f
    have hinv := (injEquivPluckerPerm m n).left_inv f
    have hfun : (fun i => ((injEquivPluckerPerm m n f).1.1 ((injEquivPluckerPerm m n f).2 i))) =
        f.1 := congrArg Subtype.val hinv
    have hpt : ∀ j, (injEquivPluckerPerm m n f).1.1 ((injEquivPluckerPerm m n f).2 j) = f.1 j :=
      congrFun hfun
    simp only [hpt]

lemma so_mem_orthogonal {N : ℕ} (g : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    g.1ᵀ * g.1 = 1 ∧ g.1 * g.1ᵀ = 1 :=
  ⟨g.2.1.1, g.2.1.2⟩

lemma compoundMatrix_so_mul_self {m n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) :
    (compoundMatrix g.1)ᵀ * compoundMatrix g.1 = 1 := by
  rw [← compoundMatrix_transpose, ← compoundMatrix_mul, (so_mem_orthogonal g).1, compoundMatrix_one]

lemma compoundMatrix_so_self_mul {m n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) :
    compoundMatrix g.1 * (compoundMatrix g.1)ᵀ = 1 := by
  rw [← compoundMatrix_transpose, ← compoundMatrix_mul, (so_mem_orthogonal g).2, compoundMatrix_one]

lemma soAct_one {m n : ℕ} (p : PluckerSpace m n) : soAct 1 p = p := by
  simp [soAct, compoundMatrix_one]

lemma soAct_mul {m n : ℕ} (g h : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : soAct (g * h) p = soAct g (soAct h p) := by
  simp [soAct, compoundMatrix_mul, Matrix.mulVec_mulVec]

lemma soAct_inv_self {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : soAct g⁻¹ (soAct g p) = p := by
  rw [← soAct_mul, inv_mul_cancel, soAct_one]

lemma soAct_self_inv {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : soAct g (soAct g⁻¹ p) = p := by
  rw [← soAct_mul, mul_inv_cancel, soAct_one]

lemma soAct_add {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p q : PluckerSpace m n) : soAct g (p + q) = soAct g p + soAct g q :=
  Matrix.mulVec_add _ _ _

lemma soAct_smul {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (c : ℝ) (p : PluckerSpace m n) : soAct g (c • p) = c • soAct g p :=
  Matrix.mulVec_smul _ _ _

lemma soAct_neg {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : soAct g (-p) = -soAct g p :=
  Matrix.mulVec_neg _ _

lemma soAct_dotProduct {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p q : PluckerSpace m n) : soAct g p ⬝ᵥ soAct g q = p ⬝ᵥ q := by
  unfold soAct
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    compoundMatrix_so_mul_self, Matrix.vecMul_one]

lemma pluckerNormSq_eq_dotProduct {m n : ℕ} (p : PluckerSpace m n) :
    pluckerNormSq p = p ⬝ᵥ p := by
  simp [pluckerNormSq, dotProduct, sq]

lemma pluckerNormSq_nonneg {m n : ℕ} (p : PluckerSpace m n) : 0 ≤ pluckerNormSq p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pluckerNormSq_smul {m n : ℕ} (t : ℝ) (p : PluckerSpace m n) :
    pluckerNormSq (t • p) = t ^ 2 * pluckerNormSq p := by
  simp only [pluckerNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma pluckerNorm_smul {m n : ℕ} {t : ℝ} (ht : 0 ≤ t) (p : PluckerSpace m n) :
    pluckerNorm (t • p) = t * pluckerNorm p := by
  rw [pluckerNorm, pluckerNormSq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, pluckerNorm]

lemma pluckerNormSq_soAct {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : pluckerNormSq (soAct g p) = pluckerNormSq p := by
  rw [pluckerNormSq_eq_dotProduct, soAct_dotProduct, ← pluckerNormSq_eq_dotProduct]

lemma pluckerNorm_soAct {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : pluckerNorm (soAct g p) = pluckerNorm p := by
  simp [pluckerNorm, pluckerNormSq_soAct]

lemma pluckerNormSq_basePoint {m n : ℕ} : pluckerNormSq (basePoint m n) = 1 := by
  simp [pluckerNormSq, basePoint, Pi.single_apply]

lemma pluckerNormSq_eq_one_of_mem {m n : ℕ} {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : pluckerNormSq p = 1 := by
  rcases hp with ⟨g, rfl⟩
  rw [pluckerNormSq_soAct, pluckerNormSq_basePoint]

lemma pluckerNorm_eq_one_of_mem {m n : ℕ} {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : pluckerNorm p = 1 := by
  simp [pluckerNorm, pluckerNormSq_eq_one_of_mem hp]

lemma pluckerNorm_pos_of_mem_cone {m n : ℕ} {q : PluckerSpace m n}
    (hq : q ∈ PluckerCone m n) : 0 < pluckerNorm q := by
  rcases hq with ⟨t, ht, p, hp, rfl⟩
  rw [pluckerNorm_smul ht.le, pluckerNorm_eq_one_of_mem hp, mul_one]
  exact ht

lemma pluckerNormSq_pos_of_mem_cone {m n : ℕ} {q : PluckerSpace m n}
    (hq : q ∈ PluckerCone m n) : 0 < pluckerNormSq q := by
  rcases hq with ⟨t, ht, p, hp, rfl⟩
  rw [pluckerNormSq_smul, pluckerNormSq_eq_one_of_mem hp, mul_one]
  positivity

lemma basePoint_mem_grassmannian (m n : ℕ) :
    basePoint m n ∈ OrientedGrassmannian m n :=
  ⟨1, soAct_one _⟩

lemma soAct_mem_grassmannian {m n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : soAct g p ∈ OrientedGrassmannian m n := by
  rcases hp with ⟨h, rfl⟩
  exact ⟨g * h, soAct_mul g h _⟩

lemma mem_cone_of_mem_grassmannian {m n : ℕ} {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : p ∈ PluckerCone m n :=
  ⟨1, one_pos, p, hp, (one_smul ℝ p).symm⟩

/-- Diagonal flip matrix `diag(-1, 1, ..., 1; -1, 1, ..., 1) ∈ SO(m + n)`. -/
def flipMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.diagonal fun i =>
    if i = Fin.castAdd n ⟨0, hm⟩ ∨ i = Fin.natAdd m ⟨0, hn⟩ then -1 else 1

lemma flipMatrix_mem_so {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    flipMatrix hm hn ∈ Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := by
  have hne := castAdd_ne_natAdd (⟨0, hm⟩ : Fin m) (⟨0, hn⟩ : Fin n)
  have htr : (flipMatrix hm hn)ᵀ = flipMatrix hm hn := Matrix.diagonal_transpose _
  have hsq : flipMatrix hm hn * flipMatrix hm hn = 1 := by
    ext i j
    simp only [flipMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (flipMatrix hm hn)ᴴ * flipMatrix hm hn = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, htr, hsq]
  · change flipMatrix hm hn * (flipMatrix hm hn)ᴴ = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, htr, hsq]
  · change Matrix.det (flipMatrix hm hn) = 1
    rw [flipMatrix, Matrix.det_diagonal]
    have hprod : ∏ i : Fin (m + n),
        (if i = Fin.castAdd n ⟨0, hm⟩ ∨ i = Fin.natAdd m ⟨0, hn⟩ then (-1 : ℝ) else 1) =
        ∏ i ∈ ({Fin.castAdd n ⟨0, hm⟩, Fin.natAdd m ⟨0, hn⟩} : Finset (Fin (m + n))), (-1 : ℝ) := by
      rw [← Finset.prod_subset (Finset.subset_univ _)]
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [if_pos hi]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [if_neg (not_or.mpr hi)]
    rw [hprod, Finset.prod_pair hne]
    norm_num

def flipSO {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ :=
  ⟨flipMatrix hm hn, flipMatrix_mem_so hm hn⟩

lemma soAct_flipSO_basePoint {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    soAct (flipSO hm hn) (basePoint m n) = -basePoint m n := by
  ext I
  have hlhs : soAct (flipSO hm hn) (basePoint m n) I =
      Matrix.det ((flipMatrix hm hn).submatrix I.1 (stdIdx m n).1) := by
    simp [soAct, basePoint, Matrix.mulVec, dotProduct, Pi.single_apply, compoundMatrix, flipSO]
  rw [hlhs]
  simp only [Pi.neg_apply, basePoint]
  by_cases hI : I = stdIdx m n
  · subst hI
    rw [Pi.single_eq_same]
    have hdiag : (flipMatrix hm hn).submatrix (stdIdx m n).1 (stdIdx m n).1 =
        Matrix.diagonal (fun i : Fin m => if i = ⟨0, hm⟩ then (-1 : ℝ) else 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, flipMatrix, Matrix.diagonal_apply, stdIdx]
      by_cases hij : i = j
      · subst hij
        have hlt := castAdd_ne_natAdd i (⟨0, hn⟩ : Fin n)
        simp only [↓reduceIte, hlt, or_false]
        by_cases hi0 : i = ⟨0, hm⟩
        · subst hi0; simp
        · have hne0 : Fin.castAdd n i ≠ Fin.castAdd n ⟨0, hm⟩ := fun h => hi0 (Fin.castAdd_inj.mp h)
          rw [if_neg hne0, if_neg hi0]
      · have hne' : Fin.castAdd n i ≠ Fin.castAdd n j := fun h => hij (Fin.castAdd_inj.mp h)
        simp [hij, hne']
    rw [hdiag, Matrix.det_diagonal]
    rw [Finset.prod_eq_single ⟨0, hm⟩]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne hI, neg_zero]
    have hne : Finset.univ.image I.1 ≠ Finset.univ.image (stdIdx m n).1 :=
      fun heq => hI (pluckerIdx_eq_of_image_eq heq)
    have hnot : ¬ Finset.univ.image I.1 ⊆ Finset.univ.image (stdIdx m n).1 := by
      intro hsub
      apply hne
      apply Finset.eq_of_subset_of_card_le hsub
      rw [card_image_inj (pluckerIdx_injective I),
        card_image_inj (pluckerIdx_injective (stdIdx m n))]
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hxI, hx0⟩
    rcases Finset.mem_image.mp hxI with ⟨i₀, _, rfl⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i₀
    intro j
    have hij : I.1 i₀ ≠ (stdIdx m n).1 j := fun heq =>
      hx0 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    simp [Matrix.submatrix_apply, flipMatrix, hij]

lemma neg_mem_grassmannian {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : -p ∈ OrientedGrassmannian m n := by
  rcases hp with ⟨g, rfl⟩
  refine ⟨g * flipSO hm hn, ?_⟩
  rw [soAct_mul, soAct_flipSO_basePoint, soAct_neg]

/-! ### Section 2: Geometric Tangent Spaces and Radial Projection Derivative -/

def isTangentIdx {m n : ℕ} (I : PluckerIdx m n) : Prop :=
  (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card = 1

instance {m n : ℕ} : DecidablePred (isTangentIdx (m := m) (n := n)) :=
  fun _ => inferInstanceAs (Decidable (_ = 1))

def baseTangentSet (m n : ℕ) : Set (PluckerSpace m n) :=
  { v | ∀ I : PluckerIdx m n, ¬ isTangentIdx I → v I = 0 }

/-- Givens rotation in the `(a, m + b)` plane of `ℝ^(m + n)`. -/
noncomputable def givensMat {m n : ℕ} (a : Fin m) (b : Fin n) (θ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.of fun i j =>
    let ia := Fin.castAdd n a
    let ib := Fin.natAdd m b
    if i = ia ∧ j = ia then Real.cos θ
    else if i = ib ∧ j = ib then Real.cos θ
    else if i = ib ∧ j = ia then Real.sin θ
    else if i = ia ∧ j = ib then -Real.sin θ
    else if i = j then 1
    else 0

lemma givensMat_zero {m n : ℕ} (a : Fin m) (b : Fin n) :
    givensMat a b 0 = 1 := by
  ext i j
  have hne := castAdd_ne_natAdd a b
  simp only [givensMat, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  by_cases hi1 : i = Fin.castAdd n a <;> by_cases hj1 : j = Fin.castAdd n a <;>
    by_cases hi2 : i = Fin.natAdd m b <;> by_cases hj2 : j = Fin.natAdd m b <;>
    simp_all

lemma givensMat_mul_transpose {m n : ℕ} (a : Fin m) (b : Fin n) (θ : ℝ) :
    givensMat a b θ * (givensMat a b θ)ᵀ = 1 := by
  have hne := castAdd_ne_natAdd a b
  set ia : Fin (m + n) := Fin.castAdd n a
  set ib : Fin (m + n) := Fin.natAdd m b
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hi1 : i = ia
  · subst hi1
    have hsum : ∑ k : Fin (m + n), givensMat a b θ ia k * givensMat a b θ j k =
        givensMat a b θ ia ia * givensMat a b θ j ia +
        givensMat a b θ ia ib * givensMat a b θ j ib := by
      rw [← Finset.sum_subset (Finset.subset_univ ({ia, ib} : Finset (Fin (m + n))))]
      · rw [Finset.sum_pair hne]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hka : k ≠ ia := hk.1
        have hkb : k ≠ ib := hk.2
        simp [givensMat, ia, ib, hne, hka, hkb, hka.symm]
    rw [hsum]
    by_cases hj1 : j = ia
    · subst hj1
      simp only [givensMat, Matrix.of_apply, ia, ib, hne, hne.symm, and_self, and_false,
        false_and, ↓reduceIte]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    · by_cases hj2 : j = ib
      · subst hj2
        simp only [givensMat, Matrix.of_apply, ia, ib, hne, hne.symm, and_self, and_false,
          false_and, ↓reduceIte]
        ring
      · simp [givensMat, ia, ib, hne, hj1, hj2, Ne.symm hj1]
  · by_cases hi2 : i = ib
    · subst hi2
      have hsum : ∑ k : Fin (m + n), givensMat a b θ ib k * givensMat a b θ j k =
          givensMat a b θ ib ia * givensMat a b θ j ia +
          givensMat a b θ ib ib * givensMat a b θ j ib := by
        rw [← Finset.sum_subset (Finset.subset_univ ({ia, ib} : Finset (Fin (m + n))))]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hka : k ≠ ia := hk.1
          have hkb : k ≠ ib := hk.2
          simp [givensMat, ia, ib, hne.symm, hka, hkb, hkb.symm]
      rw [hsum]
      by_cases hj1 : j = ia
      · subst hj1
        simp only [givensMat, Matrix.of_apply, ia, ib, hne, hne.symm, and_self, and_false,
          false_and, ↓reduceIte]
        ring
      · by_cases hj2 : j = ib
        · subst hj2
          simp only [givensMat, Matrix.of_apply, ia, ib, hne, hne.symm, and_self, and_false,
            false_and, ↓reduceIte]
          nlinarith [Real.cos_sq_add_sin_sq θ]
        · simp [givensMat, ia, ib, hne, hj1, hj2, Ne.symm hj2]
    · have hsum : ∑ k : Fin (m + n), givensMat a b θ i k * givensMat a b θ j k =
          givensMat a b θ i i * givensMat a b θ j i := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          simp [givensMat, ia, ib, hi1, hi2, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have h1 : givensMat a b θ i i = 1 := by simp [givensMat, ia, ib, hi1, hi2]
      rw [h1, one_mul]
      by_cases hij : i = j
      · subst hij; simp [givensMat, ia, ib, hi1, hi2]
      · simp [givensMat, ia, ib, hi1, hi2, hij, Ne.symm hij]

lemma givensMat_transpose_eq {m n : ℕ} (a : Fin m) (b : Fin n) (θ : ℝ) :
    (givensMat a b θ)ᵀ = givensMat a b (-θ) := by
  have hne := castAdd_ne_natAdd a b
  ext i j
  simp only [Matrix.transpose_apply, givensMat, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
    neg_neg]
  by_cases hi1 : i = Fin.castAdd n a <;> by_cases hj1 : j = Fin.castAdd n a <;>
    by_cases hi2 : i = Fin.natAdd m b <;> by_cases hj2 : j = Fin.natAdd m b <;>
    simp_all [eq_comm]

lemma givensMat_mem_so {m n : ℕ} (a : Fin m) (b : Fin n) (θ : ℝ) :
    givensMat a b θ ∈ Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := by
  have horth1 : ∀ t, givensMat a b t * (givensMat a b t)ᵀ = 1 := givensMat_mul_transpose a b
  have horth2 : ∀ t, (givensMat a b t)ᵀ * givensMat a b t = 1 := by
    intro t
    have h := givensMat_mul_transpose a b (-t)
    rw [givensMat_transpose_eq, neg_neg] at h
    rw [givensMat_transpose_eq]
    exact h
  have hdet_sq : ∀ t, (Matrix.det (givensMat a b t)) ^ 2 = 1 := by
    intro t
    have := congrArg Matrix.det (horth1 t)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  have hcont : Continuous (fun t => Matrix.det (givensMat a b t)) := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [givensMat, Matrix.of_apply]
    split_ifs <;> fun_prop
  have hdet_one : Matrix.det (givensMat a b θ) = 1 := by
    have hval : ∀ t, Matrix.det (givensMat a b t) = 1 ∨ Matrix.det (givensMat a b t) = -1 :=
      fun t => sq_eq_one_iff.mp (hdet_sq t)
    by_contra hne
    have hneg : Matrix.det (givensMat a b θ) = -1 := (hval θ).resolve_left hne
    have hzero : Matrix.det (givensMat a b 0) = 1 := by rw [givensMat_zero, Matrix.det_one]
    have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hreach : ∃ c, Matrix.det (givensMat a b c) = 0 := by
      rcases le_total 0 θ with h0θ | hθ0
      · have := intermediate_value_Icc' h0θ hcont.continuousOn (by rw [hneg, hzero]; exact hmem)
        rcases this with ⟨c, _, hc⟩; exact ⟨c, hc⟩
      · have := intermediate_value_Icc hθ0 hcont.continuousOn (by rw [hneg, hzero]; exact hmem)
        rcases this with ⟨c, _, hc⟩; exact ⟨c, hc⟩
    rcases hreach with ⟨c, hc⟩
    have := hdet_sq c
    rw [hc] at this
    norm_num at this
  exact ⟨⟨horth2 θ, horth1 θ⟩, hdet_one⟩

def givensDeriv {m n : ℕ} (a : Fin m) (b : Fin n) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.of fun i j =>
    let ia := Fin.castAdd n a
    let ib := Fin.natAdd m b
    if i = ib ∧ j = ia then 1
    else if i = ia ∧ j = ib then -1
    else 0

lemma hasDerivAt_givensMat_entry {m n : ℕ} (a : Fin m) (b : Fin n)
    (i j : Fin (m + n)) :
    HasDerivAt (fun t => givensMat a b t i j) (givensDeriv a b i j) 0 := by
  have hne := castAdd_ne_natAdd a b
  unfold givensMat givensDeriv
  dsimp only [Matrix.of_apply]
  by_cases h1 : i = Fin.castAdd n a ∧ j = Fin.castAdd n a
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, hne, and_false, false_and, ↓reduceIte]
    simpa using Real.hasDerivAt_cos 0
  · by_cases h2 : i = Fin.natAdd m b ∧ j = Fin.natAdd m b
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [and_self, hne.symm, and_false, false_and, ↓reduceIte]
      simpa using Real.hasDerivAt_cos 0
    · by_cases h3 : i = Fin.natAdd m b ∧ j = Fin.castAdd n a
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [and_self, hne, hne.symm, and_false, false_and, ↓reduceIte]
        simpa using Real.hasDerivAt_sin 0
      · by_cases h4 : i = Fin.castAdd n a ∧ j = Fin.natAdd m b
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [and_self, hne, hne.symm, and_false, false_and, ↓reduceIte]
          simpa using (Real.hasDerivAt_sin 0).fun_neg
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact hasDerivAt_const (0 : ℝ) _

lemma hasDerivAt_list_prod_mat_entry {N : ℕ} {α : Type*}
    (f : α → ℝ → Matrix (Fin N) (Fin N) ℝ) (D : α → Matrix (Fin N) (Fin N) ℝ)
    (hf0 : ∀ x, f x 0 = 1) (hfd : ∀ x i j, HasDerivAt (fun t => f x t i j) (D x i j) 0) :
    ∀ l : List α,
      (l.map (fun x => f x 0)).prod = 1 ∧
      ∀ i j : Fin N,
        HasDerivAt (fun t => (l.map (fun x => f x t)).prod i j) ((l.map D).sum i j) 0 := by
  intro l
  induction l with
  | nil =>
    refine ⟨rfl, fun i j => ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j)
  | cons x xs ih =>
    refine ⟨by simp [hf0 x, ih.1], fun i j => ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Matrix.mul_apply, Matrix.add_apply]
    have hsum : HasDerivAt
        (fun t => ∑ k : Fin N, f x t i k * (xs.map (fun y => f y t)).prod k j)
        (∑ k : Fin N, (D x i k * (xs.map (fun y => f y 0)).prod k j +
          f x 0 i k * (xs.map D).sum k j)) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      exact (hfd x i k).mul (ih.2 k j)
    convert hsum using 1
    rw [hf0 x, ih.1]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Index obtained by replacing `a : Fin m` in `stdIdx m n` with `Fin.natAdd m b`. -/
def tangentIdx {m n : ℕ} (a : Fin m) (b : Fin n) : PluckerIdx m n :=
  ⟨fun i : Fin m =>
      if h : i.val < a.val then Fin.castAdd n i
      else if h2 : i.val + 1 < m then Fin.castAdd n ⟨i.val + 1, h2⟩
      else Fin.natAdd m b,
    by
      intro i j hij
      have hlt : i.val < j.val := hij
      dsimp only
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact hlt
      · change i.val < j.val + 1; omega
      · change i.val < m + b.val; omega
      · omega
      · change i.val + 1 < j.val + 1; omega
      · change i.val + 1 < m + b.val; omega
      · omega
      · omega
      · omega⟩

lemma tangentIdx_last {m n : ℕ} (hm : 1 ≤ m) (a : Fin m) (b : Fin n) :
    (tangentIdx a b).1 ⟨m - 1, by omega⟩ = Fin.natAdd m b := by
  have h1 : ¬ (m - 1 < a.val) := by have := a.isLt; omega
  have h2 : ¬ (m - 1 + 1 < m) := by omega
  change (if _ : m - 1 < a.val then _ else if _ : m - 1 + 1 < m then _ else Fin.natAdd m b) = _
  rw [dif_neg h1, dif_neg h2]

lemma tangentIdx_lt_m_of_ne_last {m n : ℕ} (a : Fin m) (b : Fin n) {i : Fin m}
    (hi : i.val + 1 < m) : ((tangentIdx a b).1 i).val < m := by
  simp only [tangentIdx]
  split_ifs with h1
  · simp [i.isLt]
  · simp [hi]

lemma isTangentIdx_tangentIdx {m n : ℕ} (hm : 1 ≤ m) (a : Fin m) (b : Fin n) :
    isTangentIdx (tangentIdx a b) := by
  unfold isTangentIdx
  have hset : (Finset.univ.filter fun i : Fin m => m ≤ ((tangentIdx a b).1 i).val) =
      {⟨m - 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have hlt : i.val + 1 < m := by
        have := i.isLt
        have : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
        omega
      have := tangentIdx_lt_m_of_ne_last a b hlt
      omega
    · rintro rfl
      rw [tangentIdx_last hm]
      simp
  rw [hset, Finset.card_singleton]

lemma eq_tangentIdx_of_isTangentIdx {m n : ℕ} {I : PluckerIdx m n} (hI : isTangentIdx I) :
    ∃ (a : Fin m) (b : Fin n), I = tangentIdx a b := by
  have hm : 1 ≤ m := by
    rcases Finset.card_eq_one.mp hI with ⟨i₀, _⟩
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
  have hlast : m ≤ (I.1 ⟨m - 1, by omega⟩).val := by
    rcases Finset.card_eq_one.mp hI with ⟨i₀, hi₀⟩
    have hi₀_mem : m ≤ (I.1 i₀).val := by
      have : i₀ ∈ Finset.univ.filter (fun i : Fin m => m ≤ (I.1 i).val) := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp this).2
    by_cases heq : i₀ = ⟨m - 1, by omega⟩
    · rwa [← heq]
    · have hlt : i₀ < ⟨m - 1, by omega⟩ := by
        change i₀.val < m - 1
        have := i₀.isLt
        have : i₀.val ≠ m - 1 := fun h => heq (Fin.ext h)
        omega
      have := pluckerIdx_strictMono I hlt
      change (I.1 i₀).val < (I.1 ⟨m - 1, by omega⟩).val at this
      omega
  have hlt_other : ∀ i : Fin m, i.val + 1 < m → (I.1 i).val < m := by
    intro i hi
    by_contra hge
    push Not at hge
    have hmem1 : i ∈ Finset.univ.filter (fun j : Fin m => m ≤ (I.1 j).val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hmem2 : (⟨m - 1, by omega⟩ : Fin m) ∈
        Finset.univ.filter (fun j : Fin m => m ≤ (I.1 j).val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
    have hne : i ≠ ⟨m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rcases Finset.card_eq_one.mp hI with ⟨x, hx⟩
    rw [hx, Finset.mem_singleton] at hmem1 hmem2
    exact hne (hmem1.trans hmem2.symm)
  let b : Fin n := ⟨(I.1 ⟨m - 1, by omega⟩).val - m, by
    have := (I.1 ⟨m - 1, by omega⟩).isLt; omega⟩
  let sSmall : Finset (Fin m) := (Finset.univ.filter fun i : Fin m => i.val + 1 < m).attach.image
    (fun x => ⟨(I.1 x.1).val, hlt_other x.1 (by
      have hx := x.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx)⟩)
  have hcard_sSmall : sSmall.card = m - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach]
      have : (Finset.univ.filter fun i : Fin m => i.val + 1 < m) =
          Finset.univ.erase ⟨m - 1, by omega⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro h; exact ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, trivial⟩
        · rintro ⟨h, _⟩; have := i.isLt; have : i.val ≠ m - 1 := fun he => h (Fin.ext he); omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    · intro x y hxy
      apply Subtype.ext
      apply pluckerIdx_injective I
      exact Fin.ext (by simpa using congrArg Fin.val hxy)
  have hcard_compl : (Finset.univ \ sSmall).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_sSmall]
    omega
  rcases Finset.card_eq_one.mp hcard_compl with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  apply pluckerIdx_eq_of_image_eq
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val + 1 < m
    · have hlt : (I.1 i).val < m := hlt_other i hi
      let y : Fin m := ⟨(I.1 i).val, hlt⟩
      have hy_mem : y ∈ sSmall :=
        Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      have hy_ne : y ≠ a := by
        intro hya
        have : a ∈ Finset.univ \ sSmall := by rw [ha]; exact Finset.mem_singleton_self a
        rw [Finset.mem_sdiff] at this
        exact this.2 (hya ▸ hy_mem)
      by_cases hlt_a : y.val < a.val
      · refine ⟨y, ?_⟩
        simp only [tangentIdx, hlt_a, ↓reduceDIte]
        exact Fin.ext rfl
      · have hgt : a.val < y.val := by
          have : y.val ≠ a.val := fun h => hy_ne (Fin.ext h); omega
        refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
        have h1 : ¬ (y.val - 1 < a.val) := by omega
        have h2 : y.val - 1 + 1 < m := by omega
        simp only [tangentIdx, h1, h2, ↓reduceDIte]
        apply Fin.ext
        change y.val - 1 + 1 = (I.1 i).val
        have hy : y.val = (I.1 i).val := rfl
        omega
    · have hieq : i = ⟨m - 1, by omega⟩ := by apply Fin.ext; dsimp only; have := i.isLt; omega
      rw [hieq]
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [tangentIdx_last hm]
      apply Fin.ext; simp [b]; omega
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val + 1 < m
    · have hlt : ((tangentIdx a b).1 j).val < m := tangentIdx_lt_m_of_ne_last a b hj
      let y : Fin m := ⟨((tangentIdx a b).1 j).val, hlt⟩
      have hy_ne : y ≠ a := by
        intro hya
        have hval := congrArg Fin.val hya
        dsimp [y, tangentIdx] at hval
        split_ifs at hval with h1
        · simp at hval; omega
        · simp at hval; omega
      have hy_mem : y ∈ sSmall := by
        by_contra hnot
        have : y ∈ Finset.univ \ sSmall := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [ha, Finset.mem_singleton] at this
        exact hy_ne this
      rcases Finset.mem_image.mp hy_mem with ⟨⟨i, _⟩, _, hi⟩
      refine ⟨i, ?_⟩
      exact Fin.ext (by simpa [y] using congrArg Fin.val hi)
    · have hjeq : j = ⟨m - 1, by omega⟩ := by apply Fin.ext; dsimp only; have := j.isLt; omega
      rw [hjeq, tangentIdx_last hm]
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      apply Fin.ext; simp [b]; omega

lemma tangentIdx_injective {m n : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun p : Fin m × Fin n => tangentIdx p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  have hb : b₁ = b₂ := by
    have hlast := congrFun (congrArg Subtype.val heq) ⟨m - 1, by omega⟩
    rw [tangentIdx_last hm, tangentIdx_last hm] at hlast
    exact fin_natAdd_eq_iff.mp hlast
  subst hb
  have ha : a₁ = a₂ := by
    by_contra hne
    have hnot : ∀ a : Fin m, Fin.castAdd n a ∉ Set.range (tangentIdx a b₁).1 := by
      intro a ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      dsimp [tangentIdx] at hv
      split_ifs at hv with h1 h2
      · simp at hv; omega
      · simp at hv; omega
      · simp at hv; omega
    have hmem : Fin.castAdd n a₁ ∈ Set.range (tangentIdx a₂ b₁).1 := by
      by_cases hlt : a₁.val < a₂.val
      · refine ⟨a₁, ?_⟩
        change (if _ : a₁.val < a₂.val then Fin.castAdd n a₁ else _) = _
        rw [dif_pos hlt]
      · have hgt : a₂.val < a₁.val := by
          have : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h); omega
        refine ⟨⟨a₁.val - 1, by have := a₁.isLt; omega⟩, ?_⟩
        have h1 : ¬ (a₁.val - 1 < a₂.val) := by omega
        have h2 : a₁.val - 1 + 1 < m := by have := a₁.isLt; omega
        simp only [tangentIdx, h1, h2, ↓reduceDIte]
        apply Fin.ext; simp; omega
    have heq' : tangentIdx a₁ b₁ = tangentIdx a₂ b₁ := heq
    rw [← heq'] at hmem
    exact hnot a₁ hmem
  exact Prod.ext ha rfl

/-- Canonical permutation moving `a` to `m - 1` and shifting `(a+1)..(m-1)` down by 1. -/
noncomputable def shiftToLastPerm {m : ℕ} (hm : 1 ≤ m) (a : Fin m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun j : Fin m =>
      if j.val < a.val then j
      else if j.val = a.val then ⟨m - 1, by omega⟩
      else ⟨j.val - 1, by omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro j₁ j₂ heq
      dsimp at heq
      split_ifs at heq with h1 h2 h3 h4 h5 h6
      · exact heq
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))

lemma shiftToLastPerm_match {m n : ℕ} (hm : 1 ≤ m) (a : Fin m) (b : Fin n) {j : Fin m}
    (hja : j ≠ a) : (tangentIdx a b).1 (shiftToLastPerm hm a j) = Fin.castAdd n j := by
  have hval_ne : j.val ≠ a.val := fun h => hja (Fin.ext h)
  change (tangentIdx a b).1
    (if j.val < a.val then j else if j.val = a.val then ⟨m - 1, by omega⟩
      else ⟨j.val - 1, by omega⟩) = Fin.castAdd n j
  by_cases hlt : j.val < a.val
  · simp only [hlt, ↓reduceIte, tangentIdx, ↓reduceDIte]
  · have hgt : a.val < j.val := by omega
    have h1 : ¬ (j.val - 1 < a.val) := by omega
    have h2 : j.val - 1 + 1 < m := by have := j.isLt; omega
    simp only [hlt, hval_ne, ↓reduceIte, tangentIdx, h1, h2, ↓reduceDIte]
    apply Fin.ext; simp; omega

lemma shiftToLastPerm_apply_self {m : ℕ} (hm : 1 ≤ m) (a : Fin m) :
    shiftToLastPerm hm a a = ⟨m - 1, by omega⟩ := by
  change (if a.val < a.val then a else if a.val = a.val then ⟨m - 1, by omega⟩ else _) = _
  simp

lemma sign_shiftToLastPerm {m : ℕ} (hm : 1 ≤ m) (a : Fin m) :
    (Equiv.Perm.sign (shiftToLastPerm hm a) : ℝ) = (-1 : ℝ) ^ (m - 1 - a.val) := by
  suffices ∀ k : ℕ, (hk : k < m) →
      (Equiv.Perm.sign (shiftToLastPerm hm ⟨k, hk⟩) : ℝ) = (-1 : ℝ) ^ (m - 1 - k) from
    this a.val a.isLt
  intro k hk
  induction hrem : m - 1 - k generalizing k with
  | zero =>
    have hkm : k = m - 1 := by omega
    have heq1 : shiftToLastPerm hm ⟨k, hk⟩ = 1 := by
      ext j
      change (if j.val < k then j else if j.val = k then ⟨m - 1, by omega⟩
        else ⟨j.val - 1, by omega⟩).val = j.val
      split_ifs with h1 h2
      · rfl
      · dsimp; omega
      · exfalso; have := j.isLt; omega
    rw [heq1, map_one]; simp
  | succ d ih =>
    have hk1 : k + 1 < m := by omega
    let k1 : Fin m := ⟨k, hk⟩
    let k2 : Fin m := ⟨k + 1, hk1⟩
    have hk12 : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hrel : shiftToLastPerm hm k1 = shiftToLastPerm hm k2 * Equiv.swap k1 k2 := by
      ext j
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hjk : j = k1
      · subst hjk
        rw [Equiv.swap_apply_left, shiftToLastPerm_apply_self, shiftToLastPerm_apply_self]
      · by_cases hjk2 : j = k2
        · subst hjk2
          rw [Equiv.swap_apply_right]
          change (if k + 1 < k then _ else if k + 1 = k then _ else (⟨k + 1 - 1, _⟩ : Fin m)).val =
            (if k < k + 1 then (⟨k, hk⟩ : Fin m) else _).val
          have h1 : ¬ (k + 1 < k) := by omega
          have h2 : ¬ (k + 1 = k) := by omega
          have h3 : k < k + 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact Nat.add_sub_cancel k 1
        · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk2]
          have hne1 : j.val ≠ k := fun h => hjk (Fin.ext h)
          have hne2 : j.val ≠ k + 1 := fun h => hjk2 (Fin.ext h)
          change (if j.val < k then j else if j.val = k then _ else _).val =
            (if j.val < k + 1 then j else if j.val = k + 1 then _ else _).val
          by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (j.val < k + 1) := by omega
            simp [hlt, hlt', hne1, hne2]
    rw [hrel, map_mul, Equiv.Perm.sign_swap hk12]
    push_cast
    rw [ih (k + 1) hk1 (by omega), pow_succ]

/-- Determinant of a matrix `[I_m; row_b]` restricted to rows `tangentIdx a b`. -/
lemma det_submatrix_tangentIdx_of_top_id {m n : ℕ} (hm : 1 ≤ m)
    (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (hU_top : ∀ i j : Fin m, U (Fin.castAdd n i) j = if i = j then 1 else 0)
    (a : Fin m) (b : Fin n) :
    Matrix.det (U.submatrix (tangentIdx a b).1 id) =
      ((-1 : ℝ) ^ (m - 1 - a.val)) * U (Fin.natAdd m b) a := by
  rw [Matrix.det_apply']
  let σ₀ := shiftToLastPerm hm a
  rw [Finset.sum_eq_single σ₀]
  · rw [sign_shiftToLastPerm hm a]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hprod1 : ∏ j ∈ Finset.univ.erase a,
        (U.submatrix (tangentIdx a b).1 id) (σ₀ j) j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [Matrix.submatrix_apply, id_eq]
      rw [shiftToLastPerm_match hm a b (Finset.ne_of_mem_erase hj), hU_top j j, if_pos rfl]
    rw [hprod1, mul_one]
    simp only [Matrix.submatrix_apply, id_eq, σ₀, shiftToLastPerm_apply_self, tangentIdx_last hm]
  · intro σ _ hσ
    have hprod0 : ∏ j : Fin m, (U.submatrix (tangentIdx a b).1 id) (σ j) j = 0 := by
      by_contra hne0
      have hnonzero : ∀ j : Fin m, j ≠ a →
          (tangentIdx a b).1 (σ j) = Fin.castAdd n j := by
        intro j hja
        by_contra hne
        -- Show `(U.submatrix (tangentIdx a b).1 id) (σ j) j = 0` or `σ j = ⟨m-1, _⟩`
        by_cases hlast : σ j = ⟨m - 1, by omega⟩
        · -- Then `σ a ≠ ⟨m - 1, _⟩`, so `(tangentIdx a b).1 (σ a) = castAdd n y` for some `y ≠ a`!
          have hlt : (σ a).val + 1 < m := by
            have := (σ a).isLt
            have hne_last : σ a ≠ ⟨m - 1, by omega⟩ :=
              fun h => hja (σ.injective (hlast.trans h.symm))
            have : (σ a).val ≠ m - 1 := fun h => hne_last (Fin.ext h)
            omega
          have hsmall := tangentIdx_lt_m_of_ne_last a b hlt
          let y : Fin m := ⟨((tangentIdx a b).1 (σ a)).val, hsmall⟩
          have hy_ne : y ≠ a := by
            intro hya
            have hv := congrArg Fin.val hya
            dsimp [y, tangentIdx] at hv
            split_ifs at hv with h1
            · simp at hv; omega
            · simp at hv; omega
          have hzero : (U.submatrix (tangentIdx a b).1 id) (σ a) a = 0 := by
            simp only [Matrix.submatrix_apply, id_eq]
            have heq : (tangentIdx a b).1 (σ a) = Fin.castAdd n y := Fin.ext rfl
            rw [heq, hU_top y a, if_neg hy_ne]
          exact hne0 (Finset.prod_eq_zero (Finset.mem_univ a) hzero)
        · have hlt : (σ j).val + 1 < m := by
            have := (σ j).isLt; have : (σ j).val ≠ m - 1 := fun h => hlast (Fin.ext h); omega
          have hsmall := tangentIdx_lt_m_of_ne_last a b hlt
          let y : Fin m := ⟨((tangentIdx a b).1 (σ j)).val, hsmall⟩
          have hy_ne : y ≠ j := fun hyj => hne (Fin.ext (by simpa [y] using congrArg Fin.val hyj))
          have hzero : (U.submatrix (tangentIdx a b).1 id) (σ j) j = 0 := by
            simp only [Matrix.submatrix_apply, id_eq]
            have heq : (tangentIdx a b).1 (σ j) = Fin.castAdd n y := Fin.ext rfl
            rw [heq, hU_top y j, if_neg hy_ne]
          exact hne0 (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
      apply hσ
      ext j
      apply congrArg Fin.val
      by_cases hja : j = a
      · rw [hja, show σ₀ a = ⟨m - 1, by omega⟩ from shiftToLastPerm_apply_self hm a]
        by_contra hne
        let j' := σ.symm ⟨m - 1, by omega⟩
        have hj'a : j' ≠ a := fun h => hne (by rw [← h]; simp [j'])
        have hm' := hnonzero j' hj'a
        simp only [j', Equiv.apply_symm_apply, tangentIdx_last hm] at hm'
        exact (castAdd_ne_natAdd j' b).symm hm'
      · apply pluckerIdx_injective (tangentIdx a b)
        rw [hnonzero j hja, shiftToLastPerm_match hm a b hja]
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hasDerivAt_det_at_one_aux {m n : ℕ} (hm : 1 ≤ m)
    (G : ℝ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hG0 : G 0 = 1)
    (hGd : ∀ i j, HasDerivAt (fun t => G t i j) (X i j) 0)
    (hXdiag : ∀ i : Fin m, X (Fin.castAdd n i) (Fin.castAdd n i) = 0) :
    HasDerivAt (fun t => compoundMatrix (G t) *ᵥ basePoint m n)
      (fun I =>
        if h : isTangentIdx I then
          let a := (eq_tangentIdx_of_isTangentIdx h).choose
          let b := (eq_tangentIdx_of_isTangentIdx h).choose_spec.choose
          ((-1 : ℝ) ^ (m - 1 - a.val)) * X (Fin.natAdd m b) (Fin.castAdd n a)
        else 0) 0 := by
  rw [hasDerivAt_pi]
  intro I
  have hDet : HasDerivAt
      (fun t => (compoundMatrix (G t) *ᵥ basePoint m n) I)
      (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
        ∑ j₀ : Fin m,
          (∏ j ∈ Finset.univ.erase j₀, (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
            (I.1 (σ j)) (Fin.castAdd n j)) *
          X (I.1 (σ j₀)) (Fin.castAdd n j₀)) 0 := by
    have hfun : (fun t => (compoundMatrix (G t) *ᵥ basePoint m n) I) =
        fun t => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin m, G t (I.1 (σ j)) (Fin.castAdd n j) := by
      funext t
      have hmv : (compoundMatrix (G t) *ᵥ basePoint m n) I =
          Matrix.det ((G t).submatrix I.1 (stdIdx m n).1) := by
        simp [basePoint, Matrix.mulVec, dotProduct, Pi.single_apply, compoundMatrix]
      rw [hmv, Matrix.det_apply']
      rfl
    rw [hfun]
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.const_mul
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin m)))
      (f := fun j t => G t (I.1 (σ j)) (Fin.castAdd n j))
      (f' := fun j => X (I.1 (σ j)) (Fin.castAdd n j))
      (fun j _ => hGd (I.1 (σ j)) (Fin.castAdd n j))
    have hprod' : HasDerivAt (fun t => ∏ j : Fin m, G t (I.1 (σ j)) (Fin.castAdd n j))
        (∑ j₀ : Fin m, (∏ j ∈ Finset.univ.erase j₀, (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
          (I.1 (σ j)) (Fin.castAdd n j)) * X (I.1 (σ j₀)) (Fin.castAdd n j₀)) 0 := by
      have h1 : HasDerivAt (fun t => ∏ j : Fin m, G t (I.1 (σ j)) (Fin.castAdd n j)) _ 0 :=
        hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
      refine h1.congr_deriv ?_
      apply Finset.sum_congr rfl; intro j₀ _; rw [hG0]; ring
    exact hprod'
  refine hDet.congr_deriv ?_
  symm
  by_cases hI : isTangentIdx I
  · rw [dif_pos hI]
    dsimp only
    set a := (eq_tangentIdx_of_isTangentIdx hI).choose
    set b := (eq_tangentIdx_of_isTangentIdx hI).choose_spec.choose
    have hIeq : I.1 = (tangentIdx a b).1 :=
      congrArg Subtype.val (eq_tangentIdx_of_isTangentIdx hI).choose_spec.choose_spec
    rw [hIeq]
    let σ₀ := shiftToLastPerm hm a
    symm
    rw [Finset.sum_eq_single σ₀]
    · rw [Finset.sum_eq_single a]
      · have hprod1 : ∏ j ∈ Finset.univ.erase a,
            (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
              ((tangentIdx a b).1 (σ₀ j)) (Fin.castAdd n j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          rw [shiftToLastPerm_match hm a b (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
        rw [hprod1, one_mul, show (tangentIdx a b).1 (σ₀ a) = Fin.natAdd m b by
          rw [show σ₀ a = ⟨m - 1, by omega⟩ from shiftToLastPerm_apply_self hm a,
            tangentIdx_last hm], sign_shiftToLastPerm hm a]
      · intro j₀ _ hj₀a
        have hzero : ∏ j ∈ Finset.univ.erase j₀,
            (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
              ((tangentIdx a b).1 (σ₀ j)) (Fin.castAdd n j) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj₀a.symm, Finset.mem_univ a⟩)
          rw [show σ₀ a = ⟨m - 1, by omega⟩ from shiftToLastPerm_apply_self hm a,
            tangentIdx_last hm, Matrix.one_apply_ne (castAdd_ne_natAdd a b).symm]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ _ hσ
      have hsum0 : ∑ j₀ : Fin m,
          (∏ j ∈ Finset.univ.erase j₀,
            (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
              ((tangentIdx a b).1 (σ j)) (Fin.castAdd n j)) *
          X ((tangentIdx a b).1 (σ j₀)) (Fin.castAdd n j₀) = 0 := by
        apply Finset.sum_eq_zero
        intro j₀ _
        by_cases hprod : ∏ j ∈ Finset.univ.erase j₀,
            (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
              ((tangentIdx a b).1 (σ j)) (Fin.castAdd n j) = 0
        · rw [hprod, zero_mul]
        · exfalso
          have hall : ∀ j ∈ Finset.univ.erase j₀,
              (tangentIdx a b).1 (σ j) = Fin.castAdd n j := by
            intro j hj
            by_contra hne
            exact hprod (Finset.prod_eq_zero hj (Matrix.one_apply_ne hne))
          have hj₀_eq : j₀ = a := by
            by_contra hj₀a
            have hmem := hall a (Finset.mem_erase.mpr ⟨Ne.symm hj₀a, Finset.mem_univ a⟩)
            have hv := congrArg Fin.val hmem
            dsimp [tangentIdx] at hv
            split_ifs at hv with h1 h2
            · simp at hv; omega
            · simp at hv; omega
            · simp at hv; omega
          subst hj₀_eq
          apply hσ
          ext j
          by_cases hja : j = a
          · subst hja
            rw [show σ₀ a = ⟨m - 1, by omega⟩ from shiftToLastPerm_apply_self hm a]
            by_contra hne
            let j' := σ.symm ⟨m - 1, by omega⟩
            have hj'a : j' ≠ a := fun h => hne (by rw [← h]; simp [j'])
            have hmatch := hall j' (Finset.mem_erase.mpr ⟨hj'a, Finset.mem_univ _⟩)
            simp only [j', Equiv.apply_symm_apply, tangentIdx_last hm] at hmatch
            exact (castAdd_ne_natAdd j' b).symm hmatch
          · apply congrArg Fin.val
            apply pluckerIdx_injective (tangentIdx a b)
            rw [hall j (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ _⟩),
              shiftToLastPerm_match hm a b hja]
      rw [hsum0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hI]
    unfold isTangentIdx at hI
    by_cases hcard0 : (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card = 0
    · have hI0 : I = stdIdx m n := by
        apply pluckerIdx_eq_of_image_eq
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          have hlt : (I.1 i).val < m := by
            by_contra hge
            push Not at hge
            have hmem : i ∈ Finset.univ.filter (fun j : Fin m => m ≤ (I.1 j).val) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            rw [Finset.card_eq_zero.mp hcard0] at hmem
            exact Finset.notMem_empty _ hmem
          exact Finset.mem_image.mpr ⟨⟨(I.1 i).val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · rw [card_image_inj (pluckerIdx_injective I),
            card_image_inj (pluckerIdx_injective (stdIdx m n))]
      subst hI0
      symm
      apply Finset.sum_eq_zero
      intro σ _
      by_cases hσ : σ = 1
      · subst hσ
        have hsum0 : ∑ j₀ : Fin m,
            (∏ j ∈ Finset.univ.erase j₀,
              (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
                ((stdIdx m n).1 j) (Fin.castAdd n j)) *
            X ((stdIdx m n).1 j₀) (Fin.castAdd n j₀) = 0 := by
          apply Finset.sum_eq_zero
          intro j₀ _
          rw [show (stdIdx m n).1 j₀ = Fin.castAdd n j₀ from rfl, hXdiag j₀, mul_zero]
        rw [map_one]; simp only [Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
        exact hsum0
      · have hsum0 : ∑ j₀ : Fin m,
            (∏ j ∈ Finset.univ.erase j₀,
              (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
                ((stdIdx m n).1 (σ j)) (Fin.castAdd n j)) *
            X ((stdIdx m n).1 (σ j₀)) (Fin.castAdd n j₀) = 0 := by
          apply Finset.sum_eq_zero
          intro j₀ _
          have hex : ∃ j ∈ Finset.univ.erase j₀, σ j ≠ j := by
            by_contra hall
            push Not at hall
            apply hσ
            ext j
            apply congrArg Fin.val
            change σ j = j
            by_cases hjj : j = j₀
            · subst hjj
              by_contra hne
              have h1 := hall (σ j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
              exact hne (σ.injective h1)
            · exact hall j (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ _⟩)
          rcases hex with ⟨j, hj, hσj⟩
          have hprod0 : ∏ k ∈ Finset.univ.erase j₀,
              (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
                ((stdIdx m n).1 (σ k)) (Fin.castAdd n k) = 0 :=
            Finset.prod_eq_zero hj (Matrix.one_apply_ne fun h => hσj (Fin.castAdd_inj.mp h))
          rw [hprod0, zero_mul]
        rw [hsum0, mul_zero]
    · have hcard2 : 1 < (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card := by omega
      rcases Finset.one_lt_card.mp hcard2 with ⟨i₁, hi₁, i₂, hi₂, hi12⟩
      have hge1 : m ≤ (I.1 i₁).val := (Finset.mem_filter.mp hi₁).2
      have hge2 : m ≤ (I.1 i₂).val := (Finset.mem_filter.mp hi₂).2
      symm
      apply Finset.sum_eq_zero
      intro σ _
      have hsum0 : ∑ j₀ : Fin m,
          (∏ j ∈ Finset.univ.erase j₀,
            (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (I.1 (σ j)) (Fin.castAdd n j)) *
          X (I.1 (σ j₀)) (Fin.castAdd n j₀) = 0 := by
        apply Finset.sum_eq_zero
        intro j₀ _
        have hne : σ.symm i₁ ≠ j₀ ∨ σ.symm i₂ ≠ j₀ := by
          by_contra h
          push Not at h
          exact hi12 (σ.symm.injective (h.1.trans h.2.symm))
        rcases hne with h1 | h2
        · have hprod0 : ∏ j ∈ Finset.univ.erase j₀,
              (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (I.1 (σ j)) (Fin.castAdd n j) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)
            rw [Equiv.apply_symm_apply]
            exact Matrix.one_apply_ne fun heq => by
              have := congrArg Fin.val heq; simp at this; omega
          rw [hprod0, zero_mul]
        · have hprod0 : ∏ j ∈ Finset.univ.erase j₀,
              (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (I.1 (σ j)) (Fin.castAdd n j) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)
            rw [Equiv.apply_symm_apply]
            exact Matrix.one_apply_ne fun heq => by
              have := congrArg Fin.val heq; simp at this; omega
          rw [hprod0, zero_mul]
      rw [hsum0, mul_zero]

lemma baseTangentSet_subset_tangentSpace {m n : ℕ} (hm : 1 ≤ m) :
    baseTangentSet m n ⊆ TangentSpace m n (basePoint m n) := by
  intro v hv
  let c : Fin m × Fin n → ℝ := fun p =>
    ((-1 : ℝ) ^ (m - 1 - p.1.val)) * v (tangentIdx p.1 p.2)
  let l : List (Fin m × Fin n) := (Finset.univ : Finset (Fin m × Fin n)).toList
  let f : Fin m × Fin n → ℝ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    fun p t => givensMat p.1 p.2 (c p * t)
  let D : Fin m × Fin n → Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    fun p => c p • givensDeriv p.1 p.2
  have hf0 : ∀ p, f p 0 = 1 := fun p => by simp [f, givensMat_zero]
  have hfd : ∀ p i j, HasDerivAt (fun t => f p t i j) (D p i j) 0 := by
    intro p i j
    have hlin : HasDerivAt (fun t : ℝ => c p * t) (c p) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c p)
    have hcomp := HasDerivAt.comp (0 : ℝ)
      (by simpa using hasDerivAt_givensMat_entry p.1 p.2 i j) hlin
    simpa [f, D, Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hG_so : ∀ t, (l.map (fun p => f p t)).prod ∈
      Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := by
    intro t
    apply Submonoid.list_prod_mem
    intro M hM
    rcases List.mem_map.mp hM with ⟨p, _, rfl⟩
    exact givensMat_mem_so p.1 p.2 (c p * t)
  let G : ℝ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ := fun t => (l.map (fun p => f p t)).prod
  have hG0d := hasDerivAt_list_prod_mat_entry f D hf0 hfd l
  have hsum_eq : (l.map D).sum = ∑ p : Fin m × Fin n, D p := by
    change ((Finset.univ : Finset (Fin m × Fin n)).toList.map D).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  refine ⟨fun t => compoundMatrix (G t) *ᵥ basePoint m n, ?_, ?_, ?_⟩
  · intro t; exact ⟨⟨G t, hG_so t⟩, rfl⟩
  · dsimp only [G]
    rw [hG0d.1, compoundMatrix_one, Matrix.one_mulVec]
  · have hXdiag : ∀ i : Fin m, (l.map D).sum (Fin.castAdd n i) (Fin.castAdd n i) = 0 := by
      intro i
      rw [hsum_eq, Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro p _
      have h1 : ¬ (Fin.castAdd n i = Fin.natAdd m p.2 ∧ Fin.castAdd n i = Fin.castAdd n p.1) :=
        fun h => castAdd_ne_natAdd i p.2 h.1
      have h2 : ¬ (Fin.castAdd n i = Fin.castAdd n p.1 ∧ Fin.castAdd n i = Fin.natAdd m p.2) :=
        fun h => castAdd_ne_natAdd i p.2 h.2
      change c p * (if _ then 1 else if _ then -1 else 0) = 0
      rw [if_neg h1, if_neg h2, mul_zero]
    have hD := hasDerivAt_det_at_one_aux hm G (l.map D).sum hG0d.1 hG0d.2 hXdiag
    convert hD using 1
    funext I
    by_cases hI : isTangentIdx I
    · simp only [hI, ↓reduceDIte]
      set a := (eq_tangentIdx_of_isTangentIdx hI).choose
      set b := (eq_tangentIdx_of_isTangentIdx hI).choose_spec.choose
      have hIeq : I = tangentIdx a b := (eq_tangentIdx_of_isTangentIdx hI).choose_spec.choose_spec
      have hXab : (l.map D).sum (Fin.natAdd m b) (Fin.castAdd n a) = c (a, b) := by
        rw [hsum_eq, Matrix.sum_apply, Finset.sum_eq_single (a, b)]
        · change c (a, b) * (if _ then 1 else if _ then -1 else 0) = c (a, b)
          rw [if_pos ⟨rfl, rfl⟩, mul_one]
        · rintro ⟨a', b'⟩ _ hne
          have h1 : ¬ (Fin.natAdd m b = Fin.natAdd m b' ∧ Fin.castAdd n a = Fin.castAdd n a') := by
            rintro ⟨hb, ha⟩
            exact hne (Prod.ext (Fin.castAdd_inj.mp ha).symm (fin_natAdd_eq_iff.mp hb).symm)
          have h2 : ¬ (Fin.natAdd m b = Fin.castAdd n a' ∧ Fin.castAdd n a = Fin.natAdd m b') := by
            rintro ⟨h, _⟩; exact (castAdd_ne_natAdd a' b).symm h
          change c (a', b') * (if _ then 1 else if _ then -1 else 0) = 0
          rw [if_neg h1, if_neg h2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hXab]
      simp only [c, ← hIeq]
      have hsq : ((-1 : ℝ) ^ (m - 1 - a.val)) * ((-1 : ℝ) ^ (m - 1 - a.val)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [← mul_assoc, hsq, one_mul]
    · simp only [hI, ↓reduceDIte]
      exact hv I hI

lemma minor_quadratic_bound {m n : ℕ} (hm : 1 ≤ m) {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) (hp0 : (1 / 2 : ℝ) ≤ |p (stdIdx m n)|)
    {I : PluckerIdx m n} (hI : 2 ≤ (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card) :
    |p I| ≤ 4 * (m.factorial : ℝ) *
      (∑ J ∈ Finset.univ.erase (stdIdx m n), |p J|) ^ 2 := by
  rcases hp with ⟨g, rfl⟩
  set p₀ := soAct g (basePoint m n)
  have hp_eq : ∀ J : PluckerIdx m n,
      p₀ J = Matrix.det (g.1.submatrix J.1 (stdIdx m n).1) := by
    intro J; simp [p₀, soAct, basePoint, compoundMatrix]
  let A : Matrix (Fin m) (Fin m) ℝ := g.1.submatrix (stdIdx m n).1 (stdIdx m n).1
  have hAdet : A.det = p₀ (stdIdx m n) := (hp_eq (stdIdx m n)).symm
  have hAdet_ne : A.det ≠ 0 := by
    intro h; rw [← hAdet] at hp0; rw [h, abs_zero] at hp0; linarith
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let Gcol : Matrix (Fin (m + n)) (Fin m) ℝ := g.1.submatrix id (stdIdx m n).1
  let U : Matrix (Fin (m + n)) (Fin m) ℝ := Gcol * A⁻¹
  have hU_top : ∀ i j : Fin m, U (Fin.castAdd n i) j = if i = j then 1 else 0 := by
    intro i j
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAunit
    have h' := congrFun (congrFun hmul i) j
    simpa [U, Gcol, A, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, stdIdx] using h'
  have hU_det : ∀ J : PluckerIdx m n,
      Matrix.det (U.submatrix J.1 id) = p₀ J / p₀ (stdIdx m n) := by
    intro J
    have hmat : U.submatrix J.1 id = g.1.submatrix J.1 (stdIdx m n).1 * A⁻¹ := by
      ext i j; simp [U, Gcol, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hmat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hAdet, ← hp_eq J, div_eq_mul_inv]
  let S : ℝ := ∑ J ∈ Finset.univ.erase (stdIdx m n), |p₀ J|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hU_bot_bound : ∀ (a : Fin m) (b : Fin n),
      |U (Fin.natAdd m b) a| ≤ S / |p₀ (stdIdx m n)| := by
    intro a b
    have hdet1 := det_submatrix_tangentIdx_of_top_id hm U hU_top a b
    rw [hU_det (tangentIdx a b)] at hdet1
    have habs : |U (Fin.natAdd m b) a| = |p₀ (tangentIdx a b)| / |p₀ (stdIdx m n)| := by
      have := congrArg abs hdet1
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div] at this
      exact this.symm
    rw [habs]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have hne : tangentIdx a b ≠ stdIdx m n := by
      intro heq
      have hlast := congrFun (congrArg Subtype.val heq) ⟨m - 1, by omega⟩
      rw [tangentIdx_last hm] at hlast
      exact (castAdd_ne_natAdd ⟨m - 1, by omega⟩ b).symm hlast
    exact Finset.single_le_sum (f := fun J => |p₀ J|) (fun _ _ => abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  -- Split into `S ≤ 1/2` (giving `S / |p₀(I₀)| ≤ 1`) and `S > 1/2` (trivial from `|p₀ I| ≤ 1`).
  have hp_le_one : ∀ J : PluckerIdx m n, |p₀ J| ≤ 1 := by
    intro J
    have hsq : (p₀ J) ^ 2 ≤ 1 := by
      rw [← pluckerNormSq_eq_one_of_mem ⟨g, rfl⟩]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ J)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  by_cases hS : S ≤ 1 / 2
  · have hratio_le_one : S / |p₀ (stdIdx m n)| ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hratio_nonneg : 0 ≤ S / |p₀ (stdIdx m n)| := div_nonneg hS_nonneg (by linarith)
    have hlt1 : 1 < (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card := by omega
    rcases Finset.one_lt_card.mp hlt1
      with ⟨i₁, hi₁, i₂, hi₂, hi12⟩
    have hge1 : m ≤ (I.1 i₁).val := (Finset.mem_filter.mp hi₁).2
    have hge2 : m ≤ (I.1 i₂).val := (Finset.mem_filter.mp hi₂).2
    have hU_entry_le_one : ∀ (i j : Fin m), |U (I.1 i) j| ≤ 1 := by
      intro i j
      by_cases hi : (I.1 i).val < m
      · have heq : I.1 i = Fin.castAdd n ⟨(I.1 i).val, hi⟩ := Fin.ext rfl
        rw [heq, hU_top]
        split_ifs <;> norm_num
      · push Not at hi
        have heq : I.1 i = Fin.natAdd m ⟨(I.1 i).val - m, by have := (I.1 i).isLt; omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq]
        exact (hU_bot_bound j _).trans hratio_le_one
    have hU_ge_bound : ∀ (i j : Fin m), m ≤ (I.1 i).val →
        |U (I.1 i) j| ≤ S / |p₀ (stdIdx m n)| := by
      intro i j hi
      have heq : I.1 i = Fin.natAdd m ⟨(I.1 i).val - m, by have := (I.1 i).isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      rw [heq]
      exact hU_bot_bound j _
    have hdet_bound : |Matrix.det (U.submatrix I.1 id)| ≤
        (m.factorial : ℝ) * (S / |p₀ (stdIdx m n)|) ^ 2 := by
      rw [Matrix.det_apply']
      calc
        |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
            ∏ j : Fin m, (U.submatrix I.1 id) (σ j) j|
            ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) *
                ∏ j : Fin m, (U.submatrix I.1 id) (σ j) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin m), (S / |p₀ (stdIdx m n)|) ^ 2 := by
            apply Finset.sum_le_sum
            intro σ _
            rw [abs_mul, Finset.abs_prod]
            have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
            -- Factor out `j₁ = σ⁻¹ i₁` and `j₂ = σ⁻¹ i₂` (`j₁ ≠ j₂`)!
            let j₁ := σ.symm i₁
            let j₂ := σ.symm i₂
            have hj12 : j₁ ≠ j₂ := fun h => hi12 (σ.symm.injective h)
            have hsub : ({j₁, j₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.prod_mul_prod_compl ({j₁, j₂} : Finset (Fin m))]
            have hcompl : ∏ j ∈ ({j₁, j₂} : Finset (Fin m))ᶜ,
                |(U.submatrix I.1 id) (σ j) j| ≤ 1 := by
              apply Finset.prod_le_one
              · intro j _; exact abs_nonneg _
              · intro j _; exact hU_entry_le_one (σ j) j
            have hpair : ∏ j ∈ ({j₁, j₂} : Finset (Fin m)),
                |(U.submatrix I.1 id) (σ j) j| ≤ (S / |p₀ (stdIdx m n)|) ^ 2 := by
              rw [Finset.prod_pair hj12, sq]
              apply mul_le_mul
              · simp only [Matrix.submatrix_apply, id_eq, j₁, Equiv.apply_symm_apply]
                exact hU_ge_bound i₁ j₁ hge1
              · simp only [Matrix.submatrix_apply, id_eq, j₂, Equiv.apply_symm_apply]
                exact hU_ge_bound i₂ j₂ hge2
              · exact abs_nonneg _
              · exact hratio_nonneg
            calc
              (∏ j ∈ ({j₁, j₂} : Finset (Fin m)), |(U.submatrix I.1 id) (σ j) j|) *
                  (∏ j ∈ ({j₁, j₂} : Finset (Fin m))ᶜ, |(U.submatrix I.1 id) (σ j) j|)
                  ≤ (S / |p₀ (stdIdx m n)|) ^ 2 * 1 :=
                    mul_le_mul hpair hcompl (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      (sq_nonneg _)
              _ = (S / |p₀ (stdIdx m n)|) ^ 2 := mul_one _
        _ = (m.factorial : ℝ) * (S / |p₀ (stdIdx m n)|) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
    rw [hU_det I, abs_div] at hdet_bound
    have hmul := (div_le_iff₀ (by linarith : 0 < |p₀ (stdIdx m n)|)).mp hdet_bound
    have h1 : |p₀ (stdIdx m n)| ≤ 1 := hp_le_one (stdIdx m n)
    have h2 : (S / |p₀ (stdIdx m n)|) ^ 2 ≤ 4 * S ^ 2 := by
      rw [div_pow]
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 4 : ℝ) ≤ |p₀ (stdIdx m n)| ^ 2 := by nlinarith
      nlinarith [sq_nonneg S]
    calc
      |p₀ I| ≤ (m.factorial : ℝ) * (S / |p₀ (stdIdx m n)|) ^ 2 * |p₀ (stdIdx m n)| := hmul
      _ ≤ (m.factorial : ℝ) * (4 * S ^ 2) * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        · exact h1
        · exact abs_nonneg _
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg S))
      _ = 4 * (m.factorial : ℝ) * S ^ 2 := by ring
  · push Not at hS
    have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hI1 : |p₀ I| ≤ 1 := hp_le_one I
    have hS2 : (1 / 4 : ℝ) ≤ S ^ 2 := by
      have : (1 / 2 : ℝ) * (1 / 2) ≤ S * S := mul_self_le_mul_self (by norm_num) hS.le
      linarith [sq S]
    have h4S : (1 : ℝ) ≤ 4 * S ^ 2 := by linarith
    have hfin : (1 : ℝ) ≤ 4 * (m.factorial : ℝ) * S ^ 2 := by
      have := mul_le_mul h4S hm1 (by norm_num) (by linarith)
      linarith
    exact hI1.trans hfin

lemma tangentSpace_subset_baseTangentSet {m n : ℕ} (hm : 1 ≤ m) :
    TangentSpace m n (basePoint m n) ⊆ baseTangentSet m n := by
  intro v ⟨γ, hγM, hγ0, hγd⟩ I hI
  have hγdI : ∀ J : PluckerIdx m n, HasDerivAt (fun t => γ t J) (v J) 0 :=
    fun J => hasDerivAt_pi.mp hγd J
  unfold isTangentIdx at hI
  by_cases hcard0 : (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card = 0
  · have hI0 : I = stdIdx m n := by
      apply pluckerIdx_eq_of_image_eq
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have hlt : (I.1 i).val < m := by
          by_contra hge
          push Not at hge
          have hmem : i ∈ Finset.univ.filter (fun j : Fin m => m ≤ (I.1 j).val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          rw [Finset.card_eq_zero.mp hcard0] at hmem
          exact Finset.notMem_empty _ hmem
        exact Finset.mem_image.mpr ⟨⟨(I.1 i).val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rw [card_image_inj (pluckerIdx_injective I),
          card_image_inj (pluckerIdx_injective (stdIdx m n))]
    subst hI0
    have hconst : (fun t => pluckerNormSq (γ t)) = fun _ => (1 : ℝ) := by
      funext t; exact pluckerNormSq_eq_one_of_mem (hγM t)
    have hderiv1 : HasDerivAt (fun t => pluckerNormSq (γ t)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have hderiv2 : HasDerivAt (fun t => pluckerNormSq (γ t))
        (∑ J : PluckerIdx m n, 2 * γ 0 J * v J) 0 := by
      unfold pluckerNormSq
      apply HasDerivAt.fun_sum
      intro J _
      exact ((hγdI J).fun_pow 2).congr_deriv (by norm_num)
    have heq := hderiv2.unique hderiv1
    rw [hγ0] at heq
    simp only [basePoint, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq
    linarith
  · have hcard2 : 2 ≤ (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card := by omega
    have hI_ne : I ≠ stdIdx m n := by
      intro heq; subst heq
      have : (Finset.univ.filter fun i : Fin m => m ≤ ((stdIdx m n).1 i).val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; exact Nat.not_le.mpr i.isLt
      rw [this, Finset.card_empty] at hcard2; omega
    have hγ0_J : ∀ J ∈ Finset.univ.erase (stdIdx m n), γ 0 J = 0 := by
      intro J hJ
      rw [hγ0, basePoint, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hJ)]
    have hslope_I : Filter.Tendsto (fun t : ℝ => γ t I / t) (nhdsWithin 0 {0}ᶜ) (nhds (v I)) := by
      have h := (hγdI I).tendsto_slope_zero
      simpa [hγ0_J I (Finset.mem_erase.mpr ⟨hI_ne, Finset.mem_univ _⟩), sub_zero,
        div_eq_inv_mul, smul_eq_mul] using h
    have hslope_S : Filter.Tendsto
        (fun t : ℝ => ∑ J ∈ Finset.univ.erase (stdIdx m n), |γ t J / t|)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (∑ J ∈ Finset.univ.erase (stdIdx m n), |v J|)) := by
      apply tendsto_finsetSum
      intro J hJ
      have h := (hγdI J).tendsto_slope_zero.abs
      simpa [hγ0_J J hJ, sub_zero, div_eq_inv_mul, smul_eq_mul] using h
    have hbound_zero : Filter.Tendsto
        (fun t : ℝ => 4 * (m.factorial : ℝ) * |t| *
          (∑ J ∈ Finset.univ.erase (stdIdx m n), |γ t J / t|) ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have ht0 : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using
          ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      have hprod :=
        (((tendsto_const_nhds (x := 4 * (m.factorial : ℝ))).mul ht0).mul (hslope_S.pow 2))
      simpa using hprod
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        |γ t I / t| ≤ 4 * (m.factorial : ℝ) * |t| *
          (∑ J ∈ Finset.univ.erase (stdIdx m n), |γ t J / t|) ^ 2 := by
      have hcont0 : ContinuousAt (fun t => |γ t (stdIdx m n)|) 0 :=
        (hγdI (stdIdx m n)).continuousAt.abs
      have hmem : ∀ᶠ t in nhds (0 : ℝ), (1 / 2 : ℝ) < |γ t (stdIdx m n)| := by
        apply hcont0.eventually
        exact Ioi_mem_nhds (by
          dsimp only; rw [hγ0, basePoint, Pi.single_eq_same, abs_one]; norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htne
      have htne' : t ≠ 0 := Set.mem_compl_singleton_iff.mp htne
      have hmb := minor_quadratic_bound hm (hγM t) ht.le hcard2
      have hdiv := div_le_div_of_nonneg_right hmb (abs_nonneg t)
      rw [← abs_div] at hdiv
      refine hdiv.trans_eq ?_
      have hsum_abs : ∑ J ∈ Finset.univ.erase (stdIdx m n), |γ t J / t| =
          (∑ J ∈ Finset.univ.erase (stdIdx m n), |γ t J|) / |t| := by
        simp_rw [abs_div, Finset.sum_div]
      rw [hsum_abs, div_pow]
      have htpos : |t| ≠ 0 := abs_ne_zero.mpr htne'
      field_simp [htpos]
    have hzero_abs : Filter.Tendsto (fun t : ℝ => |γ t I / t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) hev hbound_zero
    have heq0 : |v I| = 0 := tendsto_nhds_unique hslope_I.abs hzero_abs
    exact abs_eq_zero.mp heq0

lemma tangentSpace_basePoint_eq {m n : ℕ} (hm : 1 ≤ m) :
    TangentSpace m n (basePoint m n) = baseTangentSet m n :=
  Set.Subset.antisymm (tangentSpace_subset_baseTangentSet hm)
    (baseTangentSet_subset_tangentSpace hm)

lemma mem_tangentSpace_soAct {m n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) {p v : PluckerSpace m n} :
    v ∈ TangentSpace m n p ↔ soAct g v ∈ TangentSpace m n (soAct g p) := by
  have hlin : ∀ h : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ,
      ∀ γ : ℝ → PluckerSpace m n, ∀ w : PluckerSpace m n,
        HasDerivAt γ w 0 → HasDerivAt (fun t => soAct h (γ t)) (soAct h w) 0 := by
    intro h γ w hγ
    rw [hasDerivAt_pi] at hγ ⊢
    intro I
    simp only [soAct, Matrix.mulVec, dotProduct]
    apply HasDerivAt.fun_sum
    intro J _
    exact (hγ J).const_mul _
  constructor
  · rintro ⟨γ, hM, h0, hd⟩
    exact ⟨fun t => soAct g (γ t), fun t => soAct_mem_grassmannian g (hM t),
      by dsimp only; rw [h0], hlin g γ v hd⟩
  · rintro ⟨γ, hM, h0, hd⟩
    refine ⟨fun t => soAct g⁻¹ (γ t), fun t => soAct_mem_grassmannian g⁻¹ (hM t), ?_, ?_⟩
    · dsimp only; rw [h0, soAct_inv_self]
    · simpa [soAct_inv_self] using hlin g⁻¹ γ (soAct g v) hd

lemma tangentSpace_zero {m n : ℕ} {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : (0 : PluckerSpace m n) ∈ TangentSpace m n p :=
  ⟨fun _ => p, fun _ => hp, rfl, hasDerivAt_const 0 p⟩

lemma tangentSpace_add {m n : ℕ} (hm : 1 ≤ m) {p u v : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) (hu : u ∈ TangentSpace m n p)
    (hv : v ∈ TangentSpace m n p) : u + v ∈ TangentSpace m n p := by
  rcases hp with ⟨g, rfl⟩
  rw [mem_tangentSpace_soAct g⁻¹] at hu hv ⊢
  rw [soAct_inv_self] at hu hv ⊢
  rw [soAct_add]
  rw [tangentSpace_basePoint_eq hm] at hu hv ⊢
  intro I hI
  simp [hu I hI, hv I hI]

lemma tangentSpace_smul {m n : ℕ} (hm : 1 ≤ m) {p v : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) (c : ℝ) (hv : v ∈ TangentSpace m n p) :
    c • v ∈ TangentSpace m n p := by
  rcases hp with ⟨g, rfl⟩
  rw [mem_tangentSpace_soAct g⁻¹] at hv ⊢
  rw [soAct_inv_self] at hv ⊢
  rw [soAct_smul]
  rw [tangentSpace_basePoint_eq hm] at hv ⊢
  intro I hI
  simp [hv I hI]

lemma tangentSpace_neg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p v : PluckerSpace m n}
    (hv : v ∈ TangentSpace m n p) : -v ∈ TangentSpace m n (-p) := by
  rcases hv with ⟨γ, hM, h0, hd⟩
  exact ⟨fun t => -(γ t), fun t => neg_mem_grassmannian hm hn (hM t),
    by dsimp only; rw [h0], hd.neg⟩

lemma tangentSpace_dotProduct_eq_zero {m n : ℕ} (hm : 1 ≤ m) {p v : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) (hv : v ∈ TangentSpace m n p) :
    p ⬝ᵥ v = 0 := by
  rcases hp with ⟨g, rfl⟩
  rw [mem_tangentSpace_soAct g⁻¹, soAct_inv_self, tangentSpace_basePoint_eq hm] at hv
  rw [← soAct_dotProduct g⁻¹, soAct_inv_self]
  have hnot : ¬ isTangentIdx (stdIdx m n) := by
    unfold isTangentIdx
    have : (Finset.univ.filter fun i : Fin m => m ≤ ((stdIdx m n).1 i).val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; exact Nat.not_le.mpr i.isLt
    rw [this, Finset.card_empty]; norm_num
  simp [basePoint, dotProduct, Pi.single_apply, hv (stdIdx m n) hnot]

noncomputable def dotCLM {m n : ℕ} (q : PluckerSpace m n) : PluckerSpace m n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => q ⬝ᵥ v
      map_add' := fun u v => dotProduct_add q u v
      map_smul' := fun c v => by rw [dotProduct_smul]; rfl }

lemma hasFDerivAt_pluckerNormSq {m n : ℕ} (q : PluckerSpace m n) :
    HasFDerivAt (pluckerNormSq (m := m) (n := n)) ((2 : ℝ) • dotCLM q) q := by
  have hsum : HasFDerivAt (fun x : PluckerSpace m n => ∑ I : PluckerIdx m n, (x I) ^ 2)
      (∑ I : PluckerIdx m n, (2 * q I) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PluckerIdx m n => ℝ) I)) q := by
    apply HasFDerivAt.fun_sum
    intro I _
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PluckerIdx m n => ℝ) I).hasFDerivAt (x := q)
    have hmul : HasFDerivAt (fun x : PluckerSpace m n => (x I) ^ 2)
        (q I • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PluckerIdx m n => ℝ) I +
         q I • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PluckerIdx m n => ℝ) I) q :=
      (hp.fun_mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq (x I))
    refine hmul.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hfun : (fun x : PluckerSpace m n => ∑ I : PluckerIdx m n, (x I) ^ 2) = pluckerNormSq := rfl
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp [dotCLM, dotProduct, Finset.mul_sum, mul_assoc]

lemma hasFDerivAt_radialProj {m n : ℕ} {q : PluckerSpace m n} (hq : 0 < pluckerNormSq q) :
    HasFDerivAt (radialProj (m := m) (n := n))
      (LinearMap.toContinuousLinearMap
        { toFun := fun v =>
            (pluckerNorm q)⁻¹ • v - ((q ⬝ᵥ v) / (pluckerNorm q) ^ 3) • q
          map_add' := fun u v => by
            simp only [dotProduct_add, add_div, smul_add, add_smul]; abel
          map_smul' := fun (c : ℝ) v => by
            ext I
            rw [dotProduct_smul]
            simp only [smul_eq_mul, Pi.sub_apply, Pi.smul_apply, RingHom.id_apply]
            ring }) q := by
  have hnorm_pos : 0 < pluckerNorm q := Real.sqrt_pos.mpr hq
  have hnorm_ne : pluckerNorm q ≠ 0 := hnorm_pos.ne'
  have hsqrt : HasFDerivAt (pluckerNorm (m := m) (n := n))
      ((1 / (2 * pluckerNorm q)) • ((2 : ℝ) • dotCLM q)) q :=
    (Real.hasDerivAt_sqrt hq.ne').comp_hasFDerivAt q (hasFDerivAt_pluckerNormSq q)
  have hinv : HasFDerivAt (fun x => (pluckerNorm x)⁻¹)
      (-((pluckerNorm q) ^ 2)⁻¹ • ((1 / (2 * pluckerNorm q)) • ((2 : ℝ) • dotCLM q))) q :=
    (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt q hsqrt
  have hsmul : HasFDerivAt (radialProj (m := m) (n := n)) _ q :=
    hinv.fun_smul (hasFDerivAt_id q)
  refine hsmul.congr_fderiv ?_
  ext v I
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotCLM]
  field_simp [hnorm_ne]
  ring

lemma fderiv_radialProj_apply {m n : ℕ} {q : PluckerSpace m n} (hq : 0 < pluckerNormSq q)
    (v : PluckerSpace m n) :
    fderiv ℝ (radialProj (m := m) (n := n)) q v =
      (pluckerNorm q)⁻¹ • v - ((q ⬝ᵥ v) / (pluckerNorm q) ^ 3) • q := by
  rw [(hasFDerivAt_radialProj hq).fderiv]
  rfl

lemma radialProj_smul {m n : ℕ} {t : ℝ} (ht : 0 < t) {p : PluckerSpace m n}
    (hp : p ∈ OrientedGrassmannian m n) : radialProj (t • p) = p := by
  rw [radialProj, pluckerNorm_smul ht.le, pluckerNorm_eq_one_of_mem hp, mul_one,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma mem_coneTangentSpace_iff {m n : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    {p : PluckerSpace m n} (hp : p ∈ OrientedGrassmannian m n) (v : PluckerSpace m n) :
    v ∈ ConeTangentSpace m n (t • p) ↔
      ∃ c : ℝ, ∃ w ∈ TangentSpace m n p, v = c • p + w := by
  constructor
  · rintro ⟨γ, hγC, hγ0, hγd⟩
    have hnorm_pos : ∀ s, 0 < pluckerNorm (γ s) := fun s => pluckerNorm_pos_of_mem_cone (hγC s)
    have hηM : ∀ s, radialProj (γ s) ∈ OrientedGrassmannian m n := by
      intro s
      rcases hγC s with ⟨u, hu, r, hr, heq⟩
      rw [heq, radialProj_smul hu hr]
      exact hr
    have hq_pos : 0 < pluckerNormSq (t • p) :=
      pluckerNormSq_pos_of_mem_cone ⟨t, ht, p, hp, rfl⟩
    have hη0 : radialProj (γ 0) = p := by rw [hγ0, radialProj_smul ht hp]
    have hηd : HasDerivAt (fun s => radialProj (γ s))
        (fderiv ℝ (radialProj (m := m) (n := n)) (t • p) v) 0 := by
      have hq' : 0 < pluckerNormSq (γ 0) := by rwa [hγ0]
      have hf := (hasFDerivAt_radialProj hq').comp_hasDerivAt (0 : ℝ) hγd
      rw [← (hasFDerivAt_radialProj hq').fderiv, hγ0] at hf
      exact hf
    have hw : t • fderiv ℝ (radialProj (m := m) (n := n)) (t • p) v ∈ TangentSpace m n p :=
      tangentSpace_smul hm hp t ⟨fun s => radialProj (γ s), hηM, hη0, hηd⟩
    refine ⟨p ⬝ᵥ v, t • fderiv ℝ (radialProj (m := m) (n := n)) (t • p) v, hw, ?_⟩
    rw [fderiv_radialProj_apply hq_pos, pluckerNorm_smul ht.le, pluckerNorm_eq_one_of_mem hp,
      mul_one]
    ext I
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct]
    field_simp [ht.ne']
    ring
  · rintro ⟨c, w, ⟨η, hηM, hη0, hηd⟩, rfl⟩
    let r : ℝ → ℝ := fun s => t * Real.exp (c / t * s)
    have hr_pos : ∀ s, 0 < r s := fun s => mul_pos ht (Real.exp_pos _)
    have hr0 : r 0 = t := by simp [r]
    have hrd : HasDerivAt r c 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (c / t)).exp.const_mul t
      exact h1.congr_deriv (by simp [mul_div_cancel₀ _ ht.ne'])
    have hη_scaled : HasDerivAt (fun s => η (s / t)) (t⁻¹ • w) 0 := by
      have hdiv : HasDerivAt (fun s : ℝ => s / t) (1 / t) 0 := (hasDerivAt_id (0 : ℝ)).div_const t
      have hη0' : HasDerivAt η w ((fun s : ℝ => s / t) 0) := by simpa using hηd
      exact (HasDerivAt.scomp (0 : ℝ) hη0' hdiv).congr_deriv (by simp [one_div])
    refine ⟨fun s => r s • η (s / t), ?_, ?_, ?_⟩
    · intro s; exact ⟨r s, hr_pos s, η (s / t), hηM (s / t), rfl⟩
    · simp [hr0, hη0]
    · have hprod := hrd.smul hη_scaled
      have heq : r 0 • t⁻¹ • w + c • η (0 / t) = c • p + w := by
        rw [hr0, zero_div, hη0, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_comm]
      exact heq ▸ hprod

lemma fderiv_radialProj_on_cone {m n : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    {p : PluckerSpace m n} (hp : p ∈ OrientedGrassmannian m n) {c : ℝ}
    {w : PluckerSpace m n} (hw : w ∈ TangentSpace m n p) :
    fderiv ℝ (radialProj (m := m) (n := n)) (t • p) (c • p + w) = t⁻¹ • w := by
  have hq_pos : 0 < pluckerNormSq (t • p) :=
    pluckerNormSq_pos_of_mem_cone ⟨t, ht, p, hp, rfl⟩
  rw [fderiv_radialProj_apply hq_pos, pluckerNorm_smul ht.le, pluckerNorm_eq_one_of_mem hp, mul_one]
  have hp_dot_p : p ⬝ᵥ p = 1 := by
    rw [← pluckerNormSq_eq_dotProduct, pluckerNormSq_eq_one_of_mem hp]
  have hp_dot_w : p ⬝ᵥ w = 0 := tangentSpace_dotProduct_eq_zero hm hp hw
  have hdot : (t • p) ⬝ᵥ (c • p + w) = t * c := by
    rw [dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, hp_dot_p, hp_dot_w]
    simp
  rw [hdot]
  ext I
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [ht.ne']
  ring


/-! ### Section 3: Compactness of SO(N), Haar Averaging, Stone-Weierstrass, and Polynomial Forms -/

lemma isCompact_so (N : ℕ) :
    IsCompact (Matrix.specialOrthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
  let box : Set (Matrix (Fin N) (Fin N) ℝ) :=
    Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (Matrix.specialOrthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) ⊆ box := by
    intro A hA i _ j _
    have horth : A * Aᵀ = 1 := by
      have h : A * Aᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hA.1.2
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hsum : ∑ k : Fin N, (A i k) ^ 2 = 1 := by
      have h := congrFun (congrFun horth i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hsq : (A i j) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => (A i k) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed
      (Matrix.specialOrthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) := by
    have heq : (Matrix.specialOrthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) =
        { A | A * Aᴴ = 1 } ∩ { A | A.det = 1 } := by
      ext A
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
        Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff,
        Matrix.star_eq_conjTranspose]
    rw [heq]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
      continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

instance instCompactSpaceSO (N : ℕ) :
    CompactSpace ↥(Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  isCompact_iff_compactSpace.mp (isCompact_so N)

instance instTopologicalGroupSO (N : ℕ) :
    IsTopologicalGroup ↥(Matrix.specialOrthogonalGroup (Fin N) ℝ) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.matrix_conjTranspose

lemma continuous_compoundMatrix {m n : ℕ} :
    Continuous (compoundMatrix (m := m) (n := n)) := by
  refine continuous_pi fun I => continuous_pi fun J => ?_
  simp only [compoundMatrix, Matrix.of_apply]
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply (J.1 j)).comp (continuous_apply (I.1 i))

lemma continuous_soAct_fst {m n : ℕ} (p : PluckerSpace m n) :
    Continuous (fun g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ => soAct g p) := by
  refine continuous_pi fun I => ?_
  simp only [soAct, Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro J _
  exact (((continuous_apply J).comp ((continuous_apply I).comp
    (continuous_compoundMatrix.comp continuous_subtype_val))).mul continuous_const)

lemma isCompact_orientedGrassmannian (m n : ℕ) :
    IsCompact (OrientedGrassmannian m n) := by
  have heq : OrientedGrassmannian m n =
      Set.range (fun g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ =>
        soAct g (basePoint m n)) := by
    ext p; rfl
  rw [heq]
  exact isCompact_range (continuous_soAct_fst (basePoint m n))

instance instCompactSpaceGrassmannian (m n : ℕ) :
    CompactSpace ↥(OrientedGrassmannian m n) :=
  isCompact_iff_compactSpace.mp (isCompact_orientedGrassmannian m n)

lemma elemWedge_apply {m n k : ℕ} (K : Fin k → PluckerIdx m n) (v : Fin k → PluckerSpace m n) :
    elemWedge K v = Matrix.det (Matrix.of fun a b : Fin k => v a (K b)) := by
  rfl

lemma alternatingMap_finset_sum_apply {m n k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k))
    (v : Fin k → PluckerSpace m n) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

lemma evalPolyForm_apply {m n k : ℕ} (α : PolyForm m n k) (q : PluckerSpace m n)
    (v : Fin k → PluckerSpace m n) :
    evalPolyForm α q v =
      ∑ K : Fin k → PluckerIdx m n, MvPolynomial.eval q (α K) * elemWedge K v := by
  unfold evalPolyForm
  rw [alternatingMap_finset_sum_apply]
  rfl

lemma elemWedge_bound {m n k : ℕ} (K : Fin k → PluckerIdx m n) (v : Fin k → PluckerSpace m n)
    (hv : ∀ a, pluckerNorm (v a) ≤ 1) :
    |elemWedge K v| ≤ (k.factorial : ℝ) := by
  rw [elemWedge_apply, Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ b : Fin k, v (σ b) (K b)|
        ≤ ∑ σ : Equiv.Perm (Fin k), |(Equiv.Perm.sign σ : ℝ) * ∏ b : Fin k, v (σ b) (K b)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        apply Finset.prod_le_one
        · intro b _; exact abs_nonneg _
        · intro b _
          have hsq : (v (σ b) (K b)) ^ 2 ≤ pluckerNormSq (v (σ b)) :=
            Finset.single_le_sum (f := fun I => (v (σ b) I) ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ _)
          have hnsq : pluckerNormSq (v (σ b)) ≤ 1 := by
            have h1 := hv (σ b)
            have h0 : 0 ≤ pluckerNormSq (v (σ b)) := pluckerNormSq_nonneg _
            rw [← Real.sq_sqrt h0]
            have : pluckerNorm (v (σ b)) = Real.sqrt (pluckerNormSq (v (σ b))) := rfl
            nlinarith [Real.sqrt_nonneg (pluckerNormSq (v (σ b)))]
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    _ = (k.factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_one]

/-- Exact expansion of any alternating `k`-form in the elementary Plücker wedges `elemWedge K`. -/
lemma alternatingMap_eq_sum_elemWedge {m n k : ℕ}
    (η : AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k)) (v : Fin k → PluckerSpace m n) :
    η v = ∑ K : Fin k → PluckerIdx m n,
      ((k.factorial : ℝ)⁻¹ * η (fun a => Pi.single (K a) 1)) * elemWedge K v := by
  have hexp : η v = ∑ L : Fin k → PluckerIdx m n,
      (∏ a : Fin k, v a (L a)) * η (fun a => Pi.single (L a) 1) := by
    have hv : v = fun a => ∑ I : PluckerIdx m n, v a I • Pi.single I (1 : ℝ) := by
      funext a I
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    change η.toMultilinearMap (fun a => ∑ I ∈ Finset.univ, v a I • Pi.single I (1 : ℝ)) = _
    rw [MultilinearMap.map_sum_finset]
    congr 1; ext L
    change η (fun a => v a (L a) • Pi.single (L a) 1) = _
    rw [AlternatingMap.map_smul_univ]
    rfl
  have hsum_eq : ∑ K : Fin k → PluckerIdx m n,
      η (fun a => Pi.single (K a) 1) * elemWedge K v = (k.factorial : ℝ) * η v := by
    simp_rw [elemWedge_apply, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hperm_eq : ∀ σ : Equiv.Perm (Fin k),
        ∑ K : Fin k → PluckerIdx m n,
          η (fun a => Pi.single (K a) 1) *
            ((Equiv.Perm.sign σ : ℝ) * ∏ b : Fin k, v (σ b) (K b)) = η v := by
      intro σ
      rw [hexp]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ (fun K => ?_)
      change (η fun a => Pi.single (K a) 1) *
          ((Equiv.Perm.sign σ : ℝ) * ∏ b : Fin k, v (σ b) (K b)) =
        (∏ a : Fin k, v a (K (σ.symm a))) * η (fun a => Pi.single (K (σ.symm a)) 1)
      have hprod : ∏ b : Fin k, v (σ b) (K b) = ∏ a : Fin k, v a (K (σ.symm a)) := by
        refine Fintype.prod_equiv σ _ _ (fun b => ?_)
        simp
      have halt : η (fun a => Pi.single (K (σ.symm a)) 1) =
          (Equiv.Perm.sign σ : ℝ) * η (fun a => Pi.single (K a) 1) := by
        have h := η.map_perm (fun a => Pi.single (K a) 1) σ.symm
        change η (fun a => Pi.single (K (σ.symm a)) 1) =
          (Equiv.Perm.sign σ.symm : ℤ) • η (fun a => Pi.single (K a) 1) at h
        rw [h, Equiv.Perm.sign_symm, zsmul_eq_mul]
      rw [hprod, halt]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] <;> ring
    simp_rw [hperm_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    η v = (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * η v) := by field_simp [hfac]
    _ = (k.factorial : ℝ)⁻¹ * ∑ K : Fin k → PluckerIdx m n,
          η (fun a => Pi.single (K a) 1) * elemWedge K v := by rw [hsum_eq]
    _ = ∑ K : Fin k → PluckerIdx m n,
          ((k.factorial : ℝ)⁻¹ * η (fun a => Pi.single (K a) 1)) * elemWedge K v := by
        rw [Finset.mul_sum]; congr 1; ext K; ring

/-- Orthogonal coordinate projection onto `baseTangentSet m n`. -/
def projBaseTangent (m n : ℕ) : PluckerSpace m n →ₗ[ℝ] PluckerSpace m n where
  toFun v I := if isTangentIdx I then v I else 0
  map_add' u v := by ext I; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma projBaseTangent_mem {m n : ℕ} (v : PluckerSpace m n) :
    projBaseTangent m n v ∈ baseTangentSet m n := by
  intro I hI
  simp [projBaseTangent, hI]

lemma projBaseTangent_of_mem {m n : ℕ} {v : PluckerSpace m n} (hv : v ∈ baseTangentSet m n) :
    projBaseTangent m n v = v := by
  ext I
  simp only [projBaseTangent, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hI
  · rfl
  · exact (hv I hI).symm

lemma projBaseTangent_soAct_comm {m n : ℕ} (hm : 1 ≤ m)
    {h : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ}
    (hh : soAct h (basePoint m n) = basePoint m n) (v : PluckerSpace m n) :
    projBaseTangent m n (soAct h v) = soAct h (projBaseTangent m n v) := by
  -- Split `v = v₁ + v₂` with `v₁ ∈ baseTangentSet` and `v₂ ⊥ baseTangentSet`.
  let v₁ := projBaseTangent m n v
  let v₂ := v - v₁
  have hv₁ : soAct h v₁ ∈ baseTangentSet m n := by
    rw [← tangentSpace_basePoint_eq hm, ← hh, ← mem_tangentSpace_soAct,
      tangentSpace_basePoint_eq hm]
    exact projBaseTangent_mem v
  have hv₂_orth : ∀ w ∈ baseTangentSet m n, v₂ ⬝ᵥ w = 0 := by
    intro w hw
    simp only [dotProduct, v₂, v₁, Pi.sub_apply, projBaseTangent, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_eq_zero
    intro I _
    by_cases hI : isTangentIdx I
    · simp [hI]
    · simp [hI, hw I hI]
  have hso_v₂ : projBaseTangent m n (soAct h v₂) = 0 := by
    ext I
    simp only [projBaseTangent, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hI
    · have heI : Pi.single I (1 : ℝ) ∈ baseTangentSet m n := by
        intro J hJ
        have hJI : J ≠ I := fun heq => hJ (heq ▸ hI)
        simp [Pi.single_eq_of_ne hJI]
      have hinv_mem : soAct h⁻¹ (Pi.single I (1 : ℝ)) ∈ baseTangentSet m n := by
        have hhinv : soAct h⁻¹ (basePoint m n) = basePoint m n := by
          conv_lhs => rw [← hh]
          exact soAct_inv_self h _
        rw [← tangentSpace_basePoint_eq hm, ← hhinv, ← mem_tangentSpace_soAct,
          tangentSpace_basePoint_eq hm]
        exact heI
      have hdot : soAct h v₂ ⬝ᵥ Pi.single I (1 : ℝ) = 0 := by
        rw [← soAct_dotProduct h⁻¹, soAct_inv_self]
        exact hv₂_orth _ hinv_mem
      simpa [dotProduct, Pi.single_apply] using hdot
    · rfl
  have hv_split : v = v₁ + v₂ := (add_sub_cancel v₁ v).symm
  conv_lhs => rw [hv_split, soAct_add, map_add, projBaseTangent_of_mem hv₁, hso_v₂, add_zero]

open Classical in
/-- Continuous `SO(m + n)`-invariant extension of an `SO(m + n)`-invariant form `ω` on `G(m, n)`
to all ambient vectors `E`. -/
noncomputable def extendSOForm {m n k : ℕ} (ω : DiffForm m n k) :
    PluckerSpace m n → AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) :=
  fun p =>
    if hp : p ∈ OrientedGrassmannian m n then
      let g := hp.choose
      ((ω (basePoint m n)).compLinearMap (projBaseTangent m n)).compLinearMap
        (Matrix.mulVecLin (compoundMatrix (g⁻¹).1))
    else 0

lemma extendSOForm_soAct_basePoint {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (v : Fin k → PluckerSpace m n) :
    extendSOForm ω (soAct g (basePoint m n)) v =
      ω (basePoint m n) (fun i => projBaseTangent m n (soAct g⁻¹ (v i))) := by
  have hp : soAct g (basePoint m n) ∈ OrientedGrassmannian m n := ⟨g, rfl⟩
  unfold extendSOForm
  rw [dif_pos hp]
  simp only [AlternatingMap.compLinearMap_apply]
  set g' := hp.choose
  have hg' : soAct g' (basePoint m n) = soAct g (basePoint m n) := hp.choose_spec
  let h := g'⁻¹ * g
  have hh : soAct h (basePoint m n) = basePoint m n := by
    rw [soAct_mul, ← hg', soAct_inv_self]
  have hstep : ∀ i, projBaseTangent m n (soAct g'⁻¹ (v i)) =
      soAct h (projBaseTangent m n (soAct g⁻¹ (v i))) := by
    intro i
    rw [← projBaseTangent_soAct_comm hm hh, ← soAct_mul]
    have hmul : h * g⁻¹ = g'⁻¹ := by simp [h, mul_assoc]
    rw [hmul]
  change ω (basePoint m n) (fun i => projBaseTangent m n (soAct g'⁻¹ (v i))) = _
  simp_rw [hstep]
  have hinv := hω h (basePoint m n) (basePoint_mem_grassmannian m n)
    (fun i => projBaseTangent m n (soAct g⁻¹ (v i)))
    (fun i => by rw [tangentSpace_basePoint_eq hm]; exact projBaseTangent_mem _)
  rw [hh] at hinv
  exact hinv

lemma extendSOForm_eq_on_tangent {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) {p : PluckerSpace m n} (hp : p ∈ OrientedGrassmannian m n)
    (v : Fin k → PluckerSpace m n) (hv : ∀ i, v i ∈ TangentSpace m n p) :
    extendSOForm ω p v = ω p v := by
  rcases hp with ⟨g, rfl⟩
  rw [extendSOForm_soAct_basePoint hm hω g]
  have hv' : ∀ i, soAct g⁻¹ (v i) ∈ baseTangentSet m n := by
    intro i
    rw [← tangentSpace_basePoint_eq hm, mem_tangentSpace_soAct g, soAct_self_inv]
    exact hv i
  simp_rw [fun i => projBaseTangent_of_mem (hv' i)]
  have hinv := hω g⁻¹ (soAct g (basePoint m n)) ⟨g, rfl⟩ v hv
  rw [soAct_inv_self] at hinv
  exact hinv

lemma extendSOForm_soAct {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) (h : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    {p : PluckerSpace m n} (hp : p ∈ OrientedGrassmannian m n)
    (v : Fin k → PluckerSpace m n) :
    extendSOForm ω (soAct h p) (fun i => soAct h (v i)) = extendSOForm ω p v := by
  rcases hp with ⟨g, rfl⟩
  rw [← soAct_mul, extendSOForm_soAct_basePoint hm hω (h * g),
    extendSOForm_soAct_basePoint hm hω g]
  congr 1; funext i
  rw [_root_.mul_inv_rev, soAct_mul, soAct_inv_self]

lemma continuous_extendSOForm_coeff {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) (K : Fin k → PluckerIdx m n) :
    Continuous (fun p : ↥(OrientedGrassmannian m n) =>
      extendSOForm ω p.1 (fun a => Pi.single (K a) 1)) := by
  let f : ↥(OrientedGrassmannian m n) → ℝ :=
    fun p => extendSOForm ω p.1 (fun a => Pi.single (K a) 1)
  let π : ↥(Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) → ↥(OrientedGrassmannian m n) :=
    fun g => ⟨soAct g (basePoint m n), ⟨g, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_soAct_fst (basePoint m n)).subtype_mk _
  have hπ_surj : Function.Surjective π := by rintro ⟨p, g, rfl⟩; exact ⟨g, rfl⟩
  have hfπ_cont : Continuous (f ∘ π) := by
    have heq : f ∘ π = fun g =>
        ∑ L : Fin k → PluckerIdx m n,
          ((k.factorial : ℝ)⁻¹ * ω (basePoint m n) (fun a => Pi.single (L a) 1)) *
            elemWedge L (fun a => projBaseTangent m n (soAct g⁻¹ (Pi.single (K a) 1))) := by
      funext g
      simp only [Function.comp_apply, f, π]
      rw [extendSOForm_soAct_basePoint hm hω g, alternatingMap_eq_sum_elemWedge]
    rw [heq]
    apply continuous_finsetSum
    intro L _
    apply Continuous.mul continuous_const
    simp_rw [elemWedge_apply]
    apply Continuous.matrix_det
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Matrix.of_apply, projBaseTangent, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (continuous_apply (L b)).comp
        ((continuous_soAct_fst (Pi.single (K a) 1)).comp continuous_inv)
    · exact continuous_const
  -- Show `f` is continuous on the compact Hausdorff space `M` via closed preimages:
  rw [continuous_iff_isClosed]
  intro s hs
  have hpre : f ⁻¹' s = π '' ((f ∘ π) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply]
    constructor
    · intro hp; rcases hπ_surj p with ⟨g, rfl⟩; exact ⟨g, hp, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  rw [hpre]
  exact (((hs.preimage hfπ_cont).isCompact).image hπ_cont).isClosed

/-- Linear change of variables `P ↦ P ∘ (soAct g)` on `MvPolynomial`. -/
noncomputable def polyCompSO {m n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) :
    MvPolynomial (PluckerIdx m n) ℝ →ₐ[ℝ] MvPolynomial (PluckerIdx m n) ℝ :=
  MvPolynomial.aeval fun I =>
    ∑ J : PluckerIdx m n, MvPolynomial.C (compoundMatrix g.1 I J) * MvPolynomial.X J

lemma eval_polyCompSO {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (P : MvPolynomial (PluckerIdx m n) ℝ) (q : PluckerSpace m n) :
    MvPolynomial.eval q (polyCompSO g P) = MvPolynomial.eval (soAct g q) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyCompSO]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P I hP =>
    rw [map_mul, map_mul, map_mul, hP]
    congr 1
    simp only [polyCompSO, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, soAct, Matrix.mulVec, dotProduct]

lemma totalDegree_polyCompSO_le' {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (P : MvPolynomial (PluckerIdx m n) ℝ) :
    (polyCompSO g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have hmon : MvPolynomial.monomial s (MvPolynomial.coeff s P) =
      MvPolynomial.C (MvPolynomial.coeff s P) * ∏ I ∈ s.support, (MvPolynomial.X I) ^ (s I) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmon, map_mul, show polyCompSO g (MvPolynomial.C (MvPolynomial.coeff s P)) =
      MvPolynomial.C (MvPolynomial.coeff s P) from MvPolynomial.aeval_C _ _, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ I ∈ s.support, (polyCompSO g (MvPolynomial.X I ^ s I)).totalDegree
        ≤ ∑ I ∈ s.support, s I := by
          apply Finset.sum_le_sum
          intro I _
          rw [map_pow]
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hlin : (polyCompSO g (MvPolynomial.X I)).totalDegree ≤ 1 := by
            simp only [polyCompSO, MvPolynomial.aeval_X]
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
            apply Finset.sup_le
            intro J _
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
          simpa using Nat.mul_le_mul_left (s I) hlin
    _ = s.sum (fun _ e => e) := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

lemma continuous_coeff_polyCompSO {m n : ℕ} (P : MvPolynomial (PluckerIdx m n) ℝ)
    (s : PluckerIdx m n →₀ ℕ) :
    Continuous (fun g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ =>
      MvPolynomial.coeff s (polyCompSO g P)) := by
  induction P using MvPolynomial.induction_on generalizing s with
  | C a =>
    simp only [polyCompSO, MvPolynomial.aeval_C]
    exact continuous_const
  | add P Q hP hQ =>
    simp only [map_add, MvPolynomial.coeff_add]
    exact (hP s).add (hQ s)
  | mul_X P I hP =>
    simp only [map_mul, MvPolynomial.coeff_mul]
    apply continuous_finsetSum
    intro x _
    apply (hP x.1).mul
    simp only [polyCompSO, MvPolynomial.aeval_X, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    apply continuous_finsetSum
    intro J _
    exact (((continuous_apply J).comp ((continuous_apply I).comp
      (continuous_compoundMatrix.comp continuous_subtype_val))).mul continuous_const)

/-- Finite set of all monomials in `PluckerIdx m n →₀ ℕ` of total degree `≤ D`. -/
noncomputable def monoFinset (m n D : ℕ) : Finset (PluckerIdx m n →₀ ℕ) :=
  (Fintype.piFinset fun _ : PluckerIdx m n => Finset.range (D + 1)).image
    Finsupp.equivFunOnFinite.symm

lemma mem_monoFinset_of_totalDegree_le {m n D : ℕ} {P : MvPolynomial (PluckerIdx m n) ℝ}
    (hD : P.totalDegree ≤ D) {s : PluckerIdx m n →₀ ℕ} (hs : s ∈ P.support) :
    s ∈ monoFinset m n D := by
  refine Finset.mem_image.mpr ⟨fun I => s I, ?_, by ext I; simp⟩
  rw [Fintype.mem_piFinset]
  intro I
  rw [Finset.mem_range]
  have hle : s I ≤ s.sum (fun _ e => e) := by
    by_cases hI : I ∈ s.support
    · exact Finset.single_le_sum (f := fun J => s J) (fun _ _ => Nat.zero_le _) hI
    · rw [Finsupp.notMem_support_iff.mp hI]; exact Nat.zero_le _
  have htd := MvPolynomial.le_totalDegree hs
  omega

lemma eq_sum_monoFinset {m n D : ℕ} {P : MvPolynomial (PluckerIdx m n) ℝ}
    (hD : P.totalDegree ≤ D) :
    P = ∑ s ∈ monoFinset m n D, MvPolynomial.monomial s (MvPolynomial.coeff s P) := by
  conv_lhs => rw [P.as_sum]
  apply Finset.sum_subset (fun s hs => mem_monoFinset_of_totalDegree_le hD hs)
  intro s _ hs
  rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]

/-- Pullback of a `PolyForm` by `soAct g`. -/
noncomputable def pullPolyForm {m n k : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) (β : PolyForm m n k) :
    PolyForm m n k :=
  fun L =>
    ∑ K : Fin k → PluckerIdx m n,
      MvPolynomial.C ((k.factorial : ℝ)⁻¹ *
        elemWedge K (fun a => soAct g (Pi.single (L a) 1))) *
      polyCompSO g (β K)

lemma evalPolyForm_pullPolyForm {m n k : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) (β : PolyForm m n k)
    (q : PluckerSpace m n) (v : Fin k → PluckerSpace m n) :
    evalPolyForm (pullPolyForm g β) q v =
      evalPolyForm β (soAct g q) (fun i => soAct g (v i)) := by
  rw [evalPolyForm_apply, evalPolyForm_apply]
  have hrew : ∀ K : Fin k → PluckerIdx m n,
      elemWedge K (fun i => soAct g (v i)) =
        ∑ L : Fin k → PluckerIdx m n,
          ((k.factorial : ℝ)⁻¹ * elemWedge K (fun a => soAct g (Pi.single (L a) 1))) *
            elemWedge L v := by
    intro K
    let η : AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) :=
      (elemWedge K).compLinearMap (Matrix.mulVecLin (compoundMatrix g.1))
    exact alternatingMap_eq_sum_elemWedge η v
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext L
  simp only [pullPolyForm, map_sum, map_mul, MvPolynomial.eval_C, eval_polyCompSO, Finset.sum_mul]
  congr 1; ext K; ring

lemma totalDegree_pullPolyForm_le {m n k : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) (β : PolyForm m n k)
    (L : Fin k → PluckerIdx m n) :
    (pullPolyForm g β L).totalDegree ≤ Finset.univ.sup (fun K => (β K).totalDegree) := by
  unfold pullPolyForm
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro K _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_polyCompSO_le' g (β K)).trans
    (Finset.le_sup (f := fun K => (β K).totalDegree) (Finset.mem_univ K))

lemma continuous_coeff_pullPolyForm {m n k : ℕ} (β : PolyForm m n k)
    (L : Fin k → PluckerIdx m n) (s : PluckerIdx m n →₀ ℕ) :
    Continuous (fun g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ =>
      MvPolynomial.coeff s (pullPolyForm g β L)) := by
  simp only [pullPolyForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  apply continuous_finsetSum
  intro K _
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    simp_rw [elemWedge_apply]
    apply Continuous.matrix_det
    refine continuous_pi fun a => continuous_pi fun b => ?_
    exact (continuous_apply (K b)).comp (continuous_soAct_fst (Pi.single (L a) 1))
  · exact continuous_coeff_polyCompSO (β K) s

/-- Stone-Weierstrass + Haar averaging + finite-dimensional closure: every `SO(m + n)`-invariant
`k`-form on `G(m, n)` restricts from an `SO(m + n)`-invariant polynomial `k`-form. -/
lemma exists_polyForm_of_isSOInvariantForm {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) : IsPolyOnGrassmannian ω := by
  let G := Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haarMeasure K₀
  have _ : MeasureTheory.IsProbabilityMeasure μ := ⟨MeasureTheory.Measure.haarMeasure_self⟩
  have hμ_int : ∀ f : G → ℝ, Continuous f → MeasureTheory.Integrable f μ :=
    fun f hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- Haar average of any `PolyForm β`:
  let haarAvg : PolyForm m n k → PolyForm m n k := fun β L =>
    let D := Finset.univ.sup (fun K => (β K).totalDegree)
    ∑ s ∈ monoFinset m n D,
      MvPolynomial.monomial s (∫ g : G, MvPolynomial.coeff s (pullPolyForm g⁻¹ β L) ∂μ)
  have hhaar_eval : ∀ (β : PolyForm m n k) (q : PluckerSpace m n) (v : Fin k → PluckerSpace m n),
      evalPolyForm (haarAvg β) q v =
        ∫ g : G, evalPolyForm β (soAct g⁻¹ q) (fun i => soAct g⁻¹ (v i)) ∂μ := by
    intro β q v
    let D := Finset.univ.sup (fun K => (β K).totalDegree)
    rw [evalPolyForm_apply]
    simp only [haarAvg, map_sum, MvPolynomial.eval_monomial]
    have hcont : ∀ (L : Fin k → PluckerIdx m n) (s : PluckerIdx m n →₀ ℕ),
        Continuous (fun g : G => MvPolynomial.coeff s (pullPolyForm g⁻¹ β L)) :=
      fun L s => (continuous_coeff_pullPolyForm β L s).comp continuous_inv
    calc
      ∑ L : Fin k → PluckerIdx m n,
          (∑ s ∈ monoFinset m n D,
            (∫ g : G, MvPolynomial.coeff s (pullPolyForm g⁻¹ β L) ∂μ) *
              ∏ I ∈ s.support, q I ^ s I) *
          elemWedge L v
          = ∑ L : Fin k → PluckerIdx m n,
              ∑ s ∈ monoFinset m n D,
                ∫ g : G, (MvPolynomial.coeff s (pullPolyForm g⁻¹ β L) *
                  (∏ I ∈ s.support, q I ^ s I) * elemWedge L v) ∂μ := by
            congr 1; ext L
            rw [Finset.sum_mul]
            congr 1; ext s
            rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
      _ = ∫ g : G, ∑ L : Fin k → PluckerIdx m n,
            ∑ s ∈ monoFinset m n D,
              MvPolynomial.coeff s (pullPolyForm g⁻¹ β L) *
                (∏ I ∈ s.support, q I ^ s I) * elemWedge L v ∂μ := by
            symm
            rw [MeasureTheory.integral_finsetSum]
            · congr 1; ext L
              rw [MeasureTheory.integral_finsetSum]
              intro s _
              exact hμ_int _ (((hcont L s).mul continuous_const).mul continuous_const)
            · intro L _
              apply MeasureTheory.integrable_finsetSum
              intro s _
              exact hμ_int _ (((hcont L s).mul continuous_const).mul continuous_const)
      _ = ∫ g : G, evalPolyForm β (soAct g⁻¹ q) (fun i => soAct g⁻¹ (v i)) ∂μ := by
            congr 1; ext g
            rw [← evalPolyForm_pullPolyForm g⁻¹ β q v, evalPolyForm_apply]
            congr 1; ext L
            rw [← Finset.sum_mul]
            congr 1
            conv_rhs => rw [eq_sum_monoFinset (totalDegree_pullPolyForm_le g⁻¹ β L)]
            simp only [map_sum, MvPolynomial.eval_monomial]
            rfl
  have hhaar_inv : ∀ β : PolyForm m n k, IsSOInvariantPolyForm (haarAvg β) := by
    intro β h q v
    rw [hhaar_eval, hhaar_eval]
    have hfun : (fun g : G =>
        evalPolyForm β (soAct g⁻¹ (soAct h q)) (fun i => soAct g⁻¹ (soAct h (v i)))) =
        fun g : G => evalPolyForm β (soAct (h⁻¹ * g)⁻¹ q) (fun i => soAct (h⁻¹ * g)⁻¹ (v i)) := by
      funext g
      simp only [_root_.mul_inv_rev, inv_inv, soAct_mul]
    rw [hfun]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun g : G => evalPolyForm β (soAct g⁻¹ q) (fun i => soAct g⁻¹ (v i))) h⁻¹
  -- Define the subspace of base-point coefficient vectors achieved by `SO`-invariant `PolyForm`s:
  let toCoeffs : AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) →
      ((Fin k → PluckerIdx m n) → ℝ) :=
    fun η K => η (fun a => Pi.single (K a) 1)
  let ImgC : Submodule ℝ ((Fin k → PluckerIdx m n) → ℝ) :=
    { carrier := { c | ∃ α : PolyForm m n k, IsSOInvariantPolyForm α ∧
        c = toCoeffs (evalPolyForm α (basePoint m n)) }
      add_mem' := by
        rintro _ _ ⟨α₁, hα₁, rfl⟩ ⟨α₂, hα₂, rfl⟩
        refine ⟨α₁ + α₂, ?_, ?_⟩
        · intro g q v
          have hadd : ∀ x y, evalPolyForm (α₁ + α₂) x y =
              evalPolyForm α₁ x y + evalPolyForm α₂ x y := by
            intro x y
            simp only [evalPolyForm_apply, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
          rw [hadd, hadd, hα₁, hα₂]
        · ext K
          simp only [toCoeffs, Pi.add_apply, evalPolyForm_apply, map_add, add_mul,
            Finset.sum_add_distrib]
      zero_mem' := ⟨0, fun _ _ _ => by simp [evalPolyForm], by ext K; simp [toCoeffs, evalPolyForm]⟩
      smul_mem' := by
        rintro r _ ⟨α, hα, rfl⟩
        refine ⟨fun K => r • α K, ?_, ?_⟩
        · intro g q v
          have hsm : ∀ x y, evalPolyForm (fun K => r • α K) x y = r * evalPolyForm α x y := by
            intro x y
            simp only [evalPolyForm_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
              mul_assoc, Finset.mul_sum]
          rw [hsm, hsm, hα]
        · ext K
          simp only [toCoeffs, Pi.smul_apply, smul_eq_mul, evalPolyForm_apply,
            MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_assoc, Finset.mul_sum] }
  have hclosed : IsClosed (ImgC : Set ((Fin k → PluckerIdx m n) → ℝ)) :=
    Submodule.closed_of_finiteDimensional ImgC
  -- Stone-Weierstrass on `C(↥(OrientedGrassmannian m n), ℝ)`:
  let evalAlgHom : MvPolynomial (PluckerIdx m n) ℝ →ₐ[ℝ]
      C(↥(OrientedGrassmannian m n), ℝ) :=
    MvPolynomial.aeval (fun I =>
      ⟨fun p : ↥(OrientedGrassmannian m n) => p.1 I,
        (continuous_apply I).comp continuous_subtype_val⟩)
  have hevalAlgHom_apply : ∀ (P : MvPolynomial (PluckerIdx m n) ℝ)
      (p : ↥(OrientedGrassmannian m n)), evalAlgHom P p = MvPolynomial.eval p.1 P := by
    intro P p
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalAlgHom]
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P I hP => simp [evalAlgHom, map_mul, hP]
  have hsep : evalAlgHom.range.SeparatesPoints := by
    intro p q hpq
    have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    have hex : ∃ I : PluckerIdx m n, p.1 I ≠ q.1 I := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨I, hI⟩
    exact ⟨_, ⟨evalAlgHom (MvPolynomial.X I), ⟨MvPolynomial.X I, rfl⟩, rfl⟩, by
      simpa [hevalAlgHom_apply] using hI⟩
  have hSW := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalAlgHom.range hsep
  -- Show `toCoeffs (extendSOForm ω (basePoint m n)) ∈ closure ImgC`:
  have hmem_clos : toCoeffs (extendSOForm ω (basePoint m n)) ∈
      closure (ImgC : Set ((Fin k → PluckerIdx m n) → ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let Mcard : ℝ := (Fintype.card (Fin k → PluckerIdx m n) : ℝ)
    let Cscale : ℝ := (Mcard + 1) * ((k.factorial : ℝ) + 1)
    have hCpos : 0 < Cscale := by positivity
    let δ : ℝ := ε / (2 * Cscale)
    have hδpos : 0 < δ := by positivity
    -- Approximate each continuous coefficient function `f_K` on `M` within `δ`:
    have hexP : ∀ K : Fin k → PluckerIdx m n,
        ∃ P : MvPolynomial (PluckerIdx m n) ℝ,
          ∀ p : ↥(OrientedGrassmannian m n),
            |MvPolynomial.eval p.1 P -
              (k.factorial : ℝ)⁻¹ * extendSOForm ω p.1 (fun a => Pi.single (K a) 1)| < δ := by
      intro K
      let fK : C(↥(OrientedGrassmannian m n), ℝ) :=
        ⟨fun p => (k.factorial : ℝ)⁻¹ * extendSOForm ω p.1 (fun a => Pi.single (K a) 1),
          continuous_const.mul (continuous_extendSOForm_coeff hm hω K)⟩
      have hfK_mem : fK ∈ (evalAlgHom.range : Set C(↥(OrientedGrassmannian m n), ℝ)) → True :=
        fun _ => trivial
      have hclos : fK ∈ closure (evalAlgHom.range : Set C(↥(OrientedGrassmannian m n), ℝ)) := by
        change fK ∈ evalAlgHom.range.topologicalClosure
        rw [hSW]; trivial
      rcases Metric.mem_closure_iff.mp hclos δ hδpos with ⟨gC, ⟨P, rfl⟩, hdist⟩
      refine ⟨P, fun p => ?_⟩
      have hpt := ContinuousMap.dist_apply_le_dist p (f := fK) (g := evalAlgHom P)
      rw [Real.dist_eq, abs_sub_comm, hevalAlgHom_apply] at hpt
      exact hpt.trans_lt hdist
    choose β hβ using hexP
    let α := haarAvg β
    refine ⟨toCoeffs (evalPolyForm α (basePoint m n)), ⟨α, hhaar_inv β, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro L
    rw [Real.dist_eq, abs_sub_comm]
    dsimp only [toCoeffs, α]
    rw [hhaar_eval β (basePoint m n) (fun a => Pi.single (L a) 1)]
    have hconst_int : extendSOForm ω (basePoint m n) (fun a => Pi.single (L a) 1) =
        ∫ g : G, extendSOForm ω (soAct g⁻¹ (basePoint m n))
          (fun a => soAct g⁻¹ (Pi.single (L a) 1)) ∂μ := by
      have hfun : (fun g : G => extendSOForm ω (soAct g⁻¹ (basePoint m n))
          (fun a => soAct g⁻¹ (Pi.single (L a) 1))) =
          fun _ => extendSOForm ω (basePoint m n) (fun a => Pi.single (L a) 1) := by
        funext g
        exact extendSOForm_soAct hm hω g⁻¹ (basePoint_mem_grassmannian m n) _
      rw [hfun, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [hconst_int]
    have hcont1 : Continuous (fun g : G =>
        evalPolyForm β (soAct g⁻¹ (basePoint m n)) (fun a => soAct g⁻¹ (Pi.single (L a) 1))) := by
      simp_rw [← evalPolyForm_pullPolyForm, evalPolyForm_apply]
      apply continuous_finsetSum
      intro K _
      apply Continuous.mul _ continuous_const
      let D := Finset.univ.sup (fun K' => (β K').totalDegree)
      have heq : (fun g : G => MvPolynomial.eval (basePoint m n) (pullPolyForm g⁻¹ β K)) =
          fun g => ∑ s ∈ monoFinset m n D,
            MvPolynomial.coeff s (pullPolyForm g⁻¹ β K) *
              ∏ I ∈ s.support, (basePoint m n I) ^ s I := by
        funext g
        conv_lhs => rw [eq_sum_monoFinset (totalDegree_pullPolyForm_le g⁻¹ β K)]
        simp only [map_sum, MvPolynomial.eval_monomial]
        rfl
      rw [heq]
      apply continuous_finsetSum
      intro s _
      exact ((continuous_coeff_pullPolyForm β K s).comp continuous_inv).mul continuous_const
    have hcont2 : Continuous (fun g : G =>
        extendSOForm ω (soAct g⁻¹ (basePoint m n)) (fun a => soAct g⁻¹ (Pi.single (L a) 1))) := by
      have hfun : (fun g : G => extendSOForm ω (soAct g⁻¹ (basePoint m n))
          (fun a => soAct g⁻¹ (Pi.single (L a) 1))) =
          fun _ => extendSOForm ω (basePoint m n) (fun a => Pi.single (L a) 1) := by
        funext g; exact extendSOForm_soAct hm hω g⁻¹ (basePoint_mem_grassmannian m n) _
      rw [hfun]; exact continuous_const
    rw [← MeasureTheory.integral_sub (hμ_int _ hcont1) (hμ_int _ hcont2)]
    have hpt_bound : ∀ g : G,
        |evalPolyForm β (soAct g⁻¹ (basePoint m n)) (fun a => soAct g⁻¹ (Pi.single (L a) 1)) -
          extendSOForm ω (soAct g⁻¹ (basePoint m n)) (fun a => soAct g⁻¹ (Pi.single (L a) 1))| ≤
          ε / 2 := by
      intro g
      let p : ↥(OrientedGrassmannian m n) := ⟨soAct g⁻¹ (basePoint m n), ⟨g⁻¹, rfl⟩⟩
      let v : Fin k → PluckerSpace m n := fun a => soAct g⁻¹ (Pi.single (L a) 1)
      have hv_norm : ∀ a, pluckerNorm (v a) ≤ 1 := by
        intro a
        rw [pluckerNorm_soAct]
        have : pluckerNormSq (Pi.single (L a) (1 : ℝ)) = 1 := by
          simp [pluckerNormSq, Pi.single_apply]
        simp [pluckerNorm, this]
      have hexp := alternatingMap_eq_sum_elemWedge (extendSOForm ω p.1) v
      change |evalPolyForm β p.1 v - extendSOForm ω p.1 v| ≤ ε / 2
      rw [hexp, evalPolyForm_apply, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      calc
        |∑ K : Fin k → PluckerIdx m n,
            (MvPolynomial.eval p.1 (β K) -
              (k.factorial : ℝ)⁻¹ * extendSOForm ω p.1 (fun a => Pi.single (K a) 1)) *
            elemWedge K v|
            ≤ ∑ K : Fin k → PluckerIdx m n,
                |(MvPolynomial.eval p.1 (β K) -
                  (k.factorial : ℝ)⁻¹ * extendSOForm ω p.1 (fun a => Pi.single (K a) 1)) *
                elemWedge K v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _K : Fin k → PluckerIdx m n, δ * (k.factorial : ℝ) := by
            apply Finset.sum_le_sum
            intro K _
            rw [abs_mul]
            exact mul_le_mul (hβ K p).le (elemWedge_bound K v hv_norm) (abs_nonneg _) hδpos.le
        _ = Mcard * (δ * (k.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Cscale * δ := by
            have h1 : Mcard ≤ Mcard + 1 := by linarith
            have h2 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) + 1 := by linarith
            have h3 : Mcard * (k.factorial : ℝ) ≤ Cscale :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            nlinarith
        _ = ε / 2 := by
            dsimp only [δ]
            field_simp [hCpos.ne']
    have habs_int : |∫ g : G, (evalPolyForm β (soAct g⁻¹ (basePoint m n))
          (fun a => soAct g⁻¹ (Pi.single (L a) 1)) -
        extendSOForm ω (soAct g⁻¹ (basePoint m n))
          (fun a => soAct g⁻¹ (Pi.single (L a) 1))) ∂μ| ≤ ε / 2 := by
      calc
        |∫ g : G, _ ∂μ|
            ≤ ∫ g : G, |evalPolyForm β (soAct g⁻¹ (basePoint m n))
                (fun a => soAct g⁻¹ (Pi.single (L a) 1)) -
              extendSOForm ω (soAct g⁻¹ (basePoint m n))
                (fun a => soAct g⁻¹ (Pi.single (L a) 1))| ∂μ :=
              MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ _g : G, (ε / 2) ∂μ := by
              apply MeasureTheory.integral_mono
              · exact (hμ_int _ (hcont1.sub hcont2)).abs
              · exact MeasureTheory.integrable_const _
              · exact hpt_bound
        _ = ε / 2 := by
              rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    linarith
  rw [hclosed.closure_eq] at hmem_clos
  rcases hmem_clos with ⟨α, hα_inv, hα_eq⟩
  refine ⟨α, hα_inv, ?_⟩
  intro p hp v hv
  rcases hp with ⟨g, rfl⟩
  have hbase_eq : ∀ w : Fin k → PluckerSpace m n,
      extendSOForm ω (basePoint m n) w = evalPolyForm α (basePoint m n) w := by
    intro w
    rw [alternatingMap_eq_sum_elemWedge (extendSOForm ω (basePoint m n)) w,
      alternatingMap_eq_sum_elemWedge (evalPolyForm α (basePoint m n)) w]
    congr 1; ext K
    have hK := congrFun hα_eq K
    dsimp only [toCoeffs] at hK
    rw [hK]
  rw [← extendSOForm_eq_on_tangent hm hω ⟨g, rfl⟩ v hv]
  have h1 := extendSOForm_soAct hm hω g (basePoint_mem_grassmannian m n)
    (fun i => soAct g⁻¹ (v i))
  simp only [soAct_self_inv] at h1
  rw [h1, hbase_eq]
  have h2 := hα_inv g (basePoint m n) (fun i => soAct g⁻¹ (v i))
  simp only [soAct_self_inv] at h2
  exact h2.symm

/-! ### Section 4: Homogenization and Radial Pullback on the Plücker Cone -/

noncomputable def homPart {m n k : ℕ} (d : ℕ) (α : PolyForm m n k) : PolyForm m n k :=
  fun K => MvPolynomial.homogeneousComponent d (α K)

lemma isHomogeneous_homPart {m n k : ℕ} (d : ℕ) (α : PolyForm m n k) :
    IsHomogeneousPolyForm d (homPart d α) :=
  fun K => MvPolynomial.homogeneousComponent_isHomogeneous d (α K)

lemma eval_smul_of_isHomogeneous {m n d : ℕ} {P : MvPolynomial (PluckerIdx m n) ℝ}
    (hP : P.IsHomogeneous d) (t : ℝ) (q : PluckerSpace m n) :
    MvPolynomial.eval (t • q) P = t ^ d * MvPolynomial.eval q P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ I ∈ s.support, s I = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [hdeg]
  ring

lemma evalPolyForm_smul_base {m n k d : ℕ} {α : PolyForm m n k}
    (hα : IsHomogeneousPolyForm d α) (t : ℝ) (q : PluckerSpace m n)
    (v : Fin k → PluckerSpace m n) :
    evalPolyForm α (t • q) v = t ^ d * evalPolyForm α q v := by
  simp only [evalPolyForm_apply, Finset.mul_sum]
  congr 1; ext K
  rw [eval_smul_of_isHomogeneous (hα K) t q]
  ring

lemma evalPolyForm_smul_vec {m n k : ℕ} (α : PolyForm m n k) (q : PluckerSpace m n)
    (s : ℝ) (v : Fin k → PluckerSpace m n) :
    evalPolyForm α q (fun i => s • v i) = s ^ k * evalPolyForm α q v := by
  have h := (evalPolyForm α q).map_smul_univ (fun _ : Fin k => s) v
  simpa [Finset.prod_const, Finset.card_fin] using h

lemma evalPolyForm_eq_sum_homPart {m n k : ℕ} (α : PolyForm m n k) (D : ℕ)
    (hD : ∀ K, (α K).totalDegree ≤ D) (q : PluckerSpace m n) (v : Fin k → PluckerSpace m n) :
    evalPolyForm α q v = ∑ d ∈ Finset.range (D + 1), evalPolyForm (homPart d α) q v := by
  simp only [evalPolyForm_apply]
  rw [Finset.sum_comm]
  congr 1; ext K
  rw [← Finset.sum_mul]
  congr 1
  have hsum : α K = ∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d (α K) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (α K)]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hD K)))
    intro d _ hd
    rw [Finset.mem_range, not_lt] at hd
    exact MvPolynomial.homogeneousComponent_eq_zero _ _ hd
  conv_lhs => rw [hsum, map_sum]
  rfl

lemma poly_eq_zero_of_forall_pos {P : Polynomial ℝ} (hP : ∀ t : ℝ, 0 < t → P.eval t = 0) :
    P = 0 := by
  by_contra hne
  have hsub : Set.Ioi (0 : ℝ) ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hP t ht
  exact (Set.Ioi_infinite (0 : ℝ)) ((P.roots.toFinset.finite_toSet).subset hsub)

lemma isSOInvariantPolyForm_homPart {m n k : ℕ} {α : PolyForm m n k}
    (hα : IsSOInvariantPolyForm α) (d : ℕ) :
    IsSOInvariantPolyForm (homPart d α) := by
  intro g q v
  let D := max d (Finset.univ.sup (fun K => (α K).totalDegree))
  have hD : ∀ K, (α K).totalDegree ≤ D := fun K =>
    (Finset.le_sup (f := fun K' => (α K').totalDegree) (Finset.mem_univ K)).trans (le_max_right _ _)
  let P₁ : Polynomial ℝ := ∑ r ∈ Finset.range (D + 1),
    Polynomial.C (evalPolyForm (homPart r α) (soAct g q) (fun i => soAct g (v i))) *
      Polynomial.X ^ r
  let P₂ : Polynomial ℝ := ∑ r ∈ Finset.range (D + 1),
    Polynomial.C (evalPolyForm (homPart r α) q v) * Polynomial.X ^ r
  have heq : P₁ - P₂ = 0 := by
    apply poly_eq_zero_of_forall_pos
    intro t _
    simp only [Polynomial.eval_sub, P₁, P₂, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : ∑ r ∈ Finset.range (D + 1),
        evalPolyForm (homPart r α) (soAct g q) (fun i => soAct g (v i)) * t ^ r =
        evalPolyForm α (soAct g (t • q)) (fun i => soAct g (v i)) := by
      rw [soAct_smul, evalPolyForm_eq_sum_homPart α D hD]
      congr 1; ext r
      rw [evalPolyForm_smul_base (isHomogeneous_homPart r α), mul_comm]
    have h2 : ∑ r ∈ Finset.range (D + 1), evalPolyForm (homPart r α) q v * t ^ r =
        evalPolyForm α (t • q) v := by
      rw [evalPolyForm_eq_sum_homPart α D hD]
      congr 1; ext r
      rw [evalPolyForm_smul_base (isHomogeneous_homPart r α), mul_comm]
    rw [h1, h2, hα g (t • q) v, sub_self]
  have hP : P₁ = P₂ := sub_eq_zero.mp heq
  have hcoeff := congrArg (fun P => P.coeff d) hP
  have hd_mem : d ∈ Finset.range (D + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
  simpa [P₁, P₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    hd_mem] using hcoeff

/-- The `SO(m + n)`-invariant quadratic polynomial `∑_I X_I²`. -/
noncomputable def normSqPoly (m n : ℕ) : MvPolynomial (PluckerIdx m n) ℝ :=
  ∑ I : PluckerIdx m n, (MvPolynomial.X I) ^ 2

lemma eval_normSqPoly {m n : ℕ} (q : PluckerSpace m n) :
    MvPolynomial.eval q (normSqPoly m n) = pluckerNormSq q := by
  simp [normSqPoly, pluckerNormSq]

lemma isHomogeneous_normSqPoly (m n : ℕ) : (normSqPoly m n).IsHomogeneous 2 := by
  unfold normSqPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro I _
  simpa [sq] using (MvPolynomial.isHomogeneous_X ℝ I).mul (MvPolynomial.isHomogeneous_X ℝ I)

/-- Radial-derivative polynomial pullback `liftPolyForm β`: evaluates `β` on
`P_q(w) = pluckerNormSq q • w - (q ⬝ᵥ w) • q`. -/
noncomputable def liftPolyForm {m n k : ℕ} (β : PolyForm m n k) : PolyForm m n k :=
  fun L =>
    (k.factorial : ℝ)⁻¹ •
      ∑ K : Fin k → PluckerIdx m n,
        β K *
          Matrix.det (Matrix.of fun a b : Fin k =>
            (if L a = K b then normSqPoly m n else 0) -
              MvPolynomial.X (L a) * MvPolynomial.X (K b))

lemma evalPolyForm_liftPolyForm {m n k : ℕ} (β : PolyForm m n k)
    (q : PluckerSpace m n) (v : Fin k → PluckerSpace m n) :
    evalPolyForm (liftPolyForm β) q v =
      evalPolyForm β q (fun i => pluckerNormSq q • v i - (q ⬝ᵥ v i) • q) := by
  let Pq : PluckerSpace m n →ₗ[ℝ] PluckerSpace m n :=
    { toFun := fun w => pluckerNormSq q • w - (q ⬝ᵥ w) • q
      map_add' := fun u w => by simp [dotProduct_add, smul_add, add_smul]; abel
      map_smul' := fun (c : ℝ) w => by
        ext I; rw [dotProduct_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let η : AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) :=
    (evalPolyForm β q).compLinearMap Pq
  change evalPolyForm (liftPolyForm β) q v = η v
  rw [alternatingMap_eq_sum_elemWedge η v]
  rw [evalPolyForm_apply]
  congr 1; ext L
  congr 1
  simp only [liftPolyForm, η, AlternatingMap.compLinearMap_apply, evalPolyForm_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum, Finset.mul_sum]
  congr 1; ext K
  congr 1
  rw [elemWedge_apply, RingHom.map_det]
  refine congrArg (MvPolynomial.eval q (β K) * ·) (congrArg Matrix.det ?_)
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul,
    MvPolynomial.eval_X, Pq, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Pi.single_apply]
  by_cases h : L a = K b
  · simp [h, eval_normSqPoly]
  · simp [h, Ne.symm h]

lemma isHomogeneous_liftPolyForm' {m n k d : ℕ} {β : PolyForm m n k}
    (hβ : IsHomogeneousPolyForm d β) :
    IsHomogeneousPolyForm (d + 2 * k) (liftPolyForm β) := by
  intro L
  unfold liftPolyForm
  rw [MvPolynomial.smul_eq_C_mul]
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun K _ => by
      refine (hβ K).mul ?_
      rw [Matrix.det_apply']
      apply MvPolynomial.IsHomogeneous.sum
      intro σ _
      have hprod : (∏ j : Fin k,
          ((if L (σ j) = K j then normSqPoly m n else 0) -
            MvPolynomial.X (L (σ j)) * MvPolynomial.X (K j))).IsHomogeneous (2 * k) := by
        have hcard : ∑ _j : Fin k, 2 = 2 * k := by simp [mul_comm]
        rw [← hcard]
        apply MvPolynomial.IsHomogeneous.prod
        intro j _
        apply MvPolynomial.IsHomogeneous.sub
        · split_ifs
          · exact isHomogeneous_normSqPoly m n
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        · exact (MvPolynomial.isHomogeneous_X ℝ _).mul (MvPolynomial.isHomogeneous_X ℝ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      · exact hprod
      · exact hprod.neg)

lemma isSOInvariantPolyForm_liftPolyForm {m n k : ℕ} {β : PolyForm m n k}
    (hβ : IsSOInvariantPolyForm β) : IsSOInvariantPolyForm (liftPolyForm β) := by
  intro g q v
  rw [evalPolyForm_liftPolyForm, evalPolyForm_liftPolyForm]
  have hstep : ∀ i,
      pluckerNormSq (soAct g q) • soAct g (v i) - (soAct g q ⬝ᵥ soAct g (v i)) • soAct g q =
        soAct g (pluckerNormSq q • v i - (q ⬝ᵥ v i) • q) := by
    intro i
    rw [pluckerNormSq_soAct, soAct_dotProduct, sub_eq_add_neg, sub_eq_add_neg, soAct_add,
      soAct_neg, soAct_smul, soAct_smul]
  simp_rw [hstep]
  exact hβ g q _

lemma splitEvenOddPolyForm {m n k : ℕ} {α : PolyForm m n k} (hα : IsSOInvariantPolyForm α) :
    ∃ (βp βm : PolyForm m n k) (dp dm rp rm : ℕ),
      IsSOInvariantPolyForm βp ∧ IsSOInvariantPolyForm βm ∧
      IsHomogeneousPolyForm dp βp ∧ IsHomogeneousPolyForm dm βm ∧
      dp + k = 2 * rp ∧ dm + k = 2 * rm + 1 ∧
      (∀ p : PluckerSpace m n, pluckerNormSq p = 1 → ∀ v,
        evalPolyForm α p v = evalPolyForm βp p v + evalPolyForm βm p v) := by
  let D := Finset.univ.sup (fun K => (α K).totalDegree)
  have hD : ∀ K, (α K).totalDegree ≤ D := fun K =>
    Finset.le_sup (f := fun K' => (α K').totalDegree) (Finset.mem_univ K)
  let dp : ℕ := if Even (D + k) then D else D + 1
  let dm : ℕ := if Even (D + k) then D + 1 else D
  have hdp_ge : D ≤ dp := by dsimp [dp]; split_ifs <;> omega
  have hdm_ge : D ≤ dm := by dsimp [dm]; split_ifs <;> omega
  have hdp_even : Even (dp + k) := by
    dsimp [dp]; split_ifs with h
    · exact h
    · rcases Nat.not_even_iff_odd.mp h with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  have hdm_odd : Odd (dm + k) := by
    dsimp [dm]; split_ifs with h
    · rcases h with ⟨r, hr⟩; exact ⟨r, by omega⟩
    · exact Nat.not_even_iff_odd.mp h
  rcases hdp_even with ⟨rp, hrp⟩
  rcases hdm_odd with ⟨rm, hrm⟩
  let βp : PolyForm m n k := fun K =>
    ∑ d ∈ (Finset.range (D + 1)).filter (fun d => Even (d + k)),
      homPart d α K * (normSqPoly m n) ^ ((dp - d) / 2)
  let βm : PolyForm m n k := fun K =>
    ∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ Even (d + k)),
      homPart d α K * (normSqPoly m n) ^ ((dm - d) / 2)
  refine ⟨βp, βm, dp, dm, rp, rm, ?_, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · -- `IsSOInvariantPolyForm βp`
    intro g q v
    have hev : ∀ (x : PluckerSpace m n) (w : Fin k → PluckerSpace m n),
        evalPolyForm βp x w =
          ∑ d ∈ (Finset.range (D + 1)).filter (fun d => Even (d + k)),
            (pluckerNormSq x) ^ ((dp - d) / 2) * evalPolyForm (homPart d α) x w := by
      intro x w
      simp only [evalPolyForm_apply, βp, map_sum, map_mul, map_pow, eval_normSqPoly, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; ext d
      rw [Finset.mul_sum]
      congr 1; ext K; ring
    rw [hev, hev]
    congr 1; ext d
    rw [pluckerNormSq_soAct, isSOInvariantPolyForm_homPart hα d]
  · -- `IsSOInvariantPolyForm βm`
    intro g q v
    have hev : ∀ (x : PluckerSpace m n) (w : Fin k → PluckerSpace m n),
        evalPolyForm βm x w =
          ∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ Even (d + k)),
            (pluckerNormSq x) ^ ((dm - d) / 2) * evalPolyForm (homPart d α) x w := by
      intro x w
      simp only [evalPolyForm_apply, βm, map_sum, map_mul, map_pow, eval_normSqPoly, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; ext d
      rw [Finset.mul_sum]
      congr 1; ext K; ring
    rw [hev, hev]
    congr 1; ext d
    rw [pluckerNormSq_soAct, isSOInvariantPolyForm_homPart hα d]
  · -- `IsHomogeneousPolyForm dp βp`
    intro K
    apply MvPolynomial.IsHomogeneous.sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    have hdeg : d + 2 * ((dp - d) / 2) = dp := by
      rcases hd.2 with ⟨a, ha⟩
      omega
    have hmul :=
      (isHomogeneous_homPart d α K).mul ((isHomogeneous_normSqPoly m n).pow ((dp - d) / 2))
    rwa [hdeg] at hmul
  · -- `IsHomogeneousPolyForm dm βm`
    intro K
    apply MvPolynomial.IsHomogeneous.sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    have hdeg : d + 2 * ((dm - d) / 2) = dm := by
      rcases Nat.not_even_iff_odd.mp hd.2 with ⟨a, ha⟩
      omega
    have hmul :=
      (isHomogeneous_homPart d α K).mul ((isHomogeneous_normSqPoly m n).pow ((dm - d) / 2))
    rwa [hdeg] at hmul
  · -- Sum equals `evalPolyForm α` on `pluckerNormSq p = 1`
    intro p hp v
    rw [evalPolyForm_eq_sum_homPart α D hD]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1))
      (fun d => Even (d + k)) (fun d => evalPolyForm (homPart d α) p v)
    rw [← hsplit]
    congr 1
    · simp only [evalPolyForm_apply, βp, map_sum, map_mul, map_pow, eval_normSqPoly, hp,
        one_pow, mul_one, Finset.sum_mul]
      rw [Finset.sum_comm]
    · simp only [evalPolyForm_apply, βm, map_sum, map_mul, map_pow, eval_normSqPoly, hp,
        one_pow, mul_one, Finset.sum_mul]
      rw [Finset.sum_comm]

lemma radialPullback_hom_eval {m n k d : ℕ} {β : PolyForm m n k}
    (hβ : IsHomogeneousPolyForm d β) {q : PluckerSpace m n} (hq : 0 < pluckerNormSq q)
    (v : Fin k → PluckerSpace m n) :
    evalPolyForm β (radialProj q) (fun i => fderiv ℝ (radialProj (m := m) (n := n)) q (v i)) =
      (pluckerNorm q)⁻¹ ^ (d + 3 * k) * evalPolyForm (liftPolyForm β) q v := by
  have hnorm_pos : 0 < pluckerNorm q := Real.sqrt_pos.mpr hq
  have hnorm_ne : pluckerNorm q ≠ 0 := hnorm_pos.ne'
  have hnorm_sq : (pluckerNorm q) ^ 2 = pluckerNormSq q := Real.sq_sqrt hq.le
  have hfderiv : ∀ i, fderiv ℝ (radialProj (m := m) (n := n)) q (v i) =
      ((pluckerNorm q)⁻¹ ^ 3) • (pluckerNormSq q • v i - (q ⬝ᵥ v i) • q) := by
    intro i
    rw [fderiv_radialProj_apply hq]
    ext I
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hnorm_sq]
    field_simp [hnorm_ne]
  simp_rw [hfderiv]
  rw [radialProj, evalPolyForm_smul_base hβ, evalPolyForm_smul_vec, evalPolyForm_liftPolyForm,
    ← mul_assoc, ← pow_mul, ← pow_add]

lemma inv_norm_pow_even {m n : ℕ} {q : PluckerSpace m n} (hq : 0 < pluckerNormSq q) (r : ℕ) :
    (pluckerNorm q)⁻¹ ^ (2 * r) = (pluckerNormSq q) ^ (-(r : ℤ)) := by
  have hsq : (pluckerNorm q) ^ 2 = pluckerNormSq q := Real.sq_sqrt hq.le
  rw [pow_mul, inv_pow, hsq, _root_.zpow_neg, zpow_natCast, inv_pow]

lemma inv_norm_pow_odd {m n : ℕ} {q : PluckerSpace m n} (hq : 0 < pluckerNormSq q) (r : ℕ) :
    (pluckerNorm q)⁻¹ ^ (2 * r + 1) = (pluckerNormSq q) ^ (-(r : ℤ)) / pluckerNorm q := by
  rw [pow_succ, inv_norm_pow_even hq r, div_eq_mul_inv]

lemma isAlgebraicOnCone_of_isSOInvariantForm {m n k : ℕ} (hm : 1 ≤ m) {ω : DiffForm m n k}
    (hω : IsSOInvariantForm ω) : IsAlgebraicOnCone ω := by
  rcases exists_polyForm_of_isSOInvariantForm hm hω with ⟨α, hα_inv, hα_eq⟩
  rcases splitEvenOddPolyForm hα_inv with
    ⟨βp, βm, dp, dm, rp, rm, hβp_inv, hβm_inv, hβp_hom, hβm_hom, hdp, hdm, hsum⟩
  refine ⟨liftPolyForm βp, liftPolyForm βm, dp + 2 * k, dm + 2 * k, rp + k, rm + k,
    isSOInvariantPolyForm_liftPolyForm hβp_inv, isSOInvariantPolyForm_liftPolyForm hβm_inv,
    isHomogeneous_liftPolyForm' hβp_hom, isHomogeneous_liftPolyForm' hβm_hom,
    by omega, by omega, ?_⟩
  intro q hq v hv
  rcases hq with ⟨t, ht, p, hp, rfl⟩
  have hq_pos : 0 < pluckerNormSq (t • p) := pluckerNormSq_pos_of_mem_cone ⟨t, ht, p, hp, rfl⟩
  have hrad : radialProj (t • p) = p := radialProj_smul ht hp
  have htan : ∀ i, fderiv ℝ (radialProj (m := m) (n := n)) (t • p) (v i) ∈ TangentSpace m n p := by
    intro i
    rcases (mem_coneTangentSpace_iff hm ht hp (v i)).mp (hv i) with ⟨c, w, hw, hvi⟩
    rw [hvi, fderiv_radialProj_on_cone hm ht hp hw]
    exact tangentSpace_smul hm hp t⁻¹ hw
  unfold radialPullback
  have hp_ev := radialPullback_hom_eval hβp_hom hq_pos v
  have hm_ev := radialPullback_hom_eval hβm_hom hq_pos v
  rw [hrad] at hp_ev hm_ev
  rw [hrad, hα_eq p hp _ htan, hsum p (pluckerNormSq_eq_one_of_mem hp), hp_ev, hm_ev]
  have he1 : dp + 3 * k = 2 * (rp + k) := by omega
  have he2 : dm + 3 * k = 2 * (rm + k) + 1 := by omega
  rw [he1, he2, inv_norm_pow_even hq_pos, inv_norm_pow_odd hq_pos]

lemma isExplicitRationalOnCone_of_isAntipodalEven {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ω : DiffForm m n k} (hω : IsSOInvariantForm ω) (heven : IsAntipodalEven ω) :
    IsExplicitRationalOnCone ω := by
  rcases exists_polyForm_of_isSOInvariantForm hm hω with ⟨α, hα_inv, hα_eq⟩
  rcases splitEvenOddPolyForm hα_inv with
    ⟨βp, βm, dp, dm, rp, rm, hβp_inv, _, hβp_hom, hβm_hom, hdp, hdm, hsum⟩
  have hβp_eq : ∀ p ∈ OrientedGrassmannian m n, ∀ v : Fin k → PluckerSpace m n,
      (∀ i, v i ∈ TangentSpace m n p) → ω p v = evalPolyForm βp p v := by
    intro p hp v hv
    have hp1 : pluckerNormSq p = 1 := pluckerNormSq_eq_one_of_mem hp
    have hnp1 : pluckerNormSq (-p) = 1 := by
      rw [← neg_one_smul ℝ p, pluckerNormSq_smul, hp1]; norm_num
    have h1 : ω p v = evalPolyForm βp p v + evalPolyForm βm p v := by
      rw [hα_eq p hp v hv, hsum p hp1 v]
    have h2 : ω (-p) (fun i => -(v i)) = evalPolyForm βp p v - evalPolyForm βm p v := by
      rw [hα_eq (-p) (neg_mem_grassmannian hm hn hp) (fun i => -(v i))
        (fun i => tangentSpace_neg hm hn (hv i)), hsum (-p) hnp1]
      have hneg_p : (-p : PluckerSpace m n) = (-1 : ℝ) • p := by simp
      have hneg_v : (fun i => -(v i)) = fun i => (-1 : ℝ) • v i := by funext i; simp
      rw [hneg_p, hneg_v, evalPolyForm_smul_base hβp_hom, evalPolyForm_smul_vec,
        evalPolyForm_smul_base hβm_hom, evalPolyForm_smul_vec,
        ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hdp, hdm]
      have hp_pow : (-1 : ℝ) ^ (2 * rp) = 1 := by rw [pow_mul]; norm_num
      have hm_pow : (-1 : ℝ) ^ (2 * rm + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hp_pow, hm_pow]; ring
    rw [heven p hp v hv] at h2
    linarith
  refine ⟨liftPolyForm βp, dp + 2 * k, rp + k, isSOInvariantPolyForm_liftPolyForm hβp_inv,
    isHomogeneous_liftPolyForm' hβp_hom, by omega, ?_⟩
  intro q hq v hv
  rcases hq with ⟨t, ht, p, hp, rfl⟩
  have hq_pos : 0 < pluckerNormSq (t • p) := pluckerNormSq_pos_of_mem_cone ⟨t, ht, p, hp, rfl⟩
  have hrad : radialProj (t • p) = p := radialProj_smul ht hp
  have htan : ∀ i, fderiv ℝ (radialProj (m := m) (n := n)) (t • p) (v i) ∈ TangentSpace m n p := by
    intro i
    rcases (mem_coneTangentSpace_iff hm ht hp (v i)).mp (hv i) with ⟨c, w, hw, hvi⟩
    rw [hvi, fderiv_radialProj_on_cone hm ht hp hw]
    exact tangentSpace_smul hm hp t⁻¹ hw
  unfold radialPullback
  have hp_ev := radialPullback_hom_eval hβp_hom hq_pos v
  rw [hrad] at hp_ev
  rw [hrad, hβp_eq p hp _ htan, hp_ev]
  have he1 : dp + 3 * k = 2 * (rp + k) := by omega
  rw [he1, inv_norm_pow_even hq_pos]

lemma isRationalOnCone_of_isExplicitRationalOnCone {m n k : ℕ} {ω : DiffForm m n k}
    (h : IsExplicitRationalOnCone ω) : IsRationalOnCone ω := by
  rcases h with ⟨α, d, r, _, _, _, heq⟩
  refine ⟨α, fun _ => (normSqPoly m n) ^ r, ?_, ?_⟩
  · intro q hq _
    rw [map_pow, eval_normSqPoly]
    exact pow_ne_zero r (pluckerNormSq_pos_of_mem_cone hq).ne'
  · intro q hq v hv
    rw [heq q hq v hv]
    simp only [evalPolyForm_apply, Finset.mul_sum, map_pow, eval_normSqPoly, _root_.zpow_neg,
      zpow_natCast]
    congr 1; ext K
    ring


/-! ### Section 5: Rationality Converse on the Plücker Cone -/

noncomputable def polyLine {m n : ℕ} (p : PluckerSpace m n)
    (P : MvPolynomial (PluckerIdx m n) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun I => Polynomial.C (p I) * Polynomial.X) P

lemma eval_polyLine {m n : ℕ} (p : PluckerSpace m n)
    (P : MvPolynomial (PluckerIdx m n) ℝ) (t : ℝ) :
    (polyLine p P).eval t = MvPolynomial.eval (t • p) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyLine]
  | add P Q hP hQ =>
    rw [polyLine, map_add, Polynomial.eval_add, ← polyLine, ← polyLine, hP, hQ, map_add]
  | mul_X P I hP =>
    rw [polyLine, map_mul, Polynomial.eval_mul, ← polyLine, hP, map_mul, MvPolynomial.eval_X,
      MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, mul_comm (p I) t]

lemma isAntipodalEven_of_isRationalOnCone {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ω : DiffForm m n k} (hrat : IsRationalOnCone ω) : IsAntipodalEven ω := by
  rcases hrat with ⟨A, B, hB, heq⟩
  intro p hp v hv
  let D : Polynomial ℝ := ∏ K : Fin k → PluckerIdx m n, polyLine p (B K)
  let N : Polynomial ℝ :=
    Polynomial.X ^ k * ∑ K : Fin k → PluckerIdx m n,
      polyLine p (A K) * (∏ L ∈ Finset.univ.erase K, polyLine p (B L)) *
        Polynomial.C (elemWedge K v)
  have hND : ∀ (t : ℝ), t • p ∈ PluckerCone m n →
      (∀ i, t • v i ∈ ConeTangentSpace m n (t • p)) →
      N.eval t = radialPullback ω (t • p) (fun i => t • v i) * D.eval t := by
    intro t htp htv
    rw [heq (t • p) htp (fun i => t • v i) htv]
    have hD_eval : D.eval t = ∏ K : Fin k → PluckerIdx m n, MvPolynomial.eval (t • p) (B K) := by
      simp [D, Polynomial.eval_prod, eval_polyLine]
    have hN_eval : N.eval t =
        t ^ k * ∑ K : Fin k → PluckerIdx m n,
          MvPolynomial.eval (t • p) (A K) *
            (∏ L ∈ Finset.univ.erase K, MvPolynomial.eval (t • p) (B L)) *
            elemWedge K v := by
      simp [N, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_C, eval_polyLine]
    have hwedge : ∀ K, elemWedge K (fun i => t • v i) = t ^ k * elemWedge K v := by
      intro K
      have h := (elemWedge K).map_smul_univ (fun _ : Fin k => t) v
      simpa [Finset.prod_const, Finset.card_fin] using h
    simp_rw [hwedge, hN_eval, hD_eval, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K _
    have hBK : MvPolynomial.eval (t • p) (B K) ≠ 0 := hB (t • p) htp K
    rw [← Finset.mul_prod_erase Finset.univ (fun L => MvPolynomial.eval (t • p) (B L))
      (Finset.mem_univ K)]
    field_simp [hBK]
  have hpoly0 : N - Polynomial.C (ω p v) * D = 0 := by
    apply poly_eq_zero_of_forall_pos
    intro t ht
    have htp : t • p ∈ PluckerCone m n := ⟨t, ht, p, hp, rfl⟩
    have htv : ∀ i, t • v i ∈ ConeTangentSpace m n (t • p) := by
      intro i
      rw [mem_coneTangentSpace_iff hm ht hp]
      exact ⟨0, t • v i, tangentSpace_smul hm hp t (hv i), by simp⟩
    have hpull : radialPullback ω (t • p) (fun i => t • v i) = ω p v := by
      unfold radialPullback
      rw [radialProj_smul ht hp]
      congr 1; funext i
      dsimp only
      have hvi : t • v i = (0 : ℝ) • p + t • v i := by simp
      rw [hvi, fderiv_radialProj_on_cone hm ht hp (tangentSpace_smul hm hp t (hv i)),
        smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hND t htp htv, hpull, sub_self]
  have hneg_eq : N.eval (-1) = ω p v * D.eval (-1) := by
    have := congrArg (fun P : Polynomial ℝ => P.eval (-1)) hpoly0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at this
    linarith
  have hnpM : -p ∈ OrientedGrassmannian m n := neg_mem_grassmannian hm hn hp
  have hnpC : (-1 : ℝ) • p ∈ PluckerCone m n := by
    simpa using mem_cone_of_mem_grassmannian hnpM
  have hnvC : ∀ i, (-1 : ℝ) • v i ∈ ConeTangentSpace m n ((-1 : ℝ) • p) := by
    intro i
    have h1 : (-1 : ℝ) • p = (1 : ℝ) • (-p) := by simp
    rw [h1, mem_coneTangentSpace_iff hm one_pos hnpM]
    exact ⟨0, -(v i), tangentSpace_neg hm hn (hv i), by simp⟩
  have hpull_neg : radialPullback ω ((-1 : ℝ) • p) (fun i => (-1 : ℝ) • v i) =
      ω (-p) (fun i => -(v i)) := by
    unfold radialPullback
    have h1 : (-1 : ℝ) • p = (1 : ℝ) • (-p) := by simp
    rw [h1, radialProj_smul one_pos hnpM]
    congr 1; funext i
    dsimp only
    have hvi : (-1 : ℝ) • v i = (0 : ℝ) • (-p) + -(v i) := by simp
    rw [hvi, fderiv_radialProj_on_cone hm one_pos hnpM (tangentSpace_neg hm hn (hv i))]
    simp
  have hD_neg_ne : D.eval (-1) ≠ 0 := by
    simp only [D, Polynomial.eval_prod, eval_polyLine]
    exact Finset.prod_ne_zero_iff.mpr fun K _ => hB ((-1 : ℝ) • p) hnpC K
  have hneg2 := hND (-1) hnpC hnvC
  rw [hpull_neg, hneg_eq] at hneg2
  exact (mul_right_cancel₀ hD_neg_ne hneg2).symm

/-! ### Section 6: Exact Classification (`Odd m ∧ Odd n`) and Volume Form (`Even (m + n)`) -/

lemma odd_odd_implies_antipodalEven {m n k : ℕ} (hm_odd : Odd m) (hn_odd : Odd n)
    {ω : DiffForm m n k} (hω : IsSOInvariantForm ω) : IsAntipodalEven ω := by
  have heven_mn : Even (m + n) := by
    rcases hm_odd with ⟨a, rfl⟩; rcases hn_odd with ⟨b, rfl⟩; exact ⟨a + b + 1, by omega⟩
  have hneg_mem : (-1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := by
    refine ⟨?_, ?_⟩
    · change (-1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) ∈ Matrix.unitaryGroup (Fin (m + n)) ℝ
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      simp
    · change Matrix.det (-1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one, heven_mn.neg_one_pow]
  let gNeg : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := ⟨-1, hneg_mem⟩
  have hact : ∀ q : PluckerSpace m n, soAct gNeg q = -q := by
    intro q
    have hcomp : compoundMatrix (-1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = -1 := by
      ext I J
      simp only [compoundMatrix, Matrix.of_apply, Matrix.neg_apply]
      have hsub : (-1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).submatrix I.1 J.1 =
          -((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).submatrix I.1 J.1) := by
        ext i j; simp
      rw [hsub, Matrix.det_neg, Fintype.card_fin, hm_odd.neg_one_pow, neg_one_mul]
      have h1 := congrFun (congrFun (compoundMatrix_one (m := m) (n := n)) I) J
      simp only [compoundMatrix, Matrix.of_apply] at h1
      rw [h1]
    unfold soAct
    rw [show gNeg.1 = -1 from rfl, hcomp, Matrix.neg_mulVec, Matrix.one_mulVec]
  intro p hp v hv
  have h := hω gNeg p hp v hv
  simpa [hact] using h

/-- Block-diagonal `(m + n) × (m + n)` matrix `diag(A, B)`. -/
def blockDiagMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < m then 0
      else B ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

lemma blockDiagMat_cast_cast {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    blockDiagMat A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [blockDiagMat, i.isLt, j.isLt]

lemma blockDiagMat_nat_nat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    blockDiagMat A B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by
  have hi : ¬ (m + i.val < m) := by omega
  have hj : ¬ (m + j.val < m) := by omega
  simp [blockDiagMat, hi, hj]

lemma blockDiagMat_cast_nat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockDiagMat A B (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  have hj : ¬ (m + j.val < m) := by omega
  simp [blockDiagMat, i.isLt, hj]

lemma blockDiagMat_nat_cast {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    blockDiagMat A B (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  have hi : ¬ (m + i.val < m) := by omega
  simp [blockDiagMat, hi, j.isLt]

lemma det_blockDiagMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.det (blockDiagMat A B) = A.det * B.det := by
  have hsub : (blockDiagMat A B).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j)
    · simp [blockDiagMat_cast_cast]
    · simp [blockDiagMat_cast_nat]
    · simp [blockDiagMat_nat_cast]
    · simp [blockDiagMat_nat_nat]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (blockDiagMat A B), hsub,
    Matrix.det_fromBlocks_zero₁₂]

lemma compoundMatrix_blockDiag_zero_of_card_ne {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    {I J : PluckerIdx m n}
    (hne : (Finset.univ.filter fun i : Fin m => m ≤ (I.1 i).val).card ≠
      (Finset.univ.filter fun j : Fin m => m ≤ (J.1 j).val).card) :
    compoundMatrix (blockDiagMat A B) I J = 0 := by
  simp only [compoundMatrix, Matrix.of_apply, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hprod0 : ∏ j : Fin m, (blockDiagMat A B).submatrix I.1 J.1 (σ j) j = 0 := by
    by_contra hne0
    have hiff : ∀ j : Fin m, m ≤ (I.1 (σ j)).val ↔ m ≤ (J.1 j).val := by
      intro j
      have hnz : blockDiagMat A B (I.1 (σ j)) (J.1 j) ≠ 0 := by
        intro hz
        exact hne0 (Finset.prod_eq_zero (Finset.mem_univ j) hz)
      constructor <;> intro h <;> by_contra h' <;> apply hnz
      · have h1 : ¬ ((I.1 (σ j)).val < m) := by omega
        have h2 : (J.1 j).val < m := by omega
        simp [blockDiagMat, h1, h2]
      · have h1 : (I.1 (σ j)).val < m := by omega
        have h2 : ¬ ((J.1 j).val < m) := by omega
        simp [blockDiagMat, h1, h2]
    apply hne
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hiff (σ.symm i)).mp (by simpa using hi)
    · intro i₁ _ i₂ _ heq; exact σ.symm.injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff j).mpr hj⟩, by simp⟩
  rw [hprod0, mul_zero]

lemma stab_is_blockDiag {m n : ℕ} (hm : 1 ≤ m)
    {g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hg : soAct g (basePoint m n) = ε • basePoint m n) :
    ∃ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ * A = 1 ∧ A * Aᵀ = 1 ∧ A.det = ε ∧
      Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧ B.det = ε ∧
      g.1 = blockDiagMat A B := by
  let A : Matrix (Fin m) (Fin m) ℝ := g.1.submatrix (Fin.castAdd n) (Fin.castAdd n)
  let B : Matrix (Fin n) (Fin n) ℝ := g.1.submatrix (Fin.natAdd m) (Fin.natAdd m)
  have hp_eq : ∀ J : PluckerIdx m n,
      soAct g (basePoint m n) J = Matrix.det (g.1.submatrix J.1 (stdIdx m n).1) := by
    intro J; simp [soAct, basePoint, compoundMatrix]
  have hAdet : A.det = ε := by
    have h := congrFun hg (stdIdx m n)
    rw [hp_eq (stdIdx m n)] at h
    simpa [basePoint, stdIdx] using h
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (hAdet ▸ hε_ne)
  let Gcol : Matrix (Fin (m + n)) (Fin m) ℝ := g.1.submatrix id (stdIdx m n).1
  let U : Matrix (Fin (m + n)) (Fin m) ℝ := Gcol * A⁻¹
  have hU_top : ∀ i j : Fin m, U (Fin.castAdd n i) j = if i = j then 1 else 0 := by
    intro i j
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAunit
    have h' := congrFun (congrFun hmul i) j
    simpa [U, Gcol, A, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, stdIdx] using h'
  have hU_bot : ∀ (b : Fin n) (a : Fin m), U (Fin.natAdd m b) a = 0 := by
    intro b a
    have hdet1 := det_submatrix_tangentIdx_of_top_id hm U hU_top a b
    have hmat : U.submatrix (tangentIdx a b).1 id =
        g.1.submatrix (tangentIdx a b).1 (stdIdx m n).1 * A⁻¹ := by
      ext i j; simp [U, Gcol, Matrix.mul_apply, Matrix.submatrix_apply]
    have hdet2 : Matrix.det (U.submatrix (tangentIdx a b).1 id) = 0 := by
      rw [hmat, Matrix.det_mul, ← hp_eq (tangentIdx a b), hg]
      have hne : tangentIdx a b ≠ stdIdx m n := by
        intro heq
        have hlast := congrFun (congrArg Subtype.val heq) ⟨m - 1, by omega⟩
        rw [tangentIdx_last hm] at hlast
        exact (castAdd_ne_natAdd ⟨m - 1, by omega⟩ b).symm hlast
      simp [basePoint, Pi.single_eq_of_ne hne]
    rw [hdet2] at hdet1
    have hsign_ne : ((-1 : ℝ) ^ (m - 1 - a.val)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hdet1.symm).resolve_left hsign_ne
  have hC0 : ∀ (b : Fin n) (j : Fin m), g.1 (Fin.natAdd m b) (Fin.castAdd n j) = 0 := by
    intro b j
    have hmul : U * A = Gcol := by
      rw [show U = Gcol * A⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAunit,
        Matrix.mul_one]
    have h' := congrFun (congrFun hmul (Fin.natAdd m b)) j
    simp only [Matrix.mul_apply, hU_bot, zero_mul, Finset.sum_const_zero] at h'
    simpa [Gcol, stdIdx] using h'.symm
  have horth1 : g.1ᵀ * g.1 = 1 := (so_mem_orthogonal g).1
  have horth2 : g.1 * g.1ᵀ = 1 := (so_mem_orthogonal g).2
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    have h := congrFun (congrFun horth1 (Fin.castAdd n i)) (Fin.castAdd n j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.castAdd_inj] at h ⊢
    rw [← h, ← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin m ⊕ Fin n => g.1 (finSumFinEquiv x) (Fin.castAdd n i) *
        g.1 (finSumFinEquiv x) (Fin.castAdd n j))
      (fun k : Fin (m + n) => g.1 k (Fin.castAdd n i) * g.1 k (Fin.castAdd n j)) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hC0, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  have hAAt : A * Aᵀ = 1 := by
    have hinv : Aᵀ = A⁻¹ := by
      calc Aᵀ = Aᵀ * 1 := (Matrix.mul_one _).symm
        _ = Aᵀ * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hAunit]
        _ = (Aᵀ * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = A⁻¹ := by rw [hAtA, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv A hAunit]
  have hD0 : ∀ (i : Fin m) (b : Fin n), g.1 (Fin.castAdd n i) (Fin.natAdd m b) = 0 := by
    intro i b
    have h1 := congrFun (congrFun horth2 (Fin.castAdd n i)) (Fin.castAdd n i)
    have h2 := congrFun (congrFun hAAt i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1 h2
    have hsplit : ∑ k : Fin (m + n), g.1 (Fin.castAdd n i) k * g.1 (Fin.castAdd n i) k =
        (∑ j : Fin m, A i j * A i j) +
        (∑ c : Fin n, (g.1 (Fin.castAdd n i) (Fin.natAdd m c)) ^ 2) := by
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun x : Fin m ⊕ Fin n => g.1 (Fin.castAdd n i) (finSumFinEquiv x) *
          g.1 (Fin.castAdd n i) (finSumFinEquiv x))
        (fun k : Fin (m + n) => g.1 (Fin.castAdd n i) k * g.1 (Fin.castAdd n i) k) (fun _ => rfl)]
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, sq]
      rfl
    rw [hsplit, h2] at h1
    have hsum0 : ∑ c : Fin n, (g.1 (Fin.castAdd n i) (Fin.natAdd m c)) ^ 2 = 0 := by linarith
    have hsq0 : (g.1 (Fin.castAdd n i) (Fin.natAdd m b)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hsq0
  have hBtB : Bᵀ * B = 1 := by
    ext i j
    have h := congrFun (congrFun horth1 (Fin.natAdd m i)) (Fin.natAdd m j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, fin_natAdd_eq_iff] at h ⊢
    rw [← h, ← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin m ⊕ Fin n => g.1 (finSumFinEquiv x) (Fin.natAdd m i) *
        g.1 (finSumFinEquiv x) (Fin.natAdd m j))
      (fun k : Fin (m + n) => g.1 k (Fin.natAdd m i) * g.1 k (Fin.natAdd m j)) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hD0, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  have hBBt : B * Bᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun horth2 (Fin.natAdd m i)) (Fin.natAdd m j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, fin_natAdd_eq_iff] at h ⊢
    rw [← h, ← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin m ⊕ Fin n => g.1 (Fin.natAdd m i) (finSumFinEquiv x) *
        g.1 (Fin.natAdd m j) (finSumFinEquiv x))
      (fun k : Fin (m + n) => g.1 (Fin.natAdd m i) k * g.1 (Fin.natAdd m j) k) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hC0, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  have hg_eq : g.1 = blockDiagMat A B := by
    ext i j
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
      have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi', hj', blockDiagMat_cast_cast]; rfl
    · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
      have hj' : j = Fin.natAdd m ⟨j.val - m, by have := j.isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hi', hj', blockDiagMat_cast_nat, hD0]
    · have hi' : i = Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hi', hj', blockDiagMat_nat_cast, hC0]
    · have hi' : i = Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      have hj' : j = Fin.natAdd m ⟨j.val - m, by have := j.isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hi', hj', blockDiagMat_nat_nat]; rfl
  have hBdet : B.det = ε := by
    have hdet1 : g.1.det = 1 := g.2.2
    rw [hg_eq, det_blockDiagMat, hAdet] at hdet1
    rcases hε with rfl | rfl <;> linarith
  exact ⟨A, B, hAtA, hAAt, hAdet, hBtB, hBBt, hBdet, hg_eq⟩

/-- Linear map identifying `Matrix (Fin n) (Fin m) ℝ` with `baseTangentSet m n`. -/
noncomputable def tanMap {m n : ℕ} (_hm : 1 ≤ m) :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] PluckerSpace m n where
  toFun X I :=
    if h : isTangentIdx I then
      let a := (eq_tangentIdx_of_isTangentIdx h).choose
      let b := (eq_tangentIdx_of_isTangentIdx h).choose_spec.choose
      ((-1 : ℝ) ^ (m - 1 - a.val)) * X b a
    else 0
  map_add' X Y := by
    ext I; dsimp only [Pi.add_apply]
    split_ifs with h
    · simp only [Matrix.add_apply]; ring
    · simp
  map_smul' c X := by
    ext I; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · simp only [Matrix.smul_apply, smul_eq_mul]; ring
    · simp

def tanInv {m n : ℕ} : PluckerSpace m n →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ where
  toFun v := Matrix.of fun b a => ((-1 : ℝ) ^ (m - 1 - a.val)) * v (tangentIdx a b)
  map_add' u v := by ext b a; simp [Matrix.add_apply]; ring
  map_smul' c v := by ext b a; simp [Matrix.smul_apply]; ring

lemma tanMap_apply_tangentIdx {m n : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin m) (b : Fin n) :
    tanMap hm X (tangentIdx a b) = ((-1 : ℝ) ^ (m - 1 - a.val)) * X b a := by
  have h := isTangentIdx_tangentIdx hm a b
  simp only [tanMap, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
  set a' := (eq_tangentIdx_of_isTangentIdx h).choose
  set b' := (eq_tangentIdx_of_isTangentIdx h).choose_spec.choose
  have heq : tangentIdx a b = tangentIdx a' b' :=
    (eq_tangentIdx_of_isTangentIdx h).choose_spec.choose_spec
  have hpair := tangentIdx_injective hm
    (show (fun p : Fin m × Fin n => tangentIdx p.1 p.2) (a, b) =
      (fun p : Fin m × Fin n => tangentIdx p.1 p.2) (a', b') from heq)
  have ha : a' = a := (Prod.mk.inj hpair).1.symm
  have hb : b' = b := (Prod.mk.inj hpair).2.symm
  change ((-1 : ℝ) ^ (m - 1 - a'.val)) * X b' a' = ((-1 : ℝ) ^ (m - 1 - a.val)) * X b a
  rw [ha, hb]

lemma tanMap_mem_baseTangentSet {m n : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin m) ℝ) :
    tanMap hm X ∈ baseTangentSet m n := by
  intro I hI
  simp [tanMap, hI]

lemma tanInv_tanMap {m n : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin m) ℝ) :
    tanInv (tanMap hm X) = X := by
  ext b a
  simp only [tanInv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, tanMap_apply_tangentIdx hm]
  have hsq : ((-1 : ℝ) ^ (m - 1 - a.val)) * ((-1 : ℝ) ^ (m - 1 - a.val)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← mul_assoc, hsq, one_mul]

lemma tanMap_tanInv {m n : ℕ} (hm : 1 ≤ m) (v : PluckerSpace m n) :
    tanMap hm (tanInv v) = projBaseTangent m n v := by
  ext I
  by_cases hI : isTangentIdx I
  · rcases eq_tangentIdx_of_isTangentIdx hI with ⟨a, b, rfl⟩
    rw [tanMap_apply_tangentIdx hm]
    simp only [tanInv, projBaseTangent, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      isTangentIdx_tangentIdx hm, ↓reduceIte]
    have hsq : ((-1 : ℝ) ^ (m - 1 - a.val)) * ((-1 : ℝ) ^ (m - 1 - a.val)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul]
  · simp [tanMap, projBaseTangent, hI]

/-- Action of a block-diagonal `g = diag(A, B) ∈ SO(m + n)` on `tanMap hm X`:
`soAct g (tanMap hm X) = A.det • tanMap hm (B * X * Aᵀ)`. -/
lemma soAct_blockDiag_tanMap {m n : ℕ} (hm : 1 ≤ m)
    {g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hAtA : Aᵀ * A = 1) (hg : g.1 = blockDiagMat A B) (X : Matrix (Fin n) (Fin m) ℝ) :
    soAct g (tanMap hm X) = A.det • tanMap hm (B * X * Aᵀ) := by
  -- Build the `(m + n) × (m + n)` matrix `Umat X = [I_m, 0; X, 0]`!
  let Umat : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    fun Y => Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then (if i.val = j.val then 1 else 0) else 0
      else
        if hj : j.val < m then Y ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩ else 0
  have hUmat_tangent : ∀ (Y : Matrix (Fin n) (Fin m) ℝ) (a : Fin m) (b : Fin n),
      (compoundMatrix (Umat Y) *ᵥ basePoint m n) (tangentIdx a b) =
        tanMap hm Y (tangentIdx a b) := by
    intro Y a b
    rw [tanMap_apply_tangentIdx hm]
    have hlhs : (compoundMatrix (Umat Y) *ᵥ basePoint m n) (tangentIdx a b) =
        Matrix.det ((Umat Y).submatrix (tangentIdx a b).1 (stdIdx m n).1) := by
      simp [basePoint, compoundMatrix]
    rw [hlhs]
    let Ucol : Matrix (Fin (m + n)) (Fin m) ℝ := (Umat Y).submatrix id (stdIdx m n).1
    have hUcol_top : ∀ i j : Fin m, Ucol (Fin.castAdd n i) j = if i = j then 1 else 0 := by
      intro i j
      simp only [Ucol, Umat, Matrix.submatrix_apply, Matrix.of_apply, stdIdx, id_eq,
        Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.ext_iff]
    have hdet := det_submatrix_tangentIdx_of_top_id hm Ucol hUcol_top a b
    have hbot : Ucol (Fin.natAdd m b) a = Y b a := by
      have hb : ¬ (m + b.val < m) := by omega
      simp [Ucol, Umat, stdIdx, hb, a.isLt]
    have hsub_eq : Ucol.submatrix (tangentIdx a b).1 id =
        (Umat Y).submatrix (tangentIdx a b).1 (stdIdx m n).1 := rfl
    rw [hsub_eq, hbot] at hdet
    exact hdet
  have hmul_col : ∀ (i : Fin (m + n)) (j : Fin m),
      (blockDiagMat A B * Umat X) i (Fin.castAdd n j) =
        ((Umat (B * X * Aᵀ)).submatrix id (stdIdx m n).1 * A) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, stdIdx]
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin m ⊕ Fin n => blockDiagMat A B i (finSumFinEquiv x) *
        Umat X (finSumFinEquiv x) (Fin.castAdd n j))
      (fun k : Fin (m + n) => blockDiagMat A B i k * Umat X k (Fin.castAdd n j)) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    by_cases hi : i.val < m
    · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi']
      simp only [blockDiagMat_cast_cast, blockDiagMat_cast_nat, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hL : ∀ k : Fin m, Umat X (Fin.castAdd n k) (Fin.castAdd n j) =
          if k = j then 1 else 0 := by
        intro k; simp only [Umat, Matrix.of_apply, Fin.val_castAdd, k.isLt, j.isLt, ↓reduceDIte,
          Fin.ext_iff]
      have hR : ∀ k : Fin m, Umat (B * X * Aᵀ) (Fin.castAdd n ⟨i.val, hi⟩) (Fin.castAdd n k) =
          if (⟨i.val, hi⟩ : Fin m) = k then 1 else 0 := by
        intro k; simp only [Umat, Matrix.of_apply, Fin.val_castAdd, hi, k.isLt, ↓reduceDIte,
          Fin.ext_iff]
      simp_rw [hL, hR]
      simp
    · have hi' : i = Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hi']
      simp only [blockDiagMat_nat_cast, blockDiagMat_nat_nat, zero_mul,
        Finset.sum_const_zero, zero_add]
      have hL : ∀ c : Fin n, Umat X (Fin.natAdd m c) (Fin.castAdd n j) = X c j := by
        intro c; have hc : ¬ (m + c.val < m) := by omega
        simp only [Umat, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd, hc, j.isLt, ↓reduceDIte,
          Nat.add_sub_cancel_left, Fin.eta]
      have hR : ∀ k : Fin m,
          Umat (B * X * Aᵀ) (Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩)
            (Fin.castAdd n k) = (B * X * Aᵀ) ⟨i.val - m, by have := i.isLt; omega⟩ k := by
        intro k; have hc : ¬ (m + (i.val - m) < m) := by omega
        simp only [Umat, Matrix.of_apply, Fin.val_natAdd, Fin.val_castAdd, hc, k.isLt, ↓reduceDIte,
          Nat.add_sub_cancel_left, Fin.eta]
      simp_rw [hL, hR]
      have hassoc : (B * X * Aᵀ) * A = B * X := by
        rw [Matrix.mul_assoc (B * X), hAtA, Matrix.mul_one]
      have h' := congrFun (congrFun hassoc ⟨i.val - m, by have := i.isLt; omega⟩) j
      simpa [Matrix.mul_apply] using h'.symm
  ext I
  by_cases hI : isTangentIdx I
  · rcases eq_tangentIdx_of_isTangentIdx hI with ⟨a, b, rfl⟩
    have hact_eq : soAct g (tanMap hm X) (tangentIdx a b) =
        (compoundMatrix (blockDiagMat A B) *ᵥ (compoundMatrix (Umat X) *ᵥ basePoint m n))
          (tangentIdx a b) := by
      simp only [soAct, hg, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro J _
      by_cases hJ : isTangentIdx J
      · rcases eq_tangentIdx_of_isTangentIdx hJ with ⟨a', b', rfl⟩
        rw [← hUmat_tangent X a' b']; rfl
      · have hzero : compoundMatrix (blockDiagMat A B) (tangentIdx a b) J = 0 :=
          compoundMatrix_blockDiag_zero_of_card_ne A B (by
            have h1 := isTangentIdx_tangentIdx hm a b
            unfold isTangentIdx at h1 hJ
            omega)
        rw [hzero, zero_mul, zero_mul]
    rw [hact_eq, Matrix.mulVec_mulVec, ← compoundMatrix_mul]
    have hdet : (compoundMatrix (blockDiagMat A B * Umat X) *ᵥ basePoint m n) (tangentIdx a b) =
        Matrix.det ((blockDiagMat A B * Umat X).submatrix (tangentIdx a b).1 (stdIdx m n).1) := by
      simp [basePoint, compoundMatrix]
    rw [hdet]
    have hsub : (blockDiagMat A B * Umat X).submatrix (tangentIdx a b).1 (stdIdx m n).1 =
        (Umat (B * X * Aᵀ)).submatrix (tangentIdx a b).1 (stdIdx m n).1 * A := by
      ext i j
      exact hmul_col ((tangentIdx a b).1 i) j
    rw [hsub, Matrix.det_mul, mul_comm, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hdet2 : Matrix.det ((Umat (B * X * Aᵀ)).submatrix (tangentIdx a b).1 (stdIdx m n).1) =
        (compoundMatrix (Umat (B * X * Aᵀ)) *ᵥ basePoint m n) (tangentIdx a b) := by
      simp [basePoint, compoundMatrix]
    rw [hdet2, hUmat_tangent (B * X * Aᵀ) a b]
  · have hlhs : soAct g (tanMap hm X) I = 0 := by
      simp only [soAct, hg, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro J _
      by_cases hJ : isTangentIdx J
      · have hzero : compoundMatrix (blockDiagMat A B) I J = 0 :=
          compoundMatrix_blockDiag_zero_of_card_ne A B (by
            unfold isTangentIdx at hI hJ; omega)
        rw [hzero, zero_mul]
      · rw [tanMap_mem_baseTangentSet hm X J hJ, mul_zero]
    rw [hlhs, Pi.smul_apply, smul_eq_mul, tanMap_mem_baseTangentSet hm _ I hI, mul_zero]

open Classical in
/-- Transfer any `SO(m) × SO(n)`-invariant alternating `k`-form on `Matrix (Fin n) (Fin m) ℝ`
to an `SO(m + n)`-invariant differential `k`-form on `G(m, n)`. -/
noncomputable def formFromMatAlt {m n k : ℕ}
    (η : AlternatingMap ℝ (Matrix (Fin n) (Fin m) ℝ) ℝ (Fin k)) : DiffForm m n k :=
  fun p =>
    if hp : p ∈ OrientedGrassmannian m n then
      let g := hp.choose
      (η.compLinearMap tanInv).compLinearMap (Matrix.mulVecLin (compoundMatrix (g⁻¹).1))
    else 0

lemma formFromMatAlt_soAct_basePoint {m n k : ℕ} (hm : 1 ≤ m)
    (η : AlternatingMap ℝ (Matrix (Fin n) (Fin m) ℝ) ℝ (Fin k))
    (hη : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ * A = 1 → A * Aᵀ = 1 → A.det = 1 → Bᵀ * B = 1 → B * Bᵀ = 1 → B.det = 1 →
      ∀ X : Fin k → Matrix (Fin n) (Fin m) ℝ, η (fun i => B * X i * Aᵀ) = η X)
    (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (v : Fin k → PluckerSpace m n) :
    formFromMatAlt η (soAct g (basePoint m n)) v =
      η (fun i => tanInv (soAct g⁻¹ (v i))) := by
  have hp : soAct g (basePoint m n) ∈ OrientedGrassmannian m n := ⟨g, rfl⟩
  unfold formFromMatAlt
  rw [dif_pos hp]
  simp only [AlternatingMap.compLinearMap_apply]
  set g' := hp.choose
  have hg' : soAct g' (basePoint m n) = soAct g (basePoint m n) := hp.choose_spec
  let h := g'⁻¹ * g
  have hh : soAct h (basePoint m n) = (1 : ℝ) • basePoint m n := by
    rw [one_smul, soAct_mul, ← hg', soAct_inv_self]
  rcases stab_is_blockDiag hm (Or.inl rfl) hh with
    ⟨A, B, hAtA, hAAt, hAdet, hBtB, hBBt, hBdet, hh_eq⟩
  have hstep : ∀ i, tanInv (soAct g'⁻¹ (v i)) = B * tanInv (soAct g⁻¹ (v i)) * Aᵀ := by
    intro i
    have hmul : g'⁻¹ = h * g⁻¹ := by simp [h, mul_assoc]
    rw [hmul, soAct_mul]
    have hproj : tanInv (soAct h (soAct g⁻¹ (v i))) =
        tanInv (projBaseTangent m n (soAct h (soAct g⁻¹ (v i)))) := by
      rw [← tanMap_tanInv hm, tanInv_tanMap hm]
    rw [hproj, projBaseTangent_soAct_comm hm (by simpa using hh), ← tanMap_tanInv hm,
      soAct_blockDiag_tanMap hm hAtA hh_eq, hAdet, one_smul, tanInv_tanMap hm]
  change η (fun i => tanInv (soAct g'⁻¹ (v i))) = _
  simp_rw [hstep]
  exact hη A B hAtA hAAt hAdet hBtB hBBt hBdet _

lemma isSOInvariantForm_formFromMatAlt {m n k : ℕ} (hm : 1 ≤ m)
    (η : AlternatingMap ℝ (Matrix (Fin n) (Fin m) ℝ) ℝ (Fin k))
    (hη : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ * A = 1 → A * Aᵀ = 1 → A.det = 1 → Bᵀ * B = 1 → B * Bᵀ = 1 → B.det = 1 →
      ∀ X : Fin k → Matrix (Fin n) (Fin m) ℝ, η (fun i => B * X i * Aᵀ) = η X) :
    IsSOInvariantForm (formFromMatAlt η) := by
  intro h p hp v _
  rcases hp with ⟨g, rfl⟩
  rw [← soAct_mul, formFromMatAlt_soAct_basePoint hm η hη (h * g),
    formFromMatAlt_soAct_basePoint hm η hη g]
  congr 1; funext i
  rw [_root_.mul_inv_rev, soAct_mul, soAct_inv_self]

/-- Compute the orientation-reversal action `ω (-p₀) (-tanMap X)` for ANY `SO(m + n)`-invariant
`k`-form `ω` via `flipSO hm hn = diag(A_flip, B_flip)`. -/
def flipA {m : ℕ} (hm : 1 ≤ m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i => if i = ⟨0, hm⟩ then -1 else 1

def flipB {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i = ⟨0, hn⟩ then -1 else 1

lemma flipA_props {m : ℕ} (hm : 1 ≤ m) :
    (flipA hm)ᵀ = flipA hm ∧ flipA hm * flipA hm = 1 ∧ (flipA hm).det = -1 := by
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
  · ext i j
    simp only [flipA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  · rw [flipA, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hm⟩]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma flipB_props {n : ℕ} (hn : 1 ≤ n) :
    (flipB hn)ᵀ = flipB hn ∧ flipB hn * flipB hn = 1 ∧ (flipB hn).det = -1 := by
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
  · ext i j
    simp only [flipB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  · rw [flipB, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma flipSO_eq_blockDiag {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (flipSO hm hn).1 = blockDiagMat (flipA hm) (flipB hn) := by
  ext i j
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
    have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hi', hj', blockDiagMat_cast_cast]
    simp only [flipSO, flipMatrix, flipA, Matrix.diagonal_apply]
    by_cases hij : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩
    · rw [if_pos hij, if_pos (congrArg (Fin.castAdd n) hij)]
      have hlt := castAdd_ne_natAdd (⟨i.val, hi⟩ : Fin m) (⟨0, hn⟩ : Fin n)
      simp only [hlt, or_false, Fin.castAdd_inj]
    · have hne : Fin.castAdd n (⟨i.val, hi⟩ : Fin m) ≠ Fin.castAdd n ⟨j.val, hj⟩ :=
        fun h => hij (Fin.castAdd_inj.mp h)
      rw [if_neg hij, if_neg hne]
  · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
    have hj' : j = Fin.natAdd m ⟨j.val - m, by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hi', hj', blockDiagMat_cast_nat]
    exact Matrix.diagonal_apply_ne _ (castAdd_ne_natAdd _ _)
  · have hi' : i = Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩ := by
      apply Fin.ext; simp; omega
    have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hi', hj', blockDiagMat_nat_cast]
    exact Matrix.diagonal_apply_ne _ (castAdd_ne_natAdd _ _).symm
  · have hi' : i = Fin.natAdd m ⟨i.val - m, by have := i.isLt; omega⟩ := by
      apply Fin.ext; simp; omega
    have hj' : j = Fin.natAdd m ⟨j.val - m, by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hi', hj', blockDiagMat_nat_nat]
    simp only [flipSO, flipMatrix, flipB, Matrix.diagonal_apply]
    by_cases hij : (⟨i.val - m, by have := i.isLt; omega⟩ : Fin n) =
        ⟨j.val - m, by have := j.isLt; omega⟩
    · rw [if_pos hij, if_pos (congrArg (Fin.natAdd m) hij)]
      have hlt := (castAdd_ne_natAdd (⟨0, hm⟩ : Fin m)
        (⟨i.val - m, by have := i.isLt; omega⟩ : Fin n)).symm
      simp only [hlt, false_or, fin_natAdd_eq_iff]
    · have hne : Fin.natAdd m (⟨i.val - m, by have := i.isLt; omega⟩ : Fin n) ≠
          Fin.natAdd m ⟨j.val - m, by have := j.isLt; omega⟩ :=
        fun h => hij (fin_natAdd_eq_iff.mp h)
      rw [if_neg hij, if_neg hne]

lemma antipodal_eval_via_flip {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ω : DiffForm m n k} (hω : IsSOInvariantForm ω)
    (X : Fin k → Matrix (Fin n) (Fin m) ℝ) :
    ω (-basePoint m n) (fun i => -(tanMap hm (X i))) =
      ω (basePoint m n) (fun i => tanMap hm (flipB hn * X i * (flipA hm)ᵀ)) := by
  have hA := flipA_props hm
  have hB := flipB_props hn
  have hAtA : (flipA hm)ᵀ * flipA hm = 1 := by rw [hA.1, hA.2.1]
  have hstep : ∀ i, -(tanMap hm (X i)) =
      soAct (flipSO hm hn) (tanMap hm (flipB hn * X i * (flipA hm)ᵀ)) := by
    intro i
    rw [soAct_blockDiag_tanMap hm hAtA (flipSO_eq_blockDiag hm hn), hA.2.2, neg_one_smul]
    congr 1
    congr 1
    rw [hA.1]
    calc
      X i = (flipB hn * flipB hn) * X i * (flipA hm * flipA hm) := by
        rw [hB.2.1, hA.2.1, Matrix.one_mul, Matrix.mul_one]
      _ = flipB hn * (flipB hn * X i * flipA hm) * flipA hm := by
        simp only [Matrix.mul_assoc]
  rw [← soAct_flipSO_basePoint hm hn]
  simp_rw [hstep]
  exact hω (flipSO hm hn) (basePoint m n) (basePoint_mem_grassmannian m n) _
    (fun i => by rw [tangentSpace_basePoint_eq hm]; exact tanMap_mem_baseTangentSet hm _)

/-! #### Part 6A: Top-Degree Volume Form (`k = m * n`) -/

def matFinEquiv (m n : ℕ) : Fin n × Fin m ≃ Fin (m * n) :=
  finProdFinEquiv.trans (finCongr (mul_comm n m))

def matToVecLin (m n : ℕ) : Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (Fin (m * n) → ℝ) where
  toFun X i := X ((matFinEquiv m n).symm i).1 ((matFinEquiv m n).symm i).2
  invFun v := Matrix.of fun b a => v (matFinEquiv m n (b, a))
  left_inv X := by ext b a; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma matToVecLin_apply_equiv {m n : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (b : Fin n) (a : Fin m) :
    matToVecLin m n X (matFinEquiv m n (b, a)) = X b a := by
  change X ((matFinEquiv m n).symm (matFinEquiv m n (b, a))).1
    ((matFinEquiv m n).symm (matFinEquiv m n (b, a))).2 = X b a
  simp

lemma matToVecLin_symm_apply {m n : ℕ} (v : Fin (m * n) → ℝ) (b : Fin n) (a : Fin m) :
    (matToVecLin m n).symm v b a = v (matFinEquiv m n (b, a)) :=
  rfl

def volMatAlt (m n : ℕ) : AlternatingMap ℝ (Matrix (Fin n) (Fin m) ℝ) ℝ (Fin (m * n)) :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin (m * n))).compLinearMap
    (matToVecLin m n).toLinearMap

lemma detRowAlternating_compLinearMap {N : ℕ} (T : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (v : Fin N → Fin N → ℝ) :
    Matrix.detRowAlternating (fun i => T (v i)) =
      (LinearMap.toMatrix' T).det * Matrix.detRowAlternating v := by
  have hmat : Matrix.of (fun i => T (v i)) = Matrix.of v * (LinearMap.toMatrix' T)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      LinearMap.toMatrix'_apply]
    have hv : v i = ∑ k : Fin N, v i k • Pi.single k (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, map_smul]
  change Matrix.det (Matrix.of fun i => T (v i)) =
    (LinearMap.toMatrix' T).det * Matrix.det (Matrix.of v)
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma volMatAlt_mul {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin (m * n) → Matrix (Fin n) (Fin m) ℝ) :
    volMatAlt m n (fun i => B * X i * Aᵀ) = B.det ^ m * A.det ^ n * volMatAlt m n X := by
  -- Factor `X ↦ B * X * Aᵀ` as `L_B ∘ L_A` where `L_B X = B * X` and `L_A X = X * Aᵀ`.
  let LB : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun Y => B * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let LA : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun Y => Y * Aᵀ
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  let TB : (Fin (m * n) → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) :=
    (matToVecLin m n).toLinearMap.comp (LB.comp (matToVecLin m n).symm.toLinearMap)
  let TA : (Fin (m * n) → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) :=
    (matToVecLin m n).toLinearMap.comp (LA.comp (matToVecLin m n).symm.toLinearMap)
  have hcomp : ∀ Y, matToVecLin m n (B * Y * Aᵀ) = TB (TA (matToVecLin m n Y)) := by
    intro Y
    simp only [TB, TA, LB, LA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  have hdetTB : (LinearMap.toMatrix' TB).det = B.det ^ m := by
    let eB : Fin n × Fin m ≃ Fin (m * n) := matFinEquiv m n
    have hsub : (LinearMap.toMatrix' TB).submatrix eB eB =
        Matrix.blockDiagonal (fun _ : Fin m => B) := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, TB, LB, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, eB, matToVecLin_apply_equiv,
        Matrix.mul_apply, matToVecLin_symm_apply, Matrix.blockDiagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single b₂]
        · simp
        · intro c _ hcb
          have hne : matFinEquiv m n (c, a₁) ≠ matFinEquiv m n (b₂, a₁) :=
            fun h => hcb (Prod.mk.inj ((matFinEquiv m n).injective h)).1
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro c _
        have hne : matFinEquiv m n (c, a₁) ≠ matFinEquiv m n (b₂, a₂) :=
          fun h => ha (Prod.mk.inj ((matFinEquiv m n).injective h)).2
        simp [Pi.single_eq_of_ne hne]
    rw [← Matrix.det_submatrix_equiv_self eB, hsub, Matrix.det_blockDiagonal]
    simp
  have hdetTA : (LinearMap.toMatrix' TA).det = A.det ^ n := by
    let eA : Fin m × Fin n ≃ Fin (m * n) := (Equiv.prodComm (Fin m) (Fin n)).trans (matFinEquiv m n)
    have hsub : (LinearMap.toMatrix' TA).submatrix eA eA =
        Matrix.blockDiagonal (fun _ : Fin n => A) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, TA, LA, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, eA, Equiv.trans_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, matToVecLin_apply_equiv, Matrix.mul_apply,
        Matrix.transpose_apply, matToVecLin_symm_apply, Matrix.blockDiagonal_apply]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a₂]
        · simp
        · intro c _ hca
          have hne : matFinEquiv m n (b₁, c) ≠ matFinEquiv m n (b₁, a₂) :=
            fun h => hca (Prod.mk.inj ((matFinEquiv m n).injective h)).2
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hb, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro c _
        have hne : matFinEquiv m n (b₁, c) ≠ matFinEquiv m n (b₂, a₂) :=
          fun h => hb (Prod.mk.inj ((matFinEquiv m n).injective h)).1
        simp [Pi.single_eq_of_ne hne]
    rw [← Matrix.det_submatrix_equiv_self eA, hsub, Matrix.det_blockDiagonal]
    simp
  simp only [volMatAlt, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap]
  simp_rw [hcomp]
  rw [detRowAlternating_compLinearMap TB, detRowAlternating_compLinearMap TA, hdetTB, hdetTA,
    mul_assoc]

lemma volMatAlt_nonzero (m n : ℕ) :
    volMatAlt m n (fun i => (matToVecLin m n).symm (Pi.single i 1)) = 1 := by
  simp only [volMatAlt, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  have h1 : Matrix.of (fun i : Fin (m * n) => Pi.single i (1 : ℝ)) = 1 := by
    ext i j
    change (Pi.single i (1 : ℝ) : Fin (m * n) → ℝ) j =
      (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℝ) i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  change Matrix.det (Matrix.of fun i : Fin (m * n) => Pi.single i (1 : ℝ)) = 1
  rw [h1, Matrix.det_one]

/-- Every alternating `N`-form on `Fin N → ℝ` is a scalar multiple of `Matrix.detRowAlternating`. -/
lemma alternatingMap_top_eq_smul_det {N : ℕ}
    (η : AlternatingMap ℝ (Fin N → ℝ) ℝ (Fin N)) (v : Fin N → Fin N → ℝ) :
    η v = η (fun i => Pi.single i 1) * Matrix.detRowAlternating v := by
  have hv : v = fun a => ∑ j : Fin N, v a j • Pi.single j (1 : ℝ) := by
    funext a l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  change η.toMultilinearMap (fun a => ∑ j ∈ Finset.univ, v a j • Pi.single j (1 : ℝ)) = _
  rw [MultilinearMap.map_sum_finset]
  have hsub : ∑ f : Fin N → Fin N, η (fun a => v a (f a) • Pi.single (f a) 1) =
      ∑ σ : Equiv.Perm (Fin N), η (fun a => v a (σ a) • Pi.single (σ a) 1) := by
    classical
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun f : Fin N → Fin N => Function.Bijective f)
      (fun f => η (fun a => v a (f a) • Pi.single (f a) 1))
    have hzero : ∑ f : { f : Fin N → Fin N // ¬ Function.Bijective f },
        η (fun a => v a (f.1 a) • Pi.single (f.1 a) 1) = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      have hninj : ¬ Function.Injective f.1 := fun hinj =>
        f.2 (Finite.injective_iff_bijective.mp hinj)
      simp only [Function.Injective, not_forall] at hninj
      rcases hninj with ⟨a₁, a₂, hfeq, hne⟩
      rw [AlternatingMap.map_smul_univ]
      simp only [smul_eq_mul]
      rw [η.map_eq_zero_of_eq _ (by rw [hfeq]) hne, mul_zero]
    rw [← hsplit, hzero, add_zero]
    refine Fintype.sum_equiv
      { toFun := fun ⟨f, hf⟩ => Equiv.ofBijective f hf
        invFun := fun σ => ⟨σ, σ.bijective⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun σ => by ext i; rfl } _ _ (fun _ => rfl)
  have hpi : Fintype.piFinset (fun _ : Fin N => (Finset.univ : Finset (Fin N))) = Finset.univ := by
    ext f; simp
  rw [hpi]
  change ∑ f : Fin N → Fin N, η (fun a => v a (f a) • Pi.single (f a) 1) = _
  rw [hsub]
  change ∑ σ : Equiv.Perm (Fin N), η (fun a => v a (σ a) • Pi.single (σ a) 1) =
      η (fun i => Pi.single i 1) * Matrix.det (Matrix.of v)
  rw [Matrix.det_apply', Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ (fun σ => ?_)
  simp only [Equiv.inv_apply]
  rw [AlternatingMap.map_smul_univ]
  simp only [smul_eq_mul]
  have halt : η (fun a => Pi.single (σ a) 1) =
      (Equiv.Perm.sign σ : ℝ) * η (fun i => Pi.single i 1) := by
    have h := η.map_perm (fun i => Pi.single i 1) σ
    change η (fun a => Pi.single (σ a) 1) =
      (Equiv.Perm.sign σ : ℤ) • η (fun i => Pi.single i 1) at h
    rw [h, zsmul_eq_mul]
  have hprod : ∏ a : Fin N, v a (σ a) = ∏ b : Fin N, v (σ⁻¹ b) b := by
    refine Fintype.prod_equiv σ _ _ (fun a => ?_); simp
  have hinv : (Equiv.Perm.sign σ⁻¹ : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
    rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [halt, hprod, hinv]
  simp only [Matrix.of_apply]
  ring

lemma volume_form_part {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ ω : DiffForm m n (m * n), IsSOInvariantForm ω ∧ IsNonzeroOnGrassmannian ω) ∧
    ∀ ω : DiffForm m n (m * n), IsSOInvariantForm ω → IsNonzeroOnGrassmannian ω →
      (IsAntipodalEven ω ↔ Even (m + n)) := by
  constructor
  · -- Existence of nonzero `SO(m + n)`-invariant volume form
    have hvol_inv : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
        Aᵀ * A = 1 → A * Aᵀ = 1 → A.det = 1 → Bᵀ * B = 1 → B * Bᵀ = 1 → B.det = 1 →
        ∀ X : Fin (m * n) → Matrix (Fin n) (Fin m) ℝ,
          volMatAlt m n (fun i => B * X i * Aᵀ) = volMatAlt m n X := by
      intro A B _ _ hAdet _ _ hBdet X
      rw [volMatAlt_mul, hAdet, hBdet, one_pow, one_pow, one_mul, one_mul]
    refine ⟨formFromMatAlt (volMatAlt m n), isSOInvariantForm_formFromMatAlt hm _ hvol_inv, ?_⟩
    refine ⟨basePoint m n, basePoint_mem_grassmannian m n,
      fun i => tanMap hm ((matToVecLin m n).symm (Pi.single i 1)),
      fun i => by rw [tangentSpace_basePoint_eq hm]; exact tanMap_mem_baseTangentSet hm _, ?_⟩
    have h1 := formFromMatAlt_soAct_basePoint hm (volMatAlt m n) hvol_inv 1
      (fun i => tanMap hm ((matToVecLin m n).symm (Pi.single i 1)))
    simp only [soAct_one, inv_one, tanInv_tanMap hm, volMatAlt_nonzero] at h1
    rw [h1]
    exact one_ne_zero
  · -- Exact parity `(-1)^(m + n)` for every nonzero `SO(m + n)`-invariant `(m * n)`-form
    intro ω hω hnz
    let η : AlternatingMap ℝ (Fin (m * n) → ℝ) ℝ (Fin (m * n)) :=
      ((ω (basePoint m n)).compLinearMap (tanMap hm)).compLinearMap
        (matToVecLin m n).symm.toLinearMap
    let c : ℝ := η (fun i => Pi.single i 1)
    have hω_base : ∀ X : Fin (m * n) → Matrix (Fin n) (Fin m) ℝ,
        ω (basePoint m n) (fun i => tanMap hm (X i)) = c * volMatAlt m n X := by
      intro X
      have h := alternatingMap_top_eq_smul_det η (fun i => matToVecLin m n (X i))
      simpa [η, c, volMatAlt] using h
    have hc_ne : c ≠ 0 := by
      rcases hnz with ⟨p, ⟨g, rfl⟩, v, hv, hvne⟩
      apply fun hc0 => hvne ?_
      have hinv := hω g⁻¹ (soAct g (basePoint m n)) ⟨g, rfl⟩ v hv
      rw [soAct_inv_self] at hinv
      rw [← hinv]
      have hv' : (fun i => soAct g⁻¹ (v i)) = fun i => tanMap hm (tanInv (soAct g⁻¹ (v i))) := by
        funext i
        rw [tanMap_tanInv hm, projBaseTangent_of_mem]
        rw [← tangentSpace_basePoint_eq hm, mem_tangentSpace_soAct g, soAct_self_inv]
        exact hv i
      rw [hv', hω_base, hc0, zero_mul]
    have hflip_val : ∀ X : Fin (m * n) → Matrix (Fin n) (Fin m) ℝ,
        ω (-basePoint m n) (fun i => -(tanMap hm (X i))) =
          (-1 : ℝ) ^ (m + n) * ω (basePoint m n) (fun i => tanMap hm (X i)) := by
      intro X
      rw [antipodal_eval_via_flip hm hn hω, hω_base, hω_base, volMatAlt_mul,
        (flipA_props hm).2.2, (flipB_props hn).2.2, ← pow_add]
      ring
    constructor
    · intro heven
      let X₀ : Fin (m * n) → Matrix (Fin n) (Fin m) ℝ :=
        fun i => (matToVecLin m n).symm (Pi.single i 1)
      have h1 := heven (basePoint m n) (basePoint_mem_grassmannian m n)
        (fun i => tanMap hm (X₀ i))
        (fun i => by rw [tangentSpace_basePoint_eq hm]; exact tanMap_mem_baseTangentSet hm _)
      rw [hflip_val X₀, hω_base X₀, volMatAlt_nonzero, mul_one] at h1
      have hpow : (-1 : ℝ) ^ (m + n) = 1 := by
        have : (-1 : ℝ) ^ (m + n) * c = 1 * c := by simpa using h1
        exact mul_right_cancel₀ hc_ne this
      by_contra hodd
      rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hpow
      norm_num at hpow
    · intro heven p hp v hv
      rcases hp with ⟨g, rfl⟩
      have h1 := hω g⁻¹ (-(soAct g (basePoint m n)))
        (neg_mem_grassmannian hm hn ⟨g, rfl⟩) (fun i => -(v i))
        (fun i => tangentSpace_neg hm hn (hv i))
      have h2 := hω g⁻¹ (soAct g (basePoint m n)) ⟨g, rfl⟩ v hv
      rw [soAct_neg, soAct_inv_self] at h1
      rw [soAct_inv_self] at h2
      rw [← h1, ← h2]
      have hv' : (fun i => soAct g⁻¹ (v i)) = fun i => tanMap hm (tanInv (soAct g⁻¹ (v i))) := by
        funext i
        rw [tanMap_tanInv hm, projBaseTangent_of_mem]
        rw [← tangentSpace_basePoint_eq hm, mem_tangentSpace_soAct g, soAct_self_inv]
        exact hv i
      have hneg_v : (fun i => soAct g⁻¹ (-(v i))) =
          fun i => -(tanMap hm (tanInv (soAct g⁻¹ (v i)))) := by
        funext i
        calc soAct g⁻¹ (-(v i)) = -(soAct g⁻¹ (v i)) := soAct_neg _ _
          _ = -(tanMap hm (tanInv (soAct g⁻¹ (v i)))) := congrArg Neg.neg (congrFun hv' i)
      rw [hneg_v, hv', hflip_val, heven.neg_one_pow, one_mul]

/-! #### Part 6B: Explicit Euler `m`-Form for Even `m = 2 * r ≥ 2` -/

lemma sum_perm_conj_contract {m r : ℕ} (hm_eq : m = 2 * r)
    (A : Matrix (Fin m) (Fin m) ℝ) (M : Fin r → Matrix (Fin m) (Fin m) ℝ) :
    ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) *
      ∏ t : Fin r, (A * M t * Aᵀ) (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
    A.det * ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) *
      ∏ t : Fin r, M t (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) := by
  let ePair : Fin r × Fin 2 ≃ Fin m :=
    (finProdFinEquiv (m := r) (n := 2)).trans (finCongr (by omega : r * 2 = m))
  have hePair0 : ∀ t : Fin r, ePair (t, 0) = ⟨2 * t.val, by omega⟩ := by
    intro t; apply Fin.ext; simp [ePair, finProdFinEquiv]
  have hePair1 : ∀ t : Fin r, ePair (t, 1) = ⟨2 * t.val + 1, by omega⟩ := by
    intro t; apply Fin.ext; simp [ePair, finProdFinEquiv]; omega
  -- Expand each `(A * M t * Aᵀ) i j = ∑ p : Fin m × Fin m, A i p.1 * A j p.2 * M t p.1 p.2`
  have hexp_t : ∀ (τ : Equiv.Perm (Fin m)) (t : Fin r),
      (A * M t * Aᵀ) (τ (ePair (t, 0))) (τ (ePair (t, 1))) =
        ∑ p : Fin m × Fin m,
          A (τ (ePair (t, 0))) p.1 * A (τ (ePair (t, 1))) p.2 * M t p.1 p.2 := by
    intro τ t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    congr 1; ext u
    rw [Finset.sum_mul]
    congr 1; ext v
    ring
  -- Convert `∏ t, ∑ p, ...` into `∑ f : Fin m → Fin m, (∏ a, A (τ a) (f a)) * ∏ t, M t ...`
  let eqFun : (Fin r → Fin m × Fin m) ≃ (Fin m → Fin m) :=
    { toFun := fun g a =>
        if (ePair.symm a).2 = 0 then (g (ePair.symm a).1).1 else (g (ePair.symm a).1).2
      invFun := fun f t => (f (ePair (t, 0)), f (ePair (t, 1)))
      left_inv := fun g => by
        funext t; apply Prod.ext <;> simp
      right_inv := fun f => by
        funext a
        rcases h : ePair.symm a with ⟨t, b⟩
        have ha : a = ePair (t, b) := by rw [← h, Equiv.apply_symm_apply]
        fin_cases b <;> simp [ha] }
  have hstep1 : ∀ τ : Equiv.Perm (Fin m),
      ∏ t : Fin r, (A * M t * Aᵀ) (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
        ∑ f : Fin m → Fin m,
          (∏ a : Fin m, A (τ a) (f a)) *
            ∏ t : Fin r, M t (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩) := by
    intro τ
    simp_rw [← hePair0, ← hePair1, hexp_t, Fintype.prod_sum, Finset.prod_mul_distrib]
    refine Fintype.sum_equiv eqFun _ _ (fun g => ?_)
    congr 1
    · rw [← Fintype.prod_equiv ePair
        (fun x : Fin r × Fin 2 => A (τ (ePair x)) (eqFun g (ePair x)))
        (fun a : Fin m => A (τ a) (eqFun g a)) (fun _ => rfl)]
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro t _
      rw [Fin.prod_univ_two]
      simp [eqFun]
    · apply Finset.prod_congr rfl; intro t _
      simp [eqFun]
  simp_rw [hstep1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin m → Fin m,
      ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) *
        ((∏ a : Fin m, A (τ a) (f a)) *
          ∏ t : Fin r, M t (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩)) =
      Matrix.det (A.submatrix id f) *
        ∏ t : Fin r, M t (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩) := by
    intro f
    rw [Matrix.det_apply', Finset.sum_mul]
    congr 1; ext τ
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  simp_rw [hinner]
  classical
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun f : Fin m → Fin m => Function.Bijective f)
    (fun f => Matrix.det (A.submatrix id f) *
      ∏ t : Fin r, M t (f ⟨2 * t.val, by omega⟩) (f ⟨2 * t.val + 1, by omega⟩))
  have hzero : ∑ f : { f : Fin m → Fin m // ¬ Function.Bijective f },
      Matrix.det (A.submatrix id f.1) *
        ∏ t : Fin r, M t (f.1 ⟨2 * t.val, by omega⟩) (f.1 ⟨2 * t.val + 1, by omega⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    have hninj : ¬ Function.Injective f.1 := fun hinj =>
      f.2 (Finite.injective_iff_bijective.mp hinj)
    simp only [Function.Injective, not_forall] at hninj
    rcases hninj with ⟨j₁, j₂, hfeq, hne⟩
    have hdet0 : Matrix.det (A.submatrix id f.1) = 0 :=
      Matrix.det_zero_of_column_eq hne fun i => by simp [hfeq]
    rw [hdet0, zero_mul]
  rw [← hsplit, hzero, add_zero]
  refine Fintype.sum_equiv
    { toFun := fun ⟨f, hf⟩ => Equiv.ofBijective f hf
      invFun := fun π => ⟨π, π.bijective⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun π => by ext i; rfl } _ _ (fun ⟨f, hf⟩ => ?_)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f hf
  have hdetπ : Matrix.det (A.submatrix id f) = (Equiv.Perm.sign π : ℝ) * A.det := by
    rw [← Matrix.det_transpose (A.submatrix id f), ← Matrix.det_transpose A]
    have hsub : (A.submatrix id f)ᵀ = Aᵀ.submatrix π id := by ext i j; rfl
    rw [hsub, Matrix.det_permute]
  rw [hdetπ]
  have hπ : ∀ x, (Equiv.ofBijective f hf) x = f x := fun _ => rfl
  change (Equiv.Perm.sign π : ℝ) * A.det * ∏ t : Fin r, M t (f _) (f _) =
    A.det * ((Equiv.Perm.sign π : ℝ) * ∏ t : Fin r, M t (π _) (π _))
  simp only [π, hπ]
  ring

def eulerFun {m n r : ℕ} (hm_eq : m = 2 * r)
    (X : Fin m → Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
      ∏ t : Fin r,
        ((X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩))
          (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩)

def eulerMatAlt {m n r : ℕ} (hm_eq : m = 2 * r) :
    AlternatingMap ℝ (Matrix (Fin n) (Fin m) ℝ) ℝ (Fin m) where
  toFun := eulerFun hm_eq
  map_update_add' := by
    intro dec X i Y Z
    have hdec : dec = instDecidableEqFin m := Subsingleton.elim _ _
    subst hdec
    unfold eulerFun
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    rw [← mul_add]
    congr 1
    -- Exactly one `t₀ : Fin r` contains `σ.symm i` (either as `2*t₀` or `2*t₀ + 1`)!
    let k₀ : Fin m := σ.symm i
    let t₀ : Fin r := ⟨k₀.val / 2, by have := k₀.isLt; omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
    have hother : ∀ t ∈ Finset.univ.erase t₀,
        (Function.update X i (Y + Z) (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i (Y + Z) (σ ⟨2 * t.val + 1, by omega⟩) =
        (X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩) ∧
        (Function.update X i Y (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i Y (σ ⟨2 * t.val + 1, by omega⟩) =
        (X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩) ∧
        (Function.update X i Z (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i Z (σ ⟨2 * t.val + 1, by omega⟩) =
        (X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩) := by
      intro t ht
      have hne_t : t.val ≠ k₀.val / 2 := fun h => Finset.ne_of_mem_erase ht (Fin.ext h)
      have hne1 : σ ⟨2 * t.val, by omega⟩ ≠ i := fun h =>
        hne_t (by
          have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
          dsimp [k₀] at this; omega)
      have hne2 : σ ⟨2 * t.val + 1, by omega⟩ ≠ i := fun h =>
        hne_t (by
          have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
          dsimp [k₀] at this; omega)
      simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
    have hprod_eq1 : ∏ t ∈ Finset.univ.erase t₀,
        ((Function.update X i (Y + Z) (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i (Y + Z) (σ ⟨2 * t.val + 1, by omega⟩))
          (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
        ∏ t ∈ Finset.univ.erase t₀,
          ((X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun t ht => by rw [(hother t ht).1]
    have hprod_eq2 : ∏ t ∈ Finset.univ.erase t₀,
        ((Function.update X i Y (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i Y (σ ⟨2 * t.val + 1, by omega⟩))
          (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
        ∏ t ∈ Finset.univ.erase t₀,
          ((X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun t ht => by rw [(hother t ht).2.1]
    have hprod_eq3 : ∏ t ∈ Finset.univ.erase t₀,
        ((Function.update X i Z (σ ⟨2 * t.val, by omega⟩))ᵀ *
          Function.update X i Z (σ ⟨2 * t.val + 1, by omega⟩))
          (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
        ∏ t ∈ Finset.univ.erase t₀,
          ((X (σ ⟨2 * t.val, by omega⟩))ᵀ * X (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun t ht => by rw [(hother t ht).2.2]
    rw [hprod_eq1, hprod_eq2, hprod_eq3, ← add_mul]
    congr 1
    by_cases hpar : k₀.val % 2 = 0
    · have heq1 : σ ⟨2 * t₀.val, by omega⟩ = i := by
        have : (⟨2 * t₀.val, by omega⟩ : Fin m) = k₀ := Fin.ext (by dsimp [t₀]; omega)
        rw [this]; exact Equiv.apply_symm_apply σ i
      have hne2 : σ ⟨2 * t₀.val + 1, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
        dsimp [t₀, k₀] at this; omega
      simp [heq1, Function.update_self, Function.update_of_ne hne2, Matrix.transpose_add,
        Matrix.add_mul]
    · have heq2 : σ ⟨2 * t₀.val + 1, by omega⟩ = i := by
        have : (⟨2 * t₀.val + 1, by omega⟩ : Fin m) = k₀ := Fin.ext (by dsimp [t₀]; omega)
        rw [this]; exact Equiv.apply_symm_apply σ i
      have hne1 : σ ⟨2 * t₀.val, by omega⟩ ≠ i := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
        dsimp [t₀, k₀] at this; omega
      simp [heq2, Function.update_self, Function.update_of_ne hne1, Matrix.mul_add]
  map_update_smul' := by
    intro dec X i c Y
    have hdec : dec = instDecidableEqFin m := Subsingleton.elim _ _
    subst hdec
    unfold eulerFun
    simp only [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    have hmul : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ∏ t : Fin r,
          ((Function.update X i (c • Y) (σ ⟨2 * t.val, by omega⟩))ᵀ *
            Function.update X i (c • Y) (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
        c * ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
          ∏ t : Fin r,
            ((Function.update X i Y (σ ⟨2 * t.val, by omega⟩))ᵀ *
              Function.update X i Y (σ ⟨2 * t.val + 1, by omega⟩))
              (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩)) := by
      let k₀ : Fin m := σ.symm i
      let t₀ : Fin r := ⟨k₀.val / 2, by have := k₀.isLt; omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
      have hother : ∀ t ∈ Finset.univ.erase t₀,
          (Function.update X i (c • Y) (σ ⟨2 * t.val, by omega⟩))ᵀ *
            Function.update X i (c • Y) (σ ⟨2 * t.val + 1, by omega⟩) =
          (Function.update X i Y (σ ⟨2 * t.val, by omega⟩))ᵀ *
            Function.update X i Y (σ ⟨2 * t.val + 1, by omega⟩) := by
        intro t ht
        have hne_t : t.val ≠ k₀.val / 2 := fun h => Finset.ne_of_mem_erase ht (Fin.ext h)
        have hne1 : σ ⟨2 * t.val, by omega⟩ ≠ i := fun h =>
          hne_t (by
            have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
            dsimp [k₀] at this; omega)
        have hne2 : σ ⟨2 * t.val + 1, by omega⟩ ≠ i := fun h =>
          hne_t (by
            have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
            dsimp [k₀] at this; omega)
        simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
      have hprod_eq : ∏ t ∈ Finset.univ.erase t₀,
          ((Function.update X i (c • Y) (σ ⟨2 * t.val, by omega⟩))ᵀ *
            Function.update X i (c • Y) (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) =
          ∏ t ∈ Finset.univ.erase t₀,
            ((Function.update X i Y (σ ⟨2 * t.val, by omega⟩))ᵀ *
              Function.update X i Y (σ ⟨2 * t.val + 1, by omega⟩))
              (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) :=
        Finset.prod_congr rfl fun t ht => by rw [hother t ht]
      rw [hprod_eq]
      by_cases hpar : k₀.val % 2 = 0
      · have heq1 : σ ⟨2 * t₀.val, by omega⟩ = i := by
          have : (⟨2 * t₀.val, by omega⟩ : Fin m) = k₀ := Fin.ext (by dsimp [t₀]; omega)
          rw [this]; exact Equiv.apply_symm_apply σ i
        have hne2 : σ ⟨2 * t₀.val + 1, by omega⟩ ≠ i := fun h => by
          have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
          dsimp [t₀, k₀] at this; omega
        simp only [heq1, Function.update_self, Function.update_of_ne hne2,
          Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        ring
      · have heq2 : σ ⟨2 * t₀.val + 1, by omega⟩ = i := by
          have : (⟨2 * t₀.val + 1, by omega⟩ : Fin m) = k₀ := Fin.ext (by dsimp [t₀]; omega)
          rw [this]; exact Equiv.apply_symm_apply σ i
        have hne1 : σ ⟨2 * t₀.val, by omega⟩ ≠ i := fun h => by
          have := congrArg Fin.val (σ.injective (h.trans (Equiv.apply_symm_apply σ i).symm))
          dsimp [t₀, k₀] at this; omega
        simp only [heq2, Function.update_self, Function.update_of_ne hne1,
          Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        ring
    exact hmul
  map_eq_zero_of_eq' := by
    intro X i j hXij hij
    have hneg : eulerFun hm_eq X = -eulerFun hm_eq X := by
      unfold eulerFun
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ (fun σ => ?_)
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro τ _
      simp only [Equiv.coe_mulLeft, map_mul, Equiv.Perm.sign_swap hij, Units.val_mul,
        Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
      have hXswap : ∀ a : Fin m, X ((Equiv.swap i j * σ) a) = X (σ a) := by
        intro a
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases h1 : σ a = i
        · rw [h1, Equiv.swap_apply_left, hXij]
        · by_cases h2 : σ a = j
          · rw [h2, Equiv.swap_apply_right, hXij]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp_rw [hXswap]
      ring
    linarith

lemma eulerMatAlt_mul {m n r : ℕ} (hm_eq : m = 2 * r)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hBtB : Bᵀ * B = 1) (X : Fin m → Matrix (Fin n) (Fin m) ℝ) :
    eulerMatAlt hm_eq (fun i => B * X i * Aᵀ) = A.det * eulerMatAlt hm_eq X := by
  change eulerFun hm_eq (fun i => B * X i * Aᵀ) = A.det * eulerFun hm_eq X
  unfold eulerFun
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  have hgram : ∀ u v : Fin m, (B * X u * Aᵀ)ᵀ * (B * X v * Aᵀ) = A * ((X u)ᵀ * X v) * Aᵀ := by
    intro u v
    calc
      (B * X u * Aᵀ)ᵀ * (B * X v * Aᵀ)
          = (A * (X u)ᵀ * Bᵀ) * (B * X v * Aᵀ) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A * (X u)ᵀ * (Bᵀ * B) * X v * Aᵀ := by
            simp [Matrix.mul_assoc]
      _ = A * ((X u)ᵀ * X v) * Aᵀ := by
            rw [hBtB, Matrix.mul_one]; simp [Matrix.mul_assoc]
  simp_rw [hgram]
  have hpull : ∀ f : Equiv.Perm (Fin m) → ℝ,
      ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign τ : ℝ) * f τ) =
        (Equiv.Perm.sign σ : ℝ) * ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) * f τ :=
    fun f => (Finset.mul_sum _ _ _).symm
  simp_rw [mul_assoc (Equiv.Perm.sign σ : ℝ)]
  rw [hpull, hpull, sum_perm_conj_contract hm_eq A]
  ring

lemma eulerMatAlt_nonzero {m n r : ℕ} (hm_eq : m = 2 * r) (hn : 1 ≤ n) :
    eulerMatAlt hm_eq (fun a : Fin m =>
      Matrix.of fun b c => if b = ⟨0, hn⟩ ∧ c = a then (1 : ℝ) else 0) = (m.factorial : ℝ) := by
  let E : Fin m → Matrix (Fin n) (Fin m) ℝ :=
    fun a => Matrix.of fun b c => if b = ⟨0, hn⟩ ∧ c = a then 1 else 0
  have hgram : ∀ u v p q : Fin m,
      ((E u)ᵀ * E v) p q = if p = u ∧ q = v then 1 else 0 := by
    intro u v p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · by_cases hp : p = u <;> by_cases hq : q = v <;> simp [hp, hq]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  change eulerFun hm_eq E = (m.factorial : ℝ)
  unfold eulerFun
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ∏ t : Fin r,
          ((E (σ ⟨2 * t.val, by omega⟩))ᵀ * E (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) = 1 := by
    intro σ
    rw [Finset.sum_eq_single σ]
    · have hprod1 : ∏ t : Fin r,
          ((E (σ ⟨2 * t.val, by omega⟩))ᵀ * E (σ ⟨2 * t.val + 1, by omega⟩))
            (σ ⟨2 * t.val, by omega⟩) (σ ⟨2 * t.val + 1, by omega⟩) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        rw [hgram]; simp
      rw [hprod1, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · intro τ _ hτσ
      have hprod0 : ∏ t : Fin r,
          ((E (σ ⟨2 * t.val, by omega⟩))ᵀ * E (σ ⟨2 * t.val + 1, by omega⟩))
            (τ ⟨2 * t.val, by omega⟩) (τ ⟨2 * t.val + 1, by omega⟩) = 0 := by
        have hex : ∃ a : Fin m, τ a ≠ σ a := by
          by_contra hall; push Not at hall; exact hτσ (Equiv.ext hall)
        rcases hex with ⟨a, ha⟩
        let t₀ : Fin r := ⟨a.val / 2, by have := a.isLt; omega⟩
        apply Finset.prod_eq_zero (Finset.mem_univ t₀)
        rw [hgram]
        by_cases hpar : a.val % 2 = 0
        · have heq : (⟨2 * t₀.val, by omega⟩ : Fin m) = a := Fin.ext (by dsimp [t₀]; omega)
          rw [heq]; simp [ha]
        · have heq : (⟨2 * t₀.val + 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp [t₀]; omega)
          rw [heq]; simp [ha]
      rw [hprod0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma exists_non_antipodalEven_of_even_m {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm_even : Even m) :
    ∃ ω : DiffForm m n m, IsSOInvariantForm ω ∧ ¬ IsAntipodalEven ω := by
  rcases hm_even with ⟨r, hr⟩
  have hm_eq : m = 2 * r := by omega
  have heuler_inv : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ * A = 1 → A * Aᵀ = 1 → A.det = 1 → Bᵀ * B = 1 → B * Bᵀ = 1 → B.det = 1 →
      ∀ X : Fin m → Matrix (Fin n) (Fin m) ℝ,
        eulerMatAlt hm_eq (fun i => B * X i * Aᵀ) = eulerMatAlt hm_eq X := by
    intro A B _ _ hAdet hBtB _ _ X
    rw [eulerMatAlt_mul hm_eq A B hBtB, hAdet, one_mul]
  let ω := formFromMatAlt (eulerMatAlt (n := n) hm_eq)
  refine ⟨ω, isSOInvariantForm_formFromMatAlt hm _ heuler_inv, ?_⟩
  intro heven
  let E : Fin m → Matrix (Fin n) (Fin m) ℝ :=
    fun a => Matrix.of fun b c => if b = ⟨0, hn⟩ ∧ c = a then 1 else 0
  have h1 := heven (basePoint m n) (basePoint_mem_grassmannian m n)
    (fun i => tanMap hm (E i))
    (fun i => by rw [tangentSpace_basePoint_eq hm]; exact tanMap_mem_baseTangentSet hm _)
  rw [antipodal_eval_via_flip hm hn (isSOInvariantForm_formFromMatAlt hm _ heuler_inv)] at h1
  have hev_base : ∀ X : Fin m → Matrix (Fin n) (Fin m) ℝ,
      ω (basePoint m n) (fun i => tanMap hm (X i)) = eulerMatAlt hm_eq X := by
    intro X
    have h := formFromMatAlt_soAct_basePoint hm (eulerMatAlt (n := n) hm_eq) heuler_inv 1
      (fun i => tanMap hm (X i))
    simpa [ω, soAct_one, inv_one, tanInv_tanMap hm] using h
  rw [hev_base, hev_base] at h1
  have hBtB : (flipB hn)ᵀ * flipB hn = 1 := by rw [(flipB_props hn).1, (flipB_props hn).2.1]
  rw [eulerMatAlt_mul hm_eq (flipA hm) (flipB hn) hBtB, (flipA_props hm).2.2,
    eulerMatAlt_nonzero hm_eq hn] at h1
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  linarith

end OMA.P_mo_258179

open OMA.S_mo_258179 OMA.P_mo_258179 in
theorem OMA.solution : type_of% @OMA.S_mo_258179.main := by
  intro m n hm hn
  have hrat_iff : ∀ (k : ℕ) (ω : DiffForm m n k), IsSOInvariantForm ω →
      (IsRationalOnCone ω ↔ IsAntipodalEven ω) ∧
      (IsAntipodalEven ω → IsExplicitRationalOnCone ω) := by
    intro k ω hω
    have hexp : IsAntipodalEven ω → IsExplicitRationalOnCone ω :=
      isExplicitRationalOnCone_of_isAntipodalEven hm hn hω
    exact ⟨⟨isAntipodalEven_of_isRationalOnCone hm hn,
      fun h => isRationalOnCone_of_isExplicitRationalOnCone (hexp h)⟩, hexp⟩
  have hvol := volume_form_part hm hn
  refine ⟨?_, hrat_iff, ?_, ?_⟩
  · intro k ω hω
    exact ⟨exists_polyForm_of_isSOInvariantForm hm hω,
      isAlgebraicOnCone_of_isSOInvariantForm hm hω⟩
  · constructor
    · intro hall
      by_cases hm_even : Even m
      · exfalso
        rcases exists_non_antipodalEven_of_even_m hm hn hm_even with ⟨ω, hω, hne⟩
        exact hne ((hrat_iff m ω hω).1.mp (hall m ω hω))
      · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
        refine ⟨hm_odd, ?_⟩
        by_contra hn_not_odd
        have hn_even : Even n := Nat.not_odd_iff_even.mp hn_not_odd
        have hmn_odd : ¬ Even (m + n) := by
          rcases hm_odd with ⟨a, rfl⟩; rcases hn_even with ⟨b, rfl⟩
          intro ⟨c, hc⟩; omega
        rcases hvol.1 with ⟨ω, hω, hnz⟩
        have hrat := hall (m * n) ω hω
        exact hmn_odd ((hvol.2 ω hω hnz).mp ((hrat_iff (m * n) ω hω).1.mp hrat))
    · rintro ⟨hm_odd, hn_odd⟩ k ω hω
      exact (hrat_iff k ω hω).1.mpr (odd_odd_implies_antipodalEven hm_odd hn_odd hω)
  · refine ⟨hvol.1, fun ω hω hnz => ?_⟩
    rw [(hrat_iff (m * n) ω hω).1]
    exact hvol.2 ω hω hnz
