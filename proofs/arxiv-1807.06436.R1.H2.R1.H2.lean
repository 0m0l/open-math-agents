import OMAReductions.R_arxiv_1807_06436_R1_H2_R1

-- Credit: @devallibus

/-!
# Proof of `OMA.R_arxiv_1807_06436_R1_H2_R1.H2` (SMP Block-Packing & Cycle Supergraph Bridge)

We prove `OMA.R_arxiv_1807_06436_R1_H2_R1.H2` (`arXiv:1511.06705`, Theorems 34, 36, and 48):
pairwise vertex-disjoint SSP blocks and cycles `C_{k+3}` in any graph `G` on `Fin n` (`1 ≤ n`)
satisfy `q G + (L.map Prod.snd).sum ≤ n`.

1. **Section 1**: Polynomial annihilator bounds, `card_roots_aeval_le` via polynomial divisibility,
   and Cayley–Hamilton trace reduction `trace_pow_mul_eq_zero_of_lt_dim`.
2. **Section 2**: The Strong Multiplicity Property (`HasSMP`), invariance under reindexing and
   scalar shifts, diagonal SMP, and direct-sum SMP (`hasSMP_fromBlocks`) via explicit Bézout
   identities on disjoint real spectra.
3. **Section 3**: The SMP Supergraph Theorem (`q_le_of_smp_subgraph`) via the Cayley-polynomial
   map `smpPhi A (k, c) = cayleyQ k * (A + ∑ r : Fin n, c r • A ^ r) * (cayleyQ k)ᵀ` and the
   surjective inverse function theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`).
4. **Section 4**: The flipped-cycle SMP matrix `A = C + Cᵀ` on `Fin (k + 3)`, proving both
   `A.charpoly.roots.toFinset.card ≤ (k + 3) - (k + 3) / 2` via Chebyshev polynomials and
   `HasSMP A` via anti-diagonal propagation of `C * X - X * C = 0`.
5. **Section 5**: Inductive disjoint block packing, isolated-vertex diagonal padding, and final
   assembly of `OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1.H2`.
-/

namespace OMA.P_arxiv_1807_06436_R1_H2_R1_H2

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1
open SimpleGraph Polynomial Matrix

/- ============================================================================
   SECTION 1: Spectral Annihilator & Eigenvalue Utilities
   ============================================================================ -/

lemma card_roots_le_of_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (p : ℝ[X]) (hp : p ≠ 0) (hzero : aeval A p = 0) :
    A.charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hH := isHermitian_of_isSymm hA
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) p = 0 := by
    rw [hH.spectral_theorem, aeval_algHom_apply] at hzero
    exact (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary).injective
      (by rw [map_zero]; exact hzero)
  have hroot : ∀ i, p.eval (hH.eigenvalues i) = 0 := by
    intro i
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)
        = diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [hdiag, aeval_algHom_apply, aeval_pi_apply] at hD
    have hentry := congrFun (congrFun hD i) i
    simpa [Matrix.diagonal_apply, aeval_def, eval₂_eq_eval_map] using hentry
  have hsub : A.charpoly.roots.toFinset ⊆ p.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues] at hr
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hroot i
  calc A.charpoly.roots.toFinset.card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma card_roots_le_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.charpoly.roots.toFinset.card ≤ n := by
  calc A.charpoly.roots.toFinset.card
      ≤ A.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ A.charpoly.natDegree := Polynomial.card_roots' _
    _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]

lemma q_le_card {n : ℕ} (G : SimpleGraph (Fin n)) : q G ≤ n := by
  obtain ⟨A, _, hk⟩ := q_spec G
  rw [← hk]
  exact card_roots_le_dim A

lemma isSymm_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (k : ℕ) :
    (A ^ k).IsSymm := by
  induction k with
  | zero => exact Matrix.isSymm_one
  | succ k ih =>
    change (A ^ k * A)ᵀ = A ^ k * A
    rw [Matrix.transpose_mul, hA.eq, ih.eq, ← pow_succ', pow_succ]

lemma isSymm_aeval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (P : ℝ[X]) :
    (aeval A P).IsSymm := by
  refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [map_add]
    exact hp.add hq
  · rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext i j
    simpa [Matrix.smul_apply, Matrix.transpose_apply] using
      congrArg (a * ·) ((isSymm_pow hA k).apply i j)

lemma card_roots_aeval_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (P : ℝ[X]) :
    (aeval A P).charpoly.roots.toFinset.card ≤ A.charpoly.roots.toFinset.card := by
  set S_A := A.charpoly.roots.toFinset
  set Q : ℝ[X] := ∏ r ∈ S_A, (X - C (P.eval r))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)
  have hQ_deg : Q.natDegree = S_A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    simp
  have hdvd : (∏ r ∈ S_A, (X - C r)) ∣ (∏ r ∈ S_A, (P - C (P.eval r))) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => ?_)
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp
  obtain ⟨R, hR⟩ := hdvd
  have hae0 : aeval (aeval A P) Q = 0 := by
    have h1 : ∀ S : Finset ℝ, aeval (aeval A P) (∏ r ∈ S, (X - C (P.eval r))) =
        aeval A (∏ r ∈ S, (P - C (P.eval r))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, map_mul, ih]
        simp
    rw [h1 S_A, hR, map_mul, aeval_prod A hA, zero_mul]
  rw [← hQ_deg]
  exact card_roots_le_of_annihilator (aeval A P) (isSymm_aeval hA P) Q hQ_monic.ne_zero hae0

lemma trace_pow_mul_eq_zero_of_lt_dim {n : ℕ} {A Y : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (htr : ∀ r : Fin n, Matrix.trace (A ^ (r : ℕ) * Y) = 0) :
    ∀ d : ℕ, Matrix.trace (A ^ d * Y) = 0 := by
  intro d
  set p := ∏ r ∈ A.charpoly.roots.toFinset, (X - C r) with hp
  have hm := prod_monic A
  have hroot := aeval_prod A hA
  have heq : A ^ d = aeval A ((X : ℝ[X]) ^ d %ₘ p) := by
    have h1 : aeval A ((X : ℝ[X]) ^ d) = aeval A ((X ^ d) %ₘ p) :=
      (Polynomial.aeval_modByMonic_eq_self_of_root hroot).symm
    simpa using h1
  by_cases hp1 : p = 1
  · rw [heq, hp1, Polynomial.modByMonic_one, map_zero, zero_mul, Matrix.trace_zero]
  · have hdeg_lt : ((X : ℝ[X]) ^ d %ₘ p).natDegree < n := by
      have h1 := Polynomial.natDegree_modByMonic_lt ((X : ℝ[X]) ^ d) hm hp1
      have h2 := prod_natDegree A
      have h3 := card_roots_le_dim A
      rw [← hp] at h1 h2
      omega
    rw [heq, Polynomial.aeval_eq_sum_range' hdeg_lt, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.smul_mul, Matrix.trace_smul, htr ⟨j, hj⟩, smul_zero]

/- ============================================================================
   SECTION 2: The Strong Multiplicity Property (`HasSMP`) & Block Operations
   ============================================================================ -/

def HasSSP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → (∀ i, X i i = 0) →
    (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0

def HasSMP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → (∀ i, X i i = 0) →
    (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A →
    (∀ r : ℕ, Matrix.trace (A ^ r * X) = 0) → X = 0

lemma hasSMP_of_hasSSP {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSSP : HasSSP A) : HasSMP A :=
  fun X h1 h2 h3 h4 _ => hSSP X h1 h2 h3 h4

lemma reindex_mul_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M N : Matrix α α ℝ) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun x => rfl

lemma reindex_pow_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) (r : ℕ) :
    (Matrix.reindex e e M) ^ r = Matrix.reindex e e (M ^ r) := by
  induction r with
  | zero =>
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  | succ r ih =>
    rw [pow_succ, pow_succ, ih, reindex_mul_eq]

lemma trace_reindex_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun x => rfl

lemma hasSMP_reindex {m k : ℕ} (e : Fin m ≃ Fin k) {A : Matrix (Fin m) (Fin m) ℝ}
    (hSMP : HasSMP A) : HasSMP (Matrix.reindex e e A) := by
  intro X hXsym hXdiag hXzero hcomm htr
  let Y : Matrix (Fin m) (Fin m) ℝ := Matrix.reindex e.symm e.symm X
  have hXeq : X = Matrix.reindex e e Y := by
    ext i j; simp [Y]
  have hYsym : Y.IsSymm := by
    ext i j
    simpa [Y, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      hXsym.apply (e i) (e j)
  have hYdiag : ∀ i, Y i i = 0 := fun i => by
    simpa [Y, Matrix.reindex_apply, Matrix.submatrix_apply] using hXdiag (e i)
  have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := fun i j hij => by
    have hA' : Matrix.reindex e e A (e i) (e j) ≠ 0 := by
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
    simpa [Y, Matrix.reindex_apply, Matrix.submatrix_apply] using hXzero (e i) (e j) hA'
  have hYcomm : A * Y = Y * A := by
    have h1 : Matrix.reindex e e (A * Y) = Matrix.reindex e e (Y * A) := by
      rw [← reindex_mul_eq, ← reindex_mul_eq, ← hXeq]
      exact hcomm
    ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hYtr : ∀ r : ℕ, Matrix.trace (A ^ r * Y) = 0 := fun r => by
    rw [← trace_reindex_eq e (A ^ r * Y), ← reindex_mul_eq, ← reindex_pow_eq, ← hXeq]
    exact htr r
  have hY0 : Y = 0 := hSMP Y hYsym hYdiag hYzero hYcomm hYtr
  rw [hXeq, hY0]
  ext i j; simp

lemma hasSMP_add_scalar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSMP : HasSMP A) (c : ℝ) :
    HasSMP (A + Matrix.scalar (Fin n) c) := by
  set B := A + Matrix.scalar (Fin n) c
  have hB_eq : B = A + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [B, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  intro M hMsym hMdiag hMzero hcomm htr
  have hAzero : ∀ i j, A i j ≠ 0 → M i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; exact hMdiag i
    · refine hMzero i j ?_
      simpa [B, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ heq] using hij
  have hAcomm : A * M = M * A := by
    have h1 := hcomm
    rw [hB_eq, add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h1
    exact add_right_cancel h1
  have hAtr : ∀ r : ℕ, Matrix.trace (A ^ r * M) = 0 := by
    intro r
    have hAB : A ^ r = aeval B ((Polynomial.X - C c) ^ r) := by
      rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hB_eq,
        add_sub_cancel_right]
    rw [hAB]
    refine Polynomial.induction_on' ((Polynomial.X - C c : ℝ[X]) ^ r)
      (fun p q hp hq => ?_) (fun k a => ?_)
    · rw [map_add, add_mul, Matrix.trace_add, hp, hq, add_zero]
    · rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.smul_mul, Matrix.trace_smul, htr k, smul_zero]
  exact hSMP M hMsym hMdiag hAzero hAcomm hAtr

lemma add_scalar_mem_S {n : ℕ} {G : SimpleGraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ S G) (c : ℝ) : A + Matrix.scalar (Fin n) c ∈ S G := by
  refine ⟨?_, fun i j hij => ?_⟩
  · ext i j
    by_cases heq : i = j
    · subst heq; simp [Matrix.transpose_apply]
    · simp [Matrix.transpose_apply, Matrix.scalar_apply, heq, Ne.symm heq, hA.1.apply i j]
  · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, hA.2 i j hij]

lemma roots_add_scalar_eq_image {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (A + Matrix.scalar (Fin n) c).charpoly.roots.toFinset =
      A.charpoly.roots.toFinset.image (fun r => r + c) := by
  ext μ
  simp only [Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def, Finset.mem_image, Matrix.eval_charpoly]
  constructor
  · intro hdet
    refine ⟨μ - c, ?_, by ring⟩
    have hmat : Matrix.scalar (Fin n) (μ - c) - A =
        Matrix.scalar (Fin n) μ - (A + Matrix.scalar (Fin n) c) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rwa [hmat]
  · rintro ⟨r, hr, rfl⟩
    have hmat : Matrix.scalar (Fin n) (r + c) - (A + Matrix.scalar (Fin n) c) =
        Matrix.scalar (Fin n) r - A := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rwa [hmat]

lemma roots_add_scalar_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (A + Matrix.scalar (Fin n) c).charpoly.roots.toFinset.card =
      A.charpoly.roots.toFinset.card := by
  rw [roots_add_scalar_eq_image, Finset.card_image_of_injective _ (add_left_injective c)]

lemma isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℝ[X]) (X - C b : ℝ[X]) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  have h1 : C ((b - a)⁻¹) * (X - C a) + -C ((b - a)⁻¹) * (X - C b) =
      C ((b - a)⁻¹) * C (b - a) := by
    rw [map_sub]
    ring
  rw [h1, ← C_mul, inv_mul_cancel₀ hba, C_1]

lemma aeval_intertwine {m₁ m₂ : ℕ} {A₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
    {A₂ : Matrix (Fin m₂) (Fin m₂) ℝ} {M : Matrix (Fin m₁) (Fin m₂) ℝ}
    (hcomm : A₁ * M = M * A₂) (P : ℝ[X]) :
    aeval A₁ P * M = M * aeval A₂ P := by
  have hpow : ∀ k : ℕ, A₁ ^ k * M = M * A₂ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  · rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hpow k]

lemma fromBlocks_diag_pow {m₁ m₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (A₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (r : ℕ) :
    (Matrix.fromBlocks A₁ 0 0 A₂) ^ r = Matrix.fromBlocks (A₁ ^ r) 0 0 (A₂ ^ r) := by
  induction r with
  | zero => simp [Matrix.fromBlocks_one]
  | succ r ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ]

lemma trace_aeval_mul_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A X : Matrix α α ℝ} (htr : ∀ r : ℕ, Matrix.trace (A ^ r * X) = 0) (P : ℝ[X]) :
    Matrix.trace (aeval A P * X) = 0 := by
  refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [map_add, add_mul, Matrix.trace_add, hp, hq, add_zero]
  · rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mul, Matrix.trace_smul, htr k, smul_zero]

lemma hasSMP_fromBlocks {m₁ m₂ : ℕ} {A₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
    {A₂ : Matrix (Fin m₂) (Fin m₂) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hSMP₁ : HasSMP A₁) (hSMP₂ : HasSMP A₂)
    (hdisj : Disjoint A₁.charpoly.roots.toFinset A₂.charpoly.roots.toFinset) :
    HasSMP (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂)) := by
  set e := (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
  set B := Matrix.fromBlocks A₁ 0 0 A₂
  intro Z hZsym hZdiag hZzero hZcomm hZtr
  let W : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := Matrix.reindex e.symm e.symm Z
  have hZeq : Z = Matrix.reindex e e W := by ext i j; simp [W]
  have hWsym : W.IsSymm := by
    ext i j
    simpa [W, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      hZsym.apply (e i) (e j)
  have hWdiag : ∀ i, W i i = 0 := fun i => by
    simpa [W, Matrix.reindex_apply, Matrix.submatrix_apply] using hZdiag (e i)
  have hWzero : ∀ i j, B i j ≠ 0 → W i j = 0 := fun i j hij => by
    have hB' : Matrix.reindex e e B (e i) (e j) ≠ 0 := by
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
    simpa [W, Matrix.reindex_apply, Matrix.submatrix_apply] using hZzero (e i) (e j) hB'
  have hBcomm : B * W = W * B := by
    have h1 : Matrix.reindex e e (B * W) = Matrix.reindex e e (W * B) := by
      rw [← reindex_mul_eq, ← reindex_mul_eq, ← hZeq]
      exact hZcomm
    ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hBtr : ∀ r : ℕ, Matrix.trace (B ^ r * W) = 0 := fun r => by
    rw [← trace_reindex_eq e (B ^ r * W), ← reindex_mul_eq, ← reindex_pow_eq, ← hZeq]
    exact hZtr r
  have hWblocks : W = Matrix.fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks W).symm
  have hcomm_blk : Matrix.fromBlocks (A₁ * W.toBlocks₁₁) (A₁ * W.toBlocks₁₂)
      (A₂ * W.toBlocks₂₁) (A₂ * W.toBlocks₂₂) =
      Matrix.fromBlocks (W.toBlocks₁₁ * A₁) (W.toBlocks₁₂ * A₂)
      (W.toBlocks₂₁ * A₁) (W.toBlocks₂₂ * A₂) := by
    have h1 := hBcomm
    rw [hWblocks] at h1
    simpa [B, Matrix.fromBlocks_multiply] using h1
  have h11_comm : A₁ * W.toBlocks₁₁ = W.toBlocks₁₁ * A₁ := by
    ext i j
    exact congrFun (congrFun hcomm_blk (Sum.inl i)) (Sum.inl j)
  have h12_comm : A₁ * W.toBlocks₁₂ = W.toBlocks₁₂ * A₂ := by
    ext i j
    exact congrFun (congrFun hcomm_blk (Sum.inl i)) (Sum.inr j)
  have h22_comm : A₂ * W.toBlocks₂₂ = W.toBlocks₂₂ * A₂ := by
    ext i j
    exact congrFun (congrFun hcomm_blk (Sum.inr i)) (Sum.inr j)
  set S₁ := A₁.charpoly.roots.toFinset
  set S₂ := A₂.charpoly.roots.toFinset
  set p₁ : ℝ[X] := ∏ r ∈ S₁, (Polynomial.X - C r)
  set p₂ : ℝ[X] := ∏ r ∈ S₂, (Polynomial.X - C r)
  have hcop : IsCoprime p₁ p₂ := by
    refine IsCoprime.prod_left fun r₁ hr₁ => IsCoprime.prod_right fun r₂ hr₂ => ?_
    exact isCoprime_X_sub_C_of_ne (fun heq => Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂))
  obtain ⟨u, v, huv⟩ := hcop
  have hp₁0 : aeval A₁ p₁ = 0 := aeval_prod A₁ hA₁
  have hp₂0 : aeval A₂ p₂ = 0 := aeval_prod A₂ hA₂
  have h12_zero : W.toBlocks₁₂ = 0 := by
    calc W.toBlocks₁₂
        = (1 : Matrix (Fin m₁) (Fin m₁) ℝ) * W.toBlocks₁₂ := (Matrix.one_mul _).symm
      _ = aeval A₁ (u * p₁ + v * p₂) * W.toBlocks₁₂ := by rw [huv, map_one]
      _ = (aeval A₁ u * aeval A₁ p₁) * W.toBlocks₁₂ +
            aeval A₁ v * (aeval A₁ p₂ * W.toBlocks₁₂) := by
          rw [map_add, map_mul, map_mul, Matrix.add_mul,
            Matrix.mul_assoc (aeval A₁ v) (aeval A₁ p₂) W.toBlocks₁₂]
      _ = 0 := by
          rw [hp₁0, mul_zero, Matrix.zero_mul, zero_add, aeval_intertwine h12_comm p₂, hp₂0,
            Matrix.mul_zero, Matrix.mul_zero]
  have h21_zero : W.toBlocks₂₁ = 0 := by
    ext i j
    have hsym := hWsym.apply (Sum.inl j) (Sum.inr i)
    have h0 := congrFun (congrFun h12_zero j) i
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hsym.trans h0
  have htr_sum : ∀ r : ℕ, Matrix.trace (A₁ ^ r * W.toBlocks₁₁) +
      Matrix.trace (A₂ ^ r * W.toBlocks₂₂) = 0 := by
    intro r
    have h1 := hBtr r
    have hpow : B ^ r * W =
        Matrix.fromBlocks (A₁ ^ r * W.toBlocks₁₁) 0 0 (A₂ ^ r * W.toBlocks₂₂) := by
      calc B ^ r * W
          = Matrix.fromBlocks (A₁ ^ r) 0 0 (A₂ ^ r) *
              Matrix.fromBlocks W.toBlocks₁₁ 0 0 W.toBlocks₂₂ := by
              rw [fromBlocks_diag_pow]
              conv_lhs => rw [hWblocks, h12_zero, h21_zero]
        _ = Matrix.fromBlocks (A₁ ^ r * W.toBlocks₁₁) 0 0 (A₂ ^ r * W.toBlocks₂₂) := by
              simp [Matrix.fromBlocks_multiply]
    have htr_blk : Matrix.trace (Matrix.fromBlocks (A₁ ^ r * W.toBlocks₁₁) 0 0
        (A₂ ^ r * W.toBlocks₂₂)) =
        Matrix.trace (A₁ ^ r * W.toBlocks₁₁) + Matrix.trace (A₂ ^ r * W.toBlocks₂₂) := by
      simp [Matrix.trace, Fintype.sum_sum_type]
    rw [hpow, htr_blk] at h1
    exact h1
  have htr_poly : ∀ Q : ℝ[X], Matrix.trace (aeval A₁ Q * W.toBlocks₁₁) +
      Matrix.trace (aeval A₂ Q * W.toBlocks₂₂) = 0 := by
    intro Q
    refine Polynomial.induction_on' Q (fun p q hp hq => ?_) (fun k a => ?_)
    · rw [map_add, map_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]
      linarith
    · simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, ← mul_add, htr_sum k, mul_zero]
  have h11_tr : ∀ r : ℕ, Matrix.trace (A₁ ^ r * W.toBlocks₁₁) = 0 := by
    intro r
    have h := htr_poly (Polynomial.X ^ r * v * p₂)
    have hae1 : aeval A₁ (v * p₂) = 1 := by
      have h1 := congrArg (aeval A₁) huv
      rw [map_add, map_mul, hp₁0, mul_zero, zero_add, map_one] at h1
      exact h1
    have hL : aeval A₁ (Polynomial.X ^ r * v * p₂) = A₁ ^ r := by
      rw [mul_assoc, map_mul, map_pow, aeval_X, hae1, mul_one]
    have hR : aeval A₂ (Polynomial.X ^ r * v * p₂) = 0 := by
      rw [map_mul, hp₂0, mul_zero]
    rw [hL, hR, zero_mul, Matrix.trace_zero, add_zero] at h
    exact h
  have h22_tr : ∀ r : ℕ, Matrix.trace (A₂ ^ r * W.toBlocks₂₂) = 0 := by
    intro r
    have h := htr_poly (Polynomial.X ^ r * u * p₁)
    have hae2 : aeval A₂ (u * p₁) = 1 := by
      have h1 := congrArg (aeval A₂) huv
      rw [map_add, map_mul, map_mul, hp₂0, mul_zero, add_zero, ← map_mul, map_one] at h1
      exact h1
    have hR : aeval A₂ (Polynomial.X ^ r * u * p₁) = A₂ ^ r := by
      rw [mul_assoc, map_mul, map_pow, aeval_X, hae2, mul_one]
    have hL : aeval A₁ (Polynomial.X ^ r * u * p₁) = 0 := by
      rw [map_mul, hp₁0, mul_zero]
    rw [hL, hR, zero_mul, Matrix.trace_zero, zero_add] at h
    exact h
  have h11_zero : W.toBlocks₁₁ = 0 := by
    refine hSMP₁ W.toBlocks₁₁ ?_ (fun i => hWdiag (Sum.inl i))
      (fun i j hij => hWzero (Sum.inl i) (Sum.inl j) (by simpa [B] using hij)) h11_comm h11_tr
    ext i j
    simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using hWsym.apply (Sum.inl i) (Sum.inl j)
  have h22_zero : W.toBlocks₂₂ = 0 := by
    refine hSMP₂ W.toBlocks₂₂ ?_ (fun i => hWdiag (Sum.inr i))
      (fun i j hij => hWzero (Sum.inr i) (Sum.inr j) (by simpa [B] using hij)) h22_comm h22_tr
    ext i j
    simpa [Matrix.toBlocks₂₂, Matrix.transpose_apply] using hWsym.apply (Sum.inr i) (Sum.inr j)
  have hW0 : W = 0 := by
    rw [hWblocks, h11_zero, h12_zero, h21_zero, h22_zero]
    ext x y; rcases x <;> rcases y <;> rfl
  rw [hZeq, hW0]
  ext i j; simp

lemma hasSSP_diagonal {m : ℕ} {d : Fin m → ℝ} (hd_inj : Function.Injective d) :
    HasSSP (Matrix.diagonal d) := by
  intro M _ hMdiag _ hcomm
  ext i j
  rw [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; exact hMdiag i
  · have h := congrFun (congrFun hcomm i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hdiff : (d i - d j) * M i j = 0 := by linarith
    have hdne : d i - d j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hd_inj heq))
    exact (mul_eq_zero.mp hdiff).resolve_left hdne

/- ============================================================================
   SECTION 3: The SMP Supergraph Theorem (`q_le_of_smp_subgraph`)
   ============================================================================ -/

abbrev SkewIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

abbrev ZeroIdx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ A p.1 p.2 = 0 }

def toSkew {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h1 : i < j then k ⟨(i, j), h1⟩
    else if h2 : j < i then -k ⟨(j, i), h2⟩
    else 0

lemma toSkew_transpose {n : ℕ} (k : SkewIdx n → ℝ) : (toSkew k)ᵀ = -toSkew k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, toSkew, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt h)
    simp [h, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt h)
    simp [h, hnot]

lemma toSkew_zero {n : ℕ} : toSkew (0 : SkewIdx n → ℝ) = 0 := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply, neg_zero]
  split_ifs <;> rfl

lemma toSkew_smul {n : ℕ} (t : ℝ) (k : SkewIdx n → ℝ) : toSkew (t • k) = t • toSkew k := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma toSkew_neg {n : ℕ} (k : SkewIdx n → ℝ) : toSkew (-k) = -toSkew k := by
  ext i j
  simp only [toSkew, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> ring

lemma det_one_sub_skew_ne_zero {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    (1 - K).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - K)).mpr hdet
  have hKv : K *ᵥ v = v := by
    have h1 : (1 - K) *ᵥ v = v - K *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1] at hv
    exact (sub_eq_zero.mp hv).symm
  have hdot : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have hsym : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
        _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [hK]
        _ = -(K *ᵥ v ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [dotProduct_comm]
    linarith
  rw [hKv] at hdot
  have hsum : ∑ i : Fin n, v i * v i = 0 := hdot
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hsum
  apply hv_ne
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

noncomputable def cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - toSkew k).det⁻¹ • ((1 + toSkew k) * (1 - toSkew k).adjugate)

lemma cayleyQ_zero {n : ℕ} : cayleyQ (0 : SkewIdx n → ℝ) = 1 := by
  simp [cayleyQ, toSkew_zero]

lemma one_sub_mul_cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) :
    (1 - toSkew k) * cayleyQ k = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hcomm : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
  calc (1 - K) * cayleyQ k
      = (1 - K).det⁻¹ • ((1 - K) * ((1 + K) * (1 - K).adjugate)) := by
          rw [cayleyQ, Matrix.mul_smul]
    _ = (1 - K).det⁻¹ • (((1 + K) * (1 - K)) * (1 - K).adjugate) := by
          rw [← Matrix.mul_assoc, hcomm]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [Matrix.mul_assoc, Matrix.mul_adjugate]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_mul_one_sub {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (1 - toSkew k) = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  calc cayleyQ k * (1 - K)
      = (1 - K).det⁻¹ • (((1 + K) * (1 - K).adjugate) * (1 - K)) := by
          rw [cayleyQ, Matrix.smul_mul]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [Matrix.mul_assoc, Matrix.adjugate_mul]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ = cayleyQ (-k) := by
  set K := toSkew k
  have h1 : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    have h := congrArg Matrix.transpose (one_sub_mul_cayleyQ k)
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      toSkew_transpose k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have h2 : cayleyQ (-k) * (1 + K) = 1 - K := by
    have h := cayleyQ_mul_one_sub (-k)
    rw [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have hd : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hcancel : ∀ M N : Matrix (Fin n) (Fin n) ℝ, M * (1 + K) = N * (1 + K) → M = N := by
    intro M N hMN
    have := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hMN
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hd, one_smul] at this
    exact this
  exact hcancel _ _ (h1.trans h2.symm)

lemma cayleyQ_mul_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (cayleyQ k)ᵀ = 1 := by
  set K := toSkew k
  have hd1 : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hd2 : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hT : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    rw [cayleyQ_transpose]
    have h := cayleyQ_mul_one_sub (-k)
    rwa [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hmid : (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) =
      (1 - K) * (1 : Matrix (Fin n) (Fin n) ℝ) * (1 + K) := by
    calc (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K)
        = ((1 - K) * cayleyQ k) * ((cayleyQ k)ᵀ * (1 + K)) := by simp [Matrix.mul_assoc]
      _ = (1 + K) * (1 - K) := by rw [one_sub_mul_cayleyQ, hT]
      _ = (1 - K) * (1 + K) := by noncomm_ring
      _ = (1 - K) * 1 * (1 + K) := by simp
  have hleft : (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) = 1 + K := by
    have := congrArg (fun X => (1 - K).det⁻¹ • ((1 - K).adjugate * X)) hmid
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hd1, one_smul] at this
    exact this
  have hright := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hleft
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hd2, one_smul] at hright
  exact hright

lemma cayleyQ_transpose_mul {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ * cayleyQ k = 1 := by
  have h := cayleyQ_mul_transpose (-k)
  rwa [cayleyQ_transpose, neg_neg, ← cayleyQ_transpose] at h

noncomputable def polyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + ∑ r : Fin n, c r • A ^ (r : ℕ)

noncomputable def smpPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (kc : (SkewIdx n → ℝ) × (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  cayleyQ kc.1 * polyMat A kc.2 * (cayleyQ kc.1)ᵀ

lemma smpPhi_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    smpPhi A 0 = A := by
  simp [smpPhi, polyMat, cayleyQ_zero]

lemma polyMat_eq_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    polyMat A c = aeval A (X + ∑ r : Fin n, C (c r) * X ^ (r : ℕ)) := by
  simp only [polyMat, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma smpPhi_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (kc : (SkewIdx n → ℝ) × (Fin n → ℝ)) : (smpPhi A kc).IsSymm := by
  have hP : (polyMat A kc.2).IsSymm := by
    rw [polyMat_eq_aeval]
    exact isSymm_aeval hA _
  change (cayleyQ kc.1 * polyMat A kc.2 * (cayleyQ kc.1)ᵀ)ᵀ =
    cayleyQ kc.1 * polyMat A kc.2 * (cayleyQ kc.1)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
    Matrix.mul_assoc]

lemma smpPhi_roots_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (kc : (SkewIdx n → ℝ) × (Fin n → ℝ)) :
    (smpPhi A kc).charpoly.roots.toFinset.card ≤ A.charpoly.roots.toFinset.card := by
  have hcp : (smpPhi A kc).charpoly = (polyMat A kc.2).charpoly := by
    change (cayleyQ kc.1 * polyMat A kc.2 * (cayleyQ kc.1)ᵀ).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, cayleyQ_transpose_mul, Matrix.one_mul]
  rw [hcp, polyMat_eq_aeval]
  exact card_roots_aeval_le hA _

lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_finset_prod Finset.univ (fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)

lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j))
    (i j : Fin n) :
    ContDiff ℝ 1 (fun x => (M x).adjugate i j) := by
  have hadj : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i 1)).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [hadj]
  refine contDiff_matrix_det (fun x => (M x).updateRow j (Pi.single i 1)) fun r s => ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hr] using hM r s

lemma contDiff_toSkew_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => toSkew k i j) := by
  simp only [toSkew, Matrix.of_apply]
  split_ifs with h1 h2
  · exact contDiff_apply ℝ ℝ (⟨(i, j), h1⟩ : SkewIdx n)
  · exact (contDiff_apply ℝ ℝ (⟨(j, i), h2⟩ : SkewIdx n)).neg
  · exact contDiff_const

lemma contDiff_cayleyQ_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyQ k i j) := by
  have h1sub : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k) r s) := fun r s =>
    contDiff_const.sub (contDiff_toSkew_entry r s)
  have h1add : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 + toSkew k) r s) := fun r s =>
    contDiff_const.add (contDiff_toSkew_entry r s)
  have hdet : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det) :=
    contDiff_matrix_det (fun k => 1 - toSkew k) h1sub
  have hdet_inv : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det⁻¹) :=
    hdet.inv fun k => det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hprod : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ =>
      ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) := by
    have heq : (fun k : SkewIdx n → ℝ => ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) =
        fun k => ∑ r : Fin n, (1 + toSkew k) i r * (1 - toSkew k).adjugate r j := by
      funext k; exact Matrix.mul_apply
    rw [heq]
    exact ContDiff.sum fun r _ => (h1add i r).mul (contDiff_matrix_adjugate _ h1sub r j)
  simpa [cayleyQ, Matrix.smul_apply, smul_eq_mul] using hdet_inv.mul hprod

lemma contDiff_polyMat_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun c : Fin n → ℝ => polyMat A c i j) := by
  have heq : (fun c : Fin n → ℝ => polyMat A c i j) =
      fun c => A i j + ∑ r : Fin n, c r * (A ^ (r : ℕ)) i j := by
    funext c
    simp [polyMat, Matrix.sum_apply, Matrix.smul_apply]
  rw [heq]
  exact contDiff_const.add (ContDiff.sum fun r _ => (contDiff_apply ℝ ℝ r).mul contDiff_const)

lemma contDiff_smpPhi_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun kc : (SkewIdx n → ℝ) × (Fin n → ℝ) => smpPhi A kc i j) := by
  have heq : (fun kc : (SkewIdx n → ℝ) × (Fin n → ℝ) => smpPhi A kc i j) =
      fun kc => ∑ r : Fin n, ∑ s : Fin n,
        cayleyQ kc.1 i r * polyMat A kc.2 r s * cayleyQ kc.1 j s := by
    funext kc
    simp only [smpPhi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  refine ContDiff.sum fun r _ => ContDiff.sum fun s _ => ?_
  exact (((contDiff_cayleyQ_entry i r).comp contDiff_fst).mul
    ((contDiff_polyMat_entry A r s).comp contDiff_snd)).mul
    ((contDiff_cayleyQ_entry j s).comp contDiff_fst)

lemma hasDerivAt_cayleyQ_line {n : ℕ} (h : SkewIdx n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyQ (t • h) i j) (2 * toSkew h i j) 0 := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • h) := contDiff_id.smul contDiff_const
  have hdiff : ∀ r s, DifferentiableAt ℝ (fun t : ℝ => cayleyQ (t • h) r s) 0 := fun r s =>
    ((contDiff_cayleyQ_entry r s).comp hline).differentiable one_ne_zero 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => deriv (fun t : ℝ => cayleyQ (t • h) r s) 0
  have hD : ∀ r s, HasDerivAt (fun t : ℝ => cayleyQ (t • h) r s) (D r s) 0 := fun r s =>
    (hdiff r s).hasDerivAt
  have hH : ∀ r s, HasDerivAt (fun t : ℝ => (1 - t • toSkew h) r s) (-toSkew h r s) 0 := fun r s => by
    have h0 : (fun t : ℝ => (1 - t • toSkew h) r s) =
        fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) r s - t * toSkew h r s := by
      funext t; simp [smul_eq_mul]
    rw [h0]
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) r s)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h r s))
  have hlhs : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j)
      (∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    simpa [zero_smul] using (hH i r).fun_mul (hD r j)
  have hfun_eq : (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j) =
      fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j := by
    funext t
    have hmul := congrFun (congrFun (one_sub_mul_cayleyQ (t • h)) i) j
    rw [toSkew_smul] at hmul
    simpa [Matrix.mul_apply, smul_eq_mul] using hmul
  have hrhs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j)
      (toSkew h i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h i j))
  rw [hfun_eq] at hlhs
  have heq := hlhs.unique hrhs
  have hsum : ∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
      (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j) = -toSkew h i j + D i j := by
    rw [Finset.sum_add_distrib, cayleyQ_zero]
    have h1 : ∑ r : Fin n, -toSkew h i r * (1 : Matrix (Fin n) (Fin n) ℝ) r j = -toSkew h i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [Matrix.one_apply_ne hrj]
      · intro h0; exact absurd (Finset.mem_univ j) h0
    have h2 : ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j = D i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2]
  have hDij : D i j = 2 * toSkew h i j := by linarith
  rw [← hDij]
  exact hD i j

lemma hasDerivAt_polyMat_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => polyMat A (t • d) i j)
      ((∑ r : Fin n, d r • A ^ (r : ℕ)) i j) 0 := by
  have heq : (fun t : ℝ => polyMat A (t • d) i j) =
      fun t => A i j + t * ((∑ r : Fin n, d r • A ^ (r : ℕ)) i j) := by
    funext t
    simp [polyMat, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_assoc]
  rw [heq]
  simpa using (hasDerivAt_const (0 : ℝ) (A i j)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const ((∑ r : Fin n, d r • A ^ (r : ℕ)) i j))

lemma hasDerivAt_smpPhi_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : (SkewIdx n → ℝ) × (Fin n → ℝ)) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => smpPhi A (t • hd) i j)
      (2 * (toSkew hd.1 * A - A * toSkew hd.1) i j +
        (∑ r : Fin n, hd.2 r • A ^ (r : ℕ)) i j) 0 := by
  let P := ∑ r : Fin n, hd.2 r • A ^ (r : ℕ)
  have heq : (fun t : ℝ => smpPhi A (t • hd) i j) =
      fun t => ∑ u : Fin n, ∑ v : Fin n,
        (cayleyQ (t • hd.1) i u * polyMat A (t • hd.2) u v) * cayleyQ (t • hd.1) j v := by
    funext t
    simp only [smpPhi, Prod.smul_fst, Prod.smul_snd, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  have hd_sum : HasDerivAt
      (fun t : ℝ => ∑ u : Fin n, ∑ v : Fin n,
        (cayleyQ (t • hd.1) i u * polyMat A (t • hd.2) u v) * cayleyQ (t • hd.1) j v)
      (∑ u : Fin n, ∑ v : Fin n,
        ((2 * toSkew hd.1 i u * A u v + (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v) *
            (1 : Matrix (Fin n) (Fin n) ℝ) j v +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i u * A u v) * (2 * toSkew hd.1 j v))) 0 := by
    refine HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ => ?_
    have h1 := hasDerivAt_cayleyQ_line hd.1 i u
    have h2 : HasDerivAt (fun t : ℝ => polyMat A (t • hd.2) u v) (P u v) 0 :=
      hasDerivAt_polyMat_line A hd.2 u v
    have hp0 : polyMat A 0 u v = A u v := by simp [polyMat]
    have h12 : HasDerivAt (fun t : ℝ => cayleyQ (t • hd.1) i u * polyMat A (t • hd.2) u v)
        (2 * toSkew hd.1 i u * A u v + (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v) 0 := by
      simpa [zero_smul, cayleyQ_zero, hp0] using h1.fun_mul h2
    have h3 := hasDerivAt_cayleyQ_line hd.1 j v
    simpa [zero_smul, cayleyQ_zero, hp0] using h12.fun_mul h3
  have hval : (∑ u : Fin n, ∑ v : Fin n,
      ((2 * toSkew hd.1 i u * A u v + (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v) *
          (1 : Matrix (Fin n) (Fin n) ℝ) j v +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i u * A u v) * (2 * toSkew hd.1 j v))) =
      2 * (toSkew hd.1 * A - A * toSkew hd.1) i j + P i j := by
    have hsplit : ∀ u v : Fin n,
        (2 * toSkew hd.1 i u * A u v + (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v) *
            (1 : Matrix (Fin n) (Fin n) ℝ) j v +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i u * A u v) * (2 * toSkew hd.1 j v) =
        (2 * toSkew hd.1 i u * A u v * (1 : Matrix (Fin n) (Fin n) ℝ) j v +
          (1 : Matrix (Fin n) (Fin n) ℝ) i u * A u v * (2 * toSkew hd.1 j v)) +
        (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v * (1 : Matrix (Fin n) (Fin n) ℝ) j v :=
      fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin n, ∑ v : Fin n,
        2 * toSkew hd.1 i u * A u v * (1 : Matrix (Fin n) (Fin n) ℝ) j v =
        2 * (toSkew hd.1 * A) i j := by
      have hinner : ∀ u : Fin n, ∑ v : Fin n,
          2 * toSkew hd.1 i u * A u v * (1 : Matrix (Fin n) (Fin n) ℝ) j v =
          2 * (toSkew hd.1 i u * A u j) := fun u => by
        rw [Finset.sum_eq_single j]
        · simp [mul_assoc]
        · intro v _ hvj; simp [Matrix.one_apply_ne (Ne.symm hvj)]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      simp_rw [hinner, ← Finset.mul_sum, Matrix.mul_apply]
    have h2 : ∑ u : Fin n, ∑ v : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i u * A u v * (2 * toSkew hd.1 j v) =
        -(2 * (A * toSkew hd.1) i j) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, one_mul]
        have hskew : ∀ v : Fin n, toSkew hd.1 j v = -toSkew hd.1 v j := fun v => by
          have := congrFun (congrFun (toSkew_transpose hd.1) v) j
          simpa [Matrix.transpose_apply] using this
        simp_rw [hskew]
        rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      · intro u _ hui; simp [Matrix.one_apply_ne (Ne.symm hui)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    have h3 : ∑ u : Fin n, ∑ v : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i u * P u v * (1 : Matrix (Fin n) (Fin n) ℝ) j v =
        P i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro v _ hvj; simp [Matrix.one_apply_ne (Ne.symm hvj)]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      · intro u _ hui
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [Matrix.one_apply_ne (Ne.symm hui)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2, h3, Matrix.sub_apply]
    ring
  rwa [hval] at hd_sum

lemma trace_zeroIdx_pairing {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ} (hMsym : M.IsSymm)
    (w : ZeroIdx A → ℝ) :
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if h1 : i < j then
        if h0 : A i j = 0 then w ⟨(i, j), ⟨h1, h0⟩⟩ else 0
      else if h2 : j < i then
        if h0 : A j i = 0 then w ⟨(j, i), ⟨h2, h0⟩⟩ else 0
      else 0
    Matrix.trace (Y * M) = ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) := by
  intro Y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, Y i j * M j i =
      ∑ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hMsym.apply i j]
  rw [hsplit]
  have hpoint : ∀ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 =
      (if x.1 < x.2 ∧ A x.1 x.2 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) +
      (if x.2 < x.1 ∧ A x.2 x.1 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) := by
    intro ⟨i, j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
      by_cases h0 : A i j = 0
      · simp [h, hn, h0]
      · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, h0]
        simp [h, hn, h0, hY0]
    · have hY0 : Y i i = 0 := by simp [Y]
      simp [hY0]
    · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
      by_cases h0 : A j i = 0
      · simp [h, hn, h0]
      · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, hn, h0]
        simp [h, hn, h0, hY0]
  rw [Finset.sum_congr rfl fun x _ => hpoint x]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2 ∧ A x.1 x.2 = 0),
      Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
    symm
    refine Finset.sum_bij (fun p _ => p.1)
      (fun p _ => by simp [p.2.1, p.2.2])
      (fun p₁ _ p₂ _ heq => Subtype.ext heq)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ => by simp [Y, p.2.1, p.2.2])
  have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 < x.1 ∧ A x.2 x.1 = 0),
      Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
    symm
    refine Finset.sum_bij (fun p _ => (p.1.2, p.1.1))
      (fun p _ => by simp [p.2.1, p.2.2])
      (fun p₁ _ p₂ _ heq => by
        apply Subtype.ext
        rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩
        rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨(x.2, x.1), hx⟩, Finset.mem_univ _, Prod.ext rfl rfl⟩)
      (fun p _ => by
        have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2.1)
        rw [hMsym.apply p.1.1 p.1.2]
        simp [Y, p.2.1, hn, p.2.2])
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma q_le_of_smp_subgraph {n : ℕ} {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G₀) (hSMP : HasSMP A) :
    q G ≤ A.charpoly.roots.toFinset.card := by
  classical
  let Param := (SkewIdx n → ℝ) × (Fin n → ℝ)
  let f : Param → (ZeroIdx A → ℝ) := fun kc p => smpPhi A kc p.1.1 p.1.2
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun p => contDiff_smpPhi_entry A p.1.1 p.1.2
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f 0) 0 :=
    hf_cd.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hderiv : ∀ (hd : Param) (p : ZeroIdx A),
      fderiv ℝ f 0 hd p = 2 * (toSkew hd.1 * A - A * toSkew hd.1) p.1.1 p.1.2 +
        (∑ r : Fin n, hd.2 r • A ^ (r : ℕ)) p.1.1 p.1.2 := by
    intro hd p
    have hcomp : HasDerivAt (fun t : ℝ => f (t • hd)) (fderiv ℝ f 0 hd) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • hd) hd 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const hd
      have hf0' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • hd) := by
        simpa [zero_smul] using hf_strict.hasFDerivAt
      exact hf0'.comp_hasDerivAt (0 : ℝ) h1
    have hp1 : HasDerivAt (fun t : ℝ => smpPhi A (t • hd) p.1.1 p.1.2) (fderiv ℝ f 0 hd p) 0 :=
      (hasDerivAt_pi.mp hcomp) p
    have hp2 := hasDerivAt_smpPhi_line A hd p.1.1 p.1.2
    exact hp1.unique hp2
  have hsurj : LinearMap.range (fderiv ℝ f 0).toLinearMap = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range (fderiv ℝ f 0).toLinearMap < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let w : ZeroIdx A → ℝ := fun p => φ (Pi.single p 1)
    have hφ_eq : ∀ y : ZeroIdx A → ℝ, φ y = ∑ p : ZeroIdx A, w p * y p := by
      intro y
      have hy : y = ∑ p : ZeroIdx A, y p • Pi.single p (1 : ℝ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ_ne
      ext p
      exact congrFun hw0 p
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if h1 : i < j then
        if h0 : A i j = 0 then w ⟨(i, j), ⟨h1, h0⟩⟩ else 0
      else if h2 : j < i then
        if h0 : A j i = 0 then w ⟨(j, i), ⟨h2, h0⟩⟩ else 0
      else 0
    have hYsym : Y.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
        simp [h, hn]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        simp [h, hn]
    have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
    have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := by
      intro i j hij
      simp only [Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, hij]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : A j i ≠ 0 := by rwa [hA.1.apply i j]
        simp [h, hn, hji]
    have hφ_on_deriv : ∀ hd : Param, φ (fderiv ℝ f 0 hd) = 0 := by
      intro hd
      have hmem : φ (fderiv ℝ f 0 hd) ∈
          Submodule.map φ (LinearMap.range (fderiv ℝ f 0).toLinearMap) :=
        ⟨fderiv ℝ f 0 hd, ⟨hd, rfl⟩, rfl⟩
      rw [hφ_zero] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have htr : ∀ h : SkewIdx n → ℝ, Matrix.trace ((A * Y - Y * A) * toSkew h) = 0 := by
      intro h
      let H := toSkew h
      let M := H * A - A * H
      have hMsym : M.IsSymm := by
        change (H * A - A * H)ᵀ = H * A - A * H
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          toSkew_transpose h, hA.1.eq]
        noncomm_ring
      have htr_eq : Matrix.trace ((A * Y - Y * A) * H) = Matrix.trace (Y * M) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
        have h1 : Matrix.trace (A * Y * H) = Matrix.trace (Y * (H * A)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (Y * H), Matrix.mul_assoc]
        have h2 : Matrix.trace (Y * A * H) = Matrix.trace (Y * (A * H)) := by
          rw [Matrix.mul_assoc]
        rw [h1, h2]
      rw [htr_eq]
      have hpair := trace_zeroIdx_pairing (A := A) hMsym w
      change Matrix.trace (Y * M) = _ at hpair
      have hφ0 := hφ_on_deriv (h, 0)
      rw [hφ_eq] at hφ0
      have heq0 : ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) = 0 := by
        simpa [hderiv (h, 0), M, H] using hφ0
      rw [hpair, heq0]
    let C := A * Y - Y * A
    have hCskew : Cᵀ = -C := by
      change (A * Y - Y * A)ᵀ = -(A * Y - Y * A)
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA.1.eq, hYsym.eq]
      noncomm_ring
    let h₀ : SkewIdx n → ℝ := fun p => -C p.1.1 p.1.2
    have hh₀ : toSkew h₀ = -C := by
      ext i j
      simp only [toSkew, Matrix.of_apply, Matrix.neg_apply, h₀]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h]
      · have hdiag : C i i = -C i i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) i
        simp; linarith
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [h, hn, hji]
    have htr0 := htr h₀
    change Matrix.trace (C * toSkew h₀) = 0 at htr0
    rw [hh₀, Matrix.trace] at htr0
    have hsq : ∑ i : Fin n, ∑ j : Fin n, C i j * C i j = 0 := by
      have h1 : ∀ i : Fin n, (C * -C) i i = ∑ j : Fin n, C i j * C i j := fun i => by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [hji]
      have h2 : ∑ i : Fin n, (C * -C) i i = ∑ i : Fin n, ∑ j : Fin n, C i j * C i j :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [← h2]
      exact htr0
    have hC0 : C = 0 := by
      have hall1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (C i j))).mp hsq
      ext i j
      have hall2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_self_nonneg (C i j))).mp (hall1 i (Finset.mem_univ i))
      exact mul_self_eq_zero.mp (hall2 j (Finset.mem_univ j))
    have hYcomm : A * Y = Y * A := sub_eq_zero.mp hC0
    have hYtr_fin : ∀ r : Fin n, Matrix.trace (A ^ (r : ℕ) * Y) = 0 := by
      intro r
      have hφr := hφ_on_deriv (0, Pi.single r 1)
      rw [hφ_eq] at hφr
      have hsingle : ∀ p : ZeroIdx A,
          (∑ s : Fin n, (Pi.single r (1 : ℝ) : Fin n → ℝ) s • A ^ (s : ℕ)) p.1.1 p.1.2 =
            (A ^ (r : ℕ)) p.1.1 p.1.2 := by
        intro p
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
        · intro h0; exact absurd (Finset.mem_univ r) h0
      have heqr : ∑ p : ZeroIdx A, w p * (A ^ (r : ℕ)) p.1.1 p.1.2 = 0 := by
        simpa [hderiv (0, Pi.single r 1), toSkew_zero, hsingle] using hφr
      have hpair := trace_zeroIdx_pairing (A := A) (isSymm_pow hA.1 (r : ℕ)) w
      change Matrix.trace (Y * A ^ (r : ℕ)) = _ at hpair
      have h2eq : ∑ p : ZeroIdx A, w p * (2 * (A ^ (r : ℕ)) p.1.1 p.1.2) =
          2 * ∑ p : ZeroIdx A, w p * (A ^ (r : ℕ)) p.1.1 p.1.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [Matrix.trace_mul_comm, hpair, h2eq, heqr, mul_zero]
    have hYtr : ∀ d : ℕ, Matrix.trace (A ^ d * Y) = 0 :=
      trace_pow_mul_eq_zero_of_lt_dim hA.1 hYtr_fin
    have hY0 : Y = 0 := hSMP Y hYsym hYdiag hYzero hYcomm hYtr
    apply hw_ne
    funext p
    have := congrFun (congrFun hY0 p.1.1) p.1.2
    simpa [Y, p.2.1, p.2.2] using this
  have hmap : Filter.map f (nhds (0 : Param)) = nhds (f 0) :=
    hf_strict.map_nhds_eq_of_surj hsurj
  have hf0 : f 0 = 0 := by
    funext p
    simp [f, smpPhi_zero, p.2.2]
  rw [hf0] at hmap
  let U : Set Param := { kc | ∀ i j, A i j ≠ 0 → smpPhi A kc i j ≠ 0 }
  have hU_open : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, ⋂ j : Fin n,
        { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } := by
      ext kc; simp [U]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hAij : A i j = 0
    · have hset : { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } = Set.univ := by
        ext kc; simp [hAij]
      rw [hset]
      exact isOpen_univ
    · have hcont : Continuous (fun kc => smpPhi A kc i j) :=
        (contDiff_smpPhi_entry A i j).continuous
      have hset : { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } =
          { kc : Param | smpPhi A kc i j ≠ 0 } := by
        ext kc; simp [hAij]
      rw [hset]
      exact isOpen_ne_fun hcont continuous_const
  have h0U : (0 : Param) ∈ U := fun i j hij => by
    rwa [smpPhi_zero]
  have hfU : f '' U ∈ nhds (0 : ZeroIdx A → ℝ) := by
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds h0U)
  let v : ℝ → (ZeroIdx A → ℝ) := fun t p => if G.Adj p.1.1 p.1.2 then t else 0
  have hv_cont : Continuous v :=
    continuous_pi fun p => by
      by_cases hadj : G.Adj p.1.1 p.1.2
      · simp only [v, hadj, ↓reduceIte]; exact continuous_id
      · simp only [v, hadj, ↓reduceIte]; exact continuous_const
  have hv0 : v 0 = 0 := by funext p; simp [v]
  have hpre : v ⁻¹' (f '' U) ∈ nhds (0 : ℝ) :=
    hv_cont.continuousAt.preimage_mem_nhds (by rwa [hv0])
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
    linarith
  obtain ⟨kc, hkcU, hfkc⟩ := hball ht_mem
  have hBmem : smpPhi A kc ∈ S G := by
    refine ⟨smpPhi_isSymm hA.1 kc, fun i j hij => ?_⟩
    by_cases hAij : A i j = 0
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · let p : ZeroIdx A := ⟨(i, j), ⟨hlt, hAij⟩⟩
        have heq : smpPhi A kc i j = v (ε / 2) p := congrFun hfkc p
        rw [heq]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
      · exact absurd rfl hij
      · have hAji : A j i = 0 := by rwa [← hA.1.apply j i]
        let p : ZeroIdx A := ⟨(j, i), ⟨hgt, hAji⟩⟩
        have heq : smpPhi A kc j i = v (ε / 2) p := congrFun hfkc p
        have hsym_ij : smpPhi A kc i j = smpPhi A kc j i :=
          (smpPhi_isSymm hA.1 kc).apply j i
        rw [hsym_ij, heq, G.adj_comm]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
    · have hG0 : G₀.Adj i j := (hA.2 i j hij).mp hAij
      have hG : G.Adj i j := hle hG0
      exact ⟨fun _ => hG, fun _ => hkcU i j hAij⟩
  exact (q_le G (smpPhi A kc) hBmem).trans (smpPhi_roots_le hA.1 kc)

/- ============================================================================
   SECTION 4: The Flipped-Cycle SMP Matrix (`arXiv:1511.06705`, Theorem 48)
   ============================================================================ -/

def nextIdx {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

def prevIdx {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(i.1 + (k + 2)) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma prevIdx_nextIdx {k : ℕ} (i : Fin (k + 3)) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  dsimp [prevIdx, nextIdx]
  have hi := i.2
  by_cases h : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + (k + 2) = i.1 + (k + 3) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = k + 3 := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma nextIdx_prevIdx {k : ℕ} (i : Fin (k + 3)) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have hi := i.2
  by_cases h : i.1 = 0
  · have h1 : (prevIdx i).1 = k + 2 := by
      dsimp [prevIdx]
      rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
    change ((prevIdx i).1 + 1) % (k + 3) = i.1
    rw [h1, h, show k + 2 + 1 = k + 3 by omega, Nat.mod_self]
  · have h1 : (prevIdx i).1 = i.1 - 1 := by
      dsimp [prevIdx]
      rw [show i.1 + (k + 2) = (i.1 - 1) + (k + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    change ((prevIdx i).1 + 1) % (k + 3) = i.1
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

lemma nextIdx_injective {k : ℕ} : Function.Injective (nextIdx (k := k)) :=
  Function.LeftInverse.injective prevIdx_nextIdx

lemma nextIdx_ne_self {k : ℕ} (i : Fin (k + 3)) : nextIdx i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [nextIdx] at hval
  have hi := i.2
  by_cases hlt : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : i.1 + 1 = k + 3 := by omega
    rw [heq, Nat.mod_self] at hval; omega

lemma nextIdx_ne_prevIdx {k : ℕ} (i : Fin (k + 3)) : nextIdx i ≠ prevIdx i := by
  intro h
  have h2 : nextIdx (nextIdx i) = i := by
    calc nextIdx (nextIdx i) = nextIdx (prevIdx i) := congrArg nextIdx h
      _ = i := nextIdx_prevIdx i
  have hval := congrArg Fin.val h2
  dsimp [nextIdx] at hval
  have hi := i.2
  by_cases h1 : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2' : i.1 + 1 + 1 < k + 3
    · rw [Nat.mod_eq_of_lt h2'] at hval; omega
    · have : i.1 + 1 + 1 = k + 3 := by omega
      rw [this, Nat.mod_self] at hval; omega
  · have : i.1 + 1 = k + 3 := by omega
    rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega

def signNext {k : ℕ} (i : Fin (k + 3)) : ℝ :=
  if i.1 + 1 < k + 3 then 1 else -1

lemma signNext_sq {k : ℕ} (i : Fin (k + 3)) : signNext i * signNext i = 1 := by
  dsimp [signNext]
  split_ifs <;> norm_num

lemma signNext_ne_zero {k : ℕ} (i : Fin (k + 3)) : signNext i ≠ 0 := by
  dsimp [signNext]
  split_ifs <;> norm_num

def flipShift (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  Matrix.of fun i j => if j = nextIdx i then signNext i else 0

def flipCycleMat (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  flipShift k + (flipShift k)ᵀ

def cycleStdGraph (k : ℕ) : SimpleGraph (Fin (k + 3)) :=
  SimpleGraph.fromRel fun i j => j = nextIdx i

lemma cycleStdGraph_adj {k : ℕ} (i j : Fin (k + 3)) :
    (cycleStdGraph k).Adj i j ↔ j = nextIdx i ∨ i = nextIdx j := by
  simp only [cycleStdGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | rfl
    · exact (nextIdx_ne_self i).symm
    · exact nextIdx_ne_self j

lemma flipCycleMat_mem_S (k : ℕ) : flipCycleMat k ∈ S (cycleStdGraph k) := by
  refine ⟨?_, fun i j hij => ?_⟩
  · ext i j
    simp [flipCycleMat, Matrix.transpose_apply, add_comm]
  · rw [cycleStdGraph_adj]
    simp only [flipCycleMat, flipShift, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h1 : j = nextIdx i
    · have h2 : i ≠ nextIdx j := by
        intro h2
        apply nextIdx_ne_prevIdx i
        rw [← h1]
        exact (congrArg prevIdx h2).trans (prevIdx_nextIdx j) |>.symm
      rw [if_pos h1, if_neg h2, add_zero]
      exact ⟨fun _ => Or.inl h1, fun _ => signNext_ne_zero i⟩
    · by_cases h2 : i = nextIdx j
      · rw [if_neg h1, if_pos h2, zero_add]
        exact ⟨fun _ => Or.inr h2, fun _ => signNext_ne_zero j⟩
      · rw [if_neg h1, if_neg h2, add_zero]
        simp [h1, h2]

lemma flipShift_mul_left {k m : ℕ} (M : Matrix (Fin (k + 3)) (Fin m) ℝ) (i : Fin (k + 3))
    (j : Fin m) :
    (flipShift k * M) i j = signNext i * M (nextIdx i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (nextIdx i)]
  · simp [flipShift]
  · intro t _ hne; simp [flipShift, hne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

lemma mul_flipShift_transpose {k m : ℕ} (M : Matrix (Fin m) (Fin (k + 3)) ℝ) (i : Fin m)
    (j : Fin (k + 3)) :
    (M * (flipShift k)ᵀ) i j = M i (nextIdx j) * signNext j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (nextIdx j)]
  · simp [flipShift]
  · intro t _ hne; simp [flipShift, hne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

lemma mul_flipShift_right {k m : ℕ} (M : Matrix (Fin m) (Fin (k + 3)) ℝ) (i : Fin m)
    (j : Fin (k + 3)) :
    (M * flipShift k) i j = M i (prevIdx j) * signNext (prevIdx j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (prevIdx j)]
  · simp [flipShift, nextIdx_prevIdx]
  · intro t _ hne
    have hnj : j ≠ nextIdx t := fun hj => hne ((congrArg prevIdx hj).trans (prevIdx_nextIdx t)).symm
    simp [flipShift, hnj]
  · intro h0; exact absurd (Finset.mem_univ _) h0

lemma flipShift_mul_transpose (k : ℕ) : flipShift k * (flipShift k)ᵀ = 1 := by
  ext i j
  rw [mul_flipShift_transpose]
  simp only [flipShift, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [signNext_sq]
  · have hne : nextIdx j ≠ nextIdx i := fun h => hij (nextIdx_injective h).symm
    simp [hij, hne]

lemma flipShift_transpose_mul (k : ℕ) : (flipShift k)ᵀ * flipShift k = 1 := by
  ext i j
  rw [mul_flipShift_right]
  simp only [Matrix.transpose_apply, flipShift, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [nextIdx_prevIdx, signNext_sq]
  · have hne : i ≠ nextIdx (prevIdx j) := by rwa [nextIdx_prevIdx]
    simp [hij, hne]

lemma flipShift_pow_apply (k : ℕ) :
    ∀ r : ℕ, r ≤ k + 3 → ∀ i j : Fin (k + 3),
      ((flipShift k) ^ r) i j =
        if i.1 + r < k + 3 then (if j.1 = i.1 + r then 1 else 0)
        else (if j.1 = i.1 + r - (k + 3) then -1 else 0) := by
  intro r
  induction r with
  | zero =>
    intro _ i j
    have hi := i.2
    simp only [pow_zero, Matrix.one_apply, add_zero, hi, ↓reduceIte]
    by_cases h : j.1 = i.1
    · have hj : i = j := Fin.ext h.symm
      simp [h, hj]
    · have hj : i ≠ j := fun heq => h (congrArg Fin.val heq).symm
      simp [h, hj]
  | succ r ih =>
    intro hr i j
    rw [pow_succ', flipShift_mul_left, ih (by omega) (nextIdx i) j]
    have hi := i.2
    have hj := j.2
    by_cases h_end : i.1 + 1 < k + 3
    · have hnx : (nextIdx i).1 = i.1 + 1 := Nat.mod_eq_of_lt h_end
      have hsn : signNext i = 1 := if_pos h_end
      rw [hsn, one_mul, hnx]
      by_cases hlt : i.1 + 1 + r < k + 3
      · have hlt' : i.1 + (r + 1) < k + 3 := by omega
        have heq_add : i.1 + 1 + r = i.1 + (r + 1) := by omega
        simp [hlt', heq_add]
      · have hnlt' : ¬ (i.1 + (r + 1) < k + 3) := by omega
        have heq_sub : i.1 + 1 + r - (k + 3) = i.1 + (r + 1) - (k + 3) := by omega
        simp [hlt, hnlt', heq_sub]
    · have hieq : i.1 + 1 = k + 3 := by omega
      have hnx : (nextIdx i).1 = 0 := by dsimp [nextIdx]; rw [hieq, Nat.mod_self]
      have hsn : signNext i = -1 := if_neg h_end
      have hrlt : r < k + 3 := by omega
      have hnlt' : ¬ (i.1 + (r + 1) < k + 3) := by omega
      have hsub : i.1 + (r + 1) - (k + 3) = r := by omega
      rw [hsn, hnx]
      simp only [zero_add, hrlt, hnlt', ↓reduceIte, hsub]
      by_cases hjr : j.1 = r <;> simp [hjr]

lemma flipShift_pow_dim (k : ℕ) : (flipShift k) ^ (k + 3) = -1 := by
  ext i j
  rw [flipShift_pow_apply k (k + 3) (le_refl _) i j]
  have hi := i.2
  have hnlt : ¬ (i.1 + (k + 3) < k + 3) := by omega
  have hsub : i.1 + (k + 3) - (k + 3) = i.1 := by omega
  simp only [hnlt, ↓reduceIte, hsub, Matrix.neg_apply, Matrix.one_apply]
  by_cases h : j.1 = i.1
  · have hij : i = j := Fin.ext h.symm
    simp [h, hij]
  · have hij : i ≠ j := fun heq => h (congrArg Fin.val heq).symm
    simp [h, hij]

noncomputable def cheb : ℕ → ℝ[X]
  | 0 => 2
  | 1 => X
  | r + 2 => X * cheb (r + 1) - cheb r

lemma aeval_flipCycleMat_cheb (k : ℕ) :
    ∀ r : ℕ, aeval (flipCycleMat k) (cheb r) = (flipShift k) ^ r + ((flipShift k)ᵀ) ^ r
  | 0 => by
    rw [cheb, show (2 : ℝ[X]) = 1 + 1 by norm_num, map_add, map_one, pow_zero, pow_zero]
  | 1 => by simp [cheb, flipCycleMat]
  | r + 2 => by
    simp only [cheb, map_sub, map_mul, aeval_X, aeval_flipCycleMat_cheb k (r + 1),
      aeval_flipCycleMat_cheb k r]
    set C := flipShift k
    change (C + Cᵀ) * (C ^ (r + 1) + (Cᵀ) ^ (r + 1)) - (C ^ r + (Cᵀ) ^ r) =
      C ^ (r + 2) + (Cᵀ) ^ (r + 2)
    have hCCt : C * Cᵀ = 1 := flipShift_mul_transpose k
    have hCtC : Cᵀ * C = 1 := flipShift_transpose_mul k
    have h1 : C * (Cᵀ) ^ (r + 1) = (Cᵀ) ^ r := by
      rw [pow_succ', ← mul_assoc, hCCt, one_mul]
    have h2 : Cᵀ * C ^ (r + 1) = C ^ r := by
      rw [pow_succ', ← mul_assoc, hCtC, one_mul]
    rw [add_mul, mul_add, mul_add, ← pow_succ', h1, h2, ← pow_succ']
    abel

lemma cheb_monic_and_deg :
    ∀ r : ℕ, (r = 0 → (cheb r).natDegree = 0) ∧
      (1 ≤ r → (cheb r).Monic ∧ (cheb r).natDegree = r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r'
    · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      change (2 : ℝ[X]).natDegree = 0
      simp
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      simp [cheb, Polynomial.monic_X, Polynomial.natDegree_X]
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      obtain ⟨hmon1, hdeg1⟩ := (ih (r' + 1) (by omega)).2 (by omega)
      have hdeg_r' : (cheb r').degree < (X * cheb (r' + 1)).degree := by
        apply Polynomial.degree_lt_degree
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
          Polynomial.natDegree_X, hdeg1]
        rcases r' with _ | r''
        · have h0 : (cheb 0).natDegree = 0 := by simp [cheb]
          omega
        · obtain ⟨_, hdeg0⟩ := (ih (r'' + 1) (by omega)).2 (by omega)
          omega
      have hmonic : (cheb (r' + 2)).Monic := by
        dsimp [cheb]
        exact (Polynomial.monic_X.mul hmon1).sub_of_left hdeg_r'
      have hdeg : (cheb (r' + 2)).natDegree = r' + 2 := by
        dsimp [cheb]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
            Polynomial.natDegree_X, hdeg1]
          omega
        · rcases r' with _ | r''
          · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
              Polynomial.natDegree_X, hdeg1]
            have h0 : (cheb 0).natDegree = 0 := by simp [cheb]
            omega
          · obtain ⟨_, hdeg0⟩ := (ih (r'' + 1) (by omega)).2 (by omega)
            rw [hdeg0, Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
              Polynomial.natDegree_X, hdeg1]
            omega
      exact ⟨hmonic, hdeg⟩

lemma flipCycleMat_roots_le (k : ℕ) :
    (k + 3) / 2 + (flipCycleMat k).charpoly.roots.toFinset.card ≤ k + 3 := by
  set m := k + 3
  set q0 := m / 2
  set C := flipShift k
  have hCm : C ^ m = -1 := flipShift_pow_dim k
  have hCCt_pow : ∀ d : ℕ, (Cᵀ) ^ d * C ^ d = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc (Cᵀ) ^ (d + 1) * C ^ (d + 1)
          = (Cᵀ) ^ d * (Cᵀ * C) * C ^ d := by
              rw [pow_succ, pow_succ', mul_assoc, mul_assoc, ← mul_assoc Cᵀ]
        _ = 1 := by rw [flipShift_transpose_mul, mul_one, ih]
  by_cases heven : m % 2 = 0
  · have hm_eq : 2 * q0 = m := by omega
    have hq_ge : 1 ≤ q0 := by omega
    obtain ⟨hmonic, hdeg⟩ := (cheb_monic_and_deg q0).2 hq_ge
    have hae : aeval (flipCycleMat k) (cheb q0) = 0 := by
      rw [aeval_flipCycleMat_cheb]
      have h1 : C ^ q0 + (Cᵀ) ^ q0 = (Cᵀ) ^ q0 * (C ^ (2 * q0) + 1) := by
        rw [mul_add, mul_one, two_mul, pow_add, ← mul_assoc, hCCt_pow, one_mul]
      rw [h1, hm_eq, hCm, neg_add_cancel, mul_zero]
    have hle := card_roots_le_of_annihilator (flipCycleMat k) (flipCycleMat_mem_S k).1
      (cheb q0) hmonic.ne_zero hae
    rw [hdeg] at hle
    omega
  · have hm_eq : 2 * q0 + 1 = m := by omega
    have hq_ge : 1 ≤ q0 := by omega
    obtain ⟨hm1, hd1⟩ := (cheb_monic_and_deg (q0 + 1)).2 (by omega)
    obtain ⟨hm0, hd0⟩ := (cheb_monic_and_deg q0).2 hq_ge
    let P := cheb (q0 + 1) + cheb q0
    have hP_monic : P.Monic := by
      refine hm1.add_of_left (Polynomial.degree_lt_degree ?_)
      omega
    have hP_deg : P.natDegree = q0 + 1 := by
      dsimp [P]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hd1
      · omega
    have hae : aeval (flipCycleMat k) P = 0 := by
      dsimp [P]
      rw [map_add, aeval_flipCycleMat_cheb, aeval_flipCycleMat_cheb]
      have h1 : C ^ (q0 + 1) + (Cᵀ) ^ q0 = 0 := by
        calc C ^ (q0 + 1) + (Cᵀ) ^ q0
            = (Cᵀ) ^ q0 * (C ^ (2 * q0 + 1) + 1) := by
                rw [mul_add, mul_one, show 2 * q0 + 1 = q0 + (q0 + 1) by omega,
                  pow_add C q0 (q0 + 1), ← mul_assoc, hCCt_pow, one_mul]
          _ = 0 := by rw [hm_eq, hCm, neg_add_cancel, mul_zero]
      have h2 : ((Cᵀ) ^ (q0 + 1) + C ^ q0) = 0 := by
        have ht := congrArg Matrix.transpose h1
        simpa [Matrix.transpose_add, Matrix.transpose_pow] using ht
      calc (C ^ (q0 + 1) + (Cᵀ) ^ (q0 + 1)) + (C ^ q0 + (Cᵀ) ^ q0)
          = (C ^ (q0 + 1) + (Cᵀ) ^ q0) + ((Cᵀ) ^ (q0 + 1) + C ^ q0) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    have hle := card_roots_le_of_annihilator (flipCycleMat k) (flipCycleMat_mem_S k).1
      P hP_monic.ne_zero hae
    rw [hP_deg] at hle
    omega

lemma flipCycleMat_hasSMP (k : ℕ) : HasSMP (flipCycleMat k) := by
  set m := k + 3
  set C := flipShift k
  set A := flipCycleMat k
  intro X hXsym hXdiag hXzero hcomm htr
  have hX_next : ∀ i : Fin m, X i (nextIdx i) = 0 := by
    intro i
    refine hXzero i (nextIdx i) ?_
    exact ((flipCycleMat_mem_S k).2 i (nextIdx i) (nextIdx_ne_self i).symm).mpr
      ((cycleStdGraph_adj i (nextIdx i)).mpr (Or.inl rfl))
  have hX_prev : ∀ i : Fin m, X (nextIdx i) i = 0 := fun i =>
    (hXsym.apply i (nextIdx i)).trans (hX_next i)
  let D := C * X - X * C
  have hDC_eq : D = X * Cᵀ - Cᵀ * X := by
    have h1 : (C + Cᵀ) * X = X * (C + Cᵀ) := hcomm
    calc D = (C + Cᵀ) * X - Cᵀ * X - X * C := by dsimp only [D]; noncomm_ring
      _ = X * (C + Cᵀ) - Cᵀ * X - X * C := by rw [h1]
      _ = X * Cᵀ - Cᵀ * X := by noncomm_ring
  have hCDC : C * D * C = D := by
    calc C * D * C
        = C * (X * Cᵀ - Cᵀ * X) * C := by rw [hDC_eq]
      _ = C * X * (Cᵀ * C) - (C * Cᵀ) * X * C := by noncomm_ring
      _ = C * X - X * C := by rw [flipShift_transpose_mul, flipShift_mul_transpose, mul_one, one_mul]
      _ = D := rfl
  have hD_step : ∀ i j : Fin m,
      D i j = signNext i * D (nextIdx i) (prevIdx j) * signNext (prevIdx j) := by
    intro i j
    have h := congrFun (congrFun hCDC i) j
    dsimp only [C] at h
    rw [← h, mul_flipShift_right, flipShift_mul_left]
  have hD_diag : ∀ i : Fin m, D i i = 0 := by
    intro i
    dsimp only [D, C]
    rw [Matrix.sub_apply, flipShift_mul_left, mul_flipShift_right, hX_prev i,
      show X i (prevIdx i) = 0 from by
        have := hX_prev (prevIdx i)
        rwa [nextIdx_prevIdx] at this]
    ring
  have hD_super : ∀ i : Fin m, D i (nextIdx i) = 0 := by
    intro i
    dsimp only [D, C]
    rw [Matrix.sub_apply, flipShift_mul_left, mul_flipShift_right, prevIdx_nextIdx,
      hXdiag (nextIdx i), hXdiag i]
    ring
  have hD_band : ∀ d : ℕ, d < m → ∀ i j : Fin m, (j.1 + m - i.1) % m = d → D i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd i j hdist
      have hi := i.2; have hj := j.2
      rcases d with _ | _ | d'
      · have hij : i = j := by
          apply Fin.ext
          by_cases hle : i.1 ≤ j.1
          · have hlt : j.1 - i.1 < m := by omega
            have hrew : (j.1 + m - i.1) % m = j.1 - i.1 := by
              rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt]
            omega
          · have hlt : j.1 + m - i.1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt] at hdist
            omega
        subst hij
        exact hD_diag i
      · have hij : j = nextIdx i := by
          apply Fin.ext
          dsimp [nextIdx]
          by_cases hle : i.1 ≤ j.1
          · have hlt : j.1 - i.1 < m := by omega
            have hrew : (j.1 + m - i.1) % m = j.1 - i.1 := by
              rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt]
            rw [hrew] at hdist
            have hj_eq : j.1 = i.1 + 1 := by omega
            rw [hj_eq, Nat.mod_eq_of_lt (by omega)]
          · have hlt : j.1 + m - i.1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt] at hdist
            have hi_eq : i.1 + 1 = m := by omega
            have hj_eq : j.1 = 0 := by omega
            rw [hi_eq, Nat.mod_self, hj_eq]
        subst hij
        exact hD_super i
      · have hdist' : ((prevIdx j).1 + m - (nextIdx i).1) % m = d' := by
          dsimp [prevIdx, nextIdx]
          have hnx : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [show i.1 + 1 = m by omega, Nat.mod_self]
          have hpr : (j.1 + (k + 2)) % m = if j.1 = 0 then k + 2 else j.1 - 1 := by
            split_ifs with hj0
            · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
            · rw [show j.1 + (k + 2) = (j.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          change ((j.1 + (k + 2)) % m + m - (i.1 + 1) % m) % m = d'
          rw [hnx, hpr]
          have hd_val : (if i.1 ≤ j.1 then j.1 - i.1 else j.1 + m - i.1) = d' + 2 := by
            split_ifs with hle
            · have hlt : j.1 - i.1 < m := by omega
              rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt] at hdist
              exact hdist
            · rw [Nat.mod_eq_of_lt (by omega)] at hdist
              exact hdist
          have hor : (if j.1 = 0 then k + 2 else j.1 - 1) + m -
              (if i.1 + 1 < m then i.1 + 1 else 0) = d' ∨
              (if j.1 = 0 then k + 2 else j.1 - 1) + m -
              (if i.1 + 1 < m then i.1 + 1 else 0) = d' + m := by
            split_ifs at hd_val ⊢ <;> omega
          rcases hor with heq | heq
          · rw [heq, Nat.mod_eq_of_lt (by omega)]
          · rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hD_step i j, ih d' (by omega) (by omega) (nextIdx i) (prevIdx j) hdist']
        ring
  have hCX : C * X = X * C := by
    apply sub_eq_zero.mp
    ext i j
    exact hD_band ((j.1 + m - i.1) % m) (Nat.mod_lt _ (Nat.succ_pos _)) i j rfl
  have hCXCt : C * X * Cᵀ = X := by
    rw [hCX, mul_assoc, flipShift_mul_transpose, mul_one]
  have hcomm_pow : ∀ d : ℕ, C * (C ^ d * X) * Cᵀ = C ^ d * X := by
    intro d
    calc C * (C ^ d * X) * Cᵀ
        = C ^ d * (C * X * Cᵀ) := by
            rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, mul_assoc, ← mul_assoc C X Cᵀ]
      _ = C ^ d * X := by rw [hCXCt]
  have htrace_const : ∀ M : Matrix (Fin m) (Fin m) ℝ, C * M * Cᵀ = M →
      Matrix.trace M = (m : ℝ) * M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
    intro M hM
    have hstep : ∀ i : Fin m, M (nextIdx i) (nextIdx i) = M i i := by
      intro i
      have h := congrFun (congrFun hM i) i
      dsimp only [C] at h
      rw [mul_flipShift_transpose, flipShift_mul_left] at h
      have h2 : M (nextIdx i) (nextIdx i) * (signNext i * signNext i) = M i i := by
        linarith
      rwa [signNext_sq, mul_one] at h2
    have hall : ∀ r : ℕ, (hr : r < m) → M ⟨r, hr⟩ ⟨r, hr⟩ = M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hr' : r < m := by omega
        have hnx : nextIdx ⟨r, hr'⟩ = ⟨r + 1, hr⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hr)
        rw [← hnx, hstep, ih hr']
    simp only [Matrix.trace, Matrix.diag_apply]
    have hcongr : ∑ i : Fin m, M i i = ∑ _i : Fin m, M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ :=
      Finset.sum_congr rfl fun i _ => hall i.1 i.2
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hrow0 : ∀ d : ℕ, (hd : d < m) → X ⟨d, hd⟩ ⟨0, Nat.succ_pos _⟩ = 0 := by
    intro d hd
    have htr_cheb : Matrix.trace (aeval A (cheb d) * X) = 0 :=
      trace_aeval_mul_eq_zero htr (cheb d)
    rw [aeval_flipCycleMat_cheb, add_mul, Matrix.trace_add] at htr_cheb
    have htr_eq : Matrix.trace (((Cᵀ) ^ d) * X) = Matrix.trace (C ^ d * X) := by
      calc Matrix.trace (((Cᵀ) ^ d) * X)
          = Matrix.trace ((((Cᵀ) ^ d) * X)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (X * C ^ d) := by
            rw [Matrix.transpose_mul, ← Matrix.transpose_pow, Matrix.transpose_transpose, hXsym.eq]
        _ = Matrix.trace (C ^ d * X) := Matrix.trace_mul_comm X (C ^ d)
    rw [htr_eq] at htr_cheb
    have htr_Cd : Matrix.trace (C ^ d * X) = 0 := by linarith
    rw [htrace_const (C ^ d * X) (hcomm_pow d)] at htr_Cd
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h00 : (C ^ d * X) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = 0 :=
      (mul_eq_zero.mp htr_Cd).resolve_left hm_ne
    have hdk : d < k + 3 := hd
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d, hd⟩] at h00
    · rw [flipShift_pow_apply k d (by omega) ⟨0, Nat.succ_pos _⟩ ⟨d, hd⟩] at h00
      simpa [hdk] using h00
    · intro t _ htd
      rw [flipShift_pow_apply k d (by omega) ⟨0, Nat.succ_pos _⟩ t]
      have hne : t.1 ≠ d := fun h => htd (Fin.ext h)
      simp [hdk, hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hcol0 : ∀ j : Fin m, X ⟨0, Nat.succ_pos _⟩ j = 0 := fun j =>
    (hXsym.apply j ⟨0, Nat.succ_pos _⟩).trans (hrow0 j.1 j.2)
  have hX_all : ∀ r : ℕ, (hr : r < m) → ∀ j : Fin m, X ⟨r, hr⟩ j = 0 := by
    intro r
    induction r with
    | zero => intro _ j; exact hcol0 j
    | succ r ih =>
      intro hr j
      have hr' : r < m := by omega
      have hnx : nextIdx ⟨r, hr'⟩ = ⟨r + 1, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
      have h := congrFun (congrFun hCXCt ⟨r, hr'⟩) (prevIdx j)
      dsimp only [C] at h
      rw [mul_flipShift_transpose, nextIdx_prevIdx, flipShift_mul_left, hnx,
        ih hr' (prevIdx j)] at h
      have h1 : signNext ⟨r, hr'⟩ * X ⟨r + 1, hr⟩ j = 0 :=
        (mul_eq_zero.mp h).resolve_right (signNext_ne_zero (prevIdx j))
      exact (mul_eq_zero.mp h1).resolve_left (signNext_ne_zero ⟨r, hr'⟩)
  ext i j
  exact hX_all i.1 i.2 j

/- ============================================================================
   SECTION 5: Disjoint Block Packing, Padding & Final Assembly of `H2`
   ============================================================================ -/

def HasSMPWitness {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ),
    Finset.univ.map f = B ∧ w + A.charpoly.roots.toFinset.card ≤ m ∧
    (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧ HasSMP A

lemma cycle_to_smpWitness {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ)
    (hcyc : ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    HasSMPWitness G B w := by
  obtain ⟨k, f, hmap, rfl, hadj⟩ := hcyc
  refine ⟨k + 3, f, cycleStdGraph k, flipCycleMat k, hmap, flipCycleMat_roots_le k, ?_,
    flipCycleMat_mem_S k, flipCycleMat_hasSMP k⟩
  intro i j hij
  rcases (cycleStdGraph_adj i j).mp hij with rfl | rfl
  · exact hadj i
  · exact (hadj j).symm

lemma combine_smpWitness {n : ℕ} {G : SimpleGraph (Fin n)} {B₁ B₂ : Finset (Fin n)} {w₁ w₂ : ℕ}
    (hdisj : Disjoint B₁ B₂) (h₁ : HasSMPWitness G B₁ w₁) (h₂ : HasSMPWitness G B₂ w₂) :
    HasSMPWitness G (B₁ ∪ B₂) (w₁ + w₂) := by
  classical
  obtain ⟨m₁, f₁, K₁, A₁, hm₁, hw₁, hsub₁, hS₁, hSMP₁⟩ := h₁
  obtain ⟨m₂, f₂, K₂, A₂, hm₂, hw₂, hsub₂, hS₂, hSMP₂⟩ := h₂
  have hne_f : ∀ i j, f₁ i ≠ f₂ j := by
    intro i j heq
    have h1 : f₁ i ∈ B₁ := by rw [← hm₁]; exact Finset.mem_map_of_mem f₁ (Finset.mem_univ i)
    have h2 : f₁ i ∈ B₂ := by rw [heq, ← hm₂]; exact Finset.mem_map_of_mem f₂ (Finset.mem_univ j)
    exact Finset.disjoint_left.mp hdisj h1 h2
  set e := (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
  let f : Fin (m₁ + m₂) ↪ Fin n :=
    ⟨fun x => Sum.elim f₁ f₂ (e.symm x), by
      intro x y hxy
      apply e.symm.injective
      rcases hx : e.symm x with i | i <;> rcases hy : e.symm y with j | j <;>
        simp only [hx, hy, Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg Sum.inl (f₁.injective hxy)
      · exact absurd hxy (hne_f i j)
      · exact absurd hxy.symm (hne_f j i)
      · exact congrArg Sum.inr (f₂.injective hxy)⟩
  have hf_map : Finset.univ.map f = B₁ ∪ B₂ := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union, ← hm₁, ← hm₂]
    constructor
    · rintro ⟨x, rfl⟩
      rcases hx : e.symm x with i | j
      · exact Or.inl ⟨i, by change f₁ i = Sum.elim f₁ f₂ (e.symm x); rw [hx]; rfl⟩
      · exact Or.inr ⟨j, by change f₂ j = Sum.elim f₁ f₂ (e.symm x); rw [hx]; rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨e (Sum.inl i), by change Sum.elim f₁ f₂ (e.symm (e (Sum.inl i))) = f₁ i; simp⟩
      · exact ⟨e (Sum.inr j), by change Sum.elim f₁ f₂ (e.symm (e (Sum.inr j))) = f₂ j; simp⟩
  let c : ℝ := 1 + ∑ r ∈ A₁.charpoly.roots.toFinset, |r| + ∑ r ∈ A₂.charpoly.roots.toFinset, |r|
  let A₂' := A₂ + Matrix.scalar (Fin m₂) c
  have hS₂' : A₂' ∈ S K₂ := add_scalar_mem_S hS₂ c
  have hSMP₂' : HasSMP A₂' := hasSMP_add_scalar hSMP₂ c
  have hdisj_roots : Disjoint A₁.charpoly.roots.toFinset A₂'.charpoly.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r₁ hr₁ hr₂
    rw [roots_add_scalar_eq_image, Finset.mem_image] at hr₂
    obtain ⟨r₂, hr₂_mem, heq⟩ := hr₂
    have hb1 : r₁ ≤ ∑ r ∈ A₁.charpoly.roots.toFinset, |r| :=
      (le_abs_self r₁).trans (Finset.single_le_sum (fun r _ => abs_nonneg r) hr₁)
    have hb2 : -r₂ ≤ ∑ r ∈ A₂.charpoly.roots.toFinset, |r| :=
      (neg_le_abs r₂).trans (Finset.single_le_sum (fun r _ => abs_nonneg r) hr₂_mem)
    dsimp [c] at heq
    linarith
  let K : SimpleGraph (Fin (m₁ + m₂)) := SimpleGraph.fromRel fun x y =>
    match e.symm x, e.symm y with
    | Sum.inl i, Sum.inl j => K₁.Adj i j
    | Sum.inr i, Sum.inr j => K₂.Adj i j
    | _, _ => False
  have hK_adj : ∀ x y : Fin (m₁ + m₂), K.Adj x y ↔
      (∃ i j, e.symm x = Sum.inl i ∧ e.symm y = Sum.inl j ∧ K₁.Adj i j) ∨
      (∃ i j, e.symm x = Sum.inr i ∧ e.symm y = Sum.inr j ∧ K₂.Adj i j) := by
    intro x y
    simp only [K, SimpleGraph.fromRel_adj]
    rcases hx : e.symm x with i | i <;> rcases hy : e.symm y with j | j
    · constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl ⟨i, j, rfl, rfl, h⟩
        · exact Or.inl ⟨i, j, rfl, rfl, h.symm⟩
      · rintro (⟨i', j', hi', hj', hadj⟩ | ⟨i', j', hi', _, _⟩)
        · cases hi'; cases hj'
          exact ⟨fun h => K₁.ne_of_adj hadj (by simpa [hx, hy] using congrArg e.symm h), Or.inl hadj⟩
        · cases hi'
    · simp
    · simp
    · constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inr ⟨i, j, rfl, rfl, h⟩
        · exact Or.inr ⟨i, j, rfl, rfl, h.symm⟩
      · rintro (⟨i', j', hi', _, _⟩ | ⟨i', j', hi', hj', hadj⟩)
        · cases hi'
        · cases hi'; cases hj'
          exact ⟨fun h => K₂.ne_of_adj hadj (by simpa [hx, hy] using congrArg e.symm h), Or.inl hadj⟩
  let A := Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂')
  have hA_mem : A ∈ S K := by
    refine ⟨?_, fun x y hxy => ?_⟩
    · ext x y
      simp only [A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e.symm x with i | i <;> rcases e.symm y with j | j
      · exact hS₁.1.apply i j
      · simp
      · simp
      · exact hS₂'.1.apply i j
    · rw [hK_adj]
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases hx : e.symm x with i | i <;> rcases hy : e.symm y with j | j
      · have hij : i ≠ j := fun h => hne (by rw [hx, hy, h])
        simp [hS₁.2 i j hij]
      · simp
      · simp
      · have hij : i ≠ j := fun h => hne (by rw [hx, hy, h])
        simp [hS₂'.2 i j hij]
  have hA_SMP : HasSMP A := hasSMP_fromBlocks hS₁.1 hS₂'.1 hSMP₁ hSMP₂' hdisj_roots
  have hA_roots : A.charpoly.roots.toFinset.card ≤
      A₁.charpoly.roots.toFinset.card + A₂.charpoly.roots.toFinset.card := by
    have hcp : A.charpoly = A₁.charpoly * A₂'.charpoly := by
      dsimp only [A]
      rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic A₁).ne_zero
      (Matrix.charpoly_monic A₂').ne_zero), Multiset.toFinset_add]
    exact (Finset.card_union_le _ _).trans (by rw [roots_add_scalar_card])
  refine ⟨m₁ + m₂, f, K, A, hf_map, by omega, ?_, hA_mem, hA_SMP⟩
  intro x y hxy
  rcases (hK_adj x y).mp hxy with ⟨i, j, hx, hy, hadj⟩ | ⟨i, j, hx, hy, hadj⟩
  · change G.Adj (Sum.elim f₁ f₂ (e.symm x)) (Sum.elim f₁ f₂ (e.symm y))
    rw [hx, hy]
    exact hsub₁ i j hadj
  · change G.Adj (Sum.elim f₁ f₂ (e.symm x)) (Sum.elim f₁ f₂ (e.symm y))
    rw [hx, hy]
    exact hsub₂ i j hadj

lemma list_smpWitness {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ L : List (Finset (Fin n) × ℕ),
      L.Pairwise (fun a b => Disjoint a.1 b.1) →
      (∀ p ∈ L, HasSMPWitness G p.1 p.2) →
      HasSMPWitness G (L.foldr (fun p acc => p.1 ∪ acc) ∅) (L.map Prod.snd).sum
  | [], _, _ => by
    refine ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, ⊥, 0, by simp, by simp, fun i => Fin.elim0 i,
      ⟨by ext i; exact Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
    intro M _ _ _ _ _
    ext i; exact Fin.elim0 i
  | p :: ps, hpw, hall => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hp_disj, hps_pw⟩ := hpw
    have hp := hall p List.mem_cons_self
    have hps := list_smpWitness G ps hps_pw (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    have hdisj : Disjoint p.1 (ps.foldr (fun q acc => q.1 ∪ acc) ∅) := by
      clear hp hps hall hps_pw
      induction ps with
      | nil => simp
      | cons q qs ih =>
        simp only [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hp_disj q List.mem_cons_self,
          ih (fun r hr => hp_disj r (List.mem_cons_of_mem _ hr))⟩
    simpa using combine_smpWitness hdisj hp hps

noncomputable def extendEmbeddingEquiv {k n : ℕ} (f : Fin k ↪ Fin n) :
    Fin k ⊕ Fin (n - k) ≃ Fin n := by
  classical
  let s : Finset (Fin n) := Finset.univ.image f
  have hcard_s : s.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hcard_c : (Finset.univ \ s).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_s]
  let e1 : Fin k ≃ s :=
    { toFun := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun i =>
        f.injective (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
      right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  let e2 : Fin (n - k) ≃ { x : Fin n // x ∉ s } :=
    (Finset.equivFinOfCardEq hcard_c).symm.trans
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s))

lemma extendEmbeddingEquiv_inl {k n : ℕ} (f : Fin k ↪ Fin n) (i : Fin k) :
    extendEmbeddingEquiv f (Sum.inl i) = f i := rfl

lemma q_add_le_of_smpWitness {n : ℕ} (G : SimpleGraph (Fin n)) {B : Finset (Fin n)} {w : ℕ}
    (hwit : HasSMPWitness G B w) : q G + w ≤ n := by
  obtain ⟨k, f, H, A, _, hw_le, hf, hA, hSMP⟩ := hwit
  have hk_le : k ≤ n := by
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  let M : ℝ := 1 + ∑ r ∈ A.charpoly.roots.toFinset, |r|
  let d' : Fin (n - k) → ℝ := fun j => M + (j.val : ℝ)
  have hd'_inj : Function.Injective d' := by
    intro i j hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by dsimp [d'] at hij; linarith
    exact Fin.ext (Nat.cast_injective hval)
  let D : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Matrix.diagonal d'
  have hD_sym : D.IsSymm := Matrix.isSymm_diagonal d'
  have hD_SMP : HasSMP D := hasSMP_of_hasSSP (hasSSP_diagonal hd'_inj)
  have hdisj_D : Disjoint A.charpoly.roots.toFinset D.charpoly.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hr hDr
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic D).ne_zero,
      Polynomial.IsRoot.def, Matrix.charpoly_diagonal, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hDr
    obtain ⟨j, _, hj0⟩ := hDr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    have hle : r ≤ ∑ x ∈ A.charpoly.roots.toFinset, |x| :=
      (le_abs_self r).trans (Finset.single_le_sum (fun x _ => abs_nonneg x) hr)
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    dsimp [d', M] at hj0
    linarith
  let e_sum : Fin k ⊕ Fin (n - k) ≃ Fin (k + (n - k)) := finSumFinEquiv
  let e_ext : Fin k ⊕ Fin (n - k) ≃ Fin n := extendEmbeddingEquiv f
  let e_perm : Fin (k + (n - k)) ≃ Fin n := e_sum.symm.trans e_ext
  let A_sum := Matrix.reindex e_sum e_sum (Matrix.fromBlocks A 0 0 D)
  have hSMP_sum : HasSMP A_sum := hasSMP_fromBlocks hA.1 hD_sym hSMP hD_SMP hdisj_D
  let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e_perm e_perm A_sum
  have hA'_eq : A' = Matrix.reindex e_ext e_ext (Matrix.fromBlocks A 0 0 D) := by
    ext x y
    simp [A', A_sum, e_perm, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hSMP' : HasSMP A' := hasSMP_reindex e_perm hSMP_sum
  let G₀ : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b
  have hG0_adj : ∀ x y : Fin n, G₀.Adj x y ↔ ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b := by
    intro x y
    simp only [G₀, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)⟩
      · exact ⟨a, b, rfl, rfl, hab⟩
      · exact ⟨b, a, rfl, rfl, hab.symm⟩
    · rintro ⟨a, b, rfl, rfl, hab⟩
      exact ⟨fun h => H.ne_of_adj hab (f.injective h), Or.inl ⟨a, b, rfl, rfl, hab⟩⟩
  have hle : G₀ ≤ G := by
    intro x y hxy
    obtain ⟨a, b, rfl, rfl, hab⟩ := (hG0_adj x y).mp hxy
    exact hf a b hab
  have hA'_mem : A' ∈ S G₀ := by
    rw [hA'_eq]
    refine ⟨?_, fun x y hxy => ?_⟩
    · ext x y
      simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e_ext.symm x with i | i <;> rcases e_ext.symm y with j | j
      · exact hA.1.apply i j
      · simp
      · simp
      · exact hD_sym.apply i j
    · rw [hG0_adj]
      have hne : e_ext.symm x ≠ e_ext.symm y := fun h => hxy (e_ext.symm.injective h)
      have hx : x = e_ext (e_ext.symm x) := (e_ext.apply_symm_apply x).symm
      have hy : y = e_ext (e_ext.symm y) := (e_ext.apply_symm_apply y).symm
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases hx' : e_ext.symm x with i | i <;> rcases hy' : e_ext.symm y with j | j
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        have hfx : f i = x := by rw [hx, hx', extendEmbeddingEquiv_inl]
        have hfy : f j = y := by rw [hy, hy', extendEmbeddingEquiv_inl]
        simp only [Matrix.fromBlocks_apply₁₁, hA.2 i j hij]
        constructor
        · intro hab; exact ⟨i, j, hfx, hfy, hab⟩
        · rintro ⟨a, b, ha, hb, hab⟩
          have hai : a = i := f.injective (ha.trans hfx.symm)
          have hbj : b = j := f.injective (hb.trans hfy.symm)
          rwa [hai, hbj] at hab
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, _, hb, _⟩
        have : e_ext (Sum.inl b) = e_ext (Sum.inr j) := by
          rw [extendEmbeddingEquiv_inl, hb, hy, hy']
        exact Sum.inl_ne_inr (e_ext.injective this)
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e_ext (Sum.inl a) = e_ext (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e_ext.injective this)
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simp only [D, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hij, ↓reduceIte,
          ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e_ext (Sum.inl a) = e_ext (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e_ext.injective this)
  have hq := q_le_of_smp_subgraph hle A' hA'_mem hSMP'
  have hcp : A'.charpoly = A.charpoly * D.charpoly := by
    rw [hA'_eq, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hroots_le : A'.charpoly.roots.toFinset.card ≤
      A.charpoly.roots.toFinset.card + (n - k) := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic A).ne_zero
      (Matrix.charpoly_monic D).ne_zero), Multiset.toFinset_add]
    calc (A.charpoly.roots.toFinset ∪ D.charpoly.roots.toFinset).card
        ≤ A.charpoly.roots.toFinset.card + D.charpoly.roots.toFinset.card :=
            Finset.card_union_le _ _
      _ ≤ A.charpoly.roots.toFinset.card + (n - k) := by
            gcongr; exact card_roots_le_dim D
  have hq_le := hq.trans hroots_le
  omega

end OMA.P_arxiv_1807_06436_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1.H2 := by
  intro n G _ L hpw hall
  refine OMA.P_arxiv_1807_06436_R1_H2_R1_H2.q_add_le_of_smpWitness G
    (OMA.P_arxiv_1807_06436_R1_H2_R1_H2.list_smpWitness G L hpw (fun p hp => ?_))
  rcases hall p hp with ⟨m, f, K, A, _, hmap, hw, hsub, hA, hSSP⟩ | hcyc
  · exact ⟨m, f, K, A, hmap, hw, hsub, hA,
      OMA.P_arxiv_1807_06436_R1_H2_R1_H2.hasSMP_of_hasSSP hSSP⟩
  · exact OMA.P_arxiv_1807_06436_R1_H2_R1_H2.cycle_to_smpWitness G p.1 p.2 hcyc
