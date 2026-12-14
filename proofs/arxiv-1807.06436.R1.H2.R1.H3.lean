import OMAReductions.R_arxiv_1807_06436_R1_H2_R1

-- Credit: @devallibus

/-!
# Proof of `OMA.R_arxiv_1807_06436_R1_H2_R1.H3` (High-`q` Nordhaus–Gaddum Theorem)

We prove `OMA.R_arxiv_1807_06436_R1_H2_R1.H3` (`arXiv:1807.06436`, Theorem 6.3):
for every `n ≥ 8` and every `G : SimpleGraph (Fin n)` with `n ≤ q G + 1`, we have
`q G + q Gᶜ ≤ n + 2`.
-/

namespace OMA.P_arxiv_1807_06436_R1_H2_R1_H3

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1 OMA.R_arxiv_1807_06436_R1_H2_R1
open SimpleGraph Polynomial Matrix

/- ============================================================================
   SECTION 1: Spectral Annihilator, `HasSSP`, & `HasSMP` Utilities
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

lemma aeval_mapMatrix_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) :
    aeval (A.map (Int.castRingHom ℝ)) (p.map (Int.castRingHom ℝ)) =
      (aeval A p).map (Int.castRingHom ℝ) := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    RingHom.mapMatrix (Int.castRingHom ℝ)
  change aeval (f A) (p.map (Int.castRingHom ℝ)) = f (aeval A p)
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ => ?_) (fun k a => ?_)
  · simp [Polynomial.map_add, map_add, hp₁, hp₂]
  · simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow]
    congr 1; ext i j; simp [f]

lemma card_roots_le_of_int_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (p : ℤ[X]) (hmonic : p.Monic) (hzero : aeval A p = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hsymR : (A.map (Int.castRingHom ℝ)).IsSymm := by
    ext i j
    simpa [Matrix.transpose_apply] using congrArg (Int.castRingHom ℝ) (congrFun (congrFun hsym i) j)
  have hmonicR : (p.map (Int.castRingHom ℝ)).Monic := hmonic.map (Int.castRingHom ℝ)
  have hzeroR : aeval (A.map (Int.castRingHom ℝ)) (p.map (Int.castRingHom ℝ)) = 0 := by
    rw [aeval_mapMatrix_int, hzero]; ext i j; simp
  have hdeg : (p.map (Int.castRingHom ℝ)).natDegree = p.natDegree :=
    hmonic.natDegree_map (Int.castRingHom ℝ)
  rw [← hdeg]
  exact card_roots_le_of_annihilator _ hsymR _ hmonicR.ne_zero hzeroR

lemma int_matrix_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpat : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) :
    A.map (Int.castRingHom ℝ) ∈ S G := by
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [Matrix.transpose_apply] using congrArg (Int.castRingHom ℝ) (congrFun (congrFun hsym i) j)
  · intro i j hij
    simp only [Matrix.map_apply, eq_intCast, ne_eq, Int.cast_eq_zero]
    exact hpat i j hij

lemma card_roots_le_3_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c2 c1 c0 : ℤ)
    (hzero : A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 3 := by
  let p : ℤ[X] := X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail : (C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · calc (C c2 * X ^ 2 : ℤ[X]).degree
            ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 3 + (C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 3).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le c2 (X ^ 2)).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_4_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c3 c2 c1 c0 : ℤ)
    (hzero : A ^ 4 + c3 • A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 4 := by
  let p : ℤ[X] := X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail :
      (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · calc (C c3 * X ^ 3 : ℤ[X]).degree
              ≤ (C c3 : ℤ[X]).degree + (X ^ 3 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
        · calc (C c2 * X ^ 2 : ℤ[X]).degree
              ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (X ^ 4 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 4 + (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (Polynomial.monic_X_pow 4).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le c3 (X ^ 3)).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le c2 (X ^ 2)).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one, Algebra.smul_def, add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

def graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ M i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hsym.apply i j]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma int_mat_mem_graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) :
    M.map (Int.castRingHom ℝ) ∈ S (graphOfMat M hsym) :=
  int_matrix_mem_S (graphOfMat M hsym) M hsym (fun i j hij => by simp [graphOfMat, hij])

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
  · rw [map_add]; exact hp.add hq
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
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]; simp
  have hdvd : (∏ r ∈ S_A, (X - C r)) ∣ (∏ r ∈ S_A, (P - C (P.eval r))) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => ?_)
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
  obtain ⟨R, hR⟩ := hdvd
  have hae0 : aeval (aeval A P) Q = 0 := by
    have h1 : ∀ S : Finset ℝ, aeval (aeval A P) (∏ r ∈ S, (X - C (P.eval r))) =
        aeval A (∏ r ∈ S, (P - C (P.eval r))) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, map_mul, ih]; simp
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
      rw [← hp] at h1 h2; omega
    rw [heq, Polynomial.aeval_eq_sum_range' hdeg_lt, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.smul_mul, Matrix.trace_smul, htr ⟨j, hj⟩, smul_zero]

def HasSSP {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Prop :=
  ∀ X : Matrix α α ℝ, X.IsSymm → (∀ i, X i i = 0) →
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
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

lemma reindex_pow_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) (r : ℕ) :
    (Matrix.reindex e e M) ^ r = Matrix.reindex e e (M ^ r) := by
  induction r with
  | zero =>
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  | succ r ih => rw [pow_succ, pow_succ, ih, reindex_mul_eq]

lemma trace_reindex_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

lemma hasSSP_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℝ} (hSSP : HasSSP A) :
    HasSSP (Matrix.reindex e e A) := by
  intro X hXsym hXdiag hXzero hcomm
  let Y : Matrix α α ℝ := Matrix.reindex e.symm e.symm X
  have hXeq : X = Matrix.reindex e e Y := by ext i j; simp [Y]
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
      rw [← reindex_mul_eq, ← reindex_mul_eq, ← hXeq]; exact hcomm
    ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero hYcomm
  rw [hXeq, hY0]; ext i j; simp

lemma hasSSP_smul {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hSSP : HasSSP A) {c : ℝ} (hc : c ≠ 0) : HasSSP (c • A) := by
  intro X hXsym hXdiag hXzero hcomm
  refine hSSP X hXsym hXdiag (fun i j hij => hXzero i j (by simp [hc, hij])) ?_
  have h1 : c • (A * X) = c • (X * A) := by
    simpa [Matrix.smul_mul, Matrix.mul_smul] using hcomm
  exact smul_right_injective _ hc h1

lemma hasSMP_reindex {m k : ℕ} (e : Fin m ≃ Fin k) {A : Matrix (Fin m) (Fin m) ℝ}
    (hSMP : HasSMP A) : HasSMP (Matrix.reindex e e A) := by
  intro X hXsym hXdiag hXzero hcomm htr
  let Y : Matrix (Fin m) (Fin m) ℝ := Matrix.reindex e.symm e.symm X
  have hXeq : X = Matrix.reindex e e Y := by ext i j; simp [Y]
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
      rw [← reindex_mul_eq, ← reindex_mul_eq, ← hXeq]; exact hcomm
    ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hYtr : ∀ r : ℕ, Matrix.trace (A ^ r * Y) = 0 := fun r => by
    rw [← trace_reindex_eq e (A ^ r * Y), ← reindex_mul_eq, ← reindex_pow_eq, ← hXeq]
    exact htr r
  have hY0 : Y = 0 := hSMP Y hYsym hYdiag hYzero hYcomm hYtr
  rw [hXeq, hY0]; ext i j; simp

lemma hasSMP_add_scalar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSMP : HasSMP A) (c : ℝ) :
    HasSMP (A + Matrix.scalar (Fin n) c) := by
  set B := A + Matrix.scalar (Fin n) c
  have hB_eq : B = A + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [B, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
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
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def, Finset.mem_image, Matrix.eval_charpoly]
  constructor
  · intro hdet
    refine ⟨μ - c, ?_, by ring⟩
    have hmat : Matrix.scalar (Fin n) (μ - c) - A =
        Matrix.scalar (Fin n) μ - (A + Matrix.scalar (Fin n) c) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    rwa [hmat]
  · rintro ⟨r, hr, rfl⟩
    have hmat : Matrix.scalar (Fin n) (r + c) - (A + Matrix.scalar (Fin n) c) =
        Matrix.scalar (Fin n) r - A := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> ring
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
      C ((b - a)⁻¹) * C (b - a) := by rw [map_sub]; ring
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
  | succ r ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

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
      rw [← reindex_mul_eq, ← reindex_mul_eq, ← hZeq]; exact hZcomm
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
    have h1 := hBcomm; rw [hWblocks] at h1; simpa [B, Matrix.fromBlocks_multiply] using h1
  have h11_comm : A₁ * W.toBlocks₁₁ = W.toBlocks₁₁ * A₁ := by
    ext i j; exact congrFun (congrFun hcomm_blk (Sum.inl i)) (Sum.inl j)
  have h12_comm : A₁ * W.toBlocks₁₂ = W.toBlocks₁₂ * A₂ := by
    ext i j; exact congrFun (congrFun hcomm_blk (Sum.inl i)) (Sum.inr j)
  have h22_comm : A₂ * W.toBlocks₂₂ = W.toBlocks₂₂ * A₂ := by
    ext i j; exact congrFun (congrFun hcomm_blk (Sum.inr i)) (Sum.inr j)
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
    rw [hpow, htr_blk] at h1; exact h1
  have htr_poly : ∀ Q : ℝ[X], Matrix.trace (aeval A₁ Q * W.toBlocks₁₁) +
      Matrix.trace (aeval A₂ Q * W.toBlocks₂₂) = 0 := by
    intro Q
    refine Polynomial.induction_on' Q (fun p q hp hq => ?_) (fun k a => ?_)
    · rw [map_add, map_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add]; linarith
    · simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, ← mul_add, htr_sum k, mul_zero]
  have h11_tr : ∀ r : ℕ, Matrix.trace (A₁ ^ r * W.toBlocks₁₁) = 0 := by
    intro r
    have h := htr_poly (Polynomial.X ^ r * v * p₂)
    have hae1 : aeval A₁ (v * p₂) = 1 := by
      have h1 := congrArg (aeval A₁) huv
      rw [map_add, map_mul, hp₁0, mul_zero, zero_add, map_one] at h1; exact h1
    have hL : aeval A₁ (Polynomial.X ^ r * v * p₂) = A₁ ^ r := by
      rw [mul_assoc, map_mul, map_pow, aeval_X, hae1, mul_one]
    have hR : aeval A₂ (Polynomial.X ^ r * v * p₂) = 0 := by rw [map_mul, hp₂0, mul_zero]
    rw [hL, hR, zero_mul, Matrix.trace_zero, add_zero] at h; exact h
  have h22_tr : ∀ r : ℕ, Matrix.trace (A₂ ^ r * W.toBlocks₂₂) = 0 := by
    intro r
    have h := htr_poly (Polynomial.X ^ r * u * p₁)
    have hae2 : aeval A₂ (u * p₁) = 1 := by
      have h1 := congrArg (aeval A₂) huv
      rw [map_add, map_mul, map_mul, hp₂0, mul_zero, add_zero, ← map_mul, map_one] at h1; exact h1
    have hR : aeval A₂ (Polynomial.X ^ r * u * p₁) = A₂ ^ r := by
      rw [mul_assoc, map_mul, map_pow, aeval_X, hae2, mul_one]
    have hL : aeval A₁ (Polynomial.X ^ r * u * p₁) = 0 := by rw [map_mul, hp₁0, mul_zero]
    rw [hL, hR, zero_mul, Matrix.trace_zero, zero_add] at h; exact h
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
  rw [hZeq, hW0]; ext i j; simp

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
   SECTION 2: Cayley SMP & SSP Supergraph Theorems, Cycles, Campstool, & 3-Sun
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
  · simp [h, not_lt.mpr (le_of_lt h)]
  · simp
  · simp [h, not_lt.mpr (le_of_lt h)]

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
    have h1 : (1 - K) *ᵥ v = v - K *ᵥ v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1] at hv; exact (sub_eq_zero.mp hv).symm
  have hdot : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have hsym : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
        _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [hK]
        _ = -(K *ᵥ v ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [dotProduct_comm]
    linarith
  rw [hKv] at hdot
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hdot
  apply hv_ne; funext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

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

noncomputable def cayleyPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cayleyQ k * A * (cayleyQ k)ᵀ

lemma cayleyPhi_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : cayleyPhi A 0 = A := by
  simp [cayleyPhi, cayleyQ_zero]

lemma cayleyPhi_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (k : SkewIdx n → ℝ) : (cayleyPhi A k).IsSymm := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ)ᵀ = cayleyQ k * A * (cayleyQ k)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

lemma cayleyPhi_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    (cayleyPhi A k).charpoly = A.charpoly := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ).charpoly = A.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, cayleyQ_transpose_mul, Matrix.one_mul]

lemma cayleyPhi_sq_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsq : A * A = 1)
    (k : SkewIdx n → ℝ) : cayleyPhi A k * cayleyPhi A k = 1 := by
  calc (cayleyQ k * A * (cayleyQ k)ᵀ) * (cayleyQ k * A * (cayleyQ k)ᵀ)
      = cayleyQ k * A * ((cayleyQ k)ᵀ * cayleyQ k) * A * (cayleyQ k)ᵀ := by noncomm_ring
    _ = cayleyQ k * (A * A) * (cayleyQ k)ᵀ := by
          rw [cayleyQ_transpose_mul, Matrix.mul_one]; noncomm_ring
    _ = 1 := by rw [hAsq, Matrix.mul_one, cayleyQ_mul_transpose]

noncomputable def polyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + ∑ r : Fin n, c r • A ^ (r : ℕ)

noncomputable def smpPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (kc : (SkewIdx n → ℝ) × (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  cayleyQ kc.1 * polyMat A kc.2 * (cayleyQ kc.1)ᵀ

lemma smpPhi_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : smpPhi A 0 = A := by
  simp [smpPhi, polyMat, cayleyQ_zero]

lemma polyMat_eq_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    polyMat A c = aeval A (X + ∑ r : Fin n, C (c r) * X ^ (r : ℕ)) := by
  simp only [polyMat, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma smpPhi_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (kc : (SkewIdx n → ℝ) × (Fin n → ℝ)) : (smpPhi A kc).IsSymm := by
  have hP : (polyMat A kc.2).IsSymm := by rw [polyMat_eq_aeval]; exact isSymm_aeval hA _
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

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] [DecidableEq α]
    (M : E → Matrix α α ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm α,
        (Equiv.Perm.sign σ : ℝ) * ∏ i : α, M x (σ i) i := by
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
  · subst hr; simpa [Matrix.updateRow_self] using contDiff_const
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

lemma contDiff_cayleyPhi_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) := by
  have heq : (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) =
      fun k => ∑ r : Fin n, ∑ s : Fin n, cayleyQ k i r * A r s * cayleyQ k j s := by
    funext k
    simp only [cayleyPhi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
    ((contDiff_cayleyQ_entry i r).mul contDiff_const).mul (contDiff_cayleyQ_entry j s)

lemma contDiff_polyMat_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun c : Fin n → ℝ => polyMat A c i j) := by
  have heq : (fun c : Fin n → ℝ => polyMat A c i j) =
      fun c => A i j + ∑ r : Fin n, c r * (A ^ (r : ℕ)) i j := by
    funext c; simp [polyMat, Matrix.sum_apply, Matrix.smul_apply]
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

lemma hasDerivAt_cayleyPhi_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : SkewIdx n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyPhi A (t • h) i j)
      (2 * (toSkew h * A - A * toSkew h) i j) 0 := by
  have heq : (fun t : ℝ => cayleyPhi A (t • h) i j) =
      fun t => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s := by
    funext t
    simp only [cayleyPhi, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s)
      (∑ r : Fin n, ∑ s : Fin n,
        ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) 0 := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) i r * A r s)
        (2 * toSkew h i r * A r s) 0 :=
      (hasDerivAt_cayleyQ_line h i r).mul_const (A r s)
    have h2 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) j s) (2 * toSkew h j s) 0 :=
      hasDerivAt_cayleyQ_line h j s
    simpa [zero_smul, cayleyQ_zero] using h1.fun_mul h2
  have hval : (∑ r : Fin n, ∑ s : Fin n,
      ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) =
      2 * (toSkew h * A - A * toSkew h) i j := by
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, ∑ s : Fin n,
        2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
        2 * (toSkew h * A) i j := by
      have hinner : ∀ r : Fin n, ∑ s : Fin n,
          2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
          2 * (toSkew h i r * A r j) := fun r => by
        rw [Finset.sum_eq_single j]
        · simp [mul_assoc]
        · intro s _ hsj; simp [Matrix.one_apply_ne (Ne.symm hsj)]
        · intro h0; exact absurd (Finset.mem_univ j) h0
      simp_rw [hinner, ← Finset.mul_sum, Matrix.mul_apply]
    have h2 : ∑ r : Fin n, ∑ s : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s * (2 * toSkew h j s) =
        -(2 * (A * toSkew h) i j) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, one_mul]
        have hskew : ∀ s : Fin n, toSkew h j s = -toSkew h s j := fun s => by
          have := congrFun (congrFun (toSkew_transpose h) s) j
          simpa [Matrix.transpose_apply] using this
        simp_rw [hskew]
        rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      · intro r _ hri; simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2, Matrix.sub_apply]; ring
  rwa [hval] at hd

lemma hasDerivAt_polyMat_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => polyMat A (t • d) i j)
      ((∑ r : Fin n, d r • A ^ (r : ℕ)) i j) 0 := by
  have heq : (fun t : ℝ => polyMat A (t • d) i j) =
      fun t => A i j + t * ((∑ r : Fin n, d r • A ^ (r : ℕ)) i j) := by
    funext t; simp [polyMat, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_assoc]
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
        refine Finset.sum_congr rfl fun _ _ => by ring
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
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [Matrix.one_apply_ne (Ne.symm hui)]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [h1, h2, h3, Matrix.sub_apply]; ring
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
      (fun _ _ _ _ heq => Subtype.ext heq)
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
        rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨(x.2, x.1), hx⟩, Finset.mem_univ _, Prod.ext rfl rfl⟩)
      (fun p _ => by
        have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2.1)
        rw [hMsym.apply p.1.1 p.1.2]; simp [Y, p.2.1, hn, p.2.2])
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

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
    exact hp1.unique (hasDerivAt_smpPhi_line A hd p.1.1 p.1.2)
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
    have hw_ne : w ≠ 0 := fun hw0 => hφ_ne (by ext p; exact congrFun hw0 p)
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
      · simp [h, not_lt.mpr (le_of_lt h)]
      · simp
      · simp [h, not_lt.mpr (le_of_lt h)]
    have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
    have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := by
      intro i j hij
      simp only [Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, hij]
      · simp
      · have hji : A j i ≠ 0 := by rwa [hA.1.apply i j]
        simp [h, not_lt.mpr (le_of_lt h), hji]
    have hφ_on_deriv : ∀ hd : Param, φ (fderiv ℝ f 0 hd) = 0 := by
      intro hd
      have hmem : φ (fderiv ℝ f 0 hd) ∈
          Submodule.map φ (LinearMap.range (fderiv ℝ f 0).toLinearMap) :=
        ⟨fderiv ℝ f 0 hd, ⟨hd, rfl⟩, rfl⟩
      rw [hφ_zero] at hmem; exact (Submodule.mem_bot ℝ).mp hmem
    have htr : ∀ h : SkewIdx n → ℝ, Matrix.trace ((A * Y - Y * A) * toSkew h) = 0 := by
      intro h
      let H := toSkew h
      let M := H * A - A * H
      have hMsym : M.IsSymm := by
        change (H * A - A * H)ᵀ = H * A - A * H
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          toSkew_transpose h, hA.1.eq]; noncomm_ring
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
      · have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [h, not_lt.mpr (le_of_lt h), hji]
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
      rw [← Finset.sum_congr rfl fun i _ => h1 i]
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
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [Matrix.trace_mul_comm, hpair, h2eq, heqr, mul_zero]
    have hY0 : Y = 0 := hSMP Y hYsym hYdiag hYzero hYcomm
      (trace_pow_mul_eq_zero_of_lt_dim hA.1 hYtr_fin)
    apply hw_ne
    funext p
    have := congrFun (congrFun hY0 p.1.1) p.1.2
    simpa [Y, p.2.1, p.2.2] using this
  have hmap : Filter.map f (nhds (0 : Param)) = nhds (f 0) :=
    hf_strict.map_nhds_eq_of_surj hsurj
  have hf0 : f 0 = 0 := by funext p; simp [f, smpPhi_zero, p.2.2]
  rw [hf0] at hmap
  let U : Set Param := { kc | ∀ i j, A i j ≠ 0 → smpPhi A kc i j ≠ 0 }
  have hU_open : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, ⋂ j : Fin n,
        { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } := by ext kc; simp [U]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hAij : A i j = 0
    · have hset : { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } = Set.univ := by
        ext kc; simp [hAij]
      rw [hset]; exact isOpen_univ
    · have hcont : Continuous (fun kc => smpPhi A kc i j) :=
        (contDiff_smpPhi_entry A i j).continuous
      have hset : { kc : Param | A i j ≠ 0 → smpPhi A kc i j ≠ 0 } =
          { kc : Param | smpPhi A kc i j ≠ 0 } := by ext kc; simp [hAij]
      rw [hset]; exact isOpen_ne_fun hcont continuous_const
  have h0U : (0 : Param) ∈ U := fun i j hij => by rwa [smpPhi_zero]
  have hfU : f '' U ∈ nhds (0 : ZeroIdx A → ℝ) := by
    rw [← hmap]; exact Filter.image_mem_map (hU_open.mem_nhds h0U)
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
        rw [heq]; simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
      · exact absurd rfl hij
      · have hAji : A j i = 0 := by rwa [← hA.1.apply j i]
        let p : ZeroIdx A := ⟨(j, i), ⟨hgt, hAji⟩⟩
        have heq : smpPhi A kc j i = v (ε / 2) p := congrFun hfkc p
        have hsym_ij : smpPhi A kc i j = smpPhi A kc j i := (smpPhi_isSymm hA.1 kc).apply j i
        rw [hsym_ij, heq, G.adj_comm]; simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
    · exact ⟨fun _ => hle ((hA.2 i j hij).mp hAij), fun _ => hkcU i j hAij⟩
  exact (q_le G (smpPhi A kc) hBmem).trans (smpPhi_roots_le hA.1 kc)

-- ---- SSP Gram Matrix & Cospectral SSP Supergraph Theorem ----

noncomputable def edgePairs {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  by classical exact Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2

def symmBasis {n : ℕ} (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then 1 else 0

lemma symmBasis_isSymm {n : ℕ} (p : Fin n × Fin n) : (symmBasis p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symmBasis, Matrix.of_apply]; split_ifs <;> tauto

noncomputable def symmOfVec {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ e : ↥(edgePairs H), y e • symmBasis e.1

lemma symmOfVec_apply_lt {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ)
    {i j : Fin n} (hlt : i < j) (hadj : H.Adj i j) :
    symmOfVec H y i j = y ⟨(i, j), by classical simp [edgePairs, hlt, hadj]⟩ := by
  classical
  unfold symmOfVec; rw [Matrix.sum_apply]
  have hmem : (i, j) ∈ edgePairs H := by simp [edgePairs, hlt, hadj]
  rw [Finset.sum_eq_single ⟨(i, j), hmem⟩]
  · simp [symmBasis]
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    have hfalse : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne rfl
      · exact lt_asymm hlt hab'.1
    simp [symmBasis, hfalse]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symmOfVec_properties {n : ℕ} (H : SimpleGraph (Fin n)) (y : ↥(edgePairs H) → ℝ) :
    (symmOfVec H y).IsSymm ∧
    (∀ i, symmOfVec H y i i = 0) ∧
    (∀ i j, ¬ H.Adj i j → symmOfVec H y i j = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [symmOfVec, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show symmBasis e.1 j i = symmBasis e.1 i j from
      congrArg (fun M => M i j) (symmBasis_isSymm e.1)]
  · intro i
    simp only [symmOfVec, Matrix.sum_apply, Matrix.smul_apply, symmBasis, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    have hab' : a < b := (by simpa [edgePairs] using hab : a < b ∧ H.Adj a b).1
    have : ¬ ((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact lt_irrefl _ hab'
    simp [this]
  · intro i j hn
    simp only [symmOfVec, Matrix.sum_apply, Matrix.smul_apply, symmBasis, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    have hab' : a < b ∧ H.Adj a b := by simpa [edgePairs] using hab
    have : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hn hab'.2
      · exact hn hab'.2.symm
    simp [this]

lemma eq_symmOfVec {n : ℕ} (H : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ)
    (hXsymm : X.IsSymm) (hXdiag : ∀ i, X i i = 0) (hXsupp : ∀ i j, ¬ H.Adj i j → X i j = 0) :
    X = symmOfVec H (fun e => X e.1.1 e.1.2) := by
  classical
  have ⟨hSsymm, hSdiag, hSsupp⟩ := symmOfVec_properties H (fun e => X e.1.1 e.1.2)
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_cases hadj : H.Adj i j
    · rw [symmOfVec_apply_lt H _ hlt hadj]
    · rw [hXsupp i j hadj, hSsupp i j hadj]
  · rw [hXdiag i, hSdiag i]
  · by_cases hadj : H.Adj i j
    · rw [hXsymm.apply j i, hSsymm.apply j i, symmOfVec_apply_lt H _ hgt hadj.symm]
    · rw [hXsupp i j hadj, hSsupp i j hadj]

noncomputable def sspGram {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ↥(edgePairs H) ↥(edgePairs H) ℝ :=
  Matrix.of fun e₁ e₂ => ∑ i : Fin n, ∑ j : Fin n,
    ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
    ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j)

lemma symmOfVec_comm_apply {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (y : ↥(edgePairs H) → ℝ) (i j : Fin n) :
    (symmOfVec H y * P - P * symmOfVec H y) i j =
      ∑ e : ↥(edgePairs H), y e * ((symmBasis e.1 * P - P * symmBasis e.1) i j) := by
  simp only [symmOfVec, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma dotProduct_sspGram_mulVec {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (y : ↥(edgePairs H) → ℝ) :
    dotProduct y (sspGram H P *ᵥ y) =
      ∑ i : Fin n, ∑ j : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2 := by
  have hL : dotProduct y (sspGram H P *ᵥ y) =
      ∑ e₁ : ↥(edgePairs H), ∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
        y e₁ * y e₂ * ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
        ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) := by
    simp only [dotProduct, Matrix.mulVec, sspGram, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : (∑ i : Fin n, ∑ j : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ e₁ : ↥(edgePairs H), ∑ e₂ : ↥(edgePairs H),
        y e₁ * y e₂ * ((symmBasis e₁.1 * P - P * symmBasis e₁.1) i j) *
        ((symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) := by
    simp_rw [symmOfVec_comm_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]
  have s1 : ∀ e₁ : ↥(edgePairs H),
      (∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
        y e₁ * y e₂ * (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
        (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ e₂ : ↥(edgePairs H),
        y e₁ * y e₂ * (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
        (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j := fun _ => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [s1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma ssp_iff_sspGram_det_ne_zero {n : ℕ} (H : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    (∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.IsSymm → (∀ i, X i i = 0) → (∀ i j, ¬ H.Adj i j → X i j = 0) → P * X = X * P → X = 0) ↔
    (sspGram H P).det ≠ 0 := by
  constructor
  · intro hssp hdet
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : dotProduct y (sspGram H P *ᵥ y) = 0 := by rw [hy0, dotProduct_zero]
    rw [dotProduct_sspGram_mulVec] at hdot
    have hcomm0 : symmOfVec H y * P - P * symmOfVec H y = 0 := by
      ext i j
      have h1 : ((symmOfVec H y * P - P * symmOfVec H y) i j) ^ 2 ≤
          ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i b) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) i b) ^ 2 ≤
          ∑ a : Fin n, ∑ b : Fin n, ((symmOfVec H y * P - P * symmOfVec H y) a b) ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm ((h1.trans h2).trans_eq hdot) (sq_nonneg _))
    have ⟨hS1, hS2, hS3⟩ := symmOfVec_properties H y
    have hX0 := hssp (symmOfVec H y) hS1 hS2 hS3 (sub_eq_zero.mp hcomm0).symm
    apply hy_ne
    ext ⟨⟨a, b⟩, hab⟩
    have hab' : a < b ∧ H.Adj a b := by classical simpa [edgePairs] using hab
    have := congrArg (fun M => M a b) hX0
    rwa [symmOfVec_apply_lt H y hab'.1 hab'.2] at this
  · intro hdet X hXsymm hXdiag hXsupp hPX
    let y : ↥(edgePairs H) → ℝ := fun e => X e.1.1 e.1.2
    have hXeq : X = symmOfVec H y := eq_symmOfVec H X hXsymm hXdiag hXsupp
    have hcomm : symmOfVec H y * P - P * symmOfVec H y = 0 := by
      rw [← hXeq, sub_eq_zero]; exact hPX.symm
    have hmul0 : sspGram H P *ᵥ y = 0 := by
      ext e₁
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, sspGram, Matrix.of_apply, Finset.sum_mul]
      have hswap : (∑ e₂ : ↥(edgePairs H), ∑ i : Fin n, ∑ j : Fin n,
            (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
            (symmBasis e₂.1 * P - P * symmBasis e₂.1) i j * y e₂) =
          ∑ i : Fin n, ∑ j : Fin n,
            (symmBasis e₁.1 * P - P * symmBasis e₁.1) i j *
            ((symmOfVec H y * P - P * symmOfVec H y) i j) := by
        simp_rw [symmOfVec_comm_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hswap, hcomm]; simp
    have hy0 : y = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, hmul0⟩)
    rw [hXeq, hy0]; ext i j; simp [symmOfVec]

lemma contDiff_sspGram_det {n : ℕ} (H : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (sspGram H (cayleyPhi A k)).det) := by
  classical
  refine contDiff_matrix_det (fun k => sspGram H (cayleyPhi A k)) fun e₁ e₂ => ?_
  simp only [sspGram, Matrix.of_apply]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hc : ∀ p : Fin n × Fin n,
      ContDiff ℝ 1 (fun k : SkewIdx n → ℝ =>
        (symmBasis p * cayleyPhi A k - cayleyPhi A k * symmBasis p) i j) := by
    intro p
    have heq : (fun k : SkewIdx n → ℝ =>
        (symmBasis p * cayleyPhi A k - cayleyPhi A k * symmBasis p) i j) =
        fun k => (∑ r : Fin n, symmBasis p i r * cayleyPhi A k r j) -
          (∑ r : Fin n, cayleyPhi A k i r * symmBasis p r j) := by
      funext k; simp [Matrix.sub_apply, Matrix.mul_apply]
    rw [heq]
    exact (ContDiff.sum fun r _ => contDiff_const.mul (contDiff_cayleyPhi_entry A r j)).sub
      (ContDiff.sum fun r _ => (contDiff_cayleyPhi_entry A i r).mul contDiff_const)
  exact (hc e₁.1).mul (hc e₂.1)

/-- Theorem 1.2 (`thm:smp` for SSP): any supergraph `G` of `G₀` admits a cospectral SSP matrix
    preserving `B * B = 1` whenever `A * A = 1`. -/
lemma exists_ssp_supergraph {n : ℕ} {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G₀) (hSSP : HasSSP A) :
    ∃ B ∈ S G, B.charpoly = A.charpoly ∧ (A * A = 1 → B * B = 1) ∧ HasSSP B := by
  classical
  let f : (SkewIdx n → ℝ) → (ZeroIdx A → ℝ) := fun k p => cayleyPhi A k p.1.1 p.1.2
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun p => contDiff_cayleyPhi_entry A p.1.1 p.1.2
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f 0) 0 :=
    hf_cd.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hderiv : ∀ (h : SkewIdx n → ℝ) (p : ZeroIdx A),
      fderiv ℝ f 0 h p = 2 * (toSkew h * A - A * toSkew h) p.1.1 p.1.2 := by
    intro h p
    have hcomp : HasDerivAt (fun t : ℝ => f (t • h)) (fderiv ℝ f 0 h) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • h) h 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
      have hf0' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • h) := by
        simpa [zero_smul] using hf_strict.hasFDerivAt
      exact hf0'.comp_hasDerivAt (0 : ℝ) h1
    exact ((hasDerivAt_pi.mp hcomp) p).unique (hasDerivAt_cayleyPhi_line A h p.1.1 p.1.2)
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
    have hw_ne : w ≠ 0 := fun hw0 => hφ_ne (by ext p; exact congrFun hw0 p)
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
      · simp [h, not_lt.mpr (le_of_lt h)]
      · simp
      · simp [h, not_lt.mpr (le_of_lt h)]
    have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
    have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := by
      intro i j hij
      simp only [Y, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, hij]
      · simp
      · have hji : A j i ≠ 0 := by rwa [hA.1.apply i j]
        simp [h, not_lt.mpr (le_of_lt h), hji]
    have htr : ∀ h : SkewIdx n → ℝ, Matrix.trace ((A * Y - Y * A) * toSkew h) = 0 := by
      intro h
      let H := toSkew h
      let M := H * A - A * H
      have hMsym : M.IsSymm := by
        change (H * A - A * H)ᵀ = H * A - A * H
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          toSkew_transpose h, hA.1.eq]; noncomm_ring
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
      have hφ0 : φ (fderiv ℝ f 0 h) = 0 := by
        have hmem : φ (fderiv ℝ f 0 h) ∈
            Submodule.map φ (LinearMap.range (fderiv ℝ f 0).toLinearMap) :=
          ⟨fderiv ℝ f 0 h, ⟨h, rfl⟩, rfl⟩
        rw [hφ_zero] at hmem; exact (Submodule.mem_bot ℝ).mp hmem
      rw [hφ_eq] at hφ0
      have heq0 : ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) = 0 := by
        simpa [hderiv h, M, H] using hφ0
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
      · have hji : C j i = -C i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hCskew i) j
        simp [h, not_lt.mpr (le_of_lt h), hji]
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
      rw [← Finset.sum_congr rfl fun i _ => h1 i]; exact htr0
    have hC0 : C = 0 := by
      have hall1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (C i j))).mp hsq
      ext i j
      have hall2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_self_nonneg (C i j))).mp (hall1 i (Finset.mem_univ i))
      exact mul_self_eq_zero.mp (hall2 j (Finset.mem_univ j))
    have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero (sub_eq_zero.mp hC0)
    apply hw_ne
    funext p
    have := congrFun (congrFun hY0 p.1.1) p.1.2
    simpa [Y, p.2.1, p.2.2] using this
  have hmap : Filter.map f (nhds (0 : SkewIdx n → ℝ)) = nhds (f 0) :=
    hf_strict.map_nhds_eq_of_surj hsurj
  have hf0 : f 0 = 0 := by funext p; simp [f, cayleyPhi_zero, p.2.2]
  rw [hf0] at hmap
  have hdet0 : (sspGram Gᶜ A).det ≠ 0 := by
    refine (ssp_iff_sspGram_det_ne_zero Gᶜ A).mp fun X h1 h2 h3 h4 =>
      hSSP X h1 h2 (fun i j hij => ?_) h4
    by_cases heq : i = j
    · subst heq; exact h2 i
    · exact h3 i j fun hGc => hGc.2 (hle ((hA.2 i j heq).mp hij))
  let U₁ : Set (SkewIdx n → ℝ) := { k | ∀ i j, A i j ≠ 0 → cayleyPhi A k i j ≠ 0 }
  let U₂ : Set (SkewIdx n → ℝ) := { k | (sspGram Gᶜ (cayleyPhi A k)).det ≠ 0 }
  have hU₁_open : IsOpen U₁ := by
    have hUeq : U₁ = ⋂ i : Fin n, ⋂ j : Fin n,
        { k : SkewIdx n → ℝ | A i j ≠ 0 → cayleyPhi A k i j ≠ 0 } := by ext k; simp [U₁]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hAij : A i j = 0
    · convert isOpen_univ; ext k; simp [hAij]
    · have hcont : Continuous (fun k => cayleyPhi A k i j) :=
        (contDiff_cayleyPhi_entry A i j).continuous
      convert isOpen_ne_fun hcont (continuous_const (y := (0 : ℝ))) using 1
      ext k; simp [hAij]
  have hU₂_open : IsOpen U₂ :=
    isOpen_ne_fun (contDiff_sspGram_det Gᶜ A).continuous continuous_const
  have h0U : (0 : SkewIdx n → ℝ) ∈ U₁ ∩ U₂ :=
    ⟨fun i j hij => by rwa [cayleyPhi_zero], by simpa [U₂, cayleyPhi_zero] using hdet0⟩
  have hfU : f '' (U₁ ∩ U₂) ∈ nhds (0 : ZeroIdx A → ℝ) := by
    rw [← hmap]
    exact Filter.image_mem_map ((hU₁_open.inter hU₂_open).mem_nhds h0U)
  let v : ℝ → (ZeroIdx A → ℝ) := fun t p => if G.Adj p.1.1 p.1.2 then t else 0
  have hv_cont : Continuous v :=
    continuous_pi fun p => by
      by_cases hadj : G.Adj p.1.1 p.1.2
      · simp only [v, hadj, ↓reduceIte]; exact continuous_id
      · simp only [v, hadj, ↓reduceIte]; exact continuous_const
  have hv0 : v 0 = 0 := by funext p; simp [v]
  have hpre : v ⁻¹' (f '' (U₁ ∩ U₂)) ∈ nhds (0 : ℝ) :=
    hv_cont.continuousAt.preimage_mem_nhds (by rwa [hv0])
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
    linarith
  obtain ⟨k, ⟨hkU₁, hkU₂⟩, hfk⟩ := hball ht_mem
  have hBmem : cayleyPhi A k ∈ S G := by
    refine ⟨cayleyPhi_isSymm hA.1 k, fun i j hij => ?_⟩
    by_cases hAij : A i j = 0
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · let p : ZeroIdx A := ⟨(i, j), ⟨hlt, hAij⟩⟩
        have heq : cayleyPhi A k i j = v (ε / 2) p := congrFun hfk p
        rw [heq]; simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
      · exact absurd rfl hij
      · have hAji : A j i = 0 := by rwa [← hA.1.apply j i]
        let p : ZeroIdx A := ⟨(j, i), ⟨hgt, hAji⟩⟩
        have heq : cayleyPhi A k j i = v (ε / 2) p := congrFun hfk p
        have hsym_ij : cayleyPhi A k i j = cayleyPhi A k j i :=
          (cayleyPhi_isSymm hA.1 k).apply j i
        rw [hsym_ij, heq, G.adj_comm]; simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
    · exact ⟨fun _ => hle ((hA.2 i j hij).mp hAij), fun _ => hkU₁ i j hAij⟩
  have hB_SSP : HasSSP (cayleyPhi A k) := by
    have hgram := (ssp_iff_sspGram_det_ne_zero Gᶜ (cayleyPhi A k)).mpr hkU₂
    intro X hX1 hX2 hX3 hX4
    refine hgram X hX1 hX2 (fun i j hnGc => ?_) hX4
    by_cases hij : i = j
    · subst hij; exact hX2 i
    · have hG : G.Adj i j := by
        by_contra hnG; exact hnGc ⟨hij, hnG⟩
      exact hX3 i j ((hBmem.2 i j hij).mpr hG)
  exact ⟨cayleyPhi A k, hBmem, cayleyPhi_charpoly A k,
    fun hAsq => cayleyPhi_sq_eq_one hAsq k, hB_SSP⟩

-- ---- Flipped-Cycle SMP & SubgraphSMP Padding ----

def nextIdx {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

def prevIdx {k : ℕ} (i : Fin (k + 3)) : Fin (k + 3) :=
  ⟨(i.1 + (k + 2)) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma prevIdx_nextIdx {k : ℕ} (i : Fin (k + 3)) : prevIdx (nextIdx i) = i := by
  apply Fin.ext; dsimp [prevIdx, nextIdx]
  have hi := i.2
  by_cases h : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + (k + 2) = i.1 + (k + 3) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show i.1 + 1 = k + 3 by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma nextIdx_prevIdx {k : ℕ} (i : Fin (k + 3)) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have hi := i.2
  by_cases h : i.1 = 0
  · have h1 : (prevIdx i).1 = k + 2 := by
      dsimp [prevIdx]; rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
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
  intro h; have hval := congrArg Fin.val h; dsimp [nextIdx] at hval; have hi := i.2
  by_cases hlt : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i.1 + 1 = k + 3 by omega, Nat.mod_self] at hval; omega

lemma nextIdx_ne_prevIdx {k : ℕ} (i : Fin (k + 3)) : nextIdx i ≠ prevIdx i := by
  intro h
  have h2 : nextIdx (nextIdx i) = i := (congrArg nextIdx h).trans (nextIdx_prevIdx i)
  have hval := congrArg Fin.val h2; dsimp [nextIdx] at hval; have hi := i.2
  by_cases h1 : i.1 + 1 < k + 3
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2' : i.1 + 1 + 1 < k + 3
    · rw [Nat.mod_eq_of_lt h2'] at hval; omega
    · rw [show i.1 + 1 + 1 = k + 3 by omega, Nat.mod_self] at hval; omega
  · rw [show i.1 + 1 = k + 3 by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega

def signNext {k : ℕ} (i : Fin (k + 3)) : ℝ :=
  if i.1 + 1 < k + 3 then 1 else -1

lemma signNext_sq {k : ℕ} (i : Fin (k + 3)) : signNext i * signNext i = 1 := by
  dsimp [signNext]; split_ifs <;> norm_num

lemma signNext_ne_zero {k : ℕ} (i : Fin (k + 3)) : signNext i ≠ 0 := by
  dsimp [signNext]; split_ifs <;> norm_num

def flipShift (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  Matrix.of fun i j => if j = nextIdx i then signNext i else 0

def flipCycleMat (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  flipShift k + (flipShift k)ᵀ

def cycleStdGraph (k : ℕ) : SimpleGraph (Fin (k + 3)) :=
  SimpleGraph.fromRel fun i j => j = nextIdx i

lemma cycleStdGraph_adj {k : ℕ} (i j : Fin (k + 3)) :
    (cycleStdGraph k).Adj i j ↔ j = nextIdx i ∨ i = nextIdx j := by
  simp only [cycleStdGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | rfl
  · exact (nextIdx_ne_self i).symm
  · exact nextIdx_ne_self j

lemma flipCycleMat_mem_S (k : ℕ) : flipCycleMat k ∈ S (cycleStdGraph k) := by
  refine ⟨by ext i j; simp [flipCycleMat, Matrix.transpose_apply, add_comm], fun i j _ => ?_⟩
  rw [cycleStdGraph_adj]
  simp only [flipCycleMat, flipShift, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : j = nextIdx i
  · have h2 : i ≠ nextIdx j := fun h2 => nextIdx_ne_prevIdx i
      (by rw [← h1]; exact ((congrArg prevIdx h2).trans (prevIdx_nextIdx j)).symm)
    rw [if_pos h1, if_neg h2, add_zero]
    exact ⟨fun _ => Or.inl h1, fun _ => signNext_ne_zero i⟩
  · by_cases h2 : i = nextIdx j
    · rw [if_neg h1, if_pos h2, zero_add]
      exact ⟨fun _ => Or.inr h2, fun _ => signNext_ne_zero j⟩
    · rw [if_neg h1, if_neg h2, add_zero]; simp [h1, h2]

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
  ext i j; rw [mul_flipShift_transpose]
  simp only [flipShift, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [signNext_sq]
  · simp [hij, show nextIdx j ≠ nextIdx i from fun h => hij (nextIdx_injective h).symm]

lemma flipShift_transpose_mul (k : ℕ) : (flipShift k)ᵀ * flipShift k = 1 := by
  ext i j; rw [mul_flipShift_right]
  simp only [Matrix.transpose_apply, flipShift, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [nextIdx_prevIdx, signNext_sq]
  · simp [hij, show i ≠ nextIdx (prevIdx j) by rwa [nextIdx_prevIdx]]

lemma flipShift_pow_apply (k : ℕ) :
    ∀ r : ℕ, r ≤ k + 3 → ∀ i j : Fin (k + 3),
      ((flipShift k) ^ r) i j =
        if i.1 + r < k + 3 then (if j.1 = i.1 + r then 1 else 0)
        else (if j.1 = i.1 + r - (k + 3) then -1 else 0) := by
  intro r
  induction r with
  | zero =>
    intro _ i j
    simp only [pow_zero, Matrix.one_apply, add_zero, i.2, ↓reduceIte]
    by_cases h : j.1 = i.1
    · simp [h, Fin.ext h.symm]
    · simp [h, show i ≠ j from fun heq => h (congrArg Fin.val heq).symm]
  | succ r ih =>
    intro hr i j
    rw [pow_succ', flipShift_mul_left, ih (by omega) (nextIdx i) j]
    have hi := i.2; have hj := j.2
    by_cases h_end : i.1 + 1 < k + 3
    · have hsn : signNext i = 1 := if_pos h_end
      rw [hsn, one_mul, show (nextIdx i).1 = i.1 + 1 from Nat.mod_eq_of_lt h_end]
      by_cases hlt : i.1 + 1 + r < k + 3
      · simp [show i.1 + (r + 1) < k + 3 by omega, show i.1 + 1 + r = i.1 + (r + 1) by omega]
      · simp [hlt, show ¬ (i.1 + (r + 1) < k + 3) by omega,
          show i.1 + 1 + r - (k + 3) = i.1 + (r + 1) - (k + 3) by omega]
    · have hieq : i.1 + 1 = k + 3 := by omega
      have hnx : (nextIdx i).1 = 0 := by dsimp [nextIdx]; rw [hieq, Nat.mod_self]
      have hsn : signNext i = -1 := if_neg h_end
      rw [hsn, hnx]
      simp only [zero_add, show r < k + 3 by omega, show ¬ (i.1 + (r + 1) < k + 3) by omega,
        ↓reduceIte, show i.1 + (r + 1) - (k + 3) = r by omega]
      by_cases hjr : j.1 = r <;> simp [hjr]

lemma flipShift_pow_dim (k : ℕ) : (flipShift k) ^ (k + 3) = -1 := by
  ext i j
  rw [flipShift_pow_apply k (k + 3) (le_refl _) i j]
  simp only [show ¬ (i.1 + (k + 3) < k + 3) by omega, ↓reduceIte,
    show i.1 + (k + 3) - (k + 3) = i.1 by omega, Matrix.neg_apply, Matrix.one_apply]
  by_cases h : j.1 = i.1
  · simp [h, Fin.ext h.symm]
  · simp [h, show i ≠ j from fun heq => h (congrArg Fin.val heq).symm]

noncomputable def cheb : ℕ → ℝ[X]
  | 0 => 2
  | 1 => X
  | r + 2 => X * cheb (r + 1) - cheb r

lemma aeval_flipCycleMat_cheb (k : ℕ) :
    ∀ r : ℕ, aeval (flipCycleMat k) (cheb r) = (flipShift k) ^ r + ((flipShift k)ᵀ) ^ r
  | 0 => by rw [cheb, show (2 : ℝ[X]) = 1 + 1 by norm_num, map_add, map_one, pow_zero, pow_zero]
  | 1 => by simp [cheb, flipCycleMat]
  | r + 2 => by
    simp only [cheb, map_sub, map_mul, aeval_X, aeval_flipCycleMat_cheb k (r + 1),
      aeval_flipCycleMat_cheb k r]
    set C := flipShift k
    change (C + Cᵀ) * (C ^ (r + 1) + (Cᵀ) ^ (r + 1)) - (C ^ r + (Cᵀ) ^ r) =
      C ^ (r + 2) + (Cᵀ) ^ (r + 2)
    have h1 : C * (Cᵀ) ^ (r + 1) = (Cᵀ) ^ r := by
      rw [pow_succ', ← mul_assoc, flipShift_mul_transpose, one_mul]
    have h2 : Cᵀ * C ^ (r + 1) = C ^ r := by
      rw [pow_succ', ← mul_assoc, flipShift_transpose_mul, one_mul]
    rw [add_mul, mul_add, mul_add, ← pow_succ', h1, h2, ← pow_succ']; abel

lemma cheb_monic_and_deg :
    ∀ r : ℕ, (r = 0 → (cheb r).natDegree = 0) ∧
      (1 ≤ r → (cheb r).Monic ∧ (cheb r).natDegree = r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r'
    · refine ⟨fun _ => by change (2 : ℝ[X]).natDegree = 0; simp, fun h => absurd h (by omega)⟩
    · refine ⟨fun h => absurd h (by omega), fun _ => by simp [cheb, Polynomial.monic_X]⟩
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
      have hmonic : (cheb (r' + 2)).Monic := (Polynomial.monic_X.mul hmon1).sub_of_left hdeg_r'
      have hdeg : (cheb (r' + 2)).natDegree = r' + 2 := by
        dsimp [cheb]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
            Polynomial.natDegree_X, hdeg1]; omega
        · rcases r' with _ | r''
          · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
              Polynomial.natDegree_X, hdeg1]
            have h0 : (cheb 0).natDegree = 0 := by simp [cheb]
            omega
          · obtain ⟨_, hdeg0⟩ := (ih (r'' + 1) (by omega)).2 (by omega)
            rw [hdeg0, Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
              Polynomial.natDegree_X, hdeg1]; omega
      exact ⟨hmonic, hdeg⟩

lemma flipCycleMat_roots_le (k : ℕ) :
    (k + 3) / 2 + (flipCycleMat k).charpoly.roots.toFinset.card ≤ k + 3 := by
  set m := k + 3; set q0 := m / 2; set C := flipShift k
  have hCm : C ^ m = -1 := flipShift_pow_dim k
  have hCCt_pow : ∀ d : ℕ, (Cᵀ) ^ d * C ^ d = 1 := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      calc (Cᵀ) ^ (d + 1) * C ^ (d + 1)
          = (Cᵀ) ^ d * (Cᵀ * C) * C ^ d := by
              rw [pow_succ, pow_succ', mul_assoc, mul_assoc, ← mul_assoc Cᵀ]
        _ = 1 := by rw [flipShift_transpose_mul, mul_one, ih]
  by_cases heven : m % 2 = 0
  · obtain ⟨hmonic, hdeg⟩ := (cheb_monic_and_deg q0).2 (by omega)
    have hae : aeval (flipCycleMat k) (cheb q0) = 0 := by
      rw [aeval_flipCycleMat_cheb]
      have h1 : C ^ q0 + (Cᵀ) ^ q0 = (Cᵀ) ^ q0 * (C ^ (2 * q0) + 1) := by
        rw [mul_add, mul_one, two_mul, pow_add, ← mul_assoc, hCCt_pow, one_mul]
      rw [h1, show 2 * q0 = m by omega, hCm, neg_add_cancel, mul_zero]
    have hle := card_roots_le_of_annihilator (flipCycleMat k) (flipCycleMat_mem_S k).1
      (cheb q0) hmonic.ne_zero hae
    rw [hdeg] at hle; omega
  · obtain ⟨hm1, hd1⟩ := (cheb_monic_and_deg (q0 + 1)).2 (by omega)
    obtain ⟨_, hd0⟩ := (cheb_monic_and_deg q0).2 (by omega)
    let P := cheb (q0 + 1) + cheb q0
    have hP_monic : P.Monic := hm1.add_of_left (Polynomial.degree_lt_degree (by omega))
    have hP_deg : P.natDegree = q0 + 1 :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega) |>.trans hd1
    have hae : aeval (flipCycleMat k) P = 0 := by
      dsimp [P]; rw [map_add, aeval_flipCycleMat_cheb, aeval_flipCycleMat_cheb]
      have h1 : C ^ (q0 + 1) + (Cᵀ) ^ q0 = 0 := by
        calc C ^ (q0 + 1) + (Cᵀ) ^ q0
            = (Cᵀ) ^ q0 * (C ^ (2 * q0 + 1) + 1) := by
                rw [mul_add, mul_one, show 2 * q0 + 1 = q0 + (q0 + 1) by omega,
                  pow_add C q0 (q0 + 1), ← mul_assoc, hCCt_pow, one_mul]
          _ = 0 := by rw [show 2 * q0 + 1 = m by omega, hCm, neg_add_cancel, mul_zero]
      have h2 : (Cᵀ) ^ (q0 + 1) + C ^ q0 = 0 := by
        simpa [Matrix.transpose_add, Matrix.transpose_pow] using congrArg Matrix.transpose h1
      calc (C ^ (q0 + 1) + (Cᵀ) ^ (q0 + 1)) + (C ^ q0 + (Cᵀ) ^ q0)
          = (C ^ (q0 + 1) + (Cᵀ) ^ q0) + ((Cᵀ) ^ (q0 + 1) + C ^ q0) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    have hle := card_roots_le_of_annihilator (flipCycleMat k) (flipCycleMat_mem_S k).1
      P hP_monic.ne_zero hae
    rw [hP_deg] at hle; omega

lemma flipCycleMat_hasSMP (k : ℕ) : HasSMP (flipCycleMat k) := by
  set m := k + 3; set C := flipShift k; set A := flipCycleMat k
  intro X hXsym hXdiag hXzero hcomm htr
  have hX_next : ∀ i : Fin m, X i (nextIdx i) = 0 := fun i =>
    hXzero i (nextIdx i) (((flipCycleMat_mem_S k).2 i (nextIdx i) (nextIdx_ne_self i).symm).mpr
      ((cycleStdGraph_adj i (nextIdx i)).mpr (Or.inl rfl)))
  have hX_prev : ∀ i : Fin m, X (nextIdx i) i = 0 := fun i =>
    (hXsym.apply i (nextIdx i)).trans (hX_next i)
  let D := C * X - X * C
  have hDC_eq : D = X * Cᵀ - Cᵀ * X := by
    have h1 : (C + Cᵀ) * X = X * (C + Cᵀ) := hcomm
    calc D = (C + Cᵀ) * X - Cᵀ * X - X * C := by dsimp only [D]; noncomm_ring
      _ = X * (C + Cᵀ) - Cᵀ * X - X * C := by rw [h1]
      _ = X * Cᵀ - Cᵀ * X := by noncomm_ring
  have hCDC : C * D * C = D := by
    calc C * D * C = C * (X * Cᵀ - Cᵀ * X) * C := by rw [hDC_eq]
      _ = C * X * (Cᵀ * C) - (C * Cᵀ) * X * C := by noncomm_ring
      _ = D := by rw [flipShift_transpose_mul, flipShift_mul_transpose, mul_one, one_mul]
  have hD_step : ∀ i j : Fin m,
      D i j = signNext i * D (nextIdx i) (prevIdx j) * signNext (prevIdx j) := by
    intro i j
    have h := congrFun (congrFun hCDC i) j
    dsimp only [C] at h; rw [← h, mul_flipShift_right, flipShift_mul_left]
  have hD_diag : ∀ i : Fin m, D i i = 0 := by
    intro i; dsimp only [D, C]
    rw [Matrix.sub_apply, flipShift_mul_left, mul_flipShift_right, hX_prev i,
      show X i (prevIdx i) = 0 from by have := hX_prev (prevIdx i); rwa [nextIdx_prevIdx] at this]
    ring
  have hD_super : ∀ i : Fin m, D i (nextIdx i) = 0 := by
    intro i; dsimp only [D, C]
    rw [Matrix.sub_apply, flipShift_mul_left, mul_flipShift_right, prevIdx_nextIdx,
      hXdiag (nextIdx i), hXdiag i]; ring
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
          · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdist; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hdist; omega
        subst hij; exact hD_diag i
      · have hij : j = nextIdx i := by
          apply Fin.ext; dsimp [nextIdx]
          by_cases hle : i.1 ≤ j.1
          · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdist
            rw [show j.1 = i.1 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega)] at hdist
            rw [show i.1 + 1 = m by omega, Nat.mod_self, show j.1 = 0 by omega]
        subst hij; exact hD_super i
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
            · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hdist; exact hdist
            · rw [Nat.mod_eq_of_lt (by omega)] at hdist; exact hdist
          have hor : (if j.1 = 0 then k + 2 else j.1 - 1) + m -
              (if i.1 + 1 < m then i.1 + 1 else 0) = d' ∨
              (if j.1 = 0 then k + 2 else j.1 - 1) + m -
              (if i.1 + 1 < m then i.1 + 1 else 0) = d' + m := by
            split_ifs at hd_val ⊢ <;> omega
          rcases hor with heq | heq
          · rw [heq, Nat.mod_eq_of_lt (by omega)]
          · rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hD_step i j, ih d' (by omega) (by omega) (nextIdx i) (prevIdx j) hdist']; ring
  have hCX : C * X = X * C := sub_eq_zero.mp (by
    ext i j; exact hD_band ((j.1 + m - i.1) % m) (Nat.mod_lt _ (Nat.succ_pos _)) i j rfl)
  have hCXCt : C * X * Cᵀ = X := by rw [hCX, mul_assoc, flipShift_mul_transpose, mul_one]
  have hcomm_pow : ∀ d : ℕ, C * (C ^ d * X) * Cᵀ = C ^ d * X := fun d => by
    rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, mul_assoc, ← mul_assoc C X Cᵀ, hCXCt]
  have htrace_const : ∀ M : Matrix (Fin m) (Fin m) ℝ, C * M * Cᵀ = M →
      Matrix.trace M = (m : ℝ) * M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
    intro M hM
    have hstep : ∀ i : Fin m, M (nextIdx i) (nextIdx i) = M i i := by
      intro i
      have h := congrFun (congrFun hM i) i; dsimp only [C] at h
      rw [mul_flipShift_transpose, flipShift_mul_left] at h
      have h2 : M (nextIdx i) (nextIdx i) * (signNext i * signNext i) = M i i := by linarith
      rwa [signNext_sq, mul_one] at h2
    have hall : ∀ r : ℕ, (hr : r < m) → M ⟨r, hr⟩ ⟨r, hr⟩ = M ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hnx : nextIdx ⟨r, by omega⟩ = ⟨r + 1, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
        rw [← hnx, hstep, ih (by omega)]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_congr rfl fun i _ => hall i.1 i.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hrow0 : ∀ d : ℕ, (hd : d < m) → X ⟨d, hd⟩ ⟨0, Nat.succ_pos _⟩ = 0 := by
    intro d hd
    have htr_cheb : Matrix.trace (aeval A (cheb d) * X) = 0 := trace_aeval_mul_eq_zero htr (cheb d)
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
    have h00 : (C ^ d * X) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = 0 :=
      (mul_eq_zero.mp htr_Cd).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hdk : d < k + 3 := hd
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d, hd⟩] at h00
    · rw [flipShift_pow_apply k d (by omega) ⟨0, Nat.succ_pos _⟩ ⟨d, hd⟩] at h00
      simpa [hdk] using h00
    · intro t _ htd
      rw [flipShift_pow_apply k d (by omega) ⟨0, Nat.succ_pos _⟩ t]
      simp [hdk, show t.1 ≠ d from fun h => htd (Fin.ext h)]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hcol0 : ∀ j : Fin m, X ⟨0, Nat.succ_pos _⟩ j = 0 := fun j =>
    (hXsym.apply j ⟨0, Nat.succ_pos _⟩).trans (hrow0 j.1 j.2)
  have hX_all : ∀ r : ℕ, (hr : r < m) → ∀ j : Fin m, X ⟨r, hr⟩ j = 0 := by
    intro r; induction r with
    | zero => intro _ j; exact hcol0 j
    | succ r ih =>
      intro hr j
      have hr' : r < m := by omega
      have hnx : nextIdx ⟨r, hr'⟩ = ⟨r + 1, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
      have h := congrFun (congrFun hCXCt ⟨r, hr'⟩) (prevIdx j)
      dsimp only [C] at h
      rw [mul_flipShift_transpose, nextIdx_prevIdx, flipShift_mul_left, hnx, ih hr' (prevIdx j)] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (signNext_ne_zero (prevIdx j)))).resolve_left
        (signNext_ne_zero ⟨r, hr'⟩)
  ext i j; exact hX_all i.1 i.2 j

def HasSMPWitness {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ),
    Finset.univ.map f = B ∧ w + A.charpoly.roots.toFinset.card ≤ m ∧
    (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧ HasSMP A

lemma cycle_to_smpWitness {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin (k + 3) ↪ Fin n)
    (hadj : ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    HasSMPWitness G (Finset.univ.map f) ((k + 3) / 2) := by
  refine ⟨k + 3, f, cycleStdGraph k, flipCycleMat k, rfl, flipCycleMat_roots_le k, ?_,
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
  have hne_f : ∀ i j, f₁ i ≠ f₂ j := fun i j heq =>
    Finset.disjoint_left.mp hdisj
      (by rw [← hm₁]; exact Finset.mem_map_of_mem f₁ (Finset.mem_univ i))
      (by rw [heq, ← hm₂]; exact Finset.mem_map_of_mem f₂ (Finset.mem_univ j))
  set e := (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
  let f : Fin (m₁ + m₂) ↪ Fin n :=
    ⟨fun x => Sum.elim f₁ f₂ (e.symm x), by
      intro x y hxy; apply e.symm.injective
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
    dsimp [c] at heq; linarith
  let K : SimpleGraph (Fin (m₁ + m₂)) := SimpleGraph.fromRel fun x y =>
    match e.symm x, e.symm y with
    | Sum.inl i, Sum.inl j => K₁.Adj i j
    | Sum.inr i, Sum.inr j => K₂.Adj i j
    | _, _ => False
  have hK_adj : ∀ x y : Fin (m₁ + m₂), K.Adj x y ↔
      (∃ i j, e.symm x = Sum.inl i ∧ e.symm y = Sum.inl j ∧ K₁.Adj i j) ∨
      (∃ i j, e.symm x = Sum.inr i ∧ e.symm y = Sum.inr j ∧ K₂.Adj i j) := by
    intro x y; simp only [K, SimpleGraph.fromRel_adj]
    rcases hx : e.symm x with i | i <;> rcases hy : e.symm y with j | j
    · constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl ⟨i, j, rfl, rfl, h⟩
        · exact Or.inl ⟨i, j, rfl, rfl, h.symm⟩
      · rintro (⟨i', j', hi', hj', hadj⟩ | ⟨i', _, hi', _, _⟩)
        · cases hi'; cases hj'
          exact ⟨fun h => K₁.ne_of_adj hadj (by simpa [hx, hy] using congrArg e.symm h), Or.inl hadj⟩
        · cases hi'
    · simp
    · simp
    · constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inr ⟨i, j, rfl, rfl, h⟩
        · exact Or.inr ⟨i, j, rfl, rfl, h.symm⟩
      · rintro (⟨i', _, hi', _, _⟩ | ⟨i', j', hi', hj', hadj⟩)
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
      · simp [hS₁.2 i j fun h => hne (by rw [hx, hy, h])]
      · simp
      · simp
      · simp [hS₂'.2 i j fun h => hne (by rw [hx, hy, h])]
  have hA_SMP : HasSMP A := hasSMP_fromBlocks hS₁.1 hS₂'.1 hSMP₁ hSMP₂' hdisj_roots
  have hA_roots : A.charpoly.roots.toFinset.card ≤
      A₁.charpoly.roots.toFinset.card + A₂.charpoly.roots.toFinset.card := by
    have hcp : A.charpoly = A₁.charpoly * A₂'.charpoly := by
      dsimp only [A]; rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic A₁).ne_zero
      (Matrix.charpoly_monic A₂').ne_zero), Multiset.toFinset_add]
    exact (Finset.card_union_le _ _).trans (by rw [roots_add_scalar_card])
  refine ⟨m₁ + m₂, f, K, A, hf_map, by omega, ?_, hA_mem, hA_SMP⟩
  intro x y hxy
  rcases (hK_adj x y).mp hxy with ⟨i, j, hx, hy, hadj⟩ | ⟨i, j, hx, hy, hadj⟩
  · change G.Adj (Sum.elim f₁ f₂ (e.symm x)) (Sum.elim f₁ f₂ (e.symm y))
    rw [hx, hy]; exact hsub₁ i j hadj
  · change G.Adj (Sum.elim f₁ f₂ (e.symm x)) (Sum.elim f₁ f₂ (e.symm y))
    rw [hx, hy]; exact hsub₂ i j hadj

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
  have hk_le : k ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  let M : ℝ := 1 + ∑ r ∈ A.charpoly.roots.toFinset, |r|
  let d' : Fin (n - k) → ℝ := fun j => M + (j.val : ℝ)
  have hd'_inj : Function.Injective d' := fun i j hij =>
    Fin.ext (Nat.cast_injective (by dsimp [d'] at hij; linarith : (i.val : ℝ) = j.val))
  let D : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Matrix.diagonal d'
  have hD_sym : D.IsSymm := Matrix.isSymm_diagonal d'
  have hD_SMP : HasSMP D := hasSMP_of_hasSSP (hasSSP_diagonal hd'_inj)
  have hdisj_D : Disjoint A.charpoly.roots.toFinset D.charpoly.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hr hDr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic D).ne_zero,
      Polynomial.IsRoot.def, Matrix.charpoly_diagonal, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hDr
    obtain ⟨j, _, hj0⟩ := hDr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    have hle : r ≤ ∑ x ∈ A.charpoly.roots.toFinset, |x| :=
      (le_abs_self r).trans (Finset.single_le_sum (fun x _ => abs_nonneg x) hr)
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    dsimp [d', M] at hj0; linarith
  let e_sum : Fin k ⊕ Fin (n - k) ≃ Fin (k + (n - k)) := finSumFinEquiv
  let e_ext : Fin k ⊕ Fin (n - k) ≃ Fin n := extendEmbeddingEquiv f
  let e_perm : Fin (k + (n - k)) ≃ Fin n := e_sum.symm.trans e_ext
  let A_sum := Matrix.reindex e_sum e_sum (Matrix.fromBlocks A 0 0 D)
  let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e_perm e_perm A_sum
  have hA'_eq : A' = Matrix.reindex e_ext e_ext (Matrix.fromBlocks A 0 0 D) := by
    ext x y; simp [A', A_sum, e_perm, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hSMP' : HasSMP A' :=
    hasSMP_reindex e_perm (hasSMP_fromBlocks hA.1 hD_sym hSMP hD_SMP hdisj_D)
  let G₀ : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b
  have hG0_adj : ∀ x y : Fin n, G₀.Adj x y ↔ ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b := by
    intro x y; simp only [G₀, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)⟩
      · exact ⟨a, b, rfl, rfl, hab⟩
      · exact ⟨b, a, rfl, rfl, hab.symm⟩
    · rintro ⟨a, b, rfl, rfl, hab⟩
      exact ⟨fun h => H.ne_of_adj hab (f.injective h), Or.inl ⟨a, b, rfl, rfl, hab⟩⟩
  have hle : G₀ ≤ G := by
    intro x y hxy; obtain ⟨a, b, rfl, rfl, hab⟩ := (hG0_adj x y).mp hxy; exact hf a b hab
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
        exact ⟨fun hab => ⟨i, j, hfx, hfy, hab⟩, fun ⟨a, b, ha, hb, hab⟩ => by
          rwa [f.injective (ha.trans hfx.symm), f.injective (hb.trans hfy.symm)] at hab⟩
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, _, hb, _⟩
        exact Sum.inl_ne_inr (e_ext.injective (by rw [extendEmbeddingEquiv_inl, hb, hy, hy']))
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        exact Sum.inl_ne_inr (e_ext.injective (by rw [extendEmbeddingEquiv_inl, ha, hx, hx']))
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simp only [D, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hij, ↓reduceIte,
          ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        exact Sum.inl_ne_inr (e_ext.injective (by rw [extendEmbeddingEquiv_inl, ha, hx, hx']))
  have hq := q_le_of_smp_subgraph hle A' hA'_mem hSMP'
  have hcp : A'.charpoly = A.charpoly * D.charpoly := by
    rw [hA'_eq, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hroots_le : A'.charpoly.roots.toFinset.card ≤
      A.charpoly.roots.toFinset.card + (n - k) := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic A).ne_zero
      (Matrix.charpoly_monic D).ne_zero), Multiset.toFinset_add]
    exact (Finset.card_union_le _ _).trans (by gcongr; exact card_roots_le_dim D)
  have hq_le := hq.trans hroots_le
  omega

lemma q_le_of_subgraph_ssp_pad {k n : ℕ}
    {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (f : Fin k ↪ Fin n) (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A ∈ S H) (hSSP : HasSSP A) :
    q G ≤ A.charpoly.roots.toFinset.card + (n - k) := by
  have hk_le : k ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have hc_le := card_roots_le_dim A
  have hwit : HasSMPWitness G (Finset.univ.map f) (k - A.charpoly.roots.toFinset.card) :=
    ⟨k, f, H, A, rfl, by omega, hf, hA, hasSMP_of_hasSSP hSSP⟩
  have hq := q_add_le_of_smpWitness G hwit
  omega

lemma q_le_of_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin (k + 3) ↪ Fin n)
    (hadj : ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    q G + (k + 3) / 2 ≤ n :=
  q_add_le_of_smpWitness G (cycle_to_smpWitness G k f hadj)

lemma q_le_of_disj_tri {n : ℕ} (G : SimpleGraph (Fin n)) {x y z u v w : Fin n}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hdisj : Disjoint ({x, y, z} : Finset (Fin n)) ({u, v, w} : Finset (Fin n))) :
    q G + 2 ≤ n := by
  obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G hxy hyz hzx
  obtain ⟨f2, hm2, _, hadj2⟩ := exists_tri_emb G huv hvw hwu
  have hw1 := cycle_to_smpWitness G 0 f1 hadj1
  have hw2 := cycle_to_smpWitness G 0 f2 hadj2
  rw [hm1] at hw1; rw [hm2] at hw2
  exact q_add_le_of_smpWitness G (combine_smpWitness hdisj hw1 hw2)

-- ---- Campstool (`A_2`, 5×5) and 3-Sun (`A_4`, 6×6) Integer SSP Matrices ----

def matCampstool : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 0, 2 | 2, 0 | 2, 3 | 3, 2 | 2, 4 | 4, 2 => 1
  | 1, 2 | 2, 1 => -1
  | _, _ => 0

lemma matCampstool_isSymm : matCampstool.IsSymm := by decide

lemma q_le_of_campstool {n : ℕ} (G : SimpleGraph (Fin n)) {a b c d e : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eca : G.Adj c a)
    (ecd : G.Adj c d) (ece : G.Adj c e) :
    q G ≤ 3 + (n - 5) := by
  let f : Fin 5 ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c
        else if i.1 = 3 then d else e,
      fun i j hij => by
        have := i.2; have := j.2
        dsimp at hij
        split_ifs at hij <;> exact Fin.ext (by omega)⟩
  have hf : ∀ i j : Fin 5, (graphOfMat matCampstool matCampstool_isSymm).Adj i j →
      G.Adj (f i) (f j) := by
    intro i j hij
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl ((graphOfMat matCampstool matCampstool_isSymm).ne_of_adj hij)
            | exact absurd hij.2 (by decide)
            | exact eab | exact eab.symm | exact ebc | exact ebc.symm
            | exact eca | exact eca.symm | exact ecd | exact ecd.symm | exact ece | exact ece.symm
  have hmem := int_mat_mem_graphOfMat matCampstool matCampstool_isSymm
  have hcard : (matCampstool.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 3 :=
    card_roots_le_3_int matCampstool matCampstool_isSymm 0 (-4) 0 (by decide)
  have hSSP : HasSSP (matCampstool.map (Int.castRingHom ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 5, matCampstool i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have d3 := hdiag 3; have d4 := hdiag 4
    have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
    have z02 := hz 0 2 (by decide); have z20 := hz 2 0 (by decide)
    have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
    have z23 := hz 2 3 (by decide); have z32 := hz 3 2 (by decide)
    have z24 := hz 2 4 (by decide); have z42 := hz 4 2 (by decide)
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
    have e02 := congrFun (congrFun hcomm 0) 2
    have e03 := congrFun (congrFun hcomm 0) 3
    have e04 := congrFun (congrFun hcomm 0) 4
    have e12 := congrFun (congrFun hcomm 1) 2
    have e23 := congrFun (congrFun hcomm 2) 3
    have e24 := congrFun (congrFun hcomm 2) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.map_apply, eq_intCast,
      matCampstool, Matrix.of_apply] at e02 e03 e04 e12 e23 e24
    norm_num [d0, d1, d2, d3, d4, z01, z10, z02, z20, z12, z21, z23, z32, z24, z42,
      s30, s40, s31, s41, s43] at e02 e03 e04 e12 e23 e24
    have x03 : X 0 3 = 0 := by linarith
    have x04 : X 0 4 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    have x14 : X 1 4 = 0 := by linarith
    have x34 : X 3 4 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, d4, z01, z10, z02, z20, z12, z21,
      z23, z32, z24, z42, s30, s40, s31, s41, s43, x03, x04, x13, x14, x34]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def mat3Sun : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => 2
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2
  | 3, 3 | 4, 4 | 5, 5 => 1
  | _, _ => 0

lemma mat3Sun_isSymm : mat3Sun.IsSymm := by decide

lemma mat3Sun_mul_row (X : Matrix (Fin 6) (Fin 6) ℝ) (j : Fin 6) :
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 0 j = 2 * X 0 j + X 1 j + X 2 j + X 3 j) ∧
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 1 j = X 0 j + 2 * X 1 j + X 2 j + X 4 j) ∧
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 2 j = X 0 j + X 1 j + 2 * X 2 j + X 5 j) ∧
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 3 j = X 0 j + X 3 j) ∧
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 4 j = X 1 j + X 4 j) ∧
    (((mat3Sun.map (Int.castRingHom ℝ)) * X) 5 j = X 2 j + X 5 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, mat3Sun, Matrix.map_apply, Matrix.of_apply,
      eq_intCast]; ring)

lemma mat3Sun_hasSSP : HasSSP (mat3Sun.map (Int.castRingHom ℝ)) := by
  have hAsym : (mat3Sun.map (Int.castRingHom ℝ)).IsSymm := (int_mat_mem_graphOfMat mat3Sun mat3Sun_isSymm).1
  intro X hXsym hdiag hzero hcomm
  have hsym_comm : ∀ i j : Fin 6,
      ((mat3Sun.map (Int.castRingHom ℝ)) * X) i j = ((mat3Sun.map (Int.castRingHom ℝ)) * X) j i := by
    intro i j
    have h1 := congrFun (congrFun hcomm i) j
    have ht : ((mat3Sun.map (Int.castRingHom ℝ)) * X)ᵀ = X * (mat3Sun.map (Int.castRingHom ℝ)) := by
      rw [Matrix.transpose_mul, hXsym.eq, hAsym.eq]
    exact h1.trans (congrFun (congrFun ht i) j).symm
  have hz : ∀ i j : Fin 6, mat3Sun i j ≠ 0 → X i j = 0 := fun i j hij =>
    hzero i j (by simpa using hij)
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
  have d3 := hdiag 3; have d4 := hdiag 4; have d5 := hdiag 5
  have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
  have z02 := hz 0 2 (by decide); have z20 := hz 2 0 (by decide)
  have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
  have z03 := hz 0 3 (by decide); have z30 := hz 3 0 (by decide)
  have z14 := hz 1 4 (by decide); have z41 := hz 4 1 (by decide)
  have z25 := hz 2 5 (by decide); have z52 := hz 5 2 (by decide)
  have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
  have s50 : X 5 0 = X 0 5 := hXsym.apply 0 5
  have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
  have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
  have s32 : X 3 2 = X 2 3 := hXsym.apply 2 3
  have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
  have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
  have s53 : X 5 3 = X 3 5 := hXsym.apply 3 5
  have s54 : X 5 4 = X 4 5 := hXsym.apply 4 5
  have r := mat3Sun_mul_row X
  have e03 : X 1 3 + X 2 3 = 0 := by
    have := hsym_comm 0 3; rw [(r 3).1, (r 0).2.2.2.1, z03, d3, d0, z30] at this; linarith only [this]
  have e14 : X 0 4 + X 2 4 = 0 := by
    have := hsym_comm 1 4; rw [(r 4).2.1, (r 1).2.2.2.2.1, z14, d4, d1, z41] at this; linarith only [this]
  have e25 : X 0 5 + X 1 5 = 0 := by
    have := hsym_comm 2 5; rw [(r 5).2.2.1, (r 2).2.2.2.2.2, z25, d5, d2, z52] at this; linarith only [this]
  have x34 : X 3 4 = 0 := by
    have := hsym_comm 0 4; rw [(r 4).1, (r 0).2.2.2.2.1, z14, z10, s40] at this; linarith only [this, e14]
  have x35 : X 3 5 = 0 := by
    have := hsym_comm 0 5; rw [(r 5).1, (r 0).2.2.2.2.2, z25, z20, s50] at this; linarith only [this, e25]
  have x45 : X 4 5 = 0 := by
    have := hsym_comm 1 5; rw [(r 5).2.1, (r 1).2.2.2.2.2, z25, z21, s51] at this; linarith only [this, e25]
  have e34 : X 0 4 = X 1 3 := by
    have := hsym_comm 3 4; rw [(r 4).2.2.2.1, (r 3).2.2.2.2.1, s43, x34] at this; linarith only [this]
  have e35 : X 0 5 = X 2 3 := by
    have := hsym_comm 3 5; rw [(r 5).2.2.2.1, (r 3).2.2.2.2.2, s53, x35] at this; linarith only [this]
  have e45 : X 1 5 = X 2 4 := by
    have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2, s54, x45] at this; linarith only [this]
  have x04 : X 0 4 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have x05 : X 0 5 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have x13 : X 1 3 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have x15 : X 1 5 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have x23 : X 2 3 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have x24 : X 2 4 = 0 := by linarith only [e03, e14, e25, e34, e35, e45]
  have hupper : ∀ i j : Fin 6, i < j → X i j = 0 := by
    intro i j hij
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hij (by decide) | assumption
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hupper i j hlt
  · exact hdiag i
  · rw [hXsym.apply j i]; exact hupper j i hgt

lemma q_le_of_three_sun {n : ℕ} (G : SimpleGraph (Fin n)) {a b c d e g : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eca : G.Adj c a)
    (ead : G.Adj a d) (ebe : G.Adj b e) (ecg : G.Adj c g) :
    q G ≤ 4 + (n - 6) := by
  let f : Fin 6 ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c
        else if i.1 = 3 then d else if i.1 = 4 then e else g,
      fun i j hij => by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl
                | exact absurd hij hab | exact absurd hij.symm hab
                | exact absurd hij hac | exact absurd hij.symm hac
                | exact absurd hij had | exact absurd hij.symm had
                | exact absurd hij hae | exact absurd hij.symm hae
                | exact absurd hij hag | exact absurd hij.symm hag
                | exact absurd hij hbc | exact absurd hij.symm hbc
                | exact absurd hij hbd | exact absurd hij.symm hbd
                | exact absurd hij hbe | exact absurd hij.symm hbe
                | exact absurd hij hbg | exact absurd hij.symm hbg
                | exact absurd hij hcd | exact absurd hij.symm hcd
                | exact absurd hij hce | exact absurd hij.symm hce
                | exact absurd hij hcg | exact absurd hij.symm hcg
                | exact absurd hij hde | exact absurd hij.symm hde
                | exact absurd hij hdg | exact absurd hij.symm hdg
                | exact absurd hij heg | exact absurd hij.symm heg⟩
  have hf : ∀ i j : Fin 6, (graphOfMat mat3Sun mat3Sun_isSymm).Adj i j →
      G.Adj (f i) (f j) := by
    intro i j hij
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl ((graphOfMat mat3Sun mat3Sun_isSymm).ne_of_adj hij)
            | exact absurd hij.2 (by decide)
            | exact eab | exact eab.symm | exact ebc | exact ebc.symm
            | exact eca | exact eca.symm | exact ead | exact ead.symm | exact ebe | exact ebe.symm
            | exact ecg | exact ecg.symm
  have hmem := int_mat_mem_graphOfMat mat3Sun mat3Sun_isSymm
  have hcard : (mat3Sun.map (Int.castRingHom ℝ)).charpoly.roots.toFinset.card ≤ 4 :=
    card_roots_le_4_int mat3Sun mat3Sun_isSymm (-7) 13 (-6) 0 (by decide)
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem mat3Sun_hasSSP).trans (by omega)

/- ============================================================================
   SECTION 3: SSP Orthogonal Matrices for `(pathGraph m)ᶜ` (`m ≥ 6`) & Linear Forests
   ============================================================================ -/

lemma sqrt2_mul_sqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma sqrt6_mul_sqrt6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
lemma sqrt6_ne_zero : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)

lemma mapMatrix_nsmul {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (RingHom.mapMatrix (Int.castRingHom ℝ)) (k • M) =
      (k : ℝ) • (RingHom.mapMatrix (Int.castRingHom ℝ)) M := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp

def matP6c_0 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 | 0, 3 | 3, 0 => 3
  | 3, 3 => -3
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 | 1, 3 | 3, 1 => 2
  | 3, 4 | 4, 3 => -2
  | 2, 2 => 1
  | 2, 5 | 5, 2 | 5, 5 => -1
  | _, _ => 0

def matP6c_6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
  match i, j with
  | 0, 2 | 2, 0 => 1
  | 3, 5 | 5, 3 => -1
  | 1, 2 | 2, 1 => -2
  | 4, 5 | 5, 4 => 2
  | _, _ => 0

noncomputable def matP6c : Matrix (Fin 6) (Fin 6) ℝ :=
  matP6c_0.map (Int.castRingHom ℝ) + Real.sqrt 6 • matP6c_6.map (Int.castRingHom ℝ)

lemma matP6c_isSymm : matP6c.IsSymm := by
  have hsym0 : matP6c_0.IsSymm := by decide
  have hsym6 : matP6c_6.IsSymm := by decide
  ext i j
  simp only [matP6c, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, eq_intCast, smul_eq_mul]
  rw [hsym0.apply i j, hsym6.apply i j]

lemma matP6c_sq : matP6c * matP6c = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  let f : Matrix (Fin 6) (Fin 6) ℤ →+* Matrix (Fin 6) (Fin 6) ℝ :=
    RingHom.mapMatrix (Int.castRingHom ℝ)
  have h1 : matP6c_0 * matP6c_0 + (6 : ℕ) • (matP6c_6 * matP6c_6) = (32 : ℕ) • 1 := by decide
  have h2 : matP6c_0 * matP6c_6 + matP6c_6 * matP6c_0 = 0 := by decide
  have h1R : f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6) = (32 : ℝ) • 1 := by
    have := congrArg f h1
    rw [map_add, mapMatrix_nsmul, mapMatrix_nsmul, map_mul, map_mul, map_one] at this
    exact this
  have h2R : f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0 = 0 := by
    simpa [f, map_add, map_mul, map_zero] using congrArg f h2
  change (f matP6c_0 + Real.sqrt 6 • f matP6c_6) * (f matP6c_0 + Real.sqrt 6 • f matP6c_6) = _
  rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sqrt6_mul_sqrt6]
  calc f matP6c_0 * f matP6c_0 + Real.sqrt 6 • (f matP6c_0 * f matP6c_6) +
        (Real.sqrt 6 • (f matP6c_6 * f matP6c_0) + (6 : ℝ) • (f matP6c_6 * f matP6c_6))
      = (f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6)) +
        Real.sqrt 6 • (f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0) := by
          rw [smul_add]; abel
    _ = (32 : ℝ) • 1 := by rw [h1R, h2R, smul_zero, add_zero]

lemma matP6c_mul_row (X : Matrix (Fin 6) (Fin 6) ℝ) (j : Fin 6) :
    ((matP6c * X) 0 j = 3 * X 0 j + 2 * X 1 j + Real.sqrt 6 * X 2 j + 3 * X 3 j + 2 * X 4 j) ∧
    ((matP6c * X) 1 j = 2 * X 0 j - 2 * Real.sqrt 6 * X 2 j + 2 * X 3 j) ∧
    ((matP6c * X) 2 j = Real.sqrt 6 * X 0 j - 2 * Real.sqrt 6 * X 1 j + X 2 j - X 5 j) ∧
    ((matP6c * X) 3 j = 3 * X 0 j + 2 * X 1 j - 3 * X 3 j - 2 * X 4 j - Real.sqrt 6 * X 5 j) ∧
    ((matP6c * X) 4 j = 2 * X 0 j - 2 * X 3 j + 2 * Real.sqrt 6 * X 5 j) ∧
    ((matP6c * X) 5 j = -X 2 j - Real.sqrt 6 * X 3 j + 2 * Real.sqrt 6 * X 4 j - X 5 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, matP6c, matP6c_0, matP6c_6,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      eq_intCast, smul_eq_mul]; ring)

lemma matP6c_hasSSP : HasSSP matP6c := by
  intro X hXsym hdiag hzero hcomm
  have hsym_comm : ∀ i j : Fin 6, (matP6c * X) i j = (matP6c * X) j i := by
    intro i j
    have h1 := congrFun (congrFun hcomm i) j
    have ht : (matP6c * X)ᵀ = X * matP6c := by
      rw [Matrix.transpose_mul, hXsym.eq, matP6c_isSymm.eq]
    exact h1.trans (congrFun (congrFun ht i) j).symm
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
  have d3 := hdiag 3; have d4 := hdiag 4; have d5 := hdiag 5
  have z01 : X 0 1 = 0 := hzero 0 1 (by simp [matP6c, matP6c_0, matP6c_6])
  have z10 : X 1 0 = 0 := (hXsym.apply 0 1).trans z01
  have z02 : X 0 2 = 0 := hzero 0 2 (by simp [matP6c, matP6c_0, matP6c_6])
  have z20 : X 2 0 = 0 := (hXsym.apply 0 2).trans z02
  have z03 : X 0 3 = 0 := hzero 0 3 (by simp [matP6c, matP6c_0, matP6c_6])
  have z30 : X 3 0 = 0 := (hXsym.apply 0 3).trans z03
  have z04 : X 0 4 = 0 := hzero 0 4 (by simp [matP6c, matP6c_0, matP6c_6])
  have z40 : X 4 0 = 0 := (hXsym.apply 0 4).trans z04
  have z12 : X 1 2 = 0 := hzero 1 2 (by simp [matP6c, matP6c_0, matP6c_6])
  have z21 : X 2 1 = 0 := (hXsym.apply 1 2).trans z12
  have z13 : X 1 3 = 0 := hzero 1 3 (by simp [matP6c, matP6c_0, matP6c_6])
  have z31 : X 3 1 = 0 := (hXsym.apply 1 3).trans z13
  have z25 : X 2 5 = 0 := hzero 2 5 (by simp [matP6c, matP6c_0, matP6c_6])
  have z52 : X 5 2 = 0 := (hXsym.apply 2 5).trans z25
  have z34 : X 3 4 = 0 := hzero 3 4 (by simp [matP6c, matP6c_0, matP6c_6])
  have z43 : X 4 3 = 0 := (hXsym.apply 3 4).trans z34
  have z35 : X 3 5 = 0 := hzero 3 5 (by simp [matP6c, matP6c_0, matP6c_6])
  have z53 : X 5 3 = 0 := (hXsym.apply 3 5).trans z35
  have z45 : X 4 5 = 0 := hzero 4 5 (by simp [matP6c, matP6c_0, matP6c_6])
  have z54 : X 5 4 = 0 := (hXsym.apply 4 5).trans z45
  have s50 : X 5 0 = X 0 5 := hXsym.apply 0 5
  have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
  have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
  have s32 : X 3 2 = X 2 3 := hXsym.apply 2 3
  have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
  have r := matP6c_mul_row X
  have hx14 : X 1 4 = 0 := by
    have := hsym_comm 0 1; rw [(r 1).1, (r 0).2.1] at this
    rw [z01, d1, z21, z31, s41, d0, z20, z30] at this; linarith only [this]
  have e05 : 4 * X 0 5 + 2 * X 1 5 = 0 := by
    have := hsym_comm 0 5; rw [(r 5).1, (r 0).2.2.2.2.2] at this
    rw [z25, z35, z45, z20, z30, z40, s50] at this; linarith only [this]
  have e35 : 3 * X 0 5 + 2 * X 1 5 + X 2 3 = 0 := by
    have := hsym_comm 3 5; rw [(r 5).2.2.2.1, (r 3).2.2.2.2.2] at this
    rw [z35, z45, d5, d3, z43, z53] at this; linarith only [this]
  have e03 : Real.sqrt 6 * (X 0 5 + X 2 3) = 0 := by
    have := hsym_comm 0 3; rw [(r 3).1, (r 0).2.2.2.1] at this
    rw [z03, z13, d3, z43, d0, z10, z30, z40, s50] at this
    linarith [show Real.sqrt 6 * (X 0 5 + X 2 3) = Real.sqrt 6 * X 2 3 + Real.sqrt 6 * X 0 5 by ring, this]
  have hx05_add : X 0 5 + X 2 3 = 0 := (mul_eq_zero.mp e03).resolve_left sqrt6_ne_zero
  have hx05 : X 0 5 = 0 := by linarith only [e05, e35, hx05_add]
  have hx23 : X 2 3 = 0 := by linarith only [hx05, hx05_add]
  have hx15 : X 1 5 = 0 := by linarith only [e05, hx05]
  have hx24 : X 2 4 = 0 := by
    have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2] at this
    rw [z35, d5, z34, d4, z54] at this; linarith only [this, hx05]
  have hupper : ∀ i j : Fin 6, i < j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hupper i j hlt
  · exact hdiag i
  · rw [hXsym.apply j i]; exact hupper j i hgt

lemma exists_ssp_orth_P6c :
    ∃ M ∈ S (pathGraph 6)ᶜ, M * M = 1 ∧ HasSSP M := by
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 5, 1, 4, 2, 3]
      invFun := ![0, 2, 4, 5, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  have hmem0 : matP6c ∈ S ((pathGraph 6)ᶜ.comap e.symm) := by
    refine ⟨matP6c_isSymm, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [matP6c, matP6c_0, matP6c_6, e, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
        pathGraph_adj] at hij ⊢
  let hiso : (pathGraph 6)ᶜ.comap e.symm ≃g (pathGraph 6)ᶜ :=
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  let A := Matrix.reindex e.symm e.symm matP6c
  have hA_mem : A ∈ S (pathGraph 6)ᶜ := reindex_mem hiso matP6c hmem0
  have hAsq : A * A = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [reindex_mul_eq, matP6c_sq]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  let c : ℝ := (4 * Real.sqrt 2)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) sqrt2_ne_zero)
  have hc2 : c * c * 32 = 1 := by
    have h32 : (4 * Real.sqrt 2) * (4 * Real.sqrt 2) = 32 := by
      calc (4 * Real.sqrt 2) * (4 * Real.sqrt 2)
          = 16 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 32 := by rw [sqrt2_mul_sqrt2]; norm_num
    dsimp [c]
    rw [← mul_inv, h32, inv_mul_cancel₀ (by norm_num)]
  refine ⟨c • A, ⟨?_, ?_⟩, ?_, hasSSP_smul (hasSSP_reindex e.symm matP6c_hasSSP) hc_ne⟩
  · ext i j; simp [Matrix.transpose_apply, hA_mem.1.apply i j]
  · intro i j hij; simp [hc_ne, hA_mem.2 i j hij]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAsq, smul_smul, hc2, one_smul]

noncomputable def dupMat {r : ℕ} (M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ) :
    Matrix (Fin r ⊕ Fin 2) (Fin r ⊕ Fin 2) ℝ :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  let α : ℝ := M₀ (Sum.inr 0) (Sum.inr 0)
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => M₀ (Sum.inl i) (Sum.inl j)
    | Sum.inl i, Sum.inr _ => s * M₀ (Sum.inl i) (Sum.inr 0)
    | Sum.inr _, Sum.inl j => s * M₀ (Sum.inr 0) (Sum.inl j)
    | Sum.inr a, Sum.inr b => if a = b then (α + 1) / 2 else (α - 1) / 2

lemma inv_sqrt2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, sqrt2_mul_sqrt2]; norm_num

lemma dupMat_isSymm {r : ℕ} {M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ}
    (hM₀ : M₀.IsSymm) : (dupMat M₀).IsSymm := by
  ext x y
  rcases x with i | a <;> rcases y with j | b
  · simpa [dupMat, Matrix.transpose_apply] using hM₀.apply (Sum.inl i) (Sum.inl j)
  · simpa [dupMat, Matrix.transpose_apply] using congrArg ((Real.sqrt 2)⁻¹ * ·)
      (hM₀.apply (Sum.inl i) (Sum.inr 0))
  · simpa [dupMat, Matrix.transpose_apply] using congrArg ((Real.sqrt 2)⁻¹ * ·)
      (hM₀.apply (Sum.inr 0) (Sum.inl j))
  · simp [dupMat, Matrix.transpose_apply, eq_comm]

lemma dupMat_sq {r : ℕ} {M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ}
    (hM₀_sq : M₀ * M₀ = 1) : dupMat M₀ * dupMat M₀ = 1 := by
  set s : ℝ := (Real.sqrt 2)⁻¹
  set α : ℝ := M₀ (Sum.inr 0) (Sum.inr 0)
  have hs2 : s * s = 1 / 2 := inv_sqrt2_sq
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases x with i | a <;> rcases y with j | b
  · have h0 := congrFun (congrFun hM₀_sq (Sum.inl i)) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one] at h0
    simp only [dupMat, Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq] at h0 ⊢
    have htail : s * M₀ (Sum.inl i) (Sum.inr 0) * (s * M₀ (Sum.inr 0) (Sum.inl j)) +
        s * M₀ (Sum.inl i) (Sum.inr 0) * (s * M₀ (Sum.inr 0) (Sum.inl j)) =
        M₀ (Sum.inl i) (Sum.inr 0) * M₀ (Sum.inr 0) (Sum.inl j) := by
      calc _ = (2 * (s * s)) * (M₀ (Sum.inl i) (Sum.inr 0) * M₀ (Sum.inr 0) (Sum.inl j)) := by ring
        _ = _ := by rw [hs2]; ring
    rw [htail]; exact h0
  · have h0 := congrFun (congrFun hM₀_sq (Sum.inl i)) (Sum.inr 0)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one] at h0
    simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0 ⊢
    simp only [dupMat, Matrix.of_apply]
    have hsum1 : ∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) * (s * M₀ (Sum.inl k) (Sum.inr 0)) =
        s * ∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hsum0 : ∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0) =
        -(M₀ (Sum.inl i) (Sum.inr 0) * M₀ (Sum.inr 0) (Sum.inr 0)) := by linarith [h0]
    rw [hsum1, hsum0]
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
      { simp only [↓reduceIte, one_ne_zero, zero_ne_one]; dsimp only [s]; ring }
  · have h0 := congrFun (congrFun hM₀_sq (Sum.inr 0)) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one] at h0
    simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h0 ⊢
    simp only [dupMat, Matrix.of_apply]
    have hsum1 : ∑ k : Fin r, s * M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inl j) =
        s * ∑ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inl j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hsum0 : ∑ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inl j) =
        -(M₀ (Sum.inr 0) (Sum.inr 0) * M₀ (Sum.inr 0) (Sum.inl j)) := by linarith [h0]
    rw [hsum1, hsum0]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
      { simp only [↓reduceIte, one_ne_zero, zero_ne_one]; dsimp only [s]; ring }
  · have h0 := congrFun (congrFun hM₀_sq (Sum.inr 0)) (Sum.inr 0)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one] at h0
    simp only [Matrix.one_apply, ↓reduceIte] at h0
    simp only [dupMat, Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq]
    have hsum1 : ∑ k : Fin r, s * M₀ (Sum.inr 0) (Sum.inl k) * (s * M₀ (Sum.inl k) (Sum.inr 0)) =
        (1 / 2 : ℝ) * ∑ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc s * M₀ (Sum.inr 0) (Sum.inl k) * (s * M₀ (Sum.inl k) (Sum.inr 0))
          = (s * s) * (M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0)) := by ring
        _ = _ := by rw [hs2]
    have hsum0 : ∑ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0) =
        1 - M₀ (Sum.inr 0) (Sum.inr 0) * M₀ (Sum.inr 0) (Sum.inr 0) := by linarith [h0]
    rw [hsum1, hsum0]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
      { simp only [↓reduceIte, one_ne_zero, zero_ne_one]; ring }

lemma dupMat_alpha_sub_one_ne_zero {r : ℕ} {M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ}
    (hM₀_sym : M₀.IsSymm) (hM₀_sq : M₀ * M₀ = 1)
    {i₀ : Fin r} (hi₀ : M₀ (Sum.inl i₀) (Sum.inr 0) ≠ 0) :
    (M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2 ≠ 0 := by
  have h0 := congrFun (congrFun hM₀_sq (Sum.inr 0)) (Sum.inr 0)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one] at h0
  simp only [Matrix.one_apply, ↓reduceIte] at h0
  have hsym : ∀ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) = M₀ (Sum.inl k) (Sum.inr 0) :=
    fun k => hM₀_sym.apply (Sum.inl k) (Sum.inr 0)
  simp_rw [hsym] at h0
  have hpos : 0 < M₀ (Sum.inl i₀) (Sum.inr 0) * M₀ (Sum.inl i₀) (Sum.inr 0) :=
    mul_self_pos.mpr hi₀
  have hle : M₀ (Sum.inl i₀) (Sum.inr 0) * M₀ (Sum.inl i₀) (Sum.inr 0) ≤
      ∑ k : Fin r, M₀ (Sum.inl k) (Sum.inr 0) * M₀ (Sum.inl k) (Sum.inr 0) :=
    Finset.single_le_sum (f := fun k => M₀ (Sum.inl k) (Sum.inr 0) * M₀ (Sum.inl k) (Sum.inr 0))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i₀)
  intro hdiv
  have hα : M₀ (Sum.inr 0) (Sum.inr 0) = 1 := by linarith
  rw [hα] at h0; linarith

lemma dupMat_hasSSP {r : ℕ} {M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ}
    (hM₀_sym : M₀.IsSymm) (hM₀_sq : M₀ * M₀ = 1) (hM₀_SSP : HasSSP M₀)
    {i₀ p₁ p₂ q₀ : Fin r}
    (hi₀ : M₀ (Sum.inl i₀) (Sum.inr 0) ≠ 0)
    (hp12 : p₁ ≠ p₂) (hq1 : q₀ ≠ p₁) (hq2 : q₀ ≠ p₂)
    (hb_nz : ∀ i : Fin r, i ≠ p₁ → i ≠ p₂ → M₀ (Sum.inl i) (Sum.inr 0) ≠ 0)
    (hAq1 : M₀ (Sum.inl q₀) (Sum.inl p₁) = 0)
    (hAq2 : M₀ (Sum.inl q₀) (Sum.inl p₂) ≠ 0)
    (hAp21 : M₀ (Sum.inl p₂) (Sum.inl p₁) ≠ 0) :
    HasSSP (dupMat M₀) := by
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero sqrt2_ne_zero
  have hs2 : s * s = 1 / 2 := inv_sqrt2_sq
  have hα_ne : (M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2 ≠ 0 :=
    dupMat_alpha_sub_one_ne_zero hM₀_sym hM₀_sq hi₀
  intro Z hZsym hZdiag hZzero hZcomm
  have hZ_inr : ∀ a b : Fin 2, Z (Sum.inr a) (Sum.inr b) = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact hZdiag (Sum.inr a)
    · exact hZzero (Sum.inr a) (Sum.inr b) (by simp [dupMat, hab, hα_ne])
  let W : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => Z (Sum.inl i) (Sum.inl j)
    | Sum.inl i, Sum.inr _ => s * (Z (Sum.inl i) (Sum.inr 0) + Z (Sum.inl i) (Sum.inr 1))
    | Sum.inr _, Sum.inl j => s * (Z (Sum.inr 0) (Sum.inl j) + Z (Sum.inr 1) (Sum.inl j))
    | Sum.inr _, Sum.inr _ => 0
  have hW_sym : W.IsSymm := by
    ext x y
    rcases x with i | a <;> rcases y with j | b
    · simpa [W, Matrix.transpose_apply] using hZsym.apply (Sum.inl i) (Sum.inl j)
    · simp [W, Matrix.transpose_apply, hZsym.apply (Sum.inl i) (Sum.inr 0),
        hZsym.apply (Sum.inl i) (Sum.inr 1)]
    · simp [W, Matrix.transpose_apply, hZsym.apply (Sum.inr 0) (Sum.inl j),
        hZsym.apply (Sum.inr 1) (Sum.inl j)]
    · simp [W]
  have hW_diag : ∀ x, W x x = 0 := by
    rintro (i | _)
    · exact hZdiag (Sum.inl i)
    · rfl
  have hW_zero : ∀ x y, M₀ x y ≠ 0 → W x y = 0 := by
    rintro (i | a) (j | b) hxy
    · exact hZzero (Sum.inl i) (Sum.inl j) (by simpa [dupMat] using hxy)
    · have hb : b = 0 := Subsingleton.elim b 0; subst hb
      have hz0 : Z (Sum.inl i) (Sum.inr 0) = 0 :=
        hZzero (Sum.inl i) (Sum.inr 0) (by simp [dupMat, hxy])
      have hz1 : Z (Sum.inl i) (Sum.inr 1) = 0 :=
        hZzero (Sum.inl i) (Sum.inr 1) (by simp [dupMat, hxy])
      simp [W, hz0, hz1]
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      have hz0 : Z (Sum.inr 0) (Sum.inl j) = 0 :=
        hZzero (Sum.inr 0) (Sum.inl j) (by simp [dupMat, hxy])
      have hz1 : Z (Sum.inr 1) (Sum.inl j) = 0 :=
        hZzero (Sum.inr 1) (Sum.inl j) (by simp [dupMat, hxy])
      simp [W, hz0, hz1]
    · rfl
  have hW_comm : M₀ * W = W * M₀ := by
    ext x y
    rcases x with i | a <;> rcases y with j | b
    · have h := congrFun (congrFun hZcomm (Sum.inl i)) (Sum.inl j)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_two] at h
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [dupMat, W, Matrix.of_apply] at h ⊢
      linarith
    · have hb : b = 0 := Subsingleton.elim b 0; subst hb
      have h0 := congrFun (congrFun hZcomm (Sum.inl i)) (Sum.inr 0)
      have h1 := congrFun (congrFun hZcomm (Sum.inl i)) (Sum.inr 1)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_two] at h0 h1
      simp only [hZ_inr, mul_zero, add_zero, dupMat, Matrix.of_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero] at h0 h1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [W, Matrix.of_apply, mul_zero, add_zero]
      have hL : ∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) *
          (s * (Z (Sum.inl k) (Sum.inr 0) + Z (Sum.inl k) (Sum.inr 1))) =
          s * (∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) * Z (Sum.inl k) (Sum.inr 0) +
               ∑ k : Fin r, M₀ (Sum.inl i) (Sum.inl k) * Z (Sum.inl k) (Sum.inr 1)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hR : ∑ k : Fin r, Z (Sum.inl i) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0) =
          (2 * s) * ∑ k : Fin r, Z (Sum.inl i) (Sum.inl k) * (s * M₀ (Sum.inl k) (Sum.inr 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc Z (Sum.inl i) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0)
            = (2 * (s * s)) * (Z (Sum.inl i) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inr 0)) := by
                rw [hs2]; ring
          _ = _ := by ring
      rw [hL, hR]
      have hs0 := congrArg (s * ·) h0
      have hs1 := congrArg (s * ·) h1
      have hcomb : s * (Z (Sum.inl i) (Sum.inr 0) * ((M₀ (Sum.inr 0) (Sum.inr 0) + 1) / 2) +
            Z (Sum.inl i) (Sum.inr 1) * ((M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2)) +
          s * (Z (Sum.inl i) (Sum.inr 0) * ((M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2) +
            Z (Sum.inl i) (Sum.inr 1) * ((M₀ (Sum.inr 0) (Sum.inr 0) + 1) / 2)) =
          s * (Z (Sum.inl i) (Sum.inr 0) + Z (Sum.inl i) (Sum.inr 1)) *
            M₀ (Sum.inr 0) (Sum.inr 0) := by ring
      linarith [hs0, hs1, hcomb]
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      have h0 := congrFun (congrFun hZcomm (Sum.inr 0)) (Sum.inl j)
      have h1 := congrFun (congrFun hZcomm (Sum.inr 1)) (Sum.inl j)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_two] at h0 h1
      simp only [hZ_inr, zero_mul, add_zero, dupMat, Matrix.of_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero] at h0 h1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [W, Matrix.of_apply, zero_mul, add_zero]
      have hL : ∑ k : Fin r, M₀ (Sum.inr 0) (Sum.inl k) * Z (Sum.inl k) (Sum.inl j) =
          (2 * s) * ∑ k : Fin r, s * M₀ (Sum.inr 0) (Sum.inl k) * Z (Sum.inl k) (Sum.inl j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc M₀ (Sum.inr 0) (Sum.inl k) * Z (Sum.inl k) (Sum.inl j)
            = (2 * (s * s)) * (M₀ (Sum.inr 0) (Sum.inl k) * Z (Sum.inl k) (Sum.inl j)) := by
                rw [hs2]; ring
          _ = _ := by ring
      have hR : ∑ k : Fin r, s * (Z (Sum.inr 0) (Sum.inl k) + Z (Sum.inr 1) (Sum.inl k)) *
          M₀ (Sum.inl k) (Sum.inl j) =
          s * (∑ k : Fin r, Z (Sum.inr 0) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inl j) +
               ∑ k : Fin r, Z (Sum.inr 1) (Sum.inl k) * M₀ (Sum.inl k) (Sum.inl j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hL, hR]
      have hs0 := congrArg (s * ·) h0
      have hs1 := congrArg (s * ·) h1
      have hcomb : s * (((M₀ (Sum.inr 0) (Sum.inr 0) + 1) / 2) * Z (Sum.inr 0) (Sum.inl j) +
            ((M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2) * Z (Sum.inr 1) (Sum.inl j)) +
          s * (((M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2) * Z (Sum.inr 0) (Sum.inl j) +
            ((M₀ (Sum.inr 0) (Sum.inr 0) + 1) / 2) * Z (Sum.inr 1) (Sum.inl j)) =
          M₀ (Sum.inr 0) (Sum.inr 0) *
            (s * (Z (Sum.inr 0) (Sum.inl j) + Z (Sum.inr 1) (Sum.inl j))) := by ring
      linarith [hs0, hs1, hcomb]
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      have hb : b = 0 := Subsingleton.elim b 0; subst hb
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [W, Matrix.of_apply, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hM₀_sym.apply (Sum.inl k) (Sum.inr 0), hZsym.apply (Sum.inl k) (Sum.inr 0),
        hZsym.apply (Sum.inl k) (Sum.inr 1)]
      ring
  have hW0 : W = 0 := hM₀_SSP W hW_sym hW_diag hW_zero hW_comm
  have hZ_inl : ∀ i j : Fin r, Z (Sum.inl i) (Sum.inl j) = 0 := fun i j =>
    congrFun (congrFun hW0 (Sum.inl i)) (Sum.inl j)
  have hZ_anti : ∀ i : Fin r, Z (Sum.inl i) (Sum.inr 1) = -Z (Sum.inl i) (Sum.inr 0) := by
    intro i
    have h := congrFun (congrFun hW0 (Sum.inl i)) (Sum.inr 0)
    simp only [W, Matrix.of_apply, Matrix.zero_apply] at h
    linarith [(mul_eq_zero.mp h).resolve_left hs_ne]
  have hZ_supp : ∀ i : Fin r, i ≠ p₁ → i ≠ p₂ → Z (Sum.inl i) (Sum.inr 0) = 0 := fun i hi1 hi2 =>
    hZzero (Sum.inl i) (Sum.inr 0) (by simp [dupMat, hb_nz i hi1 hi2])
  have hrow_eq : ∀ k : Fin r,
      M₀ (Sum.inl k) (Sum.inl p₁) * Z (Sum.inl p₁) (Sum.inr 0) +
      M₀ (Sum.inl k) (Sum.inl p₂) * Z (Sum.inl p₂) (Sum.inr 0) =
      Z (Sum.inl k) (Sum.inr 0) := by
    intro k
    have h := congrFun (congrFun hZcomm (Sum.inl k)) (Sum.inr 0)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [hZ_inr, hZ_inl, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      dupMat, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h
    rw [hZ_anti k] at h
    have hRHS : Z (Sum.inl k) (Sum.inr 0) * ((M₀ (Sum.inr 0) (Sum.inr 0) + 1) / 2) +
        -Z (Sum.inl k) (Sum.inr 0) * ((M₀ (Sum.inr 0) (Sum.inr 0) - 1) / 2) =
        Z (Sum.inl k) (Sum.inr 0) := by ring
    rw [hRHS] at h
    have hsum : ∑ i : Fin r, M₀ (Sum.inl k) (Sum.inl i) * Z (Sum.inl i) (Sum.inr 0) =
        M₀ (Sum.inl k) (Sum.inl p₁) * Z (Sum.inl p₁) (Sum.inr 0) +
        M₀ (Sum.inl k) (Sum.inl p₂) * Z (Sum.inl p₂) (Sum.inr 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p₂⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase p₁).erase p₂,
          M₀ (Sum.inl k) (Sum.inl i) * Z (Sum.inl i) (Sum.inr 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi2 : i ≠ p₂ := (Finset.mem_erase.mp hi).1
        have hi1 : i ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hZ_supp i hi1 hi2, mul_zero]
      rw [hrest, add_zero]
    rwa [← hsum]
  have hy2 : Z (Sum.inl p₂) (Sum.inr 0) = 0 := by
    have hq := hrow_eq q₀
    rw [hAq1, zero_mul, zero_add, hZ_supp q₀ hq1 hq2] at hq
    exact (mul_eq_zero.mp hq).resolve_left hAq2
  have hy1 : Z (Sum.inl p₁) (Sum.inr 0) = 0 := by
    have hp := hrow_eq p₂
    rw [hy2, mul_zero, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hAp21
  have hZ_col0 : ∀ i : Fin r, Z (Sum.inl i) (Sum.inr 0) = 0 := by
    intro i
    by_cases h1 : i = p₁
    · subst h1; exact hy1
    · by_cases h2 : i = p₂
      · subst h2; exact hy2
      · exact hZ_supp i h1 h2
  ext x y
  rcases x with i | a <;> rcases y with j | b
  · exact hZ_inl i j
  · fin_cases b
    · exact hZ_col0 i
    · change Z (Sum.inl i) (Sum.inr 1) = 0; rw [hZ_anti i, hZ_col0 i, neg_zero]
  · rw [hZsym.apply (Sum.inl j) (Sum.inr a)]
    fin_cases a
    · exact hZ_col0 j
    · change Z (Sum.inl j) (Sum.inr 1) = 0; rw [hZ_anti j, hZ_col0 j, neg_zero]
  · exact hZ_inr a b

lemma exists_ssp_orth_Pnc_aux :
    ∀ d : ℕ, ∃ M ∈ S (pathGraph (5 + d + 1))ᶜ, M * M = 1 ∧ HasSSP M
  | 0 => exists_ssp_orth_P6c
  | d + 1 => by
    obtain ⟨M, hM_mem, hM_sq, hM_SSP⟩ := exists_ssp_orth_Pnc_aux d
    let r := 5 + d
    have hr5 : 5 ≤ r := by omega
    let u₁ : Fin (r + 1) := ⟨r - 1, by omega⟩
    let v₁ : Fin (r + 1) := ⟨r, by omega⟩
    let e₁ : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv.trans (Equiv.swap u₁ v₁)
    have he₁_inr : e₁ (Sum.inr 0) = u₁ := by
      change Equiv.swap u₁ v₁ (finSumFinEquiv (Sum.inr 0)) = u₁
      have hf : (finSumFinEquiv (Sum.inr 0) : Fin (r + 1)) = v₁ := Fin.ext (by simp [v₁])
      rw [hf, Equiv.swap_apply_right]
    have he₁_inl_val : ∀ i : Fin r, (e₁ (Sum.inl i)).1 = if i.1 = r - 1 then r else i.1 := by
      intro i
      change (Equiv.swap u₁ v₁ (finSumFinEquiv (Sum.inl i))).1 = _
      have hf : (finSumFinEquiv (Sum.inl i) : Fin (r + 1)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hf]
      by_cases hi : i.1 = r - 1
      · have heq : (⟨i.1, by omega⟩ : Fin (r + 1)) = u₁ := Fin.ext hi
        rw [heq, Equiv.swap_apply_left]; simp [v₁, hi]
      · have hne1 : (⟨i.1, by omega⟩ : Fin (r + 1)) ≠ u₁ := fun h => hi (congrArg Fin.val h)
        have hne2 : (⟨i.1, by omega⟩ : Fin (r + 1)) ≠ v₁ := fun h => by
          have := congrArg Fin.val h; dsimp [v₁] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [hi]
    let M₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ := Matrix.reindex e₁.symm e₁.symm M
    have hM₀_sym : M₀.IsSymm := by
      ext x y
      simpa [M₀, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
        hM_mem.1.apply (e₁ x) (e₁ y)
    have hM₀_sq : M₀ * M₀ = 1 := by
      rw [reindex_mul_eq, hM_sq]
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e₁.injective.eq_iff]
    have hM₀_SSP : HasSSP M₀ := hasSSP_reindex e₁.symm hM_SSP
    have hM₀_nz : ∀ x y : Fin r ⊕ Fin 1, x ≠ y →
        (M₀ x y ≠ 0 ↔ ¬ (pathGraph (r + 1)).Adj (e₁ x) (e₁ y)) := by
      intro x y hxy
      have hne : e₁ x ≠ e₁ y := e₁.injective.ne hxy
      simpa [M₀, Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.compl_adj, hne] using
        hM_mem.2 (e₁ x) (e₁ y) hne
    let i₀ : Fin r := ⟨0, by omega⟩
    let p₁ : Fin r := ⟨r - 2, by omega⟩
    let p₂ : Fin r := ⟨r - 1, by omega⟩
    let q₀ : Fin r := ⟨r - 3, by omega⟩
    have hb_nz : ∀ i : Fin r, i ≠ p₁ → i ≠ p₂ → M₀ (Sum.inl i) (Sum.inr 0) ≠ 0 := by
      intro i hip1 hip2
      have hi1 : i.1 ≠ r - 2 := fun h => hip1 (Fin.ext h)
      have hi2 : i.1 ≠ r - 1 := fun h => hip2 (Fin.ext h)
      rw [hM₀_nz _ _ Sum.inl_ne_inr, pathGraph_adj, he₁_inl_val i, he₁_inr]
      dsimp only [u₁]
      simp only [hi2, ↓reduceIte]
      omega
    have hi₀ : M₀ (Sum.inl i₀) (Sum.inr 0) ≠ 0 :=
      hb_nz i₀
        (fun h => by have := congrArg Fin.val h; dsimp [i₀, p₁] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [i₀, p₂] at this; omega)
    have hAq1 : M₀ (Sum.inl q₀) (Sum.inl p₁) = 0 := by
      have hne : (Sum.inl q₀ : Fin r ⊕ Fin 1) ≠ Sum.inl p₁ := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); dsimp [q₀, p₁] at this; omega
      by_contra hnz
      apply (hM₀_nz _ _ hne).mp hnz
      rw [pathGraph_adj, he₁_inl_val q₀, he₁_inl_val p₁]
      dsimp only [q₀, p₁]; split_ifs <;> omega
    have hAq2 : M₀ (Sum.inl q₀) (Sum.inl p₂) ≠ 0 := by
      have hne : (Sum.inl q₀ : Fin r ⊕ Fin 1) ≠ Sum.inl p₂ := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); dsimp [q₀, p₂] at this; omega
      rw [hM₀_nz _ _ hne, pathGraph_adj, he₁_inl_val q₀, he₁_inl_val p₂]
      dsimp only [q₀, p₂]; split_ifs <;> omega
    have hAp21 : M₀ (Sum.inl p₂) (Sum.inl p₁) ≠ 0 := by
      have hne : (Sum.inl p₂ : Fin r ⊕ Fin 1) ≠ Sum.inl p₁ := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); dsimp [p₂, p₁] at this; omega
      rw [hM₀_nz _ _ hne, pathGraph_adj, he₁_inl_val p₂, he₁_inl_val p₁]
      dsimp only [p₂, p₁]; split_ifs <;> omega
    have hdup_sym : (dupMat M₀).IsSymm := dupMat_isSymm hM₀_sym
    have hdup_sq : dupMat M₀ * dupMat M₀ = 1 := dupMat_sq hM₀_sq
    have hdup_SSP : HasSSP (dupMat M₀) := dupMat_hasSSP hM₀_sym hM₀_sq hM₀_SSP hi₀
      (fun h => by have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp [q₀, p₁] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp [q₀, p₂] at this; omega)
      hb_nz hAq1 hAq2 hAp21
    let u₂ : Fin (r + 2) := ⟨r - 1, by omega⟩
    let v₂ : Fin (r + 2) := ⟨r, by omega⟩
    let e₂ : Fin r ⊕ Fin 2 ≃ Fin (r + 2) := finSumFinEquiv.trans (Equiv.swap u₂ v₂)
    have he₂_inl_val : ∀ i : Fin r, (e₂ (Sum.inl i)).1 = if i.1 = r - 1 then r else i.1 := by
      intro i
      change (Equiv.swap u₂ v₂ (finSumFinEquiv (Sum.inl i))).1 = _
      have hf : (finSumFinEquiv (Sum.inl i) : Fin (r + 2)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hf]
      by_cases hi : i.1 = r - 1
      · have heq : (⟨i.1, by omega⟩ : Fin (r + 2)) = u₂ := Fin.ext hi
        rw [heq, Equiv.swap_apply_left]; simp [v₂, hi]
      · have hne1 : (⟨i.1, by omega⟩ : Fin (r + 2)) ≠ u₂ := fun h => hi (congrArg Fin.val h)
        have hne2 : (⟨i.1, by omega⟩ : Fin (r + 2)) ≠ v₂ := fun h => by
          have := congrArg Fin.val h; dsimp [v₂] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [hi]
    have he₂_inr_val : ∀ a : Fin 2, (e₂ (Sum.inr a)).1 = if a.1 = 0 then r - 1 else r + 1 := by
      intro a
      change (Equiv.swap u₂ v₂ (finSumFinEquiv (Sum.inr a))).1 = _
      rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
      · have hf : (finSumFinEquiv (Sum.inr (0 : Fin 2)) : Fin (r + 2)) = v₂ :=
          Fin.ext (by simp [v₂])
        rw [hf, Equiv.swap_apply_right]; simp [u₂]
      · have hf : (finSumFinEquiv (Sum.inr (1 : Fin 2)) : Fin (r + 2)) = ⟨r + 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hf, Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val h; dsimp [u₂] at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [v₂] at this; omega)]
        simp
    let N : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := Matrix.reindex e₂ e₂ (dupMat M₀)
    have hN_sym : N.IsSymm := by
      ext x y
      simpa [N, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
        hdup_sym.apply (e₂.symm x) (e₂.symm y)
    have hN_sq : N * N = 1 := by
      rw [reindex_mul_eq, hdup_sq]
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e₂.symm.injective.eq_iff]
    have hN_SSP : HasSSP N := hasSSP_reindex e₂ hdup_SSP
    let G₀ : SimpleGraph (Fin (r + 2)) :=
      { Adj := fun x y => x ≠ y ∧ N x y ≠ 0
        symm := ⟨fun x y h => ⟨h.1.symm, by rw [hN_sym.apply x y]; exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hN_mem : N ∈ S G₀ := ⟨hN_sym, fun x y hxy => by simp [G₀, hxy]⟩
    have hG₀_le : G₀ ≤ (pathGraph (r + 2))ᶜ := by
      intro x y hxy
      rw [SimpleGraph.compl_adj]
      refine ⟨hxy.1, ?_⟩
      have hNxy : dupMat M₀ (e₂.symm x) (e₂.symm y) ≠ 0 := hxy.2
      have hx_eq : x = e₂ (e₂.symm x) := (e₂.apply_symm_apply x).symm
      have hy_eq : y = e₂ (e₂.symm y) := (e₂.apply_symm_apply y).symm
      have hne_s : e₂.symm x ≠ e₂.symm y := e₂.symm.injective.ne hxy.1
      rw [hx_eq, hy_eq, pathGraph_adj]
      rcases hx' : e₂.symm x with i | a <;> rcases hy' : e₂.symm y with j | b
      · rw [hx', hy'] at hNxy hne_s
        have hne1 : (Sum.inl i : Fin r ⊕ Fin 1) ≠ Sum.inl j :=
          fun h => hne_s (congrArg Sum.inl (Sum.inl.inj h))
        have hMij : M₀ (Sum.inl i) (Sum.inl j) ≠ 0 := by simpa [dupMat] using hNxy
        have hnP := (hM₀_nz _ _ hne1).mp hMij
        rw [pathGraph_adj, he₁_inl_val i, he₁_inl_val j] at hnP
        rw [he₂_inl_val i, he₂_inl_val j]
        exact hnP
      · rw [hx', hy'] at hNxy
        have hMi : M₀ (Sum.inl i) (Sum.inr 0) ≠ 0 := by simpa [dupMat] using hNxy
        have hnP := (hM₀_nz _ _ Sum.inl_ne_inr).mp hMi
        rw [pathGraph_adj, he₁_inl_val i, he₁_inr] at hnP
        dsimp [u₁] at hnP
        rw [he₂_inl_val i, he₂_inr_val b]
        have hi := i.2
        split_ifs at hnP ⊢ <;> omega
      · rw [hx', hy'] at hNxy
        have hMj : M₀ (Sum.inl j) (Sum.inr 0) ≠ 0 := by
          have : M₀ (Sum.inr 0) (Sum.inl j) ≠ 0 := by simpa [dupMat] using hNxy
          rwa [hM₀_sym.apply (Sum.inl j) (Sum.inr 0)] at this
        have hnP := (hM₀_nz _ _ Sum.inl_ne_inr).mp hMj
        rw [pathGraph_adj, he₁_inl_val j, he₁_inr] at hnP
        dsimp [u₁] at hnP
        rw [he₂_inr_val a, he₂_inl_val j]
        have hj := j.2
        split_ifs at hnP ⊢ <;> omega
      · rw [hx', hy'] at hne_s
        have hab : a ≠ b := fun h => hne_s (congrArg Sum.inr h)
        rw [he₂_inr_val a, he₂_inr_val b]
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    obtain ⟨B, hB_mem, _, hB_sq, hB_SSP⟩ := exists_ssp_supergraph hG₀_le N hN_mem hN_SSP
    exact ⟨B, hB_mem, hB_sq hN_sq, hB_SSP⟩

lemma exists_ssp_orth_Pnc {m : ℕ} (hm : 6 ≤ m) :
    ∃ M ∈ S (pathGraph m)ᶜ, M.charpoly.roots.toFinset.card ≤ 2 ∧ HasSSP M := by
  have hm_eq : m = 5 + (m - 6) + 1 := by omega
  rw [hm_eq]
  obtain ⟨M, hM_mem, hM_sq, hM_SSP⟩ := exists_ssp_orth_Pnc_aux (m - 6)
  have hp : (X ^ 2 - 1 : ℝ[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (by simp)
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hzero : aeval M (X ^ 2 - 1 : ℝ[X]) = 0 := by simp [sq, hM_sq]
  exact ⟨M, hM_mem, (card_roots_le_of_annihilator M hM_mem.1 _ hp.ne_zero hzero).trans hdeg, hM_SSP⟩

-- ---- Linear Forest Embedding into `pathGraph m` ----

lemma exists_maximal_start_path {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (S : Finset (Fin m)) (v₀ : Fin m) (hv₀ : v₀ ∈ S) :
    ∀ (fuel ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin m),
      ℓ + fuel = S.card →
      p ⟨0, Nat.succ_pos _⟩ = v₀ →
      (∀ t, p t ∈ S) →
      (∀ t : Fin ℓ, H.Adj (p t.castSucc) (p t.succ)) →
      ∃ (ℓ' : ℕ) (p' : Fin (ℓ' + 1) ↪ Fin m),
        p' ⟨0, Nat.succ_pos _⟩ = v₀ ∧
        (∀ t, p' t ∈ S) ∧
        (∀ t : Fin ℓ', H.Adj (p' t.castSucc) (p' t.succ)) ∧
        (∀ w ∈ S, (∀ t, p' t ≠ w) → ¬ H.Adj (p' (Fin.last ℓ')) w)
  | 0, ℓ, p, hcard, _, hpS, _ => by
    exfalso
    have hsub : Finset.univ.map p ⊆ S := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩; exact hpS t
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_fin] at hle
    omega
  | fuel + 1, ℓ, p, hcard, hp0, hpS, hpAdj => by
    by_cases hstop : ∀ w ∈ S, (∀ t, p t ≠ w) → ¬ H.Adj (p (Fin.last ℓ)) w
    · exact ⟨ℓ, p, hp0, hpS, hpAdj, hstop⟩
    · push Not at hstop
      obtain ⟨w, hwS, hwnp, hadj_w⟩ := hstop
      let q : Fin (ℓ + 2) ↪ Fin m :=
        ⟨fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w, by
          intro i₁ i₂ heq; dsimp at heq
          split_ifs at heq with h1 h2 h2
          · exact Fin.ext (Fin.mk.inj (p.injective heq))
          · exact absurd heq (hwnp _)
          · exact absurd heq.symm (hwnp _)
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
      refine exists_maximal_start_path H S v₀ hv₀ fuel (ℓ + 1) q (by omega) ?_ ?_ ?_
      · exact hp0
      · intro i
        change (if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w) ∈ S
        split_ifs with hi
        · exact hpS _
        · exact hwS
      · intro i
        by_cases hi : i.1 < ℓ
        · have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : i.1 + 1 < ℓ + 1 := by omega
          have hq1 : q i.castSucc = p ⟨i.1, hi1⟩ := dif_pos hi1
          have hq2 : q i.succ = p ⟨i.1 + 1, hi2⟩ := dif_pos hi2
          rw [hq1, hq2]; exact hpAdj ⟨i.1, hi⟩
        · have hieq : i.1 = ℓ := by have := i.2; omega
          have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : ¬ (i.1 + 1 < ℓ + 1) := by omega
          have hq1 : q i.castSucc = p (Fin.last ℓ) :=
            (dif_pos hi1).trans (congrArg p (Fin.ext hieq))
          have hq2 : q i.succ = w := dif_neg hi2
          rw [hq1, hq2]; exact hadj_w

lemma linear_forest_order_on_finset {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin m),
      ¬ (∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hdeg2 : ∀ v : Fin m, (Finset.univ.filter (H.Adj v)).card ≤ 2)
    (S : Finset (Fin m)) :
    ∃ e : Fin S.card ≃ { x : Fin m // x ∈ S },
      ∀ i j : Fin S.card, H.Adj (e i).1 (e j).1 → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases k with _ | k'
    · refine ⟨(Finset.equivFinOfCardEq hcard).symm, fun i => Fin.elim0 i⟩
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S, hv₀_deg⟩ := exists_deg_le_one_of_no_cycle H S hne
        (fun k₀ f _ => hacyc k₀ f)
      let p₀ : Fin 1 ↪ Fin m := ⟨fun _ => v₀, fun i j _ => Subsingleton.elim i j⟩
      obtain ⟨ℓ, p, hp0, hpS, hpAdj, hpStop⟩ := exists_maximal_start_path H S v₀ hv₀S
        (k' + 1) 0 p₀ (by omega) rfl (fun _ => hv₀S) (fun i => Fin.elim0 i)
      let P : Finset (Fin m) := Finset.univ.map p
      have hP_sub : P ⊆ S := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩; exact hpS t
      have hP_card : P.card = ℓ + 1 := by rw [Finset.card_map, Finset.card_fin]
      have hℓ_lt : ℓ + 1 ≤ k' + 1 := by rw [← hP_card, ← hcard]; exact Finset.card_le_card hP_sub
      set R : Finset (Fin m) := S \ P
      have hR_lt : R.card < k' + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S P
        rw [Finset.inter_eq_right.mpr hP_sub, hcard, hP_card] at h1
        change R.card + (ℓ + 1) = k' + 1 at h1
        omega
      have hR_card : R.card = k' + 1 - (ℓ + 1) := by
        have h1 := Finset.card_sdiff_add_card_inter S P
        rw [Finset.inter_eq_right.mpr hP_sub, hcard, hP_card] at h1
        change R.card + (ℓ + 1) = k' + 1 at h1
        omega
      obtain ⟨eR, heR⟩ := ih R.card hR_lt R rfl
      have hno_chord : ∀ t₁ t₂ : Fin (ℓ + 1), H.Adj (p t₁) (p t₂) →
          t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1 := by
        intro t₁ t₂ hadj
        have hne_t : t₁ ≠ t₂ := fun h => H.ne_of_adj hadj (congrArg p h)
        by_contra hfar
        have hgap : (t₁.1 + 2 ≤ t₂.1 ∧ H.Adj (p t₂) (p t₁)) ∨
            (t₂.1 + 2 ≤ t₁.1 ∧ H.Adj (p t₁) (p t₂)) := by
          rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
          · exact Or.inl ⟨by omega, hadj.symm⟩
          · exact absurd (Fin.ext heq) hne_t
          · exact Or.inr ⟨by omega, hadj⟩
        have hmake : ∀ a b : Fin (ℓ + 1), a.1 + 2 ≤ b.1 → H.Adj (p b) (p a) → False := by
          intro a b hab hba
          set c := b.1 - a.1 - 2
          let cyc : Fin (c + 3) ↪ Fin m :=
            ⟨fun i => p ⟨a.1 + i.1, by have := i.2; have := b.2; omega⟩,
              fun i₁ i₂ heq => by
                have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
          refine hacyc c cyc fun i => ?_
          by_cases hi_end : i.1 + 1 < c + 3
          · let idx : Fin ℓ := ⟨a.1 + i.1, by have := b.2; omega⟩
            have h1 : cyc i = p idx.castSucc := rfl
            have h2 : cyc ⟨(i.1 + 1) % (c + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p idx.succ :=
              congrArg p (Fin.ext (by
                change a.1 + ((i.1 + 1) % (c + 3)) = (a.1 + i.1) + 1
                rw [Nat.mod_eq_of_lt hi_end]; omega))
            rw [h1, h2]; exact hpAdj idx
          · have hi_eq : i.1 + 1 = c + 3 := by have := i.2; omega
            have h1 : cyc i = p b := congrArg p (Fin.ext (by change a.1 + i.1 = b.1; omega))
            have h2 : cyc ⟨(i.1 + 1) % (c + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p a :=
              congrArg p (Fin.ext (by
                change a.1 + ((i.1 + 1) % (c + 3)) = a.1
                rw [hi_eq, Nat.mod_self]; omega))
            rw [h1, h2]; exact hba
        rcases hgap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmake t₁ t₂ h1 h2
        · exact hmake t₂ t₁ h1 h2
      have hno_cross : ∀ (t : Fin (ℓ + 1)) (w : Fin m), w ∈ R → ¬ H.Adj (p t) w := by
        intro t w hwR hadj
        obtain ⟨hwS, hwnP⟩ := Finset.mem_sdiff.mp hwR
        have hwnp : ∀ s, p s ≠ w := fun s hs => hwnP (hs ▸ Finset.mem_map_of_mem p (Finset.mem_univ s))
        by_cases ht_last : t.1 = ℓ
        · have ht_eq : t = Fin.last ℓ := Fin.ext ht_last
          rw [ht_eq] at hadj
          exact hpStop w hwS hwnp hadj
        · have ht_lt : t.1 < ℓ := by have := t.2; omega
          by_cases ht0 : t.1 = 0
          · have ht_eq : t = ⟨0, Nat.succ_pos _⟩ := Fin.ext ht0
            have hp0_eq : p t = v₀ := by rw [ht_eq]; exact hp0
            have hadj1 : H.Adj v₀ (p ⟨1, by omega⟩) := by
              have h := hpAdj ⟨0, by omega⟩
              have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = ⟨0, Nat.succ_pos _⟩ := rfl
              have h1 : (⟨0, by omega⟩ : Fin ℓ).succ = ⟨1, by omega⟩ := rfl
              rw [h0, hp0, h1] at h
              exact h
            have hm1 : p ⟨1, by omega⟩ ∈ S.filter (H.Adj v₀) :=
              Finset.mem_filter.mpr ⟨hpS _, hadj1⟩
            have hm2 : w ∈ S.filter (H.Adj v₀) :=
              Finset.mem_filter.mpr ⟨hwS, hp0_eq ▸ hadj⟩
            have hcard2 : 2 ≤ (S.filter (H.Adj v₀)).card :=
              Finset.one_lt_card.mpr ⟨p ⟨1, by omega⟩, hm1, w, hm2, hwnp _⟩
            omega
          · let prev : Fin (ℓ + 1) := ⟨t.1 - 1, by omega⟩
            let nxt : Fin (ℓ + 1) := ⟨t.1 + 1, by omega⟩
            have hadj_prev : H.Adj (p t) (p prev) := by
              have h := hpAdj ⟨t.1 - 1, by omega⟩
              have hc : (⟨t.1 - 1, by omega⟩ : Fin ℓ).succ = t := Fin.ext (by change t.1 - 1 + 1 = t.1; omega)
              rw [hc] at h; exact h.symm
            have hadj_nxt : H.Adj (p t) (p nxt) := hpAdj ⟨t.1, ht_lt⟩
            have hpn_ne : p prev ≠ p nxt := p.injective.ne (fun h => by
              have := congrArg Fin.val h; dsimp [prev, nxt] at this; omega)
            have hsub3 : ({p prev, p nxt, w} : Finset (Fin m)) ⊆ Finset.univ.filter (H.Adj (p t)) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases hz with rfl | rfl | rfl
              · exact hadj_prev
              · exact hadj_nxt
              · exact hadj
            have hc3 : ({p prev, p nxt, w} : Finset (Fin m)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hpn_ne, hwnp prev]),
                Finset.card_pair (hwnp nxt)]
            have hle3 := Finset.card_le_card hsub3
            have hd2 := hdeg2 (p t)
            omega
      let g : Fin (k' + 1) → { x : Fin m // x ∈ S } := fun i =>
        if hi : i.1 < ℓ + 1 then ⟨p ⟨i.1, hi⟩, hpS _⟩
        else
          let r_idx : Fin R.card := ⟨i.1 - (ℓ + 1), by have := i.2; omega⟩
          ⟨(eR r_idx).1, (Finset.mem_sdiff.mp (eR r_idx).2).1⟩
      have hg_inj : Function.Injective g := by
        intro i₁ i₂ heq
        have hval := congrArg Subtype.val heq
        dsimp only [g] at hval
        split_ifs at hval with h1 h2 h2
        · exact Fin.ext (Fin.mk.inj (p.injective hval))
        · exfalso
          have hval' : p ⟨i₁.1, h1⟩ = (eR ⟨i₂.1 - (ℓ + 1), by have := i₂.2; omega⟩).1 := hval
          have hmemP : p ⟨i₁.1, h1⟩ ∈ P := Finset.mem_map_of_mem p (Finset.mem_univ _)
          rw [hval'] at hmemP
          exact (Finset.mem_sdiff.mp (eR _).2).2 hmemP
        · exfalso
          have hval' : (eR ⟨i₁.1 - (ℓ + 1), by have := i₁.2; omega⟩).1 = p ⟨i₂.1, h2⟩ := hval
          have hmemP : p ⟨i₂.1, h2⟩ ∈ P := Finset.mem_map_of_mem p (Finset.mem_univ _)
          rw [← hval'] at hmemP
          exact (Finset.mem_sdiff.mp (eR _).2).2 hmemP
        · have hr_eq := Fin.mk.inj (eR.injective (Subtype.ext hval))
          exact Fin.ext (by omega)
      have hcard_sub : Fintype.card (Fin (k' + 1)) = Fintype.card { x : Fin m // x ∈ S } := by
        rw [Fintype.card_fin, Fintype.card_coe, hcard]
      let eS : Fin (k' + 1) ≃ { x : Fin m // x ∈ S } :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_sub⟩)
      refine ⟨eS, fun i j hadj => ?_⟩
      change H.Adj (g i).1 (g j).1 at hadj
      dsimp only [g] at hadj
      split_ifs at hadj with hi hj hj
      · exact hno_chord ⟨i.1, hi⟩ ⟨j.1, hj⟩ hadj
      · exact absurd hadj (hno_cross ⟨i.1, hi⟩ _ (eR _).2)
      · exact absurd hadj.symm (hno_cross ⟨j.1, hj⟩ _ (eR _).2)
      · have hR_adj := heR ⟨i.1 - (ℓ + 1), by have := i.2; omega⟩
          ⟨j.1 - (ℓ + 1), by have := j.2; omega⟩ hadj
        dsimp only at hR_adj
        omega

lemma acyclic_max_deg_two_sub_pathGraph {m : ℕ} (H : SimpleGraph (Fin m))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin m),
      ¬ (∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hdeg2 : ∀ v : Fin m, (by classical exact (Finset.univ.filter (H.Adj v)).card) ≤ 2) :
    ∃ σ : Fin m ≃ Fin m, ∀ u v : Fin m, H.Adj u v → (pathGraph m).Adj (σ u) (σ v) := by
  classical
  obtain ⟨e, he⟩ := linear_forest_order_on_finset H hacyc hdeg2 Finset.univ
  let e_fin : Fin (Finset.univ : Finset (Fin m)).card ≃ Fin m :=
    finCongr (Finset.card_fin m)
  let e_univ : { x : Fin m // x ∈ (Finset.univ : Finset (Fin m)) } ≃ Fin m :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  let τ : Fin m ≃ Fin m := e_fin.symm.trans (e.trans e_univ)
  refine ⟨τ.symm, fun u v hadj => ?_⟩
  rw [pathGraph_adj]
  have hu : e (e_fin.symm (τ.symm u)) = ⟨u, Finset.mem_univ u⟩ := by
    have := τ.apply_symm_apply u
    simpa [τ, e_univ] using Subtype.ext this
  have hv : e (e_fin.symm (τ.symm v)) = ⟨v, Finset.mem_univ v⟩ := by
    have := τ.apply_symm_apply v
    simpa [τ, e_univ] using Subtype.ext this
  have h1 := he (e_fin.symm (τ.symm u)) (e_fin.symm (τ.symm v)) (by rw [hu, hv]; exact hadj)
  simp only [e_fin, finCongr_symm, finCongr_apply, Fin.val_cast] at h1
  exact h1

lemma q_compl_le_two_of_linear_forest {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hdeg2 : ∀ v : Fin n, (by classical exact (Finset.univ.filter (G.Adj v)).card) ≤ 2) :
    q Gᶜ ≤ 2 := by
  obtain ⟨σ, hsub⟩ := acyclic_max_deg_two_sub_pathGraph G hacyc hdeg2
  obtain ⟨M, hM_mem, hM_card, hM_SSP⟩ := exists_ssp_orth_Pnc hn
  have hle : (pathGraph n)ᶜ ≤ Gᶜ.comap σ.symm := by
    intro x y hxy
    rw [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
    rw [SimpleGraph.compl_adj] at hxy
    refine ⟨σ.symm.injective.ne hxy.1, fun hadj => hxy.2 ?_⟩
    simpa [σ.apply_symm_apply] using hsub (σ.symm x) (σ.symm y) hadj
  obtain ⟨B, hB_mem, hB_cp, _, _⟩ := exists_ssp_supergraph hle M hM_mem hM_SSP
  have hiso : Gᶜ ≃g Gᶜ.comap σ.symm :=
    { toEquiv := σ, map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj] }
  rw [q_iso hiso]
  exact (q_le _ B hB_mem).trans (by rw [hB_cp]; exact hM_card)

lemma q_compl_le_three_of_del_linear_forest {m : ℕ} (hm : 6 ≤ m) (G : SimpleGraph (Fin (m + 1)))
    (v : Fin (m + 1))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
      (∀ i, f i ∈ (Finset.univ : Finset (Fin (m + 1))).erase v) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hdeg2 : ∀ w ∈ (Finset.univ : Finset (Fin (m + 1))).erase v,
      (by classical exact (((Finset.univ : Finset (Fin (m + 1))).erase v).filter (G.Adj w)).card) ≤ 2) :
    q Gᶜ ≤ 3 := by
  classical
  let H : SimpleGraph (Fin m) := G.comap v.succAbove
  have hH_acyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin m),
      ¬ (∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
    intro k f hf
    let g : Fin (k + 3) ↪ Fin (m + 1) :=
      ⟨fun i => v.succAbove (f i), fun i j hij => f.injective (Fin.succAbove_right_injective hij)⟩
    exact hacyc k g (fun i => Finset.mem_erase.mpr ⟨Fin.succAbove_ne v _, Finset.mem_univ _⟩) hf
  have hH_deg2 : ∀ u : Fin m, (Finset.univ.filter (H.Adj u)).card ≤ 2 := by
    intro u
    have hu_mem : v.succAbove u ∈ (Finset.univ : Finset (Fin (m + 1))).erase v :=
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne v u, Finset.mem_univ _⟩
    have hbij : (Finset.univ.filter (H.Adj u)).card ≤
        (((Finset.univ : Finset (Fin (m + 1))).erase v).filter (G.Adj (v.succAbove u))).card := by
      have hinj : Function.Injective (v.succAbove) := Fin.succAbove_right_injective
      calc (Finset.univ.filter (H.Adj u)).card
          = ((Finset.univ.filter (H.Adj u)).image v.succAbove).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne v y, Finset.mem_univ _⟩,
                (Finset.mem_filter.mp hy).2⟩
    exact hbij.trans (hdeg2 _ hu_mem)
  obtain ⟨σ, hsub⟩ := acyclic_max_deg_two_sub_pathGraph H hH_acyc hH_deg2
  obtain ⟨M, hM_mem, hM_card, hM_SSP⟩ := exists_ssp_orth_Pnc hm
  let emb : Fin m ↪ Fin (m + 1) :=
    ⟨fun i => v.succAbove (σ.symm i),
      fun i j hij => σ.symm.injective (Fin.succAbove_right_injective hij)⟩
  have hemb : ∀ a b : Fin m, (pathGraph m)ᶜ.Adj a b → Gᶜ.Adj (emb a) (emb b) := by
    intro a b hab
    rw [SimpleGraph.compl_adj] at hab ⊢
    refine ⟨emb.injective.ne hab.1, fun hG => hab.2 ?_⟩
    simpa [σ.apply_symm_apply] using hsub (σ.symm a) (σ.symm b) hG
  exact (q_le_of_subgraph_ssp_pad emb hemb M hM_mem hM_SSP).trans (by omega)

/- ============================================================================
   SECTION 4: Forest Partition & Block-Nullity Cutset Bounds
   ============================================================================ -/

lemma forest_partition_of_acyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    ∃ (r : ℕ) (C : Fin r → Finset (Fin n)),
      S.card ≤ ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card + r ∧
      (∀ i : Fin r, (C i).Nonempty) ∧
      (∀ i : Fin r, C i ⊆ S) ∧
      (∀ x ∈ S, ∃ i : Fin r, x ∈ C i) ∧
      (∀ i j : Fin r, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i j : Fin r, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases m with _ | m'
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0
      exact ⟨0, Fin.elim0, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ hx => False.elim (Finset.notMem_empty _ hx),
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hdeg⟩ := exists_deg_le_one_of_no_cycle G S hne hacyc
      set S' : Finset (Fin n) := S.erase v
      have hcard' : S'.card = m' := by rw [Finset.card_erase_of_mem hvS, hcard]; omega
      have hacyc' : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
          (∀ i, f i ∈ S') →
          ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
        fun k f hf => hacyc k f (fun i => Finset.mem_of_mem_erase (hf i))
      obtain ⟨r', C', hcnt', hne', hsub', hcov', hdisj', hcross'⟩ :=
        ih m' (Nat.lt_succ_self m') S' hacyc' hcard'
      have he := edge_erase_eq G S hvS
      change ((S ×ˢ S).filter _).card = ((S' ×ˢ S').filter _).card + (S.filter (G.Adj v)).card at he
      by_cases hd0 : (S.filter (G.Adj v)).card = 0
      · have hno_v : ∀ y ∈ S', ¬ G.Adj v y := by
          intro y hy hadj
          have hmem : y ∈ S.filter (G.Adj v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hadj⟩
          have : 0 < (S.filter (G.Adj v)).card := Finset.card_pos.mpr ⟨y, hmem⟩
          omega
        let C : Fin (r' + 1) → Finset (Fin n) := fun i =>
          if hi : i.1 < r' then C' ⟨i.1, hi⟩ else {v}
        refine ⟨r' + 1, C, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; dsimp only [C]; split_ifs with hi
          · exact hne' ⟨i.1, hi⟩
          · exact Finset.singleton_nonempty v
        · intro i; dsimp only [C]; split_ifs with hi
          · exact (hsub' ⟨i.1, hi⟩).trans (Finset.erase_subset v S)
          · exact Finset.singleton_subset_iff.mpr hvS
        · intro x hx
          by_cases hxv : x = v
          · refine ⟨Fin.last r', ?_⟩
            dsimp only [C, Fin.val_last]
            rw [dif_neg (Nat.lt_irrefl r'), hxv]
            exact Finset.mem_singleton_self v
          · obtain ⟨i₀, hi₀⟩ := hcov' x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
            refine ⟨i₀.castSucc, ?_⟩
            dsimp only [C, Fin.val_castSucc]
            rw [dif_pos i₀.2]
            exact hi₀
        · intro i j hij
          dsimp only [C]
          split_ifs with hi hj hj
          · exact hdisj' ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
          · rw [Finset.disjoint_singleton_right]
            intro hv_in
            exact (Finset.mem_erase.mp (hsub' ⟨i.1, hi⟩ hv_in)).1 rfl
          · rw [Finset.disjoint_singleton_left]
            intro hv_in
            exact (Finset.mem_erase.mp (hsub' ⟨j.1, hj⟩ hv_in)).1 rfl
          · exfalso
            apply hij
            have := i.2; have := j.2
            exact Fin.ext (by omega)
        · intro i j hij x hx y hy
          dsimp only [C] at hx hy
          split_ifs at hx hy with hi hj hj
          · exact hcross' ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) x hx y hy
          · rw [Finset.mem_singleton] at hy
            subst hy
            intro hadj
            exact hno_v x (hsub' ⟨i.1, hi⟩ hx) hadj.symm
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact hno_v y (hsub' ⟨j.1, hj⟩ hy)
          · exfalso
            apply hij
            have := i.2; have := j.2
            exact Fin.ext (by omega)
      · have hd1 : (S.filter (G.Adj v)).card = 1 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hd1
        have hu_mem : u ∈ S.filter (G.Adj v) := by rw [hu_eq]; exact Finset.mem_singleton_self u
        obtain ⟨huS, hv_adj_u⟩ := Finset.mem_filter.mp hu_mem
        have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv_adj_u).symm, huS⟩
        obtain ⟨i₀, hi₀⟩ := hcov' u huS'
        let C : Fin r' → Finset (Fin n) := fun i => if i = i₀ then insert v (C' i₀) else C' i
        refine ⟨r', C, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; dsimp only [C]; split_ifs with h
          · exact Finset.insert_nonempty v (C' i₀)
          · exact hne' i
        · intro i; dsimp only [C]; split_ifs with h
          · exact Finset.insert_subset_iff.mpr ⟨hvS, (hsub' i₀).trans (Finset.erase_subset v S)⟩
          · exact (hsub' i).trans (Finset.erase_subset v S)
        · intro x hx
          by_cases hxv : x = v
          · refine ⟨i₀, ?_⟩
            dsimp only [C]; rw [if_pos rfl, hxv]; exact Finset.mem_insert_self v _
          · obtain ⟨i, hi⟩ := hcov' x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
            refine ⟨i, ?_⟩
            dsimp only [C]; split_ifs with h
            · subst h; exact Finset.mem_insert_of_mem hi
            · exact hi
        · intro i j hij
          dsimp only [C]
          split_ifs with hi hj hj
          · exact absurd (hi.trans hj.symm) hij
          · subst i
            rw [Finset.disjoint_insert_left]
            refine ⟨fun hv_in => (Finset.mem_erase.mp (hsub' j hv_in)).1 rfl, hdisj' i₀ j hij⟩
          · subst j
            rw [Finset.disjoint_insert_right]
            refine ⟨fun hv_in => (Finset.mem_erase.mp (hsub' i hv_in)).1 rfl, hdisj' i i₀ hij⟩
          · exact hdisj' i j hij
        · intro i j hij x hx y hy
          dsimp only [C] at hx hy
          split_ifs at hx hy with hi hj hj
          · exact absurd (hi.trans hj.symm) hij
          · subst i
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · intro hadj
              have hy_filt : y ∈ S.filter (G.Adj x) :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hsub' j hy), hadj⟩
              rw [hu_eq, Finset.mem_singleton] at hy_filt
              subst hy_filt
              exact Finset.disjoint_left.mp (hdisj' i₀ j hij) hi₀ hy
            · exact hcross' i₀ j hij x hx' y hy
          · subst j
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · intro hadj
              have hx_filt : x ∈ S.filter (G.Adj y) :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hsub' i hx), hadj.symm⟩
              rw [hu_eq, Finset.mem_singleton] at hx_filt
              subst hx_filt
              exact Finset.disjoint_left.mp (hdisj' i i₀ hij) hx hi₀
            · exact hcross' i i₀ hij x hx y hy'
          · exact hcross' i j hij x hx y hy

lemma q_le_of_block_null_vectors {n k : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (hk : D.card + 1 ≤ k)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB_symm : B.IsSymm)
    (hB_off : ∀ x y : Fin n, x ∉ D → y ∉ D → x ≠ y → (B x y ≠ 0 ↔ G.Adj x y))
    (u : Fin k → (Fin n → ℝ)) (hu_li : LinearIndependent ℝ u)
    (hu_supp : ∀ (t : Fin k) (x : Fin n), x ∈ D → u t x = 0)
    (hu_ker : ∀ (t : Fin k) (x : Fin n), x ∉ D → (B *ᵥ u t) x = 0) :
    q G ≤ 1 + (n - (k - D.card)) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun x y =>
    if x ∈ D ∨ y ∈ D then (if G.Adj x y then 1 else 0) else B x y
  have hA_symm : A.IsSymm := by
    ext x y
    simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : x ∈ D ∨ y ∈ D
    · have h' : y ∈ D ∨ x ∈ D := h.symm
      rw [if_pos h', if_pos h, G.adj_comm]
    · have h' : ¬ (y ∈ D ∨ x ∈ D) := fun hyx => h hyx.symm
      rw [if_neg h', if_neg h, hB_symm.apply x y]
  have hA_mem : A ∈ S G := by
    refine ⟨hA_symm, fun x y hxy => ?_⟩
    simp only [A, Matrix.of_apply]
    split_ifs with h hadj
    · simp [hadj]
    · simp [hadj]
    · exact hB_off x y (fun hx => h (Or.inl hx)) (fun hy => h (Or.inr hy)) hxy
  have hAu : ∀ (t : Fin k) (x : Fin n), x ∉ D → (A *ᵥ u t) x = 0 := by
    intro t x hxD
    have hrow : (A *ᵥ u t) x = (B *ᵥ u t) x := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyD : y ∈ D
      · rw [hu_supp t y hyD, mul_zero, mul_zero]
      · have hn : ¬ (x ∈ D ∨ y ∈ D) := by tauto
        simp only [A, Matrix.of_apply, if_neg hn]
    rw [hrow]
    exact hu_ker t x hxD
  have hH := isHermitian_of_isSymm hA_symm
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := hH.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff.mp hU_mem)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : A = U * diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtA : Uᵀ * A = diagonal hH.eigenvalues * Uᵀ := by
    calc Uᵀ * A = Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ) := congrArg (Uᵀ * ·) hspec
      _ = (Uᵀ * U) * diagonal hH.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal hH.eigenvalues * Uᵀ := by rw [hUtU, Matrix.one_mul]
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun j => hH.eigenvalues j = 0)
  let zOf : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun α => ∑ t : Fin k, α t • u t
      map_add' := fun α β => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α => by simp [mul_smul, Finset.smul_sum] }
  let F₁ : (Fin k → ℝ) →ₗ[ℝ] ({x : Fin n // x ∈ D} → ℝ) :=
    { toFun := fun α d => (A *ᵥ zOf α) d.1
      map_add' := fun α β => by ext d; simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c α => by ext d; simp [map_smul, Matrix.mulVec_smul] }
  let F₂ : (Fin k → ℝ) →ₗ[ℝ] ({j : Fin n // j ∈ S₀} → ℝ) :=
    { toFun := fun α j => (Uᵀ *ᵥ zOf α) j.1
      map_add' := fun α β => by ext j; simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c α => by ext j; simp [map_smul, Matrix.mulVec_smul] }
  let F := LinearMap.prod F₁ F₂
  have hF_inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hα
    obtain ⟨hF1, hF2⟩ := hα
    have hAz_zero : A *ᵥ zOf α = 0 := by
      ext x
      by_cases hxD : x ∈ D
      · exact congrFun hF1 ⟨x, hxD⟩
      · change (A *ᵥ ∑ t : Fin k, α t • u t) x = 0
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, hAu t x hxD, smul_zero]
    have hUtz_zero : Uᵀ *ᵥ zOf α = 0 := by
      ext j
      by_cases hj0 : j ∈ S₀
      · exact congrFun hF2 ⟨j, hj0⟩
      · have hnev : hH.eigenvalues j ≠ 0 := by
          simpa [S₀] using hj0
        have h1 : ((Uᵀ * A) *ᵥ zOf α) j = 0 := by
          rw [← Matrix.mulVec_mulVec, hAz_zero, Matrix.mulVec_zero, Pi.zero_apply]
        rw [hUtA, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h1
        exact (mul_eq_zero.mp h1).resolve_left hnev
    have hz_zero : zOf α = 0 := by
      calc zOf α = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ zOf α := (Matrix.one_mulVec _).symm
        _ = (U * Uᵀ) *ᵥ zOf α := by rw [hUUt]
        _ = U *ᵥ (Uᵀ *ᵥ zOf α) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hUtz_zero, Matrix.mulVec_zero]
    exact funext (Fintype.linearIndependent_iff.mp hu_li α hz_zero)
  have hrank := LinearMap.finrank_le_finrank_of_injective hF_inj
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrank
  let S_nz : Finset (Fin n) := Finset.univ.filter (fun j => ¬ hH.eigenvalues j = 0)
  have hpart := card_filter_add_card_filter_not_eq (Finset.univ : Finset (Fin n))
    (fun j => hH.eigenvalues j = 0)
  rw [Finset.card_fin] at hpart
  have hsub_roots : A.charpoly.roots.toFinset ⊆ insert (0 : ℝ) (S_nz.image hH.eigenvalues) := by
    intro r hr
    rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues] at hr
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hr
    obtain ⟨j, rfl⟩ := hr
    by_cases hj : hH.eigenvalues j = 0
    · rw [hj]; exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  have hcard_roots : A.charpoly.roots.toFinset.card ≤ 1 + S_nz.card := by
    calc A.charpoly.roots.toFinset.card
        ≤ (insert (0 : ℝ) (S_nz.image hH.eigenvalues)).card := Finset.card_le_card hsub_roots
      _ ≤ (S_nz.image hH.eigenvalues).card + 1 := Finset.card_insert_le _ _
      _ ≤ S_nz.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + S_nz.card := Nat.add_comm _ _
  have hqA := q_le G A hA_mem
  change S₀.card + S_nz.card = n at hpart
  omega

lemma exists_block_laplacian_null {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hne : S.Nonempty) :
    ∃ (B₀ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      B₀.IsSymm ∧
      (∀ x y, (x ∉ S ∨ y ∉ S) → B₀ x y = 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (B₀ x y ≠ 0 ↔ G.Adj x y)) ∧
      (∀ x, x ∉ S → v x = 0) ∧
      (∃ x ∈ S, v x ≠ 0) ∧
      (∀ x ∈ S, (B₀ *ᵥ v) x = 0) := by
  classical
  let B₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun x y =>
    if x ∈ S ∧ y ∈ S then
      if x = y then -((S.filter (G.Adj x)).card : ℝ)
      else if G.Adj x y then 1 else 0
    else 0
  let v : Fin n → ℝ := fun x => if x ∈ S then 1 else 0
  refine ⟨B₀, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y
    simp only [B₀, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : x ∈ S ∧ y ∈ S
    · have h' : y ∈ S ∧ x ∈ S := ⟨h.2, h.1⟩
      rw [if_pos h', if_pos h]
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : y ≠ x := Ne.symm hxy
        rw [if_neg hyx, if_neg hxy, G.adj_comm]
    · have h' : ¬ (y ∈ S ∧ x ∈ S) := fun hyx => h ⟨hyx.2, hyx.1⟩
      rw [if_neg h', if_neg h]
  · intro x y hout
    have hn : ¬ (x ∈ S ∧ y ∈ S) := by tauto
    simp only [B₀, Matrix.of_apply, if_neg hn]
  · intro x hx y hy hxy
    simp only [B₀, Matrix.of_apply, if_pos (⟨hx, hy⟩ : x ∈ S ∧ y ∈ S), if_neg hxy]
    split_ifs with hadj <;> simp [hadj]
  · intro x hx; exact if_neg hx
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, hx₀, by simp [v, hx₀]⟩
  · intro x hx
    simp only [Matrix.mulVec, dotProduct]
    have hsum_S : ∑ y : Fin n, B₀ x y * v y = ∑ y ∈ S, B₀ x y := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp [v, hy]
      · intro y _ hyS
        simp [v, hyS]
    rw [hsum_S, ← Finset.add_sum_erase _ _ hx]
    have hdiag : B₀ x x = -((S.filter (G.Adj x)).card : ℝ) := by
      simp [B₀, hx]
    have hoff : ∑ y ∈ S.erase x, B₀ x y = ((S.filter (G.Adj x)).card : ℝ) := by
      have hcongr : ∑ y ∈ S.erase x, B₀ x y =
          ∑ y ∈ S.erase x, (if G.Adj x y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
        simp [B₀, hx, hyS, hyx.symm]
      rw [hcongr, Finset.sum_boole]
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hyS⟩, hadj⟩ => ⟨hyS, hadj⟩,
        fun ⟨hyS, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hyS⟩, hadj⟩⟩
    rw [hdiag, hoff, neg_add_cancel]

lemma q_le_of_acyclic_cutset {n r : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (hr : D.card + 1 ≤ r)
    (C : Fin r → Finset (Fin n))
    (hC_ne : ∀ i : Fin r, (C i).Nonempty)
    (hC_sub : ∀ i : Fin r, Disjoint (C i) D)
    (hC_cov : ∀ x : Fin n, x ∉ D → ∃ i : Fin r, x ∈ C i)
    (hC_disj : ∀ i j : Fin r, i ≠ j → Disjoint (C i) (C j))
    (hC_cross : ∀ i j : Fin r, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y) :
    q G ≤ 1 + (n - (r - D.card)) := by
  classical
  have hex := fun i : Fin r => exists_block_laplacian_null G (C i) (hC_ne i)
  choose B_blk u hB_symm hB_supp hB_off hu_supp hu_nz hu_ker using hex
  let B : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin r, B_blk i
  have hB_isSymm : B.IsSymm := by
    ext x y
    simp only [B, Matrix.transpose_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => (hB_symm i).apply x y
  have hB_off_D : ∀ x y : Fin n, x ∉ D → y ∉ D → x ≠ y → (B x y ≠ 0 ↔ G.Adj x y) := by
    intro x y hxD hyD hxy
    obtain ⟨i, hxi⟩ := hC_cov x hxD
    obtain ⟨j, hyj⟩ := hC_cov y hyD
    by_cases hij : i = j
    · subst hij
      have hBxy : B x y = B_blk i x y := by
        simp only [B, Matrix.sum_apply]
        rw [Finset.sum_eq_single i]
        · intro t _ hti
          exact hB_supp t x y (Or.inl (Finset.disjoint_left.mp (hC_disj i t hti.symm) hxi))
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hBxy]
      exact hB_off i x hxi y hyj hxy
    · have hBxy0 : B x y = 0 := by
        simp only [B, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hti : t = i
        · subst t
          exact hB_supp i x y (Or.inr (Finset.disjoint_right.mp (hC_disj i j hij) hyj))
        · exact hB_supp t x y (Or.inl (Finset.disjoint_left.mp (hC_disj i t (Ne.symm hti)) hxi))
      rw [hBxy0]
      simp [hC_cross i j hij x hxi y hyj]
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro α hα t
    obtain ⟨x₀, hx₀, hnz⟩ := hu_nz t
    have hx := congrFun hα x₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [Finset.sum_eq_single t] at hx
    · exact (mul_eq_zero.mp hx).resolve_right hnz
    · intro s _ hst
      rw [hu_supp s x₀ (Finset.disjoint_left.mp (hC_disj t s hst.symm) hx₀), mul_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hu_supp_D : ∀ (t : Fin r) (x : Fin n), x ∈ D → u t x = 0 := fun t x hxD =>
    hu_supp t x (Finset.disjoint_right.mp (hC_sub t) hxD)
  have hu_ker_B : ∀ (t : Fin r) (x : Fin n), x ∉ D → (B *ᵥ u t) x = 0 := by
    intro t x hxD
    obtain ⟨i, hxi⟩ := hC_cov x hxD
    by_cases hit : i = t
    · subst hit
      have heq : (B *ᵥ u i) x = (B_blk i *ᵥ u i) x := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ C i
        · congr 1
          rw [Finset.sum_eq_single i]
          · intro s _ hsi
            exact hB_supp s x y (Or.inl (Finset.disjoint_left.mp (hC_disj i s hsi.symm) hxi))
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [hu_supp i y hy, mul_zero, mul_zero]
      rw [heq]
      exact hu_ker i x hxi
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ C t
      · have hBxy0 : B x y = 0 := by
          simp only [B, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hsi : s = i
          · subst s
            exact hB_supp i x y (Or.inr (Finset.disjoint_right.mp (hC_disj i t hit) hy))
          · exact hB_supp s x y (Or.inl (Finset.disjoint_left.mp (hC_disj i s (Ne.symm hsi)) hxi))
        rw [hBxy0, zero_mul]
      · rw [hu_supp t y hy, mul_zero]
  exact q_le_of_block_null_vectors G D hr B hB_isSymm hB_off_D u hu_li hu_supp_D hu_ker_B

lemma exists_unicyclic_block_two_null {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C₀ : Finset (Fin n)) {a₀ b₀ c₀ : Fin n}
    (hc₀_not : c₀ ∉ C₀) (ha₀ : a₀ ∈ C₀) (hb₀ : b₀ ∈ C₀)
    (hab : G.Adj a₀ b₀) (hbc : G.Adj b₀ c₀) (hca : G.Adj c₀ a₀)
    (hc₀_nbr : ∀ x ∈ insert c₀ C₀, G.Adj c₀ x → x = a₀ ∨ x = b₀)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ C₀) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    let U := insert c₀ C₀
    ∃ (M₀ : Matrix (Fin n) (Fin n) ℝ) (v₀ v₁ : Fin n → ℝ),
      M₀.IsSymm ∧
      (∀ x y, (x ∉ U ∨ y ∉ U) → M₀ x y = 0) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → (M₀ x y ≠ 0 ↔ G.Adj x y)) ∧
      (∀ x, x ∉ U → v₀ x = 0) ∧
      (∀ x, x ∉ U → v₁ x = 0) ∧
      (∀ c d : ℝ, c • v₀ + d • v₁ = 0 → c = 0 ∧ d = 0) ∧
      (∀ x ∈ U, (M₀ *ᵥ v₀) x = 0) ∧
      (∀ x ∈ U, (M₀ *ᵥ v₁) x = 0) := by
  classical
  set U : Finset (Fin n) := insert c₀ C₀
  let T : Finset (Fin n) := {a₀, b₀, c₀}
  have hT_sub : T ⊆ U := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem ha₀
    · exact Finset.mem_insert_of_mem hb₀
    · exact Finset.mem_insert_self x C₀
  let E₀ : Finset (Fin n × Fin n) := (C₀ ×ˢ C₀).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hE₀_ub : E₀.card ≤ C₀.card - 1 :=
    edges_le_pred_of_no_cycle G C₀ ⟨a₀, ha₀⟩ hacyc
  have hab_ne : a₀ ≠ b₀ := G.ne_of_adj hab
  let e_ab : Fin n × Fin n := if a₀ < b₀ then (a₀, b₀) else (b₀, a₀)
  have he_ab_mem : e_ab ∈ E₀ := by
    dsimp only [E₀, e_ab]
    rcases lt_trichotomy a₀ b₀ with hlt | rfl | hgt
    · simp [hlt, ha₀, hb₀, hab]
    · exact absurd rfl hab_ne
    · have hn : ¬ a₀ < b₀ := not_lt.mpr (le_of_lt hgt)
      simp [hn, hgt, ha₀, hb₀, hab.symm]
  let F₀ : Finset (Fin n × Fin n) := E₀.erase e_ab
  have hC₀_card2 : 2 ≤ C₀.card := Finset.one_lt_card.mpr ⟨a₀, ha₀, b₀, hb₀, hab_ne⟩
  have hU_card : U.card = C₀.card + 1 := Finset.card_insert_of_notMem hc₀_not
  have hF₀_card : (1 + F₀.card) + 2 ≤ U.card := by
    have := Finset.card_erase_of_mem he_ab_mem
    change F₀.card = E₀.card - 1 at this
    have : 1 ≤ E₀.card := Finset.card_pos.mpr ⟨e_ab, he_ab_mem⟩
    omega
  let vT : Fin n → ℝ := fun x => if x ∈ T then 1 else 0
  let vE : (Fin n × Fin n) → (Fin n → ℝ) := fun p x => if x = p.1 ∨ x = p.2 then 1 else 0
  have hvT_supp : ∀ x, x ∉ U → vT x = 0 := fun x hxU =>
    if_neg (fun hxT => hxU (hT_sub hxT))
  have hvE_supp : ∀ p ∈ F₀, ∀ x, x ∉ U → vE p x = 0 := by
    intro p hp x hxU
    have hpE : p ∈ E₀ := Finset.mem_of_mem_erase hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpE).1
    have hp1U : p.1 ∈ U := Finset.mem_insert_of_mem hp1
    have hp2U : p.2 ∈ U := Finset.mem_insert_of_mem hp2
    exact if_neg (by rintro (rfl | rfl); exact hxU hp1U; exact hxU hp2U)
  let M₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun x y =>
    vT x * vT y + ∑ p ∈ F₀, vE p x * vE p y
  have hM₀_symm : M₀.IsSymm := by
    ext x y
    simp only [M₀, Matrix.transpose_apply, Matrix.of_apply, mul_comm (vT y)]
    congr 1
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hM₀_supp : ∀ x y, (x ∉ U ∨ y ∉ U) → M₀ x y = 0 := by
    intro x y hout
    simp only [M₀, Matrix.of_apply]
    rcases hout with hx | hy
    · rw [hvT_supp x hx, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun p hp => by rw [hvE_supp p hp x hx, zero_mul]
    · rw [hvT_supp y hy, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun p hp => by rw [hvE_supp p hp y hy, mul_zero]
  have hvT_nonneg : ∀ x y, 0 ≤ vT x * vT y := by
    intro x y; dsimp only [vT]; split_ifs <;> norm_num
  have hvE_nonneg : ∀ p x y, 0 ≤ vE p x * vE p y := by
    intro p x y; dsimp only [vE]; split_ifs <;> norm_num
  have hM₀_off : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (M₀ x y ≠ 0 ↔ G.Adj x y) := by
    intro x hxU y hyU hxy
    simp only [M₀, Matrix.of_apply]
    constructor
    · intro hnz
      by_cases hTxy : vT x * vT y ≠ 0
      · have hxT : x ∈ T := by by_contra h; exact hTxy (by simp [vT, h])
        have hyT : y ∈ T := by by_contra h; exact hTxy (by simp [vT, h])
        exact adj_of_both_mem_tri G hab hbc hca hxT hyT hxy
      · push Not at hTxy
        rw [hTxy, zero_add] at hnz
        obtain ⟨p, hpF, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        obtain ⟨_, hlt, hp_adj⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hpF)
        have hx_in : x = p.1 ∨ x = p.2 := by by_contra h; exact hp_nz (by simp [vE, h])
        have hy_in : y = p.1 ∨ y = p.2 := by by_contra h; exact hp_nz (by simp [vE, h])
        rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
        · exact absurd rfl hxy
        · exact hp_adj
        · exact hp_adj.symm
        · exact absurd rfl hxy
    · intro hadj
      by_cases hbothT : x ∈ T ∧ y ∈ T
      · have h1 : vT x * vT y = 1 := by simp [vT, hbothT.1, hbothT.2]
        have hsum_nn : 0 ≤ ∑ p ∈ F₀, vE p x * vE p y :=
          Finset.sum_nonneg fun p _ => hvE_nonneg p x y
        linarith
      · have hxc : x ≠ c₀ := by
          rintro rfl
          rcases hc₀_nbr y hyU hadj with rfl | rfl <;>
            exact hbothT ⟨by simp [T], by simp [T]⟩
        have hyc : y ≠ c₀ := by
          rintro rfl
          rcases hc₀_nbr x hxU hadj.symm with rfl | rfl <;>
            exact hbothT ⟨by simp [T], by simp [T]⟩
        have hxC₀ : x ∈ C₀ := (Finset.mem_insert.mp hxU).resolve_left hxc
        have hyC₀ : y ∈ C₀ := (Finset.mem_insert.mp hyU).resolve_left hyc
        let p₀ : Fin n × Fin n := if x < y then (x, y) else (y, x)
        have hp₀_E : p₀ ∈ E₀ := by
          dsimp only [E₀, p₀]
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · simp [hlt, hxC₀, hyC₀, hadj]
          · exact absurd rfl hxy
          · have hn : ¬ x < y := not_lt.mpr (le_of_lt hgt)
            simp [hn, hgt, hxC₀, hyC₀, hadj.symm]
        have hp₀_ne : p₀ ≠ e_ab := by
          intro heq
          apply hbothT
          dsimp only [p₀, e_ab] at heq
          split_ifs at heq <;>
            { obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [T] }
        have hp₀_F : p₀ ∈ F₀ := Finset.mem_erase.mpr ⟨hp₀_ne, hp₀_E⟩
        have hp₀_val : vE p₀ x * vE p₀ y = 1 := by
          dsimp only [vE, p₀]
          split_ifs <;> simp_all
        have hle_sum : 1 ≤ ∑ p ∈ F₀, vE p x * vE p y := by
          rw [← hp₀_val]
          exact Finset.single_le_sum (f := fun p => vE p x * vE p y)
            (fun p _ => hvE_nonneg p x y) hp₀_F
        have hT_nn := hvT_nonneg x y
        linarith
  let L₁ : ({x : Fin n // x ∈ U} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ x : {x : Fin n // x ∈ U}, vT x.1 * w x
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_left_comm, Finset.mul_sum] }
  let L₂ : ({x : Fin n // x ∈ U} → ℝ) →ₗ[ℝ] ({p : Fin n × Fin n // p ∈ F₀} → ℝ) :=
    { toFun := fun w q => ∑ x : {x : Fin n // x ∈ U}, vE q.1 x.1 * w x
      map_add' := fun w₁ w₂ => by ext q; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by ext q; simp [mul_left_comm, Finset.mul_sum] }
  let L := LinearMap.prod L₁ L₂
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ ({x : Fin n // x ∈ U} → ℝ) = U.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hcod : Module.finrank ℝ (LinearMap.range L) ≤ 1 + F₀.card := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (ℝ × ({p : Fin n × Fin n // p ∈ F₀} → ℝ)) :=
              Submodule.finrank_le (LinearMap.range L)
        _ = 1 + F₀.card := by
              rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_coe]
    omega
  let b := Module.finBasis ℝ (LinearMap.ker L)
  let i0 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have := Fin.mk.inj h; omega
  let w₀ := b i0
  let w₁ := b i1
  let extU : ({x : Fin n // x ∈ U} → ℝ) → (Fin n → ℝ) :=
    fun w x => if hx : x ∈ U then w ⟨x, hx⟩ else 0
  have hker_to_M₀ : ∀ w : LinearMap.ker L, ∀ x ∈ U, (M₀ *ᵥ extU w.1) x = 0 := by
    intro w x _
    have hw := w.2
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hsumU : ∀ g : Fin n → ℝ,
        ∑ y : Fin n, g y * extU w.1 y = ∑ y : {y : Fin n // y ∈ U}, g y.1 * w.1 y := by
      intro g
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      · rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [extU, y.2]
      · intro y _ hyU
        simp [extU, hyU]
    have hMmv : (M₀ *ᵥ extU w.1) x =
        vT x * (∑ y : Fin n, vT y * extU w.1 y) +
        ∑ p ∈ F₀, vE p x * (∑ y : Fin n, vE p y * extU w.1 y) := by
      simp only [Matrix.mulVec, dotProduct, M₀, Matrix.of_apply]
      simp_rw [add_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
    change L₁ w.1 = 0 at hw1
    change L₂ w.1 = 0 at hw2
    rw [hMmv, hsumU vT]
    change vT x * L₁ w.1 + _ = 0
    rw [hw1, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hsumU (vE p)]
    have hp0 : L₂ w.1 ⟨p, hp⟩ = 0 := congrFun hw2 ⟨p, hp⟩
    change vE p x * L₂ w.1 ⟨p, hp⟩ = 0
    rw [hp0, mul_zero]
  refine ⟨M₀, extU w₀.1, extU w₁.1, hM₀_symm, hM₀_supp, hM₀_off,
    fun x hx => dif_neg hx, fun x hx => dif_neg hx, ?_, hker_to_M₀ w₀, hker_to_M₀ w₁⟩
  intro c d hcd
  have hker_eq : c • w₀ + d • w₁ = 0 := by
    apply Subtype.ext
    ext ⟨x, hx⟩
    have h := congrFun hcd x
    simpa [extU, hx] using h
  have hc0 : c = 0 := by
    have h := congrArg (fun v => b.repr v i0) hker_eq
    simpa [w₀, w₁, map_add, map_smul, map_zero, Finsupp.single_apply, hi01, hi01.symm] using h
  have hd0 : d = 0 := by
    have h := congrArg (fun v => b.repr v i1) hker_eq
    simpa [w₀, w₁, map_add, map_smul, map_zero, Finsupp.single_apply, hi01, hi01.symm] using h
  exact ⟨hc0, hd0⟩

lemma q_le_of_unicyclic_cut_vert {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w a₀ b₀ c₀ : Fin n) (hwc : w ≠ c₀)
    (hab : G.Adj a₀ b₀) (hbc : G.Adj b₀ c₀) (hca : G.Adj c₀ a₀)
    (hc₀_nbr : ∀ x : Fin n, G.Adj c₀ x → x = a₀ ∨ x = b₀)
    (hr : 2 ≤ r)
    (C' : Fin r → Finset (Fin n)) (i₀ : Fin r)
    (ha₀ : a₀ ∈ C' i₀) (hb₀ : b₀ ∈ C' i₀)
    (hC'_ne : ∀ i : Fin r, (C' i).Nonempty)
    (hC'_sub : ∀ i : Fin r, C' i ⊆ ((Finset.univ : Finset (Fin n)).erase c₀).erase w)
    (hC'_cov : ∀ x ∈ ((Finset.univ : Finset (Fin n)).erase c₀).erase w, ∃ i : Fin r, x ∈ C' i)
    (hC'_disj : ∀ i j : Fin r, i ≠ j → Disjoint (C' i) (C' j))
    (hC'_cross : ∀ i j : Fin r, i ≠ j → ∀ x ∈ C' i, ∀ y ∈ C' j, ¬ G.Adj x y)
    (hacyc₀ : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ t, f t ∈ C' i₀) →
      ¬ (∀ t : Fin (k + 3), G.Adj (f t) (f ⟨(t.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    q G ≤ 1 + (n - r) := by
  classical
  have hc₀_not_i₀ : c₀ ∉ C' i₀ := fun h =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC'_sub i₀ h))).1 rfl
  obtain ⟨M₀, v₀, v₁, hM₀_symm, hM₀_supp, hM₀_off, hv₀_supp, hv₁_supp, hv01_li, hv₀_ker, hv₁_ker⟩ :=
    exists_unicyclic_block_two_null G (C' i₀) hc₀_not_i₀ ha₀ hb₀ hab hbc hca
      (fun x _ hadj => hc₀_nbr x hadj) hacyc₀
  let C : Fin r → Finset (Fin n) := fun i => if i = i₀ then insert c₀ (C' i₀) else C' i
  have hC_disj_w : ∀ i : Fin r, Disjoint (C i) {w} := by
    intro i
    rw [Finset.disjoint_singleton_right]
    dsimp only [C]
    split_ifs with h
    · rw [Finset.mem_insert]
      rintro (rfl | hw_in)
      · exact hwc rfl
      · exact (Finset.mem_erase.mp (hC'_sub i₀ hw_in)).1 rfl
    · exact fun hw_in => (Finset.mem_erase.mp (hC'_sub i hw_in)).1 rfl
  have hC_cov : ∀ x : Fin n, x ∉ ({w} : Finset (Fin n)) → ∃ i : Fin r, x ∈ C i := by
    intro x hxw
    rw [Finset.mem_singleton] at hxw
    by_cases hxc : x = c₀
    · refine ⟨i₀, ?_⟩
      dsimp only [C]; rw [if_pos rfl, hxc]; exact Finset.mem_insert_self c₀ _
    · obtain ⟨i, hi⟩ := hC'_cov x (Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x⟩⟩)
      refine ⟨i, ?_⟩
      dsimp only [C]; split_ifs with h
      · subst h; exact Finset.mem_insert_of_mem hi
      · exact hi
  have hC_disj : ∀ i j : Fin r, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    dsimp only [C]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · subst i
      rw [Finset.disjoint_insert_left]
      refine ⟨fun hc_in => ?_, hC'_disj i₀ j hij⟩
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC'_sub j hc_in))).1 rfl
    · subst j
      rw [Finset.disjoint_insert_right]
      refine ⟨fun hc_in => ?_, hC'_disj i i₀ hij⟩
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC'_sub i hc_in))).1 rfl
    · exact hC'_disj i j hij
  have hC_cross : ∀ i j : Fin r, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y := by
    intro i j hij x hx y hy
    dsimp only [C] at hx hy
    split_ifs at hx hy with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · subst i
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · intro hadj
        rcases hc₀_nbr y hadj with rfl | rfl
        · exact Finset.disjoint_left.mp (hC'_disj i₀ j hij) ha₀ hy
        · exact Finset.disjoint_left.mp (hC'_disj i₀ j hij) hb₀ hy
      · exact hC'_cross i₀ j hij x hx' y hy
    · subst j
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · intro hadj
        rcases hc₀_nbr x hadj.symm with rfl | rfl
        · exact Finset.disjoint_left.mp (hC'_disj i i₀ hij) hx ha₀
        · exact Finset.disjoint_left.mp (hC'_disj i i₀ hij) hx hb₀
      · exact hC'_cross i i₀ hij x hx y hy'
    · exact hC'_cross i j hij x hx y hy
  have hex := fun i : Fin r => exists_block_laplacian_null G (C' i) (hC'_ne i)
  choose B_lap u_lap hBl_symm hBl_supp hBl_off hul_supp hul_nz hul_ker using hex
  let B_blk : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i => if i = i₀ then M₀ else B_lap i
  let B : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin r, B_blk i
  have hB_blk_supp : ∀ i x y, (x ∉ C i ∨ y ∉ C i) → B_blk i x y = 0 := by
    intro i x y hout
    dsimp only [B_blk, C] at hout ⊢
    split_ifs with h
    · subst i; rw [if_pos rfl] at hout; exact hM₀_supp x y hout
    · rw [if_neg h] at hout; exact hBl_supp i x y hout
  have hB_blk_off : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → (B_blk i x y ≠ 0 ↔ G.Adj x y) := by
    intro i x hx y hy hxy
    dsimp only [B_blk, C] at hx hy ⊢
    split_ifs with h
    · subst i; rw [if_pos rfl] at hx hy; exact hM₀_off x hx y hy hxy
    · rw [if_neg h] at hx hy; exact hBl_off i x hx y hy hxy
  have hB_symm : B.IsSymm := by
    ext x y
    simp only [B, Matrix.transpose_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [B_blk]
    split_ifs with h
    · exact hM₀_symm.apply x y
    · exact (hBl_symm i).apply x y
  have hB_off_D : ∀ x y : Fin n, x ∉ ({w} : Finset (Fin n)) → y ∉ ({w} : Finset (Fin n)) →
      x ≠ y → (B x y ≠ 0 ↔ G.Adj x y) := by
    intro x y hxD hyD hxy
    obtain ⟨i, hxi⟩ := hC_cov x hxD
    obtain ⟨j, hyj⟩ := hC_cov y hyD
    by_cases hij : i = j
    · subst hij
      have hBxy : B x y = B_blk i x y := by
        simp only [B, Matrix.sum_apply]
        rw [Finset.sum_eq_single i]
        · intro t _ hti
          exact hB_blk_supp t x y (Or.inl (Finset.disjoint_left.mp (hC_disj i t hti.symm) hxi))
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hBxy]
      exact hB_blk_off i x hxi y hyj hxy
    · have hBxy0 : B x y = 0 := by
        simp only [B, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hti : t = i
        · subst t
          exact hB_blk_supp i x y (Or.inr (Finset.disjoint_right.mp (hC_disj i j hij) hyj))
        · exact hB_blk_supp t x y (Or.inl (Finset.disjoint_left.mp (hC_disj i t (Ne.symm hti)) hxi))
      rw [hBxy0]
      simp [hC_cross i j hij x hxi y hyj]
  let u_sum : Fin 1 ⊕ Fin r → (Fin n → ℝ) := fun s =>
    match s with
    | Sum.inl _ => v₁
    | Sum.inr i => if i = i₀ then v₀ else u_lap i
  let u : Fin (1 + r) → (Fin n → ℝ) := u_sum ∘ finSumFinEquiv.symm
  let idxOf : Fin 1 ⊕ Fin r → Fin r := fun s =>
    match s with
    | Sum.inl _ => i₀
    | Sum.inr i => i
  have hu_sum_supp : ∀ (s : Fin 1 ⊕ Fin r) (x : Fin n), x ∉ C (idxOf s) → u_sum s x = 0 := by
    rintro (a | i) x hx
    · dsimp only [idxOf, C] at hx; rw [if_pos rfl] at hx; exact hv₁_supp x hx
    · dsimp only [idxOf, u_sum, C] at hx ⊢
      split_ifs with h
      · subst i; rw [if_pos rfl] at hx; exact hv₀_supp x hx
      · rw [if_neg h] at hx; exact hul_supp i x hx
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro α hα t
    set s_t := finSumFinEquiv.symm t
    have hsum_s : ∑ s : Fin 1 ⊕ Fin r, α (finSumFinEquiv s) • u_sum s = 0 := by
      have h1 : ∑ s : Fin 1 ⊕ Fin r, α (finSumFinEquiv s) • u (finSumFinEquiv s) =
          ∑ p : Fin (1 + r), α p • u p :=
        Equiv.sum_comp finSumFinEquiv (fun p => α p • u p)
      have h2 : ∀ s : Fin 1 ⊕ Fin r, u (finSumFinEquiv s) = u_sum s := fun s => by
        simp [u]
      simp_rw [h2] at h1
      exact h1.trans hα
    rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hsum_s
    have h_on_i₀ : α (finSumFinEquiv (Sum.inl 0)) = 0 ∧ α (finSumFinEquiv (Sum.inr i₀)) = 0 := by
      suffices hlin : α (finSumFinEquiv (Sum.inr i₀)) • v₀ + α (finSumFinEquiv (Sum.inl 0)) • v₁ = 0 by
        exact (hv01_li _ _ hlin).symm
      ext x
      by_cases hx : x ∈ C i₀
      · have hx0 := congrFun hsum_s x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hx0
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
            α (finSumFinEquiv (Sum.inr i)) * u_sum (Sum.inr i) x = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hxnot : x ∉ C i := Finset.disjoint_left.mp (hC_disj i₀ i hii₀.symm) hx
          rw [hu_sum_supp (Sum.inr i) x hxnot, mul_zero]
        rw [hrest, add_zero] at hx0
        dsimp only [u_sum] at hx0
        rw [if_pos rfl] at hx0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      · dsimp only [C] at hx; rw [if_pos rfl] at hx
        simp [hv₀_supp x hx, hv₁_supp x hx]
    have h_eq : t = finSumFinEquiv s_t := (finSumFinEquiv.apply_symm_apply t).symm
    rw [h_eq]
    rcases s_t with a | i
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      exact h_on_i₀.1
    · by_cases hi : i = i₀
      · subst i; exact h_on_i₀.2
      · obtain ⟨x₀, hx₀, hnz⟩ := hul_nz i
        have hx₀_C : x₀ ∈ C i := by dsimp only [C]; rw [if_neg hi]; exact hx₀
        have hx := congrFun hsum_s x₀
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
        have h1_0 : u_sum (Sum.inl 0) x₀ = 0 :=
          hu_sum_supp (Sum.inl 0) x₀ (Finset.disjoint_left.mp (hC_disj i i₀ hi) hx₀_C)
        rw [h1_0, mul_zero, zero_add, Finset.sum_eq_single i] at hx
        · dsimp only [u_sum] at hx; rw [if_neg hi] at hx
          exact (mul_eq_zero.mp hx).resolve_right hnz
        · intro j _ hji
          rw [hu_sum_supp (Sum.inr j) x₀ (Finset.disjoint_left.mp (hC_disj i j hji.symm) hx₀_C), mul_zero]
        · intro hi_u; exact absurd (Finset.mem_univ i) hi_u
  have hu_supp_D : ∀ (t : Fin (1 + r)) (x : Fin n), x ∈ ({w} : Finset (Fin n)) → u t x = 0 := by
    intro t x hxw
    dsimp only [u, Function.comp_apply]
    set s := finSumFinEquiv.symm t
    exact hu_sum_supp s x (Finset.disjoint_right.mp (hC_disj_w (idxOf s)) hxw)
  have hu_ker_B : ∀ (t : Fin (1 + r)) (x : Fin n), x ∉ ({w} : Finset (Fin n)) → (B *ᵥ u t) x = 0 := by
    intro t x hxw
    dsimp only [u, Function.comp_apply]
    set s := finSumFinEquiv.symm t
    let idx : Fin r := idxOf s
    have hloc_ker : ∀ z ∈ C idx, (B_blk idx *ᵥ u_sum s) z = 0 := by
      rcases s with _ | i
      · intro z hz
        dsimp only [idx, idxOf, B_blk, u_sum, C] at hz ⊢
        rw [if_pos rfl] at hz ⊢
        exact hv₁_ker z hz
      · intro z hz
        dsimp only [idx, idxOf, B_blk, u_sum, C] at hz ⊢
        split_ifs with h
        · subst i; rw [if_pos rfl] at hz; exact hv₀_ker z hz
        · rw [if_neg h] at hz; exact hul_ker i z hz
    obtain ⟨j, hxj⟩ := hC_cov x hxw
    by_cases hj : j = idx
    · subst j
      have heq : (B *ᵥ u_sum s) x = (B_blk idx *ᵥ u_sum s) x := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ C idx
        · congr 1
          rw [Finset.sum_eq_single idx]
          · intro p _ hpj
            exact hB_blk_supp p x y (Or.inl (Finset.disjoint_left.mp (hC_disj idx p hpj.symm) hxj))
          · intro hj_u; exact absurd (Finset.mem_univ idx) hj_u
        · rw [hu_sum_supp s y hy, mul_zero, mul_zero]
      rw [heq]
      exact hloc_ker x hxj
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ C idx
      · have hBxy0 : B x y = 0 := by
          simp only [B, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hpj : p = j
          · subst p
            exact hB_blk_supp j x y (Or.inr (Finset.disjoint_right.mp (hC_disj j idx hj) hy))
          · exact hB_blk_supp p x y (Or.inl (Finset.disjoint_left.mp (hC_disj j p (Ne.symm hpj)) hxj))
        rw [hBxy0, zero_mul]
      · rw [hu_sum_supp s y hy, mul_zero]
  have hcard_D : ({w} : Finset (Fin n)).card = 1 := Finset.card_singleton w
  have hbound := q_le_of_block_null_vectors G {w} (by rw [hcard_D]; omega)
    B hB_symm hB_off_D u hu_li hu_supp_D hu_ker_B
  rw [hcard_D] at hbound
  omega

/- ============================================================================
   SECTION 5: Unicyclic Reduction & Main High-`q` Theorem (`OMA.solution`)
   ============================================================================ -/

lemma unicyclic_corner_of_high_q {m : ℕ} (hm : 7 ≤ m) (G : SimpleGraph (Fin (m + 1)))
    (hq : m ≤ q G)
    (a b c : Fin (m + 1)) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ a₀ b₀ c₀ : Fin (m + 1),
      G.Adj a₀ b₀ ∧ G.Adj b₀ c₀ ∧ G.Adj c₀ a₀ ∧
      (∀ x : Fin (m + 1), G.Adj c₀ x → x = a₀ ∨ x = b₀) ∧
      (by classical exact ((Finset.univ : Finset (Fin (m + 1))).filter (G.Adj a₀)).card) ≤ 3 ∧
      (by classical exact ((Finset.univ : Finset (Fin (m + 1))).filter (G.Adj b₀)).card) ≤ 3 ∧
      (∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
        (∀ i, f i ∈ (Finset.univ : Finset (Fin (m + 1))).erase c₀) →
        ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) := by
  classical
  set V : Finset (Fin (m + 1)) := Finset.univ
  have hno_long : ∀ (k : ℕ), 1 ≤ k → ∀ (f : Fin (k + 3) ↪ Fin (m + 1)),
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
    intro k hk f hf
    have := q_le_of_cycle G k f hf
    omega
  have hno_c4 : ∀ {x y z w : Fin (m + 1)},
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → False := by
    intro x y z w h1 h2 h3 h4 h5 h6 a1 a2 a3 a4
    obtain ⟨f, hf⟩ := exists_c4_emb G h1 h2 h3 h4 h5 h6 a1 a2 a3 a4
    exact hno_long 1 (le_refl 1) f hf
  have hno_camp : ∀ {p₁ p₂ p₃ d e : Fin (m + 1)},
      G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₁ → G.Adj p₃ d → G.Adj p₃ e →
      d ∉ ({p₁, p₂, p₃} : Finset (Fin (m + 1))) →
      e ∉ ({p₁, p₂, p₃} : Finset (Fin (m + 1))) → d ≠ e → False := by
    intro p₁ p₂ p₃ d e e12 e23 e31 e3d e3e hd_not he_not hde
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not he_not
    have h := q_le_of_campstool G
      (G.ne_of_adj e12) (G.ne_of_adj e31).symm (Ne.symm hd_not.1) (Ne.symm he_not.1)
      (G.ne_of_adj e23) (Ne.symm hd_not.2.1) (Ne.symm he_not.2.1)
      (Ne.symm hd_not.2.2) (Ne.symm he_not.2.2) hde
      e12 e23 e31 e3d e3e
    omega
  have htri_deg3 : ∀ {p₁ p₂ p₃ : Fin (m + 1)},
      G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₁ → (V.filter (G.Adj p₃)).card ≤ 3 := by
    intro p₁ p₂ p₃ e12 e23 e31
    by_contra hgt
    have h4 : 4 ≤ (V.filter (G.Adj p₃)).card := by omega
    set N' := ((V.filter (G.Adj p₃)).erase p₁).erase p₂
    have hN'_card : 2 ≤ N'.card := by
      have h1 : N'.card + 1 ≥ ((V.filter (G.Adj p₃)).erase p₁).card := by
        dsimp only [N']
        by_cases hp : p₂ ∈ (V.filter (G.Adj p₃)).erase p₁
        · rw [Finset.card_erase_of_mem hp]; omega
        · rw [Finset.erase_eq_of_notMem hp]; omega
      have h2 : ((V.filter (G.Adj p₃)).erase p₁).card + 1 ≥ (V.filter (G.Adj p₃)).card := by
        by_cases hp : p₁ ∈ V.filter (G.Adj p₃)
        · rw [Finset.card_erase_of_mem hp]; omega
        · rw [Finset.erase_eq_of_notMem hp]; omega
      omega
    obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < N'.card)
    have hd_er := Finset.mem_erase.mp hd
    have hd_er2 := Finset.mem_erase.mp hd_er.2
    have hd_adj := (Finset.mem_filter.mp hd_er2.2).2
    have he_er := Finset.mem_erase.mp he
    have he_er2 := Finset.mem_erase.mp he_er.2
    have he_adj := (Finset.mem_filter.mp he_er2.2).2
    refine hno_camp e12 e23 e31 hd_adj he_adj ?_ ?_ hde
    · simp [hd_er2.1, hd_er.1, (G.ne_of_adj hd_adj).symm]
    · simp [he_er2.1, he_er.1, (G.ne_of_adj he_adj).symm]
  have htri_acyc : ∀ {p₁ p₂ p₃ : Fin (m + 1)},
      G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₁ →
      ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
        (∀ i, f i ∈ V.erase p₃) →
        ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
    intro p₁ p₂ p₃ e12 e23 e31 k f hf_er hf_adj
    have hk0 : k = 0 := by
      by_contra hne0
      exact hno_long k (by omega) f hf_adj
    subst hk0
    let u₀ := f 0; let u₁ := f 1; let u₂ := f 2
    have hu01 : G.Adj u₀ u₁ := by simpa [u₀, u₁] using hf_adj 0
    have hu12 : G.Adj u₁ u₂ := by simpa [u₁, u₂] using hf_adj 1
    have hu20 : G.Adj u₂ u₀ := by simpa [u₂, u₀] using hf_adj 2
    have hu_np : u₀ ≠ p₃ ∧ u₁ ≠ p₃ ∧ u₂ ≠ p₃ :=
      ⟨(Finset.mem_erase.mp (hf_er 0)).1, (Finset.mem_erase.mp (hf_er 1)).1,
        (Finset.mem_erase.mp (hf_er 2)).1⟩
    have hnot_disj : ¬ Disjoint ({p₃, p₁, p₂} : Finset (Fin (m + 1))) ({u₀, u₁, u₂} : Finset (Fin (m + 1))) := by
      intro hdisj
      have := q_le_of_disj_tri G e31 e12 e23 hu01 hu12 hu20 hdisj
      omega
    have hu_ne_p3 : ∀ z ∈ ({u₀, u₁, u₂} : Finset (Fin (m + 1))), z ≠ p₃ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu_np.1
      · exact hu_np.2.1
      · exact hu_np.2.2
    have hmeet := tri_meet_pair G e31 e12 e23 hu01 hu12 hu20 hu_np hnot_disj hno_c4
    rcases hmeet with ⟨hp1_in, hp2_not⟩ | ⟨hp2_in, hp1_not⟩
    · obtain ⟨d, e, hset, hp1d, hde, hep1⟩ := extract_other_two_of_mem_tri G hu01 hu12 hu20 hp1_in
      have hd_u : d ∈ ({u₀, u₁, u₂} : Finset (Fin (m + 1))) := by rw [hset]; simp
      have he_u : e ∈ ({u₀, u₁, u₂} : Finset (Fin (m + 1))) := by rw [hset]; simp
      refine hno_camp e23 e31 e12 hp1d hep1.symm ?_ ?_ (G.ne_of_adj hde)
      · simp [show d ≠ p₂ from fun h => hp2_not (h ▸ hd_u), hu_ne_p3 d hd_u, (G.ne_of_adj hp1d).symm]
      · simp [show e ≠ p₂ from fun h => hp2_not (h ▸ he_u), hu_ne_p3 e he_u, G.ne_of_adj hep1]
    · obtain ⟨d, e, hset, hp2d, hde, hep2⟩ := extract_other_two_of_mem_tri G hu01 hu12 hu20 hp2_in
      have hd_u : d ∈ ({u₀, u₁, u₂} : Finset (Fin (m + 1))) := by rw [hset]; simp
      have he_u : e ∈ ({u₀, u₁, u₂} : Finset (Fin (m + 1))) := by rw [hset]; simp
      refine hno_camp e31 e12 e23 hp2d hep2.symm ?_ ?_ (G.ne_of_adj hde)
      · simp [hu_ne_p3 d hd_u, show d ≠ p₁ from fun h => hp1_not (h ▸ hd_u), (G.ne_of_adj hp2d).symm]
      · simp [hu_ne_p3 e he_u, show e ≠ p₁ from fun h => hp1_not (h ▸ he_u), G.ne_of_adj hep2]
  have hda_le : (V.filter (G.Adj a)).card ≤ 3 := htri_deg3 hbc hca hab
  have hdb_le : (V.filter (G.Adj b)).card ≤ 3 := htri_deg3 hca hab hbc
  have hdc_le : (V.filter (G.Adj c)).card ≤ 3 := htri_deg3 hab hbc hca
  by_cases ha2 : ∀ x : Fin (m + 1), G.Adj a x → x = b ∨ x = c
  · exact ⟨b, c, a, hbc, hca, hab, ha2, hdb_le, hdc_le, htri_acyc hbc hca hab⟩
  · by_cases hb2 : ∀ x : Fin (m + 1), G.Adj b x → x = c ∨ x = a
    · exact ⟨c, a, b, hca, hab, hbc, hb2, hdc_le, hda_le, htri_acyc hca hab hbc⟩
    · by_cases hc2 : ∀ x : Fin (m + 1), G.Adj c x → x = a ∨ x = b
      · exact ⟨a, b, c, hab, hbc, hca, hc2, hda_le, hdb_le, htri_acyc hab hbc hca⟩
      · exfalso
        push Not at ha2 hb2 hc2
        obtain ⟨da, hada, hda_nb, hda_nc⟩ := ha2
        obtain ⟨db, hbdb, hdb_nc, hdb_na⟩ := hb2
        obtain ⟨dc, hcdc, hdc_na, hdc_nb⟩ := hc2
        have hda_na : da ≠ a := (G.ne_of_adj hada).symm
        have hdb_nb : db ≠ b := (G.ne_of_adj hbdb).symm
        have hdc_nc : dc ≠ c := (G.ne_of_adj hcdc).symm
        have hdab : da ≠ db := by
          rintro rfl
          exact hno_c4 (G.ne_of_adj hada) (G.ne_of_adj hab) (G.ne_of_adj hca).symm
            hda_nb hda_nc (G.ne_of_adj hbc) hada hbdb.symm hbc hca
        have hdbc : db ≠ dc := by
          rintro rfl
          exact hno_c4 (G.ne_of_adj hbdb) (G.ne_of_adj hbc) (G.ne_of_adj hab).symm
            hdb_nc hdb_na (G.ne_of_adj hca) hbdb hcdc.symm hca hab
        have hdca : dc ≠ da := by
          rintro rfl
          exact hno_c4 (G.ne_of_adj hcdc) (G.ne_of_adj hca) (G.ne_of_adj hbc).symm
            hdc_na hdc_nb (G.ne_of_adj hab) hcdc hada.symm hab hbc
        have hsun := q_le_of_three_sun G
          (G.ne_of_adj hab) (G.ne_of_adj hca).symm hda_na.symm hdb_na.symm hdc_na.symm
          (G.ne_of_adj hbc) hda_nb.symm hdb_nb.symm hdc_nb.symm
          hda_nc.symm hdb_nc.symm hdc_nc.symm
          hdab hdca.symm hdbc
          hab hbc hca hada hbdb hcdc
        omega

theorem main_h3 : OMA.R_arxiv_1807_06436_R1_H2_R1.H3 := by
  classical
  intro n
  rcases n with _ | m
  · intro _ hn; omega
  · intro G hn hq
    have hm7 : 7 ≤ m := by omega
    have hm_le_q : m ≤ q G := by omega
    set V : Finset (Fin (m + 1)) := Finset.univ
    have hV_card : V.card = m + 1 := Finset.card_fin (m + 1)
    by_cases hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
        ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
    · by_cases hdeg2 : ∀ v : Fin (m + 1), (V.filter (G.Adj v)).card ≤ 2
      · have hqc := q_compl_le_two_of_linear_forest (by omega) G hacyc hdeg2
        have hqn := q_le_card G
        omega
      · push Not at hdeg2
        obtain ⟨v, hv3⟩ := hdeg2
        have hE_V : ((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ m := by
          have h := edges_le_pred_of_no_cycle G V ⟨0, Finset.mem_univ 0⟩ (fun k f _ => hacyc k f)
          rw [hV_card] at h; omega
        set S' : Finset (Fin (m + 1)) := V.erase v
        have hS'_card : S'.card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), hV_card]; omega
        have he1 := edge_erase_eq G V (Finset.mem_univ v)
        change ((V ×ˢ V).filter _).card = ((S' ×ˢ S').filter _).card + (V.filter (G.Adj v)).card at he1
        have hS'_acyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
            (∀ i, f i ∈ S') →
            ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
          fun k f _ => hacyc k f
        obtain ⟨r₁, C₁, hcnt₁, hne₁, hsub₁, hcov₁, hdisj₁, hcross₁⟩ :=
          forest_partition_of_acyclic G S' hS'_acyc
        have hr₁_ge3 : 3 ≤ r₁ := by omega
        have hC₁_disj : ∀ i : Fin r₁, Disjoint (C₁ i) {v} := fun i =>
          Finset.disjoint_singleton_right.mpr fun hv_in =>
            (Finset.mem_erase.mp (hsub₁ i hv_in)).1 rfl
        have hC₁_cov : ∀ x : Fin (m + 1), x ∉ ({v} : Finset (Fin (m + 1))) → ∃ i : Fin r₁, x ∈ C₁ i :=
          fun x hxv => hcov₁ x (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hxv, Finset.mem_univ x⟩)
        have hq_cut₁ := q_le_of_acyclic_cutset G {v} (by simp; omega) C₁ hne₁ hC₁_disj hC₁_cov hdisj₁ hcross₁
        rw [Finset.card_singleton] at hq_cut₁
        have hdeg_eq3 : (V.filter (G.Adj v)).card = 3 := by omega
        have hq_le_m : q G ≤ m := by omega
        by_cases hS'_deg2 : ∀ w ∈ S', (S'.filter (G.Adj w)).card ≤ 2
        · have hqc := q_compl_le_three_of_del_linear_forest (by omega) G v hS'_acyc hS'_deg2
          omega
        · push Not at hS'_deg2
          obtain ⟨w, hwS', hw3⟩ := hS'_deg2
          have hwv : w ≠ v := (Finset.mem_erase.mp hwS').1
          set S'' : Finset (Fin (m + 1)) := S'.erase w
          have hS''_card : S''.card = m - 1 := by
            rw [Finset.card_erase_of_mem hwS', hS'_card]
          have he2 := edge_erase_eq G S' hwS'
          change ((S' ×ˢ S').filter _).card = ((S'' ×ˢ S'').filter _).card + (S'.filter (G.Adj w)).card at he2
          obtain ⟨r₂, C₂, hcnt₂, hne₂, hsub₂, hcov₂, hdisj₂, hcross₂⟩ :=
            forest_partition_of_acyclic G S'' (fun k f _ => hacyc k f)
          have hr₂_ge5 : 5 ≤ r₂ := by omega
          have hvw_card : ({v, w} : Finset (Fin (m + 1))).card = 2 := Finset.card_pair hwv.symm
          have hC₂_disj : ∀ i : Fin r₂, Disjoint (C₂ i) {v, w} := by
            intro i
            rw [Finset.disjoint_left]
            intro x hx hxvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxvw
            have hxS'' := hsub₂ i hx
            rcases hxvw with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxS'')).1 rfl
            · exact (Finset.mem_erase.mp hxS'').1 rfl
          have hC₂_cov : ∀ x : Fin (m + 1), x ∉ ({v, w} : Finset (Fin (m + 1))) → ∃ i : Fin r₂, x ∈ C₂ i := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            exact hcov₂ x (Finset.mem_erase.mpr ⟨hx.2, Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩⟩)
          have hq_cut₂ := q_le_of_acyclic_cutset G {v, w} (by rw [hvw_card]; omega)
            C₂ hne₂ hC₂_disj hC₂_cov hdisj₂ hcross₂
          rw [hvw_card] at hq_cut₂
          omega
    · push Not at hacyc
      obtain ⟨k₀, f₀, hf₀⟩ := hacyc
      have hq_cyc := q_le_of_cycle G k₀ f₀ hf₀
      have hk₀ : k₀ = 0 := by omega
      subst hk₀
      have hq_le_m : q G ≤ m := by omega
      have hab : G.Adj (f₀ 0) (f₀ 1) := by simpa using hf₀ 0
      have hbc : G.Adj (f₀ 1) (f₀ 2) := by simpa using hf₀ 1
      have hca : G.Adj (f₀ 2) (f₀ 0) := by simpa using hf₀ 2
      obtain ⟨a₀, b₀, c₀, ha0b0, hb0c0, hc0a0, hc0_nbr, ha0_deg, hb0_deg, hV'_acyc⟩ :=
        unicyclic_corner_of_high_q hm7 G hm_le_q (f₀ 0) (f₀ 1) (f₀ 2) hab hbc hca
      set V' : Finset (Fin (m + 1)) := V.erase c₀
      have hV'_card : V'.card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), hV_card]; omega
      by_cases hV'_deg2 : ∀ w ∈ V', (V'.filter (G.Adj w)).card ≤ 2
      · have hqc := q_compl_le_three_of_del_linear_forest (by omega) G c₀ hV'_acyc hV'_deg2
        omega
      · push Not at hV'_deg2
        obtain ⟨w, hwV', hw3⟩ := hV'_deg2
        have hwc : w ≠ c₀ := (Finset.mem_erase.mp hwV').1
        have ha0_V : (V.filter (G.Adj a₀)).card ≤ 3 := by convert ha0_deg
        have hb0_V : (V.filter (G.Adj b₀)).card ≤ 3 := by convert hb0_deg
        have hdegV'_le2 : ∀ x : Fin (m + 1), G.Adj x c₀ → (V.filter (G.Adj x)).card ≤ 3 →
            (V'.filter (G.Adj x)).card ≤ 2 := by
          intro x hxc hdx
          have hsub : insert c₀ (V'.filter (G.Adj x)) ⊆ V.filter (G.Adj x) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxc⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz').2⟩
          have hc_not : c₀ ∉ V'.filter (G.Adj x) := fun h =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hc_not] at hle
          omega
        have ha₀_degV' : (V'.filter (G.Adj a₀)).card ≤ 2 := hdegV'_le2 a₀ hc0a0.symm ha0_V
        have hb₀_degV' : (V'.filter (G.Adj b₀)).card ≤ 2 := hdegV'_le2 b₀ hb0c0 hb0_V
        have hwa : w ≠ a₀ := fun h => by subst h; omega
        have hwb : w ≠ b₀ := fun h => by subst h; omega
        set S'' : Finset (Fin (m + 1)) := V'.erase w
        have hS''_card : S''.card = m - 1 := by
          rw [Finset.card_erase_of_mem hwV', hV'_card]
        have hEV' : ((V' ×ˢ V').filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ m - 1 := by
          have h := edges_le_pred_of_no_cycle G V' ⟨w, hwV'⟩ hV'_acyc
          rwa [hV'_card] at h
        have he := edge_erase_eq G V' hwV'
        change ((V' ×ˢ V').filter _).card = ((S'' ×ˢ S'').filter _).card + (V'.filter (G.Adj w)).card at he
        have hS''_acyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
            (∀ i, f i ∈ S'') →
            ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
          fun k f hf => hV'_acyc k f (fun i => Finset.mem_of_mem_erase (hf i))
        obtain ⟨r, C', hcnt, hne, hsub, hcov, hdisj, hcross⟩ :=
          forest_partition_of_acyclic G S'' hS''_acyc
        have hr3 : 3 ≤ r := by omega
        have ha₀_S'' : a₀ ∈ S'' :=
          Finset.mem_erase.mpr ⟨hwa.symm, Finset.mem_erase.mpr ⟨G.ne_of_adj hc0a0 |>.symm, Finset.mem_univ a₀⟩⟩
        have hb₀_S'' : b₀ ∈ S'' :=
          Finset.mem_erase.mpr ⟨hwb.symm, Finset.mem_erase.mpr ⟨G.ne_of_adj hb0c0, Finset.mem_univ b₀⟩⟩
        obtain ⟨i₀, ha₀_in⟩ := hcov a₀ ha₀_S''
        obtain ⟨j₀, hb₀_in⟩ := hcov b₀ hb₀_S''
        have hij₀ : i₀ = j₀ := by
          by_contra hne_ij
          exact hcross i₀ j₀ hne_ij a₀ ha₀_in b₀ hb₀_in ha0b0
        subst hij₀
        have hacyc₀ : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)),
            (∀ t, f t ∈ C' i₀) →
            ¬ (∀ t : Fin (k + 3), G.Adj (f t) (f ⟨(t.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
          fun k f hf => hS''_acyc k f (fun t => hsub i₀ (hf t))
        have hq_uni := q_le_of_unicyclic_cut_vert G w a₀ b₀ c₀ hwc ha0b0 hb0c0 hc0a0 hc0_nbr
          (by omega) C' i₀ ha₀_in hb₀_in hne hsub hcov hdisj hcross hacyc₀
        omega

end OMA.P_arxiv_1807_06436_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1.H3 :=
  OMA.P_arxiv_1807_06436_R1_H2_R1_H3.main_h3
