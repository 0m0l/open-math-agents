import OMAStatements.S_mo_35280
import Mathlib

open CategoryTheory OMA.S_mo_35280

namespace Mo35280

/-! ### Section 1. Euclidean matrix operator norm utilities -/

private lemma scalarMatNorm_nonneg {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ scalarMatNorm α :=
  norm_nonneg _

private lemma scalarMatNorm_apply_le {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin α v‖ ≤ scalarMatNorm α * ‖v‖ :=
  ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin α).toContinuousLinearMap v

private lemma scalarMatNorm_le_of_bound {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ (Fin n), ‖Matrix.toEuclideanLin α v‖ ≤ C * ‖v‖) :
    scalarMatNorm α ≤ C :=
  ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanLin α).toContinuousLinearMap hC h

private lemma euc_norm_sq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma toEuclideanLin_ofLp {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin α v).ofLp i = ∑ j : Fin n, α i j * v.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma scalarMatNorm_le_of_sq_bound {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin m, ‖∑ j : Fin n, α i j * v.ofLp j‖ ^ 2 ≤
        C ^ 2 * ∑ j : Fin n, ‖v.ofLp j‖ ^ 2) :
    scalarMatNorm α ≤ C := by
  refine scalarMatNorm_le_of_bound α hC fun v => ?_
  have hsq : ‖Matrix.toEuclideanLin α v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [euc_norm_sq, mul_pow, euc_norm_sq]
    simpa only [toEuclideanLin_ofLp] using h v
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

private noncomputable def eucReindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (v : EuclideanSpace ℂ (Fin n₁)) : EuclideanSpace ℂ (Fin n₂) :=
  WithLp.toLp 2 (fun j => v.ofLp (e.symm j))

private lemma norm_eucReindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (v : EuclideanSpace ℂ (Fin n₁)) :
    ‖eucReindex e v‖ = ‖v‖ := by
  have hsq : ‖eucReindex e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euc_norm_sq, euc_norm_sq]
    exact Equiv.sum_comp e.symm (fun i => ‖v.ofLp i‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma scalarMatNorm_reindex_le {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (α : Matrix (Fin m₁) (Fin n₁) ℂ) :
    scalarMatNorm (Matrix.reindex e₁ e₂ α) ≤ scalarMatNorm α := by
  refine scalarMatNorm_le_of_bound _ (scalarMatNorm_nonneg α) fun v => ?_
  have heq : Matrix.toEuclideanLin (Matrix.reindex e₁ e₂ α) v =
      eucReindex e₁ (Matrix.toEuclideanLin α (eucReindex e₂.symm v)) := by
    ext i
    simp only [toEuclideanLin_ofLp, Matrix.reindex_apply, Matrix.submatrix_apply, eucReindex,
      Equiv.symm_symm]
    rw [← Equiv.sum_comp e₂.symm (fun j => α (e₁.symm i) j * v.ofLp (e₂ j))]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [heq, norm_eucReindex]
  exact (scalarMatNorm_apply_le α _).trans (by rw [norm_eucReindex])

private lemma scalarMatNorm_reindex {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (α : Matrix (Fin m₁) (Fin n₁) ℂ) :
    scalarMatNorm (Matrix.reindex e₁ e₂ α) = scalarMatNorm α := by
  refine le_antisymm (scalarMatNorm_reindex_le e₁ e₂ α) ?_
  have h := scalarMatNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ α)
  have hback : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ α) = α := by
    ext i j; simp
  rwa [hback] at h

private lemma scalarMatNorm_eq_zero_iff {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatNorm α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i j
    have hv := scalarMatNorm_apply_le α (EuclideanSpace.single j 1)
    rw [h, zero_mul, norm_le_zero_iff] at hv
    have hi := congrArg (fun w : EuclideanSpace ℂ (Fin m) => w.ofLp i) hv
    simpa [toEuclideanLin_ofLp, EuclideanSpace.single, PiLp.single_apply] using hi
  · rintro rfl
    simp [scalarMatNorm]

private lemma scalarMatNorm_add_le {m n : ℕ} (α β : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatNorm (α + β) ≤ scalarMatNorm α + scalarMatNorm β := by
  unfold scalarMatNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

private lemma scalarMatNorm_smul {m n : ℕ} (c : ℂ) (α : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatNorm (c • α) = ‖c‖ * scalarMatNorm α := by
  unfold scalarMatNorm
  rw [map_smul, map_smul, norm_smul]

private lemma scalarMatNorm_mul_le {l m n : ℕ}
    (α : Matrix (Fin l) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatNorm (α * β) ≤ scalarMatNorm α * scalarMatNorm β := by
  refine scalarMatNorm_le_of_bound _
    (mul_nonneg (scalarMatNorm_nonneg α) (scalarMatNorm_nonneg β)) fun v => ?_
  have hcomp : Matrix.toEuclideanLin (α * β) v =
      Matrix.toEuclideanLin α (Matrix.toEuclideanLin β v) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hcomp, mul_assoc]
  exact (scalarMatNorm_apply_le α _).trans
    (mul_le_mul_of_nonneg_left (scalarMatNorm_apply_le β v) (scalarMatNorm_nonneg α))

private lemma scalarMatNorm_id {n : ℕ} (hn : 0 < n) :
    scalarMatNorm (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have hid : ∀ v : EuclideanSpace ℂ (Fin n),
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by
    intro v; simp
  refine le_antisymm
    (scalarMatNorm_le_of_bound 1 zero_le_one fun v => by rw [hid, one_mul]) ?_
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h := scalarMatNorm_apply_le (1 : Matrix (Fin n) (Fin n) ℂ) e0
  rwa [hid, he0, mul_one] at h

private lemma scalarMatNorm_fin1 (α : Matrix (Fin 1) (Fin 1) ℂ) :
    scalarMatNorm α = ‖α 0 0‖ := by
  have heq : α = α 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  calc scalarMatNorm α = scalarMatNorm (α 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
        congrArg scalarMatNorm heq
    _ = ‖α 0 0‖ * scalarMatNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) := scalarMatNorm_smul _ _
    _ = ‖α 0 0‖ := by rw [scalarMatNorm_id Nat.one_pos, mul_one]

private lemma matDirectSum_inl_inl {X : Type} [Zero X] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X) (i i' : Fin m) :
    matDirectSum x y (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl i')) = x i i' := by
  rw [matDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

private lemma matDirectSum_inl_inr {X : Type} [Zero X] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X) (i : Fin m) (j : Fin n) :
    matDirectSum x y (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  rw [matDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma matDirectSum_inr_inl {X : Type} [Zero X] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X) (j : Fin n) (i : Fin m) :
    matDirectSum x y (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) = 0 := by
  rw [matDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma matDirectSum_inr_inr {X : Type} [Zero X] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) X) (y : Matrix (Fin n) (Fin n) X) (j j' : Fin n) :
    matDirectSum x y (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr j')) = y j j' := by
  rw [matDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

private lemma toEuclideanLin_directSum_inl {m n : ℕ}
    (α : Matrix (Fin m) (Fin m) ℂ) (β : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin (m + n))) (i : Fin m) :
    (Matrix.toEuclideanLin (matDirectSum α β) v).ofLp (finSumFinEquiv (Sum.inl i)) =
      ∑ i' : Fin m, α i i' * v.ofLp (finSumFinEquiv (Sum.inl i')) := by
  rw [toEuclideanLin_ofLp, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [matDirectSum_inl_inl, matDirectSum_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]

private lemma toEuclideanLin_directSum_inr {m n : ℕ}
    (α : Matrix (Fin m) (Fin m) ℂ) (β : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin (m + n))) (j : Fin n) :
    (Matrix.toEuclideanLin (matDirectSum α β) v).ofLp (finSumFinEquiv (Sum.inr j)) =
      ∑ j' : Fin n, β j j' * v.ofLp (finSumFinEquiv (Sum.inr j')) := by
  rw [toEuclideanLin_ofLp, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [matDirectSum_inr_inl, matDirectSum_inr_inr, zero_mul, Finset.sum_const_zero, zero_add]

private lemma scalarMatNorm_directSum {m n : ℕ}
    (α : Matrix (Fin m) (Fin m) ℂ) (β : Matrix (Fin n) (Fin n) ℂ) :
    scalarMatNorm (matDirectSum α β) = max (scalarMatNorm α) (scalarMatNorm β) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · set K := max (scalarMatNorm α) (scalarMatNorm β)
    have hK : 0 ≤ K := le_trans (scalarMatNorm_nonneg α) (le_max_left _ _)
    refine scalarMatNorm_le_of_bound _ hK fun v => ?_
    let v₁ : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 (fun i => v.ofLp (finSumFinEquiv (Sum.inl i)))
    let v₂ : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 (fun j => v.ofLp (finSumFinEquiv (Sum.inr j)))
    have hv : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euc_norm_sq, euc_norm_sq, euc_norm_sq,
        ← Equiv.sum_comp finSumFinEquiv (fun k => ‖v.ofLp k‖ ^ 2), Fintype.sum_sum_type]
    have hw : ‖Matrix.toEuclideanLin (matDirectSum α β) v‖ ^ 2 =
        ‖Matrix.toEuclideanLin α v₁‖ ^ 2 + ‖Matrix.toEuclideanLin β v₂‖ ^ 2 := by
      rw [euc_norm_sq, euc_norm_sq, euc_norm_sq,
        ← Equiv.sum_comp finSumFinEquiv
          (fun k => ‖(Matrix.toEuclideanLin (matDirectSum α β) v).ofLp k‖ ^ 2),
        Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by
          rw [toEuclideanLin_directSum_inl, toEuclideanLin_ofLp]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [toEuclideanLin_directSum_inr, toEuclideanLin_ofLp]
    have h1 : ‖Matrix.toEuclideanLin α v₁‖ ^ 2 ≤ K ^ 2 * ‖v₁‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((scalarMatNorm_apply_le α v₁).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v₁))) 2
    have h2 : ‖Matrix.toEuclideanLin β v₂‖ ^ 2 ≤ K ^ 2 * ‖v₂‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((scalarMatNorm_apply_le β v₂).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v₂))) 2
    have htot : ‖Matrix.toEuclideanLin (matDirectSum α β) v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
      rw [hw, mul_pow, ← hv, mul_add]
      exact add_le_add h1 h2
    exact le_of_sq_le_sq htot (mul_nonneg hK (norm_nonneg v))
  · refine scalarMatNorm_le_of_bound α (scalarMatNorm_nonneg _) fun v₁ => ?_
    let v : EuclideanSpace ℂ (Fin (m + n)) :=
      WithLp.toLp 2 (fun k => Sum.elim v₁.ofLp 0 (finSumFinEquiv.symm k))
    have hv : ‖v‖ = ‖v₁‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [euc_norm_sq, euc_norm_sq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [v]
    have hw : ‖Matrix.toEuclideanLin (matDirectSum α β) v‖ =
        ‖Matrix.toEuclideanLin α v₁‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [euc_norm_sq, euc_norm_sq,
        ← Equiv.sum_comp finSumFinEquiv
          (fun k => ‖(Matrix.toEuclideanLin (matDirectSum α β) v).ofLp k‖ ^ 2),
        Fintype.sum_sum_type]
      simp_rw [toEuclideanLin_directSum_inl, toEuclideanLin_directSum_inr, toEuclideanLin_ofLp]
      simp [v]
    rw [← hw, ← hv]
    exact scalarMatNorm_apply_le _ v
  · refine scalarMatNorm_le_of_bound β (scalarMatNorm_nonneg _) fun v₂ => ?_
    let v : EuclideanSpace ℂ (Fin (m + n)) :=
      WithLp.toLp 2 (fun k => Sum.elim 0 v₂.ofLp (finSumFinEquiv.symm k))
    have hv : ‖v‖ = ‖v₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [euc_norm_sq, euc_norm_sq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [v]
    have hw : ‖Matrix.toEuclideanLin (matDirectSum α β) v‖ =
        ‖Matrix.toEuclideanLin β v₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [euc_norm_sq, euc_norm_sq,
        ← Equiv.sum_comp finSumFinEquiv
          (fun k => ‖(Matrix.toEuclideanLin (matDirectSum α β) v).ofLp k‖ ^ 2),
        Fintype.sum_sum_type]
      simp_rw [toEuclideanLin_directSum_inl, toEuclideanLin_directSum_inr, toEuclideanLin_ofLp]
      simp [v]
    rw [← hw, ← hv]
    exact scalarMatNorm_apply_le _ v

private def kronLeft {m n : ℕ} (d : ℕ) (α : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin (m * d)) (Fin (n * d)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (fun p q => if p.2 = q.2 then α p.1 q.1 else 0)

private lemma kronLeft_apply {m n d : ℕ} (α : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (a : Fin d) (j : Fin n) (b : Fin d) :
    kronLeft d α (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if a = b then α i j else 0 := by
  let f : Fin m × Fin d → Fin n × Fin d → ℂ := fun p q => if p.2 = q.2 then α p.1 q.1 else 0
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, a)))
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma scalarMatNorm_kronLeft_le {m n : ℕ} (d : ℕ) (α : Matrix (Fin m) (Fin n) ℂ) :
    scalarMatNorm (kronLeft d α) ≤ scalarMatNorm α := by
  refine scalarMatNorm_le_of_sq_bound _ (scalarMatNorm_nonneg α) fun v => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let va : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun q => v.ofLp (finProdFinEquiv (q, a)))
  have hslice : ∀ i : Fin m,
      ∑ k : Fin (n * d), kronLeft d α (finProdFinEquiv (i, a)) k * v.ofLp k =
        (Matrix.toEuclideanLin α va).ofLp i := by
    intro i
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, toEuclideanLin_ofLp]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [kronLeft_apply, va]
  have hsum : ∑ i : Fin m,
      ‖∑ k : Fin (n * d), kronLeft d α (finProdFinEquiv (i, a)) k * v.ofLp k‖ ^ 2 =
      ‖Matrix.toEuclideanLin α va‖ ^ 2 := by
    rw [euc_norm_sq]
    exact Finset.sum_congr rfl fun i _ => by rw [hslice i]
  rw [hsum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (scalarMatNorm_apply_le α va) 2).trans_eq ?_
  rw [mul_pow, euc_norm_sq]

private def kronRight (n : ℕ) {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (n * d)) (Fin (n * d)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (fun p q => if p.1 = q.1 then T p.2 q.2 else 0)

private lemma kronRight_apply {n d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin n) (a : Fin d) (j : Fin n) (b : Fin d) :
    kronRight n T (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if i = j then T a b else 0 := by
  let f : Fin n × Fin d → Fin n × Fin d → ℂ := fun p q => if p.1 = q.1 then T p.2 q.2 else 0
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, a)))
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma scalarMatNorm_kronRight_le (n : ℕ) {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) :
    scalarMatNorm (kronRight n T) ≤ scalarMatNorm T := by
  refine scalarMatNorm_le_of_sq_bound _ (scalarMatNorm_nonneg T) fun v => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let vi : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun b => v.ofLp (finProdFinEquiv (i, b)))
  have hslice : ∀ a : Fin d,
      ∑ k : Fin (n * d), kronRight n T (finProdFinEquiv (i, a)) k * v.ofLp k =
        (Matrix.toEuclideanLin T vi).ofLp a := by
    intro a
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, toEuclideanLin_ofLp]
    simp [kronRight_apply, vi]
  have hsum : ∑ a : Fin d,
      ‖∑ k : Fin (n * d), kronRight n T (finProdFinEquiv (i, a)) k * v.ofLp k‖ ^ 2 =
      ‖Matrix.toEuclideanLin T vi‖ ^ 2 := by
    rw [euc_norm_sq]
    exact Finset.sum_congr rfl fun a _ => by rw [hslice a]
  rw [hsum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (scalarMatNorm_apply_le T vi) 2).trans_eq ?_
  rw [mul_pow, euc_norm_sq]

/-! ### Section 2. Concrete `2 × 2` BRS operator algebras `AlgA` and `AlgB` -/

private def blockRep {R : Type} (ρ : R → Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (x : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n * 2)) (Fin (n * 2)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (fun p q => ρ (x p.1 q.1) p.2 q.2)

private lemma blockRep_apply {R : Type} (ρ : R → Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ}
    (x : Matrix (Fin n) (Fin n) R) (i j : Fin n) (a b : Fin 2) :
    blockRep ρ x (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = ρ (x i j) a b := by
  let f : Fin n × Fin 2 → Fin n × Fin 2 → ℂ := fun p q => ρ (x p.1 q.1) p.2 q.2
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, a)))
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma colMatEmbed_apply {R : Type} [Zero R] {k n : ℕ}
    (x : Matrix (Fin n) (Fin n) (Fin k → R)) (i j : Fin n) (r s : Fin k) :
    colMatEmbed x (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
      if s.val = 0 then x i j r else 0 := by
  let f : Fin n × Fin k → Fin n × Fin k → R :=
    fun p q => if q.2.val = 0 then x p.1 q.1 p.2 else 0
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, r)))
    (finProdFinEquiv.symm (finProdFinEquiv (j, s))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private noncomputable def mkConcreteBRS {R : Type}
    [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (ρ : R →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (hρ_inj : Function.Injective ρ)
    (hρ_norm : ∀ r : R, ‖r‖ = scalarMatNorm (ρ r)) :
    BRSOperatorAlgebra R where
  matNorm _ x := scalarMatNorm (blockRep ρ x)
  matNorm_nonneg _ := scalarMatNorm_nonneg _
  matNorm_eq_zero_iff x := by
    rw [scalarMatNorm_eq_zero_iff]
    constructor
    · intro h
      ext i j
      apply hρ_inj
      rw [Matrix.zero_apply, map_zero]
      ext a b
      have hab := congrFun (congrFun h (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
      rwa [blockRep_apply] at hab
    · rintro rfl
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp [blockRep_apply]
  matNorm_add_le x y := by
    have h : blockRep ρ (x + y) = blockRep ρ x + blockRep ρ y := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp [blockRep_apply]
    rw [h]
    exact scalarMatNorm_add_le _ _
  matNorm_smul c x := by
    have h : blockRep ρ (c • x) = c • blockRep ρ x := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp [blockRep_apply]
    rw [h]
    exact scalarMatNorm_smul c _
  matNorm_one x := by
    rw [hρ_norm]
    let e : Fin 2 ≃ Fin (1 * 2) :=
      { toFun := fun a => finProdFinEquiv (0, a)
        invFun := fun p => (finProdFinEquiv.symm p).2
        left_inv := fun a => by simp
        right_inv := fun p => by
          obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
          fin_cases i
          simp }
    have h : blockRep ρ x = Matrix.reindex e e (ρ (x 0 0)) := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨a, rfl⟩ := e.surjective p
      obtain ⟨b, rfl⟩ := e.surjective q
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact blockRep_apply ρ x 0 0 a b
    rw [h, scalarMatNorm_reindex]
  matNorm_directSum {m n} x y := by
    let e : Fin (m * 2 + n * 2) ≃ Fin ((m + n) * 2) :=
      finSumFinEquiv.symm.trans
        (((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
          (Equiv.sumProdDistrib (Fin m) (Fin n) (Fin 2)).symm).trans
          ((Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv))
    have he_inl : ∀ (i : Fin m) (a : Fin 2),
        e (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, a)))) =
          finProdFinEquiv (finSumFinEquiv (Sum.inl i), a) := fun _ _ => by simp [e]
    have he_inr : ∀ (j : Fin n) (a : Fin 2),
        e (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, a)))) =
          finProdFinEquiv (finSumFinEquiv (Sum.inr j), a) := fun _ _ => by simp [e]
    have h : blockRep ρ (matDirectSum x y) =
        Matrix.reindex e e (matDirectSum (blockRep ρ x) (blockRep ρ y)) := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨p', rfl⟩ := e.surjective p
      obtain ⟨q', rfl⟩ := e.surjective q
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p'
      obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q'
      rcases sp with p1 | p2 <;> rcases sq with q1 | q2
      · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p1
        obtain ⟨⟨i', b⟩, rfl⟩ := finProdFinEquiv.surjective q1
        rw [he_inl, he_inl, blockRep_apply, matDirectSum_inl_inl, matDirectSum_inl_inl,
          blockRep_apply]
      · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p1
        obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q2
        rw [he_inl, he_inr, blockRep_apply, matDirectSum_inl_inr, matDirectSum_inl_inr,
          map_zero, Matrix.zero_apply]
      · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective p2
        obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective q1
        rw [he_inr, he_inl, blockRep_apply, matDirectSum_inr_inl, matDirectSum_inr_inl,
          map_zero, Matrix.zero_apply]
      · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective p2
        obtain ⟨⟨j', b⟩, rfl⟩ := finProdFinEquiv.surjective q2
        rw [he_inr, he_inr, blockRep_apply, matDirectSum_inr_inr, matDirectSum_inr_inr,
          blockRep_apply]
    rw [h, scalarMatNorm_reindex, scalarMatNorm_directSum]
  matNorm_sandwich {m n} α x β := by
    have h : blockRep ρ (scalarSandwich α x β) =
        kronLeft 2 α * blockRep ρ x * kronLeft 2 β := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [blockRep_apply]
      simp only [scalarSandwich, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [kronLeft_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [kronLeft_apply, blockRep_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    rw [h]
    calc scalarMatNorm (kronLeft 2 α * blockRep ρ x * kronLeft 2 β)
        ≤ scalarMatNorm (kronLeft 2 α * blockRep ρ x) * scalarMatNorm (kronLeft 2 β) :=
          scalarMatNorm_mul_le _ _
      _ ≤ (scalarMatNorm (kronLeft 2 α) * scalarMatNorm (blockRep ρ x)) * scalarMatNorm β :=
          mul_le_mul (scalarMatNorm_mul_le _ _) (scalarMatNorm_kronLeft_le 2 β)
            (scalarMatNorm_nonneg _) (mul_nonneg (scalarMatNorm_nonneg _) (scalarMatNorm_nonneg _))
      _ ≤ (scalarMatNorm α * scalarMatNorm (blockRep ρ x)) * scalarMatNorm β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (scalarMatNorm_kronLeft_le 2 α) (scalarMatNorm_nonneg _))
            (scalarMatNorm_nonneg β)
  matNorm_mul {n} x y := by
    have h : blockRep ρ (x * y) = blockRep ρ x * blockRep ρ y := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [blockRep_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply,
        ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [blockRep_apply, blockRep_apply]
    rw [h]
    exact scalarMatNorm_mul_le _ _
  norm_one_eq := by
    rw [hρ_norm, map_one]
    exact scalarMatNorm_id (by norm_num)

private noncomputable def rhoAMap (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p.1, p.1 - p.2; 0, p.2]

private noncomputable def rhoBMap (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p.1, 0; 0, p.2]

private lemma rhoAMap_zero : rhoAMap 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoAMap]

private lemma rhoAMap_one : rhoAMap 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoAMap]

private lemma rhoAMap_add (p q : ℂ × ℂ) : rhoAMap (p + q) = rhoAMap p + rhoAMap q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoAMap]; ring

private lemma rhoAMap_smul (c : ℂ) (p : ℂ × ℂ) : rhoAMap (c • p) = c • rhoAMap p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoAMap]; ring

private lemma rhoAMap_mul (p q : ℂ × ℂ) : rhoAMap (p * q) = rhoAMap p * rhoAMap q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoAMap, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma rhoAMap_inj : Function.Injective rhoAMap := by
  intro p q h
  exact Prod.ext
    (by simpa [rhoAMap] using congrFun (congrFun h 0) 0)
    (by simpa [rhoAMap] using congrFun (congrFun h 1) 1)

private lemma rhoBMap_zero : rhoBMap 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap]

private lemma rhoBMap_one : rhoBMap 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap]

private lemma rhoBMap_add (p q : ℂ × ℂ) : rhoBMap (p + q) = rhoBMap p + rhoBMap q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap]

private lemma rhoBMap_smul (c : ℂ) (p : ℂ × ℂ) : rhoBMap (c • p) = c • rhoBMap p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap]

private lemma rhoBMap_mul (p q : ℂ × ℂ) : rhoBMap (p * q) = rhoBMap p * rhoBMap q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rhoBMap_inj : Function.Injective rhoBMap := by
  intro p q h
  exact Prod.ext
    (by simpa [rhoBMap] using congrFun (congrFun h 0) 0)
    (by simpa [rhoBMap] using congrFun (congrFun h 1) 1)

private structure AlgA where
  val : ℂ × ℂ

private structure AlgB where
  val : ℂ × ℂ

private lemma AlgA.ext {x y : AlgA} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private lemma AlgB.ext {x y : AlgB} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private abbrev baseCommRingAlgA : CommRing AlgA where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  add_assoc _ _ _ := AlgA.ext (add_assoc _ _ _)
  zero_add _ := AlgA.ext (zero_add _)
  add_zero _ := AlgA.ext (add_zero _)
  add_comm _ _ := AlgA.ext (add_comm _ _)
  neg_add_cancel _ := AlgA.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := AlgA.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := AlgA.ext (zero_nsmul _)
  nsmul_succ n x := AlgA.ext (succ_nsmul x.val n)
  zsmul_zero' _ := AlgA.ext (zero_zsmul _)
  zsmul_succ' n x := AlgA.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := AlgA.ext (SubNegMonoid.zsmul_neg' n x.val)
  mul_assoc _ _ _ := AlgA.ext (mul_assoc _ _ _)
  one_mul _ := AlgA.ext (one_mul _)
  mul_one _ := AlgA.ext (mul_one _)
  left_distrib _ _ _ := AlgA.ext (left_distrib _ _ _)
  right_distrib _ _ _ := AlgA.ext (right_distrib _ _ _)
  zero_mul _ := AlgA.ext (zero_mul _)
  mul_zero _ := AlgA.ext (mul_zero _)
  mul_comm _ _ := AlgA.ext (mul_comm _ _)
  npow_zero _ := AlgA.ext (pow_zero _)
  npow_succ n x := AlgA.ext (pow_succ x.val n)

private noncomputable def toCLMAlgA :
    @RingHom AlgA (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      baseCommRingAlgA.toNonAssocSemiring _ :=
  letI : CommRing AlgA := baseCommRingAlgA
  { toFun := fun x => (Matrix.toEuclideanLin (rhoAMap x.val)).toContinuousLinearMap
    map_one' := by
      ext v i
      change (Matrix.toEuclideanLin (rhoAMap 1) v).ofLp i = v.ofLp i
      rw [rhoAMap_one]; simp
    map_mul' := fun x y => by
      ext v i
      change (Matrix.toEuclideanLin (rhoAMap (x.val * y.val)) v).ofLp i =
        (Matrix.toEuclideanLin (rhoAMap x.val) (Matrix.toEuclideanLin (rhoAMap y.val) v)).ofLp i
      rw [rhoAMap_mul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    map_zero' := by
      ext v i
      change (Matrix.toEuclideanLin (rhoAMap 0) v).ofLp i = 0
      rw [rhoAMap_zero]; simp
    map_add' := fun x y => by
      ext v i
      change (Matrix.toEuclideanLin (rhoAMap (x.val + y.val)) v).ofLp i = _
      rw [rhoAMap_add, map_add]
      rfl }

private lemma toCLMAlgA_inj : Function.Injective toCLMAlgA := by
  intro x y h
  apply AlgA.ext
  apply rhoAMap_inj
  ext i j
  have hv := congrArg (fun (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =>
    (L (EuclideanSpace.single j 1)).ofLp i) h
  simpa [toCLMAlgA, toEuclideanLin_ofLp, EuclideanSpace.single, PiLp.single_apply] using hv

private noncomputable instance : NormedCommRing AlgA :=
  letI : CommRing AlgA := baseCommRingAlgA
  NormedCommRing.induced AlgA (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    toCLMAlgA toCLMAlgA_inj

private noncomputable instance : Algebra ℂ AlgA where
  smul c x := ⟨c • x.val⟩
  algebraMap :=
    { toFun := fun c => ⟨(c, c)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

private noncomputable instance : NormedAlgebra ℂ AlgA where
  norm_smul_le c x := by
    change scalarMatNorm (rhoAMap (c • x.val)) ≤ ‖c‖ * scalarMatNorm (rhoAMap x.val)
    rw [rhoAMap_smul, scalarMatNorm_smul]

private instance : CompleteSpace AlgA := by
  let e : (ℂ × ℂ) ≃ₗ[ℂ] AlgA :=
    { toFun := fun p => ⟨p⟩
      invFun := fun x => x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℂ AlgA := Module.Finite.equiv e
  exact FiniteDimensional.complete ℂ AlgA

private abbrev baseCommRingAlgB : CommRing AlgB where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  add_assoc _ _ _ := AlgB.ext (add_assoc _ _ _)
  zero_add _ := AlgB.ext (zero_add _)
  add_zero _ := AlgB.ext (add_zero _)
  add_comm _ _ := AlgB.ext (add_comm _ _)
  neg_add_cancel _ := AlgB.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := AlgB.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := AlgB.ext (zero_nsmul _)
  nsmul_succ n x := AlgB.ext (succ_nsmul x.val n)
  zsmul_zero' _ := AlgB.ext (zero_zsmul _)
  zsmul_succ' n x := AlgB.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := AlgB.ext (SubNegMonoid.zsmul_neg' n x.val)
  mul_assoc _ _ _ := AlgB.ext (mul_assoc _ _ _)
  one_mul _ := AlgB.ext (one_mul _)
  mul_one _ := AlgB.ext (mul_one _)
  left_distrib _ _ _ := AlgB.ext (left_distrib _ _ _)
  right_distrib _ _ _ := AlgB.ext (right_distrib _ _ _)
  zero_mul _ := AlgB.ext (zero_mul _)
  mul_zero _ := AlgB.ext (mul_zero _)
  mul_comm _ _ := AlgB.ext (mul_comm _ _)
  npow_zero _ := AlgB.ext (pow_zero _)
  npow_succ n x := AlgB.ext (pow_succ x.val n)

private noncomputable def toCLMAlgB :
    @RingHom AlgB (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      baseCommRingAlgB.toNonAssocSemiring _ :=
  letI : CommRing AlgB := baseCommRingAlgB
  { toFun := fun x => (Matrix.toEuclideanLin (rhoBMap x.val)).toContinuousLinearMap
    map_one' := by
      ext v i
      change (Matrix.toEuclideanLin (rhoBMap 1) v).ofLp i = v.ofLp i
      rw [rhoBMap_one]; simp
    map_mul' := fun x y => by
      ext v i
      change (Matrix.toEuclideanLin (rhoBMap (x.val * y.val)) v).ofLp i =
        (Matrix.toEuclideanLin (rhoBMap x.val) (Matrix.toEuclideanLin (rhoBMap y.val) v)).ofLp i
      rw [rhoBMap_mul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    map_zero' := by
      ext v i
      change (Matrix.toEuclideanLin (rhoBMap 0) v).ofLp i = 0
      rw [rhoBMap_zero]; simp
    map_add' := fun x y => by
      ext v i
      change (Matrix.toEuclideanLin (rhoBMap (x.val + y.val)) v).ofLp i = _
      rw [rhoBMap_add, map_add]
      rfl }

private lemma toCLMAlgB_inj : Function.Injective toCLMAlgB := by
  intro x y h
  apply AlgB.ext
  apply rhoBMap_inj
  ext i j
  have hv := congrArg (fun (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =>
    (L (EuclideanSpace.single j 1)).ofLp i) h
  simpa [toCLMAlgB, toEuclideanLin_ofLp, EuclideanSpace.single, PiLp.single_apply] using hv

private noncomputable instance : NormedCommRing AlgB :=
  letI : CommRing AlgB := baseCommRingAlgB
  NormedCommRing.induced AlgB (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    toCLMAlgB toCLMAlgB_inj

private noncomputable instance : Algebra ℂ AlgB where
  smul c x := ⟨c • x.val⟩
  algebraMap :=
    { toFun := fun c => ⟨(c, c)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

private noncomputable instance : NormedAlgebra ℂ AlgB where
  norm_smul_le c x := by
    change scalarMatNorm (rhoBMap (c • x.val)) ≤ ‖c‖ * scalarMatNorm (rhoBMap x.val)
    rw [rhoBMap_smul, scalarMatNorm_smul]

private instance : CompleteSpace AlgB := by
  let e : (ℂ × ℂ) ≃ₗ[ℂ] AlgB :=
    { toFun := fun p => ⟨p⟩
      invFun := fun x => x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℂ AlgB := Module.Finite.equiv e
  exact FiniteDimensional.complete ℂ AlgB

private noncomputable def rhoA : AlgA →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := rhoAMap x.val
  map_one' := rhoAMap_one
  map_mul' x y := rhoAMap_mul x.val y.val
  map_zero' := rhoAMap_zero
  map_add' x y := rhoAMap_add x.val y.val
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhoAMap, Matrix.algebraMap_eq_diagonal]
    · rfl
    · exact sub_self c
    · rfl

private noncomputable def rhoB : AlgB →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := rhoBMap x.val
  map_one' := rhoBMap_one
  map_mul' x y := rhoBMap_mul x.val y.val
  map_zero' := rhoBMap_zero
  map_add' x y := rhoBMap_add x.val y.val
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhoBMap, Matrix.algebraMap_eq_diagonal] <;> rfl

private noncomputable def opAlgA : BRSOperatorAlgebra AlgA :=
  mkConcreteBRS rhoA (fun _ _ h => AlgA.ext (rhoAMap_inj h)) (fun _ => rfl)

private noncomputable def opAlgB : BRSOperatorAlgebra AlgB :=
  mkConcreteBRS rhoB (fun _ _ h => AlgB.ext (rhoBMap_inj h)) (fun _ => rfl)

private lemma opAlgA_matNorm {n : ℕ} (x : Matrix (Fin n) (Fin n) AlgA) :
    opAlgA.matNorm n x = scalarMatNorm (blockRep rhoA x) :=
  rfl

private lemma opAlgB_matNorm {n : ℕ} (x : Matrix (Fin n) (Fin n) AlgB) :
    opAlgB.matNorm n x = scalarMatNorm (blockRep rhoB x) :=
  rfl

private noncomputable def cbIso : AlgA ≃ₐ[ℂ] AlgB where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def simS : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]
private def simSinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private lemma sim_rhoB_eq_rhoA (p : ℂ × ℂ) :
    simS * rhoBMap p * simSinv = rhoAMap p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [simS, simSinv, rhoBMap, rhoAMap, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma sim_rhoA_eq_rhoB (p : ℂ × ℂ) :
    simSinv * rhoAMap p * simS = rhoBMap p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [simS, simSinv, rhoBMap, rhoAMap, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cb_of_conj (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    {ρ₁ ρ₂ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hconj : ∀ p, P * ρ₁ p * Q = ρ₂ p) (n : ℕ) (x : Matrix (Fin n) (Fin n) (ℂ × ℂ)) :
    scalarMatNorm (blockRep ρ₂ x) ≤
      (scalarMatNorm P * scalarMatNorm Q) * scalarMatNorm (blockRep ρ₁ x) := by
  have heq : blockRep ρ₂ x = kronRight n P * blockRep ρ₁ x * kronRight n Q := by
    refine Matrix.ext fun p q => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [blockRep_apply, ← hconj (x i j)]
    symm
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [kronRight_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type]
      simp only [kronRight_apply, blockRep_apply, ite_mul, zero_mul]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [if_true]
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hk)
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => if_neg hk
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [heq]
  calc scalarMatNorm (kronRight n P * blockRep ρ₁ x * kronRight n Q)
      ≤ scalarMatNorm (kronRight n P * blockRep ρ₁ x) * scalarMatNorm (kronRight n Q) :=
        scalarMatNorm_mul_le _ _
    _ ≤ (scalarMatNorm (kronRight n P) * scalarMatNorm (blockRep ρ₁ x)) * scalarMatNorm Q :=
        mul_le_mul (scalarMatNorm_mul_le _ _) (scalarMatNorm_kronRight_le n Q)
          (scalarMatNorm_nonneg _) (mul_nonneg (scalarMatNorm_nonneg _) (scalarMatNorm_nonneg _))
    _ ≤ (scalarMatNorm P * scalarMatNorm (blockRep ρ₁ x)) * scalarMatNorm Q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (scalarMatNorm_kronRight_le n P) (scalarMatNorm_nonneg _))
          (scalarMatNorm_nonneg Q)
    _ = (scalarMatNorm P * scalarMatNorm Q) * scalarMatNorm (blockRep ρ₁ x) := by ring

private lemma cbIso_cb :
    IsCompletelyBounded opAlgA.toOperatorSpace opAlgB.toOperatorSpace cbIso.toLinearMap :=
  ⟨scalarMatNorm simSinv * scalarMatNorm simS,
    mul_nonneg (scalarMatNorm_nonneg _) (scalarMatNorm_nonneg _), fun n x =>
      cb_of_conj simSinv simS sim_rhoA_eq_rhoB n (x.map AlgA.val)⟩

private lemma cbIso_symm_cb :
    IsCompletelyBounded opAlgB.toOperatorSpace opAlgA.toOperatorSpace cbIso.symm.toLinearMap :=
  ⟨scalarMatNorm simS * scalarMatNorm simSinv,
    mul_nonneg (scalarMatNorm_nonneg _) (scalarMatNorm_nonneg _), fun n y =>
      cb_of_conj simS simSinv sim_rhoB_eq_rhoA n (y.map AlgB.val)⟩

/-! ### Section 3. One-dimensional right `AlgB`-rigged module `modS1` -/

private noncomputable def opSpaceC : OperatorSpace ℂ where
  matNorm _ x := scalarMatNorm x
  matNorm_nonneg := scalarMatNorm_nonneg
  matNorm_eq_zero_iff := scalarMatNorm_eq_zero_iff
  matNorm_add_le := scalarMatNorm_add_le
  matNorm_smul := scalarMatNorm_smul
  matNorm_one := scalarMatNorm_fin1
  matNorm_directSum := scalarMatNorm_directSum
  matNorm_sandwich α x β := by
    have h : scalarSandwich α x β = α * x * β := by
      ext i j
      simp only [scalarSandwich, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h]
    exact (scalarMatNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (scalarMatNorm_mul_le α x) (scalarMatNorm_nonneg β))

private instance rightModS1 : Module AlgBᵐᵒᵖ ℂ where
  smul b z := z * (MulOpposite.unop b).val.1
  one_smul z := mul_one z
  mul_smul b₁ b₂ z := by
    change z * (b₂.unop.val.1 * b₁.unop.val.1) = z * b₂.unop.val.1 * b₁.unop.val.1
    ring
  smul_zero _ := zero_mul _
  smul_add _ z₁ z₂ := add_mul z₁ z₂ _
  add_smul _ _ z := mul_add z _ _
  zero_smul z := mul_zero z

private lemma fst_norm_le_opAlgB {n : ℕ} (b : Matrix (Fin n) (Fin n) AlgB) :
    scalarMatNorm (b.map (fun r => r.val.1)) ≤ opAlgB.matNorm n b := by
  rw [opAlgB_matNorm]
  refine scalarMatNorm_le_of_sq_bound _ (scalarMatNorm_nonneg _) fun v => ?_
  let w : EuclideanSpace ℂ (Fin (n * 2)) :=
    WithLp.toLp 2 (fun k =>
      if (finProdFinEquiv.symm k).2 = 0 then v.ofLp (finProdFinEquiv.symm k).1 else 0)
  have hw : ∑ k : Fin (n * 2), ‖w.ofLp k‖ ^ 2 = ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.sum_univ_two, w]
  have hrow : ∀ i : Fin n,
      (Matrix.toEuclideanLin (blockRep rhoB b) w).ofLp (finProdFinEquiv (i, 0)) =
        ∑ j : Fin n, b.map (fun r => r.val.1) i j * v.ofLp j := by
    intro i
    rw [toEuclideanLin_ofLp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    simp [blockRep_apply, rhoB, rhoBMap, w]
  have hsum : ∑ i : Fin n, ‖∑ j : Fin n, b.map (fun r => r.val.1) i j * v.ofLp j‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (blockRep rhoB b) w‖ ^ 2 := by
    rw [euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fin.sum_univ_two, hrow i]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine hsum.trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (scalarMatNorm_apply_le (blockRep rhoB b) w) 2).trans_eq ?_
  rw [mul_pow, euc_norm_sq, hw]

private noncomputable def phiS1 : ℂ →ₗ[ℂ] (Fin 1 → AlgB) where
  toFun z _ := ⟨(z, 0)⟩
  map_add' _ _ := funext fun _ => AlgB.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := funext fun _ => AlgB.ext (Prod.ext rfl (mul_zero c).symm)

private noncomputable def psiS1 : (Fin 1 → AlgB) →ₗ[ℂ] ℂ where
  toFun v := (v 0).val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def riggingS1 : RiggingNet opAlgB opSpaceC where
  Idx := PUnit
  instPreorder := inferInstance
  instDirected := ⟨fun _ _ => ⟨PUnit.unit, trivial, trivial⟩⟩
  instNonempty := ⟨PUnit.unit⟩
  size _ := 1
  size_pos _ := Nat.one_pos
  phi _ := phiS1
  psi _ := psiS1
  phi_rightLinear _ _ _ _ := AlgB.ext (Prod.ext rfl (zero_mul _).symm)
  psi_rightLinear _ _ _ := rfl
  phi_cc _ n y := by
    unfold colMatNorm
    rw [opAlgB_matNorm]
    change scalarMatNorm (blockRep rhoB (colMatEmbed (matAmplify phiS1 y))) ≤ scalarMatNorm y
    refine scalarMatNorm_le_of_sq_bound _ (scalarMatNorm_nonneg y) fun v => ?_
    let v0 : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 (fun j => v.ofLp (finProdFinEquiv (finProdFinEquiv (j, 0), 0)))
    have hv0 : ‖v0‖ ^ 2 ≤ ∑ k : Fin (n * 1 * 2), ‖v.ofLp k‖ ^ 2 := by
      rw [euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hlhs : ∑ p : Fin (n * 1 * 2),
        ‖∑ q : Fin (n * 1 * 2),
          blockRep rhoB (colMatEmbed (matAmplify phiS1 y)) p q * v.ofLp q‖ ^ 2 =
        ‖Matrix.toEuclideanLin y v0‖ ^ 2 := by
      rw [euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ∑ j : Fin n, ∑ s : Fin 1, ∑ b : Fin 2,
          blockRep rhoB (colMatEmbed (matAmplify phiS1 y))
            (finProdFinEquiv (finProdFinEquiv (i, 0), 0))
            (finProdFinEquiv (finProdFinEquiv (j, s), b)) *
            v.ofLp (finProdFinEquiv (finProdFinEquiv (j, s), b)) =
          (Matrix.toEuclideanLin y v0).ofLp i := by
        rw [toEuclideanLin_ofLp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_one, Fin.sum_univ_two]
        simp [blockRep_apply, colMatEmbed_apply, matAmplify, phiS1, rhoB, rhoBMap, v0]
      have h1 : ∑ j : Fin n, ∑ s : Fin 1, ∑ b : Fin 2,
          blockRep rhoB (colMatEmbed (matAmplify phiS1 y))
            (finProdFinEquiv (finProdFinEquiv (i, 0), 1))
            (finProdFinEquiv (finProdFinEquiv (j, s), b)) *
            v.ofLp (finProdFinEquiv (finProdFinEquiv (j, s), b)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Fin.sum_univ_one, Fin.sum_univ_two]
        simp [blockRep_apply, colMatEmbed_apply, matAmplify, phiS1, rhoB, rhoBMap]
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      have h0' : ∑ x : Fin (n * 1), ∑ b : Fin 2,
          blockRep rhoB (colMatEmbed (matAmplify phiS1 y))
            (finProdFinEquiv (finProdFinEquiv (i, 0), 0)) (finProdFinEquiv (x, b)) *
            v.ofLp (finProdFinEquiv (x, b)) = (Matrix.toEuclideanLin y v0).ofLp i := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]; exact h0
      have h1' : ∑ x : Fin (n * 1), ∑ b : Fin 2,
          blockRep rhoB (colMatEmbed (matAmplify phiS1 y))
            (finProdFinEquiv (finProdFinEquiv (i, 0), 1)) (finProdFinEquiv (x, b)) *
            v.ofLp (finProdFinEquiv (x, b)) = 0 := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]; exact h1
      rw [h0', h1', norm_zero]
      ring
    rw [hlhs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (scalarMatNorm_apply_le y v0) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hv0 (sq_nonneg _)
  psi_cc _ n z := by
    unfold colMatNorm
    have hle := fst_norm_le_opAlgB (colMatEmbed z)
    let e : Fin n ≃ Fin (n * 1) :=
      { toFun := fun i => finProdFinEquiv (i, 0)
        invFun := fun p => (finProdFinEquiv.symm p).1
        left_inv := fun i => by simp
        right_inv := fun p => by
          obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
          fin_cases r
          simp }
    have hmat : (colMatEmbed z).map (fun r => r.val.1) =
        Matrix.reindex e e (matAmplify psiS1 z) := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨i, rfl⟩ := e.surjective p
      obtain ⟨j, rfl⟩ := e.surjective q
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.map_apply]
      change (colMatEmbed z (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0))).val.1 =
        (z i j 0).val.1
      rw [colMatEmbed_apply]; rfl
    change scalarMatNorm (matAmplify psiS1 z) ≤ opAlgB.matNorm (n * 1) (colMatEmbed z)
    rwa [hmat, scalarMatNorm_reindex] at hle
  approx_id _ := tendsto_const_nhds
  phi_subord _ ε hε := ⟨PUnit.unit, fun _ _ n y => by
    unfold colMatNorm
    have hmap : colMatEmbed
        (matAmplify (phiS1.comp (psiS1.comp phiS1) - phiS1) y) = 0 := by
      refine Matrix.ext fun p q => ?_
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [colMatEmbed_apply]
      split_ifs
      · exact sub_self _
      · rfl
    rw [hmap, (opAlgB.matNorm_eq_zero_iff 0).mpr rfl]
    exact mul_nonneg hε.le (opSpaceC.matNorm_nonneg y)⟩
  psi_subord _ ε hε := ⟨PUnit.unit, fun _ _ n z => by
    have hmap : matAmplify (psiS1.comp (phiS1.comp psiS1) - psiS1) z = 0 := by
      ext i j; exact sub_self _
    rw [hmap, (opSpaceC.matNorm_eq_zero_iff 0).mpr rfl]
    exact mul_nonneg hε.le (opAlgB.matNorm_nonneg _)⟩

private noncomputable def modS1 : RightRiggedModule opAlgB where
  Carrier := ℂ
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  instCompleteSpace := inferInstance
  instRightModule := rightModS1
  opSpace := opSpaceC
  algebraMap_smul c z := mul_comm z c
  matNorm_rightAction y b := by
    have h : @matRightAction AlgB ℂ _ _ rightModS1 _ y b =
        y * b.map (fun r => r.val.1) := by
      ext i j; rfl
    rw [h]
    exact (scalarMatNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (fst_norm_le_opAlgB b) (scalarMatNorm_nonneg y))
  isRigged := ⟨riggingS1⟩

private lemma riggedHom_ext {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} {Y Z : RightRiggedModule EA}
    {f g : Y ⟶ Z} (h : f.hom = g.hom) : f = g := by
  exact match f, g, h with
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

private noncomputable def zeroHom {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {EA : BRSOperatorAlgebra A} (Y Z : RightRiggedModule EA) : Y ⟶ Z where
  hom := 0
  rightLinear _ _ := (smul_zero _).symm
  cb := ⟨0, le_refl 0, fun n y => by
    have h0 : matAmplify (0 : Y.Carrier →ₗ[ℂ] Z.Carrier) y = 0 := by ext _ _; rfl
    rw [h0, (Z.opSpace.matNorm_eq_zero_iff 0).mpr rfl, zero_mul]⟩
  adjointable x _ := by
    have hcomp : x.comp (0 : Y.Carrier →ₗ[ℂ] Z.Carrier) = 0 := LinearMap.ext fun _ => map_zero x
    rw [hcomp]
    refine ⟨fun _ _ => (zero_mul _).symm, ⟨0, le_refl 0, fun n y => ?_⟩, fun R ε hε => ?_⟩
    · have h0 : matAmplify (0 : Y.Carrier →ₗ[ℂ] A) y = 0 := by ext _ _; rfl
      rw [h0, (EA.matNorm_eq_zero_iff 0).mpr rfl, zero_mul]
    · obtain ⟨i₀⟩ := R.instNonempty
      refine ⟨i₀, fun i _ n y => ?_⟩
      have h0 : matAmplify
          (((0 : Y.Carrier →ₗ[ℂ] A).comp (R.psi i)).comp (R.phi i) -
            (0 : Y.Carrier →ₗ[ℂ] A)) y = 0 := by
        ext _ _; exact sub_zero 0
      rw [h0, (EA.matNorm_eq_zero_iff 0).mpr rfl]
      exact mul_nonneg hε.le (Y.opSpace.matNorm_nonneg y)

private def HasExactlyTwoIdem {C : Type _} [Category C] (X : C) : Prop :=
  ∃ u v : X ⟶ X, u ≠ v ∧ u ≫ u = u ∧ v ≫ v = v ∧
    ∀ w : X ⟶ X, w ≫ w = w → w = u ∨ w = v

private lemma modS1_hasExactlyTwoIdem : HasExactlyTwoIdem modS1 := by
  refine ⟨zeroHom modS1 modS1, 𝟙 modS1, ?_, ?_, Category.id_comp _, fun w hw => ?_⟩
  · intro h
    have h1 : (0 : ℂ) = 1 := congrArg (fun f : modS1 ⟶ modS1 => f.hom (1 : ℂ)) h
    exact zero_ne_one h1
  · exact riggedHom_ext (LinearMap.ext fun _ => rfl)
  · let f : ℂ →ₗ[ℂ] ℂ := w.hom
    let c : ℂ := f 1
    have hform : ∀ z : ℂ, f z = c * z := fun z => by
      have hz : f (z • (1 : ℂ)) = z • f 1 := f.map_smul z 1
      change f (z * 1) = z * c at hz
      rw [mul_one, mul_comm] at hz
      exact hz
    have hc : c * c = c := by
      have h1 : f (f 1) = f 1 := congrArg (fun g : modS1 ⟶ modS1 => g.hom (1 : ℂ)) hw
      exact (hform c).symm.trans h1
    have hsub : c * (c - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hsub with hc0 | hc1
    · left
      have hf0 : f = 0 := LinearMap.ext fun z => by rw [hform z, hc0, zero_mul]; rfl
      exact riggedHom_ext hf0
    · right
      have hc1' : c = 1 := sub_eq_zero.mp hc1
      have hf1 : f = LinearMap.id := LinearMap.ext fun z => by rw [hform z, hc1', one_mul]; rfl
      exact riggedHom_ext hf1

/-! ### Section 4. Every right `AlgA`-rigged module fails `HasExactlyTwoIdem` -/

private def idemE1 : AlgA := ⟨(1, 0)⟩
private def idemE2 : AlgA := ⟨(0, 1)⟩

private lemma idemE1_add_idemE2 : idemE1 + idemE2 = (1 : AlgA) :=
  AlgA.ext (Prod.ext (add_zero 1) (zero_add 1))

private lemma idemE1_mul_self : idemE1 * idemE1 = idemE1 :=
  AlgA.ext (Prod.ext (mul_one 1) (mul_zero 0))

private lemma idemE2_mul_idemE1 : idemE2 * idemE1 = 0 :=
  AlgA.ext (Prod.ext (zero_mul 1) (mul_zero 1))

private lemma mul_idemE1_eq (a : AlgA) : a * idemE1 = a.val.1 • idemE1 :=
  AlgA.ext (Prod.ext rfl ((mul_zero a.val.2).trans (mul_zero a.val.1).symm))

private lemma mul_idemE2_eq (a : AlgA) : a * idemE2 = a.val.2 • idemE2 :=
  AlgA.ext (Prod.ext ((mul_zero a.val.1).trans (mul_zero a.val.2).symm) rfl)

private lemma colNorm_e1_lower {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) :
    2 * ∑ r : Fin k, ‖c r‖ ^ 2 ≤
      (colMatNorm opAlgA 1 (fun _ _ r => c r • idemE1)) ^ 2 := by
  unfold colMatNorm
  rw [opAlgA_matNorm]
  set M : Matrix (Fin (1 * k * 2)) (Fin (1 * k * 2)) ℂ :=
    blockRep rhoA (colMatEmbed (fun (_ _ : Fin 1) (r : Fin k) => c r • idemE1))
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs_pos : 0 ≤ (1 / Real.sqrt 2 : ℝ) := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  have hs_norm : ‖s‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs_pos, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_two : ‖s + s‖ ^ 2 = 2 := by
    have h2 : s + s = (2 : ℂ) * s := (two_mul s).symm
    rw [h2, norm_mul, mul_pow, hs_norm]
    norm_num
  let r0 : Fin k := ⟨0, hk⟩
  have hr0 : r0.val = 0 := rfl
  let v : EuclideanSpace ℂ (Fin (1 * k * 2)) :=
    WithLp.toLp 2 (fun p =>
      if (finProdFinEquiv.symm p).1 = finProdFinEquiv (0, r0) then s else 0)
  have hv : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp ?_
    rw [one_pow, euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_eq_single (finProdFinEquiv ((0 : Fin 1), r0))]
    · simp only [Fin.sum_univ_two, v, Equiv.symm_apply_apply, if_true, hs_norm]; norm_num
    · intro q _ hq; simp [v, hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow : ∀ r : Fin k,
      (Matrix.toEuclideanLin M v).ofLp (finProdFinEquiv (finProdFinEquiv (0, r), 0)) =
        c r * (s + s) := by
    intro r
    rw [toEuclideanLin_ofLp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single r0]
    · have hM : ∀ b : Fin 2,
          M (finProdFinEquiv (finProdFinEquiv (0, r), 0))
            (finProdFinEquiv (finProdFinEquiv (0, r0), b)) = rhoA (c r • idemE1) 0 b := fun b => by
        refine (blockRep_apply rhoA _ _ _ 0 b).trans ?_
        have hc := colMatEmbed_apply (Matrix.of fun (_ _ : Fin 1) r => c r • idemE1) 0 0 r r0
        rw [if_pos hr0] at hc
        exact congrFun (congrFun (congrArg rhoA hc) 0) b
      have h00 : rhoA (c r • idemE1) 0 0 = c r := mul_one (c r)
      have h01 : rhoA (c r • idemE1) 0 1 = c r := by
        change c r * 1 - c r * 0 = c r; ring
      simp only [Fin.sum_univ_two, hM, h00, h01, v, Equiv.symm_apply_apply, if_true, mul_add]
    · intro q _ hq
      have hne : finProdFinEquiv ((0 : Fin 1), q) ≠ finProdFinEquiv (0, r0) :=
        fun h => hq (congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [v, hne]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hlow : 2 * ∑ r : Fin k, ‖c r‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M v‖ ^ 2 := by
    rw [euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Fin.sum_univ_two, hrow r, norm_mul, mul_pow, hs_two, mul_comm _ (2 : ℝ)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hup := pow_le_pow_left₀ (norm_nonneg _) (scalarMatNorm_apply_le M v) 2
  rw [hv, mul_one] at hup
  exact hlow.trans hup

private lemma colNorm_e2_lower {k : ℕ} (hk : 0 < k) (d : Fin k → ℂ) :
    2 * ∑ r : Fin k, ‖d r‖ ^ 2 ≤
      (colMatNorm opAlgA 1 (fun _ _ r => d r • idemE2)) ^ 2 := by
  unfold colMatNorm
  rw [opAlgA_matNorm]
  set M : Matrix (Fin (1 * k * 2)) (Fin (1 * k * 2)) ℂ :=
    blockRep rhoA (colMatEmbed (fun (_ _ : Fin 1) (r : Fin k) => d r • idemE2))
  let r0 : Fin k := ⟨0, hk⟩
  have hr0 : r0.val = 0 := rfl
  let idx : Fin (1 * k * 2) := finProdFinEquiv (finProdFinEquiv (0, r0), 1)
  let v : EuclideanSpace ℂ (Fin (1 * k * 2)) := EuclideanSpace.single idx 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hrow0 : ∀ r : Fin k,
      (Matrix.toEuclideanLin M v).ofLp (finProdFinEquiv (finProdFinEquiv (0, r), 0)) =
        -(d r) := by
    intro r
    simp only [toEuclideanLin_ofLp, v, EuclideanSpace.single, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, idx]
    refine (blockRep_apply rhoA _ _ _ 0 1).trans ?_
    have hc := colMatEmbed_apply (Matrix.of fun (_ _ : Fin 1) r => d r • idemE2) 0 0 r r0
    rw [if_pos hr0] at hc
    change rhoA (colMatEmbed (Matrix.of fun (_ _ : Fin 1) r => d r • idemE2)
      (finProdFinEquiv (0, r)) (finProdFinEquiv (0, r0))) 0 1 = -(d r)
    rw [hc]
    change d r * 0 - d r * 1 = -(d r)
    ring
  have hrow1 : ∀ r : Fin k,
      (Matrix.toEuclideanLin M v).ofLp (finProdFinEquiv (finProdFinEquiv (0, r), 1)) =
        d r := by
    intro r
    simp only [toEuclideanLin_ofLp, v, EuclideanSpace.single, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, idx]
    refine (blockRep_apply rhoA _ _ _ 1 1).trans ?_
    have hc := colMatEmbed_apply (Matrix.of fun (_ _ : Fin 1) r => d r • idemE2) 0 0 r r0
    rw [if_pos hr0] at hc
    change rhoA (colMatEmbed (Matrix.of fun (_ _ : Fin 1) r => d r • idemE2)
      (finProdFinEquiv (0, r)) (finProdFinEquiv (0, r0))) 1 1 = d r
    rw [hc]
    exact mul_one (d r)
  have hlow : 2 * ∑ r : Fin k, ‖d r‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M v‖ ^ 2 := by
    rw [euc_norm_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Fin.sum_univ_two, hrow0 r, hrow1 r, norm_neg, two_mul]
  have hup := pow_le_pow_left₀ (norm_nonneg _) (scalarMatNorm_apply_le M v) 2
  rw [hv, mul_one] at hup
  exact hlow.trans hup

private lemma colNorm_one_upper {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) :
    colMatNorm opAlgA 1 (fun _ _ r => c r • (1 : AlgA)) ≤
      Real.sqrt (∑ r : Fin k, ‖c r‖ ^ 2) := by
  unfold colMatNorm
  rw [opAlgA_matNorm]
  set S := ∑ r : Fin k, ‖c r‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M : Matrix (Fin (1 * k * 2)) (Fin (1 * k * 2)) ℂ :=
    blockRep rhoA (colMatEmbed (fun (_ _ : Fin 1) (r : Fin k) => c r • (1 : AlgA)))
  refine scalarMatNorm_le_of_sq_bound M (Real.sqrt_nonneg S) fun v => ?_
  rw [Real.sq_sqrt hS]
  let r0 : Fin k := ⟨0, hk⟩
  have hr0 : r0.val = 0 := rfl
  have hunit : ∀ r : Fin k, rhoA (c r • (1 : AlgA)) = c r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro r; rw [map_smul, map_one]
  have hentry : ∀ (r : Fin k) (a : Fin 2),
      ∑ q : Fin (1 * k * 2), M (finProdFinEquiv (finProdFinEquiv (0, r), a)) q * v.ofLp q =
        c r * v.ofLp (finProdFinEquiv (finProdFinEquiv (0, r0), a)) := by
    intro r a
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single r0]
    · have hM : ∀ b : Fin 2,
          M (finProdFinEquiv (finProdFinEquiv (0, r), a))
            (finProdFinEquiv (finProdFinEquiv (0, r0), b)) =
          (c r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a b := fun b =>
        (blockRep_apply rhoA _ _ _ a b).trans (by
          have hc :=
            colMatEmbed_apply (Matrix.of fun (_ _ : Fin 1) r => c r • (1 : AlgA)) 0 0 r r0
          rw [if_pos hr0] at hc
          exact (congrFun (congrFun (congrArg rhoA hc) a) b).trans
            (congrFun (congrFun (hunit r) a) b))
      rw [Fin.sum_univ_two, hM 0, hM 1]
      fin_cases a <;> simp
    · intro q _ hq
      have hqv : q.val ≠ 0 := fun h => hq (Fin.ext h)
      have hM : ∀ b : Fin 2,
          M (finProdFinEquiv (finProdFinEquiv (0, r), a))
            (finProdFinEquiv (finProdFinEquiv (0, q), b)) = 0 := fun b =>
        (blockRep_apply rhoA _ _ _ a b).trans
          (by
            have hc :=
              colMatEmbed_apply (Matrix.of fun (_ _ : Fin 1) r => c r • (1 : AlgA)) 0 0 r q
            rw [if_neg hqv] at hc
            exact (congrFun (congrFun (congrArg rhoA hc) a) b).trans
              (by rw [map_zero, Matrix.zero_apply]))
      simp [hM]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hlhs : ∑ p : Fin (1 * k * 2),
      ‖∑ q : Fin (1 * k * 2), M p q * v.ofLp q‖ ^ 2 =
      S * ∑ a : Fin 2, ‖v.ofLp (finProdFinEquiv (finProdFinEquiv (0, r0), a))‖ ^ 2 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
    simp_rw [hentry, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left ?_ hS
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
  exact Finset.single_le_sum
    (f := fun q : Fin k =>
      ∑ a : Fin 2, ‖v.ofLp (finProdFinEquiv (finProdFinEquiv (0, q), a))‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r0)

private lemma not_tendsto_of_contract {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {Z : Type} [NormedAddCommGroup Z] {y : Z} (hy : y ≠ 0) {f : ι → Z}
    (hf : ∀ i : ι, 2 * ‖f i‖ ^ 2 ≤ ‖y‖ ^ 2) :
    ¬ Filter.Tendsto f Filter.atTop (nhds y) := by
  intro ht
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hev : ∀ᶠ i : ι in Filter.atTop, dist (f i) y < ‖y‖ / 4 :=
    Metric.tendsto_nhds.mp ht (‖y‖ / 4) (by linarith)
  obtain ⟨i₀, hd⟩ := hev.exists
  have hbound : ‖f i₀‖ ≤ 3 / 4 * ‖y‖ := by
    have hsq : ‖f i₀‖ ^ 2 ≤ (3 / 4 * ‖y‖) ^ 2 := by nlinarith [hf i₀]
    exact le_of_sq_le_sq hsq (by linarith)
  have htri : ‖y‖ ≤ dist (f i₀) y + ‖f i₀‖ := by
    rw [dist_comm, dist_eq_norm]
    simpa only [sub_add_cancel] using norm_add_le (y - f i₀) (f i₀)
  linarith

private lemma smul_split (Y : RightRiggedModule opAlgA) (y : Y.Carrier) :
    y = MulOpposite.op idemE1 • y + MulOpposite.op idemE2 • y := by
  rw [← add_smul, ← MulOpposite.op_add, idemE1_add_idemE2, MulOpposite.op_one, one_smul]

private lemma riggedA_no_pure_e1 (Y : RightRiggedModule opAlgA)
    (h2 : ∀ z : Y.Carrier, MulOpposite.op idemE2 • z = 0) (y : Y.Carrier) : y = 0 := by
  by_contra hy
  obtain ⟨R⟩ := Y.isRigged
  let _ : Preorder R.Idx := R.instPreorder
  have : IsDirected R.Idx (· ≤ ·) := R.instDirected
  have : Nonempty R.Idx := R.instNonempty
  refine not_tendsto_of_contract hy (f := fun i => R.psi i (R.phi i y)) (fun i => ?_)
    (R.approx_id y)
  have hy1 : MulOpposite.op idemE1 • y = y := by
    have hs := smul_split Y y; rw [h2 y, add_zero] at hs; exact hs.symm
  let c : Fin (R.size i) → ℂ := fun r => (R.phi i y r).val.1
  have hphi : R.phi i y = fun r => c r • idemE1 := by
    ext r
    have hr := R.phi_rightLinear i y idemE1 r
    rw [hy1, mul_idemE1_eq] at hr
    exact hr
  have hcc1 : colMatNorm opAlgA 1 (fun _ _ => R.phi i y) ≤ ‖y‖ :=
    (R.phi_cc i 1 (fun _ _ => y)).trans_eq (Y.opSpace.matNorm_one _)
  have hsum : 2 * ∑ r : Fin (R.size i), ‖c r‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine (colNorm_e1_lower (R.size_pos i) c).trans ?_
    have hpeq : (fun (_ _ : Fin 1) r => c r • idemE1) = (fun _ _ => R.phi i y) := by
      rw [hphi]
    rw [hpeq]
    exact pow_le_pow_left₀ (opAlgA.matNorm_nonneg _) hcc1 2
  let w : Fin (R.size i) → AlgA := fun r => c r • (1 : AlgA)
  have hpsi_eq : R.psi i (R.phi i y) = R.psi i w := by
    have hw1 : (fun r => w r * idemE1) = R.phi i y := by
      rw [hphi]; ext r; simp [w]
    rw [← hw1, R.psi_rightLinear]
    have hs := smul_split Y (R.psi i w)
    rw [h2 (R.psi i w), add_zero] at hs
    exact hs.symm
  have hpsi_le : ‖R.psi i w‖ ≤ Real.sqrt (∑ r : Fin (R.size i), ‖c r‖ ^ 2) := by
    have h : ‖R.psi i w‖ ≤ colMatNorm opAlgA 1 (fun _ _ => w) :=
      (Y.opSpace.matNorm_one (fun _ _ => R.psi i w)).symm.trans_le (R.psi_cc i 1 (fun _ _ => w))
    exact h.trans (colNorm_one_upper (R.size_pos i) c)
  rw [hpsi_eq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hpsi_le 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  linarith

private lemma riggedA_no_pure_e2 (Y : RightRiggedModule opAlgA)
    (h1 : ∀ z : Y.Carrier, MulOpposite.op idemE1 • z = 0) (y : Y.Carrier) : y = 0 := by
  by_contra hy
  obtain ⟨R⟩ := Y.isRigged
  let _ : Preorder R.Idx := R.instPreorder
  have : IsDirected R.Idx (· ≤ ·) := R.instDirected
  have : Nonempty R.Idx := R.instNonempty
  refine not_tendsto_of_contract hy (f := fun i => R.psi i (R.phi i y)) (fun i => ?_)
    (R.approx_id y)
  have hy2 : MulOpposite.op idemE2 • y = y := by
    have hs := smul_split Y y; rw [h1 y, zero_add] at hs; exact hs.symm
  let d : Fin (R.size i) → ℂ := fun r => (R.phi i y r).val.2
  have hphi : R.phi i y = fun r => d r • idemE2 := by
    ext r
    have hr := R.phi_rightLinear i y idemE2 r
    rw [hy2, mul_idemE2_eq] at hr
    exact hr
  have hcc1 : colMatNorm opAlgA 1 (fun _ _ => R.phi i y) ≤ ‖y‖ :=
    (R.phi_cc i 1 (fun _ _ => y)).trans_eq (Y.opSpace.matNorm_one _)
  have hsum : 2 * ∑ r : Fin (R.size i), ‖d r‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine (colNorm_e2_lower (R.size_pos i) d).trans ?_
    have hpeq : (fun (_ _ : Fin 1) r => d r • idemE2) = (fun _ _ => R.phi i y) := by
      rw [hphi]
    rw [hpeq]
    exact pow_le_pow_left₀ (opAlgA.matNorm_nonneg _) hcc1 2
  let w : Fin (R.size i) → AlgA := fun r => d r • (1 : AlgA)
  have hpsi_eq : R.psi i (R.phi i y) = R.psi i w := by
    have hw2 : (fun r => w r * idemE2) = R.phi i y := by
      rw [hphi]; ext r; simp [w]
    rw [← hw2, R.psi_rightLinear]
    have hs := smul_split Y (R.psi i w)
    rw [h1 (R.psi i w), zero_add] at hs
    exact hs.symm
  have hpsi_le : ‖R.psi i w‖ ≤ Real.sqrt (∑ r : Fin (R.size i), ‖d r‖ ^ 2) := by
    have h : ‖R.psi i w‖ ≤ colMatNorm opAlgA 1 (fun _ _ => w) :=
      (Y.opSpace.matNorm_one (fun _ _ => R.psi i w)).symm.trans_le (R.psi_cc i 1 (fun _ _ => w))
    exact h.trans (colNorm_one_upper (R.size_pos i) d)
  rw [hpsi_eq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hpsi_le 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  linarith

private lemma matNorm_diag_le (a : AlgA) :
    ∀ n : ℕ, opAlgA.matNorm n (Matrix.diagonal (fun _ : Fin n => a)) ≤ ‖a‖
  | 0 => by
    have h0 : Matrix.diagonal (fun _ : Fin 0 => a) = 0 := Matrix.ext fun i => Fin.elim0 i
    rw [h0, (opAlgA.matNorm_eq_zero_iff 0).mpr rfl]
    exact norm_nonneg a
  | n + 1 => by
    let m1 : Matrix (Fin 1) (Fin 1) AlgA := fun _ _ => a
    have hds : Matrix.diagonal (fun _ : Fin (n + 1) => a) =
        matDirectSum (Matrix.diagonal (fun _ : Fin n => a)) m1 := by
      refine Matrix.ext fun i j => ?_
      obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
      rcases si with i' | i' <;> rcases sj with j' | j'
      · rw [matDirectSum_inl_inl]
        simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
      · rw [matDirectSum_inl_inr]
        simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, reduceCtorEq, if_false]
      · rw [matDirectSum_inr_inl]
        simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, reduceCtorEq, if_false]
      · fin_cases i'; fin_cases j'
        rw [matDirectSum_inr_inr, Matrix.diagonal_apply, if_pos rfl]
    rw [hds, opAlgA.matNorm_directSum, opAlgA.matNorm_one]
    exact max_le (matNorm_diag_le a n) (le_refl ‖a‖)

private noncomputable def projE1Lin (Y : RightRiggedModule opAlgA) : Y.Carrier →ₗ[ℂ] Y.Carrier where
  toFun y := MulOpposite.op idemE1 • y
  map_add' := smul_add _
  map_smul' c y := by
    change MulOpposite.op idemE1 • (c • y) = c • (MulOpposite.op idemE1 • y)
    have h1 : c • y = MulOpposite.op (algebraMap ℂ AlgA c) • y := (Y.algebraMap_smul c y).symm
    have h2 : c • (MulOpposite.op idemE1 • y) =
        MulOpposite.op (algebraMap ℂ AlgA c) • (MulOpposite.op idemE1 • y) :=
      (Y.algebraMap_smul c _).symm
    rw [h1, h2, ← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_comm]

private noncomputable def projE1Hom (Y : RightRiggedModule opAlgA) : Y ⟶ Y where
  hom := projE1Lin Y
  rightLinear y a := by
    change MulOpposite.op idemE1 • (MulOpposite.op a • y) =
      MulOpposite.op a • (MulOpposite.op idemE1 • y)
    rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_comm]
  cb := ⟨‖idemE1‖, norm_nonneg idemE1, fun n y => by
    have hact : matAmplify (projE1Lin Y) y =
        matRightAction y (Matrix.diagonal (fun _ : Fin n => idemE1)) := by
      ext i j
      simp only [matAmplify, Matrix.map_apply, projE1Lin, LinearMap.coe_mk, AddHom.coe_mk,
        matRightAction, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro p _ hp; rw [if_neg hp, MulOpposite.op_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hact, mul_comm]
    exact (Y.matNorm_rightAction y _).trans
      (mul_le_mul_of_nonneg_left (matNorm_diag_le idemE1 n) (Y.opSpace.matNorm_nonneg y))⟩
  adjointable x hx := by
    rcases hx with ⟨hlin, ⟨Cx, hCx, hcb⟩, hdual⟩
    have hcomp_apply : ∀ y : Y.Carrier, x (projE1Lin Y y) = x y * idemE1 :=
      fun y => hlin y idemE1
    refine ⟨fun y a => ?_, ⟨Cx * ‖idemE1‖, mul_nonneg hCx (norm_nonneg _), fun n y => ?_⟩,
      fun R ε hε => ?_⟩
    · change x (projE1Lin Y (MulOpposite.op a • y)) = x (projE1Lin Y y) * a
      rw [hcomp_apply, hcomp_apply, hlin]
      ring
    · have hmul : matAmplify (x.comp (projE1Lin Y)) y =
          matAmplify x y * Matrix.diagonal (fun _ : Fin n => idemE1) := by
        ext i j; simp [matAmplify, hcomp_apply, Matrix.mul_diagonal]
      rw [hmul]
      refine (opAlgA.matNorm_mul _ _).trans ?_
      refine (mul_le_mul (hcb n y) (matNorm_diag_le idemE1 n)
        (opAlgA.matNorm_nonneg _) (mul_nonneg hCx (Y.opSpace.matNorm_nonneg y))).trans_eq ?_
      ring
    · have hden : 0 < ‖idemE1‖ + 1 := by linarith [norm_nonneg idemE1]
      obtain ⟨i₀, hi₀⟩ := hdual R (ε / (‖idemE1‖ + 1)) (div_pos hε hden)
      refine ⟨i₀, fun i hi n y => ?_⟩
      let u : Y.Carrier →ₗ[ℂ] AlgA := (x.comp (R.psi i)).comp (R.phi i) - x
      have hmul : matAmplify (((x.comp (projE1Lin Y)).comp (R.psi i)).comp (R.phi i) -
            x.comp (projE1Lin Y)) y =
          matAmplify u y * Matrix.diagonal (fun _ : Fin n => idemE1) := by
        ext p q
        simp [matAmplify, u, hcomp_apply, sub_mul, Matrix.mul_diagonal]
      rw [hmul]
      have h1 := (opAlgA.matNorm_mul _ _).trans
        (mul_le_mul (hi₀ i hi n y) (matNorm_diag_le idemE1 n)
          (opAlgA.matNorm_nonneg _)
          (mul_nonneg (div_pos hε hden).le (Y.opSpace.matNorm_nonneg y)))
      refine h1.trans ?_
      have hcoef : ε / (‖idemE1‖ + 1) * ‖idemE1‖ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        linarith [mul_nonneg hε.le (norm_nonneg idemE1)]
      calc ε / (‖idemE1‖ + 1) * Y.opSpace.matNorm n y * ‖idemE1‖
          = (ε / (‖idemE1‖ + 1) * ‖idemE1‖) * Y.opSpace.matNorm n y := by ring
        _ ≤ ε * Y.opSpace.matNorm n y :=
            mul_le_mul_of_nonneg_right hcoef (Y.opSpace.matNorm_nonneg y)

private lemma projE1Hom_idem (Y : RightRiggedModule opAlgA) :
    projE1Hom Y ≫ projE1Hom Y = projE1Hom Y := by
  refine riggedHom_ext (LinearMap.ext fun y => ?_)
  change MulOpposite.op idemE1 • (MulOpposite.op idemE1 • y) = MulOpposite.op idemE1 • y
  rw [← mul_smul, ← MulOpposite.op_mul, idemE1_mul_self]

private lemma riggedA_not_hasExactlyTwoIdem (Y : RightRiggedModule opAlgA) :
    ¬ HasExactlyTwoIdem Y := by
  rintro ⟨u, v, huv, -, -, hcover⟩
  by_cases hzero : ∀ y : Y.Carrier, y = 0
  · exact huv (riggedHom_ext (LinearMap.ext fun y =>
      (hzero (u.hom y)).trans (hzero (v.hom y)).symm))
  · push Not at hzero
    obtain ⟨y₀, hy₀⟩ := hzero
    have he1 : ∃ z₁ : Y.Carrier, MulOpposite.op idemE1 • z₁ ≠ 0 := by
      by_contra h; push Not at h; exact hy₀ (riggedA_no_pure_e2 Y h y₀)
    have he2 : ∃ z₂ : Y.Carrier, MulOpposite.op idemE2 • z₂ ≠ 0 := by
      by_contra h; push Not at h; exact hy₀ (riggedA_no_pure_e1 Y h y₀)
    obtain ⟨z₁, hz₁⟩ := he1
    obtain ⟨z₂, hz₂⟩ := he2
    let f0 : Y ⟶ Y := zeroHom Y Y
    let f1 : Y ⟶ Y := 𝟙 Y
    let fp : Y ⟶ Y := projE1Hom Y
    have hf0 : f0 ≫ f0 = f0 := riggedHom_ext (LinearMap.ext fun _ => rfl)
    have hf1 : f1 ≫ f1 = f1 := Category.id_comp _
    have hfp : fp ≫ fp = fp := projE1Hom_idem Y
    have h01 : f0 ≠ f1 := fun h =>
      hy₀ (congrArg (fun g : Y ⟶ Y => g.hom y₀) h).symm
    have h0p : f0 ≠ fp := fun h =>
      hz₁ (congrArg (fun g : Y ⟶ Y => g.hom z₁) h).symm
    have h1p : f1 ≠ fp := by
      intro h
      let y₂ : Y.Carrier := MulOpposite.op idemE2 • z₂
      have hev : y₂ = MulOpposite.op idemE1 • y₂ :=
        congrArg (fun g : Y ⟶ Y => g.hom y₂) h
      have hkill : MulOpposite.op idemE1 • y₂ = 0 := by
        change MulOpposite.op idemE1 • (MulOpposite.op idemE2 • z₂) = 0
        rw [← mul_smul, ← MulOpposite.op_mul, idemE2_mul_idemE1, MulOpposite.op_zero, zero_smul]
      exact hz₂ (hev.trans hkill)
    rcases hcover f0 hf0 with rfl | rfl <;>
      rcases hcover f1 hf1 with h1 | h1 <;>
      rcases hcover fp hfp with hp | hp
    · exact h01 h1.symm
    · exact h01 h1.symm
    · exact h0p hp.symm
    · exact h1p (h1.trans hp.symm)
    · exact h1p (h1.trans hp.symm)
    · exact h0p hp.symm
    · exact h01 h1.symm
    · exact h01 h1.symm

/-! ### Section 5. Equivalence invariance and disproof of the main claim -/

private lemma hasExactlyTwoIdem_inverse {C D : Type _} [Category C] [Category D]
    (E : C ≌ D) {X : D} (hX : HasExactlyTwoIdem X) :
    HasExactlyTwoIdem (E.inverse.obj X) := by
  rcases hX with ⟨u, v, huv, hu, hv, hcover⟩
  let φ : (X ⟶ X) → (E.inverse.obj X ⟶ E.inverse.obj X) := fun f => E.inverse.map f
  let ψ : (E.inverse.obj X ⟶ E.inverse.obj X) → (X ⟶ X) := fun g =>
    E.counitIso.inv.app X ≫ E.functor.map g ≫ E.counitIso.hom.app X
  have hψ_idem : ∀ g : E.inverse.obj X ⟶ E.inverse.obj X, g ≫ g = g → ψ g ≫ ψ g = ψ g := by
    intro g hg
    simp only [ψ, Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp_assoc, hg]
  have hφψ : ∀ g : E.inverse.obj X ⟶ E.inverse.obj X, φ (ψ g) = g := by
    intro g
    simp only [φ, ψ, Functor.map_comp]
    have hnat : E.inverse.map (E.functor.map g) ≫ E.unitIso.inv.app (E.inverse.obj X) =
        E.unitIso.inv.app (E.inverse.obj X) ≫ g :=
      E.unitIso.inv.naturality g
    have hce : E.inverse.map (E.counitIso.hom.app X) = E.unitIso.inv.app (E.inverse.obj X) := by
      rw [← cancel_epi (E.unitIso.hom.app (E.inverse.obj X)),
        Equivalence.unit_inverse_comp, Iso.hom_inv_id_app]; rfl
    have hci : E.inverse.map (E.counitIso.inv.app X) = E.unitIso.hom.app (E.inverse.obj X) := by
      rw [← cancel_mono (E.unitIso.inv.app (E.inverse.obj X)), Iso.hom_inv_id_app,
        ← hce, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]; rfl
    rw [hce, hci, hnat, Iso.hom_inv_id_app_assoc]
  refine ⟨φ u, φ v, ?_, ?_, ?_, fun w hw => ?_⟩
  · exact fun h => huv (E.inverse.map_injective h)
  · simp only [φ, ← Functor.map_comp, hu]
  · simp only [φ, ← Functor.map_comp, hv]
  · rcases hcover (ψ w) (hψ_idem w hw) with h | h
    · left; rw [← hφψ w, h]
    · right; rw [← hφψ w, h]

end Mo35280

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35280.main) := by
  intro hmain
  obtain ⟨E⟩ := hmain Mo35280.AlgA Mo35280.AlgB Mo35280.opAlgA Mo35280.opAlgB
    Mo35280.cbIso Mo35280.cbIso_cb Mo35280.cbIso_symm_cb
  exact Mo35280.riggedA_not_hasExactlyTwoIdem (E.inverse.obj Mo35280.modS1)
    (Mo35280.hasExactlyTwoIdem_inverse E Mo35280.modS1_hasExactlyTwoIdem)
