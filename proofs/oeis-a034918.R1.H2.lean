import OMAReductions.R_oeis_a034918_R1

-- Credit: @Oceanswave
open Matrix OMA.S_oeis_a034918
open scoped Kronecker

private def seed : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 1]

private theorem seed_persym : IsPersymmetric seed := by
  unfold IsPersymmetric
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem seed_hadamard : seed.IsHadamard := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [seed, Unitary.mem_iff]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seed, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem reverse_pair {n : ℕ} (i : Fin n) (j : Fin 2) :
    finProdFinEquiv (i.rev, j.rev) = (finProdFinEquiv (i,j)).rev := by
  apply Fin.ext
  change (2 - (j.val + 1)) + 2 * (n - (i.val + 1)) =
    n * 2 - ((j.val + 2 * i.val) + 1)
  have := i.isLt
  have := j.isLt
  omega

private theorem double_order {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hp : IsPersymmetric A) (hh : A.IsHadamard) (hd : 0 < A.det) :
    ∃ B : Matrix (Fin (n * 2)) (Fin (n * 2)) ℤ,
      IsPersymmetric B ∧ B.IsHadamard ∧ 0 < B.det := by
  let e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv
  refine ⟨Matrix.reindex e e (A ⊗ₖ seed), ?_, (hh.kronecker seed_hadamard).reindex e e, ?_⟩
  · intro x y
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective y
    rw [show (e (i,a)).rev = e (i.rev,a.rev) from (reverse_pair i a).symm,
        show (e (j,b)).rev = e (j.rev,b.rev) from (reverse_pair j b).symm]
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kronecker_apply] using congrArg₂ (· * ·) (hp i j) (seed_persym a b)
  · rw [Matrix.det_reindex_self, Matrix.det_kronecker]
    have hs : seed.det = 2 := by norm_num [seed, Matrix.det_fin_two]
    rw [hs]
    positivity

theorem OMA.solution : OMA.R_oeis_a034918_R1.H2 := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1, ?_, ?_, by simp⟩
    · intro i j
      have : i = j := Subsingleton.elim _ _
      subst j
      simp
    · constructor
      · intro i j
        have : i = j := Subsingleton.elim _ _
        subst j
        change (1 : Matrix (Fin 1) (Fin 1) ℤ) i i ∈ unitary ℤ
        simp
      all_goals simp
  | succ k ih =>
    obtain ⟨A, hp, hh, hd⟩ := ih
    rw [pow_succ]
    exact double_order A hp hh hd
