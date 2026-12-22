import OMAStatements.S_mo_397275

open OMA.S_mo_397275

private lemma pathWeight_snoc {α : Type*} {k : ℕ} (P : Matrix α α ℝ)
    (γ : Fin (k + 1) → α) (y : α) :
    pathWeight P (Fin.snoc γ y) = pathWeight P γ * P (γ (Fin.last k)) y := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have h1 : (j.castSucc : Fin (k + 1)).castSucc = (j.castSucc : Fin (k + 1)).castSucc := rfl
    rw [Fin.snoc_castSucc]
    have h2 : (j.castSucc : Fin (k + 1)).succ = j.succ.castSucc := by
      ext
      simp
    rw [h2, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc]
    have h3 : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h3, Fin.snoc_last]

private lemma pathAction_snoc {α : Type*} {k : ℕ} (V : α → ℝ)
    (γ : Fin (k + 1) → α) (y : α) :
    pathAction V (Fin.snoc γ y) = pathAction V γ + V y := by
  unfold pathAction
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have h2 : (j.castSucc : Fin (k + 1)).succ = j.succ.castSucc := by
      ext
      simp
    rw [h2, Fin.snoc_castSucc]
  · have h3 : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h3, Fin.snoc_last]

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := by
  intro α _ _ P V k
  induction k with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hset :
          (Finset.univ : Finset (Fin 1 → α)).filter (fun γ => γ 0 = x ∧ γ (Fin.last 0) = x) =
            {fun _ => x} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h0, _⟩
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, h0]
        · intro h
          subst h
          exact ⟨rfl, rfl⟩
      rw [hset, Finset.sum_singleton]
      simp [pathWeight, pathAction]
    · rw [if_neg hxy]
      have hset :
          (Finset.univ : Finset (Fin 1 → α)).filter (fun γ => γ 0 = x ∧ γ (Fin.last 0) = y) =
            ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1⟩
        exact hxy (h0.symm.trans h1)
      rw [hset, Finset.sum_empty]
  | succ k ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, transferMatrix, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => Fin.snoc p.2 y) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc]
        exact hp.1
      · simp [Fin.snoc_last]
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := by
        have := congrArg Fin.init hEq
        simpa [Fin.init_snoc] using this
      have h1 : p₁.1 = p₂.1 := by
        rw [← hp₁.2, ← hp₂.2, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      refine ⟨⟨Fin.init γ (Fin.last k), Fin.init γ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨hγ.1, trivial⟩
      · have hlast : γ (Fin.last (k + 1)) = y := hγ.2
        rw [← hlast]
        exact Fin.snoc_init_self γ
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      rw [pathWeight_snoc, pathAction_snoc, hp.2, neg_add, Real.exp_add]
      ring
