import OMAStatements.S_mo_491013

-- Problem: Embedding Iwahori-Hecke algebra inside q-Schur algebra
-- Upstream: formal-conjectures statements/mo-491013.lean:0 (declaration OMA.S_mo_491013.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Disproof at n = 2, r = 1: the matrices of the two permutations of Fin 2 acting on Q^2 are the
-- identity and the swap, which are linearly independent, while 2 <= 1 is false. (The correct
-- threshold is r >= n - 1.)

open OMA.S_mo_491013 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have hinj : ∀ σ τ : Equiv.Perm (Fin 2), σ 0 = τ 0 → σ = τ := by decide
  have hli : LinearIndependent ℚ (P 2 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc τ
    have h1 := congrFun (congrFun hc (τ ∘ fun _ : Fin 1 => (0 : Fin 2))) (fun _ => 0)
    have key : ∀ σ : Equiv.Perm (Fin 2),
        ((τ ∘ fun _ : Fin 1 => (0 : Fin 2)) = σ ∘ fun _ : Fin 1 => (0 : Fin 2)) ↔ σ = τ := by
      intro σ
      constructor
      · intro hh
        exact hinj σ τ (congrFun hh 0).symm
      · rintro rfl
        rfl
    simp only [Matrix.sum_apply, Matrix.smul_apply, P, smul_eq_mul, key, Matrix.zero_apply] at h1
    simpa using h1
  have := (h 2 1 le_rfl).mp hli
  omega
