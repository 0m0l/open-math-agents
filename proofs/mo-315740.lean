import OMAStatements.S_mo_315740

-- The hyperplane with normal (1,-1,-1,1) contains eight permutations of (1,2,3,4).
open OMA.S_mo_315740

private def v : Fin 4 → ℤ := ![1, 2, 3, 4]
private def w : Fin 4 → ℤ := ![1, -1, -1, 1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315740.main) := by
  classical
  intro h
  have hv : Function.Injective v := by decide
  have hp (i) : 0 < (v i : ℝ) := by fin_cases i <;> norm_num [v]
  have hw : (fun i => (w i : ℝ)) ≠ 0 := by
    intro e
    have he := congrFun e 0
    norm_num [w] at he
  have hb := h 4 _ ((Int.cast_injective (α := ℝ)).comp hv) hp _ hw
  have hc : m (fun i => (v i : ℝ)) (fun i => (w i : ℝ)) = 8 := by
    have hi : (Finset.univ.filter
        fun σ : Equiv.Perm (Fin 4) => ∑ i, w i * v (σ i) = 0).card = 8 := by decide
    unfold m
    rw [← hi]
    congr 1
    apply Finset.filter_congr
    intro σ _
    change (∑ i, (w i : ℝ) * (v (σ i) : ℝ)) = 0 ↔ _
    exact_mod_cast Iff.rfl
  change m (fun i => (v i : ℝ)) (fun i => (w i : ℝ)) ≤ _ at hb
  rw [hc] at hb
  norm_num [Nat.factorial] at hb
