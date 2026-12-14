import OMAStatements.S_mo_269036

open Filter Topology OMA.S_mo_269036

theorem OMA.solution : type_of% @OMA.S_mo_269036.main := by
  intro s hs hs₁
  let w (i : ℕ) : ℝ := if i = 0 then s else 1
  let P (i j : ℕ) : ℝ := if j = i + 1 then w i else 0
  have hw (i : ℕ) : w i ≤ 1 := by by_cases h : i = 0 <;> simp [w, h, hs₁]
  have surv (n : ℕ) : survive P (n+1) = w := by
    induction n with
    | zero => funext i; simp [survive, P]
    | succ n ih => funext i; rw [survive, ih]; simp [P, ite_mul]; simp [w]
  have sup (n : ℕ) : sSup (Set.range (survive P n)) = 1 := by
    cases n
    · simp [survive]
    · exact (surv _ ▸ IsGreatest.csSup_eq ⟨⟨1, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hw i⟩)
  refine ⟨P, by simp [P, w, hs, apply_ite], fun i j hj => by simp [P, show j ≠ i + 1 by omega],
    fun i => ⟨(hasSum_ite_eq (i+1) (w i)).summable, by simpa [P] using hw i⟩,
    (tendsto_add_atTop_iff_nat 1).mp (by simp [surv, w]), sup, by simp [sup]⟩
