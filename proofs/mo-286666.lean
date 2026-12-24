import OMAStatements.S_mo_286666

/-!
Source: https://mathoverflow.net/questions/286666
Credit: @Kay0k1

Numerical Newton slope obstruction only. For a finite slope list with duality permutation and total slope g, height is twice g and the positive-slope part has height twice g minus the multiplicity of slope one. Assumes slopes nonnegative; no realization sufficiency.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286666.main := by
  intro ι _ s e g hn he hg
  have h := Equiv.sum_comp e s
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib, hg] at h
  simp at h
  have hc : (Fintype.card ι : ℚ) = 2*g := by linarith
  have hnat : Fintype.card ι = 2*g := by exact_mod_cast hc
  refine ⟨hnat, ?_⟩
  rw [← Equiv.sum_comp e (fun i => if 0 < s i then (1 : ℕ) else 0), ← Finset.sum_add_distrib, ← hnat]
  calc
    _ = ∑ _i : ι, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hn (e i)
      rw [he] at hi ⊢
      by_cases hsi : s i = 1
      · simp [hsi]
      · have hp : 0 < 1 - s i := lt_of_le_of_ne hi (by intro hz; apply hsi; linarith)
        simp [hp, hsi]
    _ = _ := by simp
