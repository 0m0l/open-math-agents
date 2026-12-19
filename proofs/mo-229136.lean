import OMAStatements.S_mo_229136

open MeasureTheory OMA.S_mo_229136
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229136.main) := by
  intro h
  let _ : MeasurableSpace Bool := ⊤
  have _ : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_bool]
    simpa only [Nat.cast_ofNat] using ENNReal.div_mul_cancel (a := 2) (b := 1) (by norm_num) (by norm_num)⟩
  let A (i n : ℕ) : Set Bool := if i = n % 2 then {true} else .univ
  let B (i : ℕ) : Set Bool := if i < 2 then {true} else .univ
  have hf := @h Bool ⊤ μ _ A B (fun _ _ => trivial)
    (fun n s _ => by
      unfold Factors
      rw [show (⋂ i ∈ s, A i n) = if n % 2 ∈ s then {true} else .univ by
        ext x; simp only [A, Set.mem_iInter, Set.mem_ite_univ_right]; exact ⟨fun h' hk => h' _ hk rfl, by rintro h' _ hi rfl; exact h' hi⟩]
      simp only [A, apply_ite, probReal_univ, Finset.prod_ite_eq']; split_ifs <;> rfl)
    (fun i N => by
      by_cases hi : i < 2
      · rw [show B i = {true} from if_pos hi]
        exact MeasurableSpace.measurableSet_generateFrom ⟨(i + N) % 2, by dsimp [A]; rw [if_pos (by omega)]⟩
      · rw [show B i = .univ from if_neg hi]; exact MeasurableSet.univ)
    {0, 1}
  unfold Factors at hf
  rw [show (⋂ i ∈ ({0, 1} : Finset ℕ), B i) = {true} by ext; simp [B], Finset.prod_pair (by decide)] at hf
  norm_num [B, μ, measureReal_def, Measure.count_singleton] at hf
