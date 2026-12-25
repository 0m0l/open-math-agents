import OMAStatements.S_mo_335328
open OMA.S_mo_335328 MeasureTheory Metric Polynomial
namespace ShellWeights
variable {n : ℕ}

theorem recover (P : ℝ[X]) (h : P.natDegree ≤ n) (v : Data n)
    (hv : Function.Injective v) (j : ℕ) :
    estimate v j (fun i => P.eval (v i)) = P.coeff j := by
  have hd : P.degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))
  conv_rhs => rw [Lagrange.eq_interpolate hv.injOn hd]
  simp [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, weight, estimate]

theorem shellEq (A : Set (Space n)) (h : IsCompact A) (v : Data n) (j : ℕ) :
    (∫ x, shell A v j x) = estimate v j (samples A v) := by
  unfold shell
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_const _ isClosed_cthickening.measurableSet, smul_eq_mul]
    rfl
  · intro i _
    rw [integrable_indicator_iff isClosed_cthickening.measurableSet]
    exact integrableOn_const h.cthickening.measure_lt_top.ne

theorem sharp (v : Data n) (j : ℕ) (x e : Data n) (he : ∀ i, 0 ≤ e i) :
    IsGreatest {b : ℝ | ∃ y : Data n, (∀ i, |y i - x i| ≤ e i) ∧
      b = |estimate v j y - estimate v j x|} (radius v j e) := by
  have diff (y : Data n) : estimate v j y - estimate v j x =
      ∑ i, (y i - x i) * weight v j i := by
    simp [estimate, sub_mul, Finset.sum_sub_distrib]
  constructor
  · let y : Data n := fun i => x i + if weight v j i < 0 then -e i else e i
    refine ⟨y, ?_, ?_⟩
    · intro i
      simp only [y, add_sub_cancel_left]
      split <;> simp [abs_of_nonneg (he i)]
    · rw [diff]
      have eq : ∑ i, (y i - x i) * weight v j i = radius v j e := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [y, add_sub_cancel_left]
        split
        · next h => rw [abs_of_neg h, neg_mul, mul_neg]
        · next h => rw [abs_of_nonneg (le_of_not_gt h)]
      rw [eq, abs_of_nonneg (show 0 ≤ radius v j e from
        Finset.sum_nonneg fun i _ => mul_nonneg (he i) (abs_nonneg _))]
  · rintro _ ⟨y, hy, rfl⟩
    rw [diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)
end ShellWeights

theorem OMA.solution : type_of% @OMA.S_mo_335328.main := by
  intro n A R P hA hd hp v hv hr j _
  have hvp : samples A v = fun i => P.eval (v i) := funext fun i => hp _ (hr i)
  have he : estimate v j (samples A v) = P.coeff j := by
    rw [hvp, ShellWeights.recover P hd v hv]
  refine ⟨(ShellWeights.shellEq A hA v j).trans he, he, ?_⟩
  intro e h
  rw [← he]
  exact ShellWeights.sharp v j _ e h

