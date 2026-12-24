import OMAStatements.S_mo_296087

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw hsum heq
  let j : Fin n := ⟨0, hn⟩
  let a := ∫ ω, w j ω ∂μ
  have ha (i : Fin n) : (∫ ω, w i ω ∂μ) = a := heq i j
  have hs : (∑ i : Fin n, ∫ ω, w i ω ∂μ) = 1 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hw i), integral_congr_ae hsum,
      integral_const, probReal_univ, one_smul]
  simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hv : a = 1 / (n : ℝ) := (eq_div_iff hn').mpr (by simpa only [mul_comm a] using hs)
  rw [integral_finsetSum Finset.univ (fun i _ => (hw i).const_mul (p i))]
  simp only [integral_const_mul, ha, ← Finset.sum_mul, hv, div_eq_mul_inv, one_mul]
