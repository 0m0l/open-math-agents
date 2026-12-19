import OMAReductions.R_mo_193713_R1

namespace BipartiteSwitch
open OMA.S_mo_193713

lemma pair_mean {n : ℕ} (S T : Finset (Fin n)) (h : S.card = T.card) (f : Fin n → ℝ) :
    switchObs S T f = ∑ a ∈ S, f a - ∑ b ∈ T, f b := by
  classical
  have hc := Finset.card_sdiff_eq_card_sdiff_iff.mpr h
  have hS := Finset.sum_inter_add_sum_sdiff S T f
  have hT := Finset.sum_inter_add_sum_sdiff T S f
  rw [Finset.inter_comm T S] at hT
  by_cases e : (S \ T).card = 0
  · have a := Finset.card_eq_zero.mp e
    have b := Finset.card_eq_zero.mp (hc.symm.trans e)
    simp [a,b] at hS hT
    simp [switchObs,a,← hS,← hT]
  · have ne : ((S \ T).card : ℝ) ≠ 0 := by exact_mod_cast e
    unfold switchObs
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← hc,← Finset.mul_sum]
    apply (div_eq_iff ne).mpr
    rw [← hS,← hT]
    ring

lemma aggregate {n : ℕ} (x : Fin n) (g : Fin n → ℝ) :
    (∑ i, ∑ k, ((if i = x then g i - g k else 0) -
      (if k = x then g i - g k else 0))) = 2 * n * g x - 2 * (∑ i, g i) := by
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

lemma regression {n d : ℕ} (hn : 0 < n) (A : Table n) (h : A ∈ tables n d)
    (x j : Fin n) :
    (∑ i, ∑ k, ((if i = x then switchObs (A i) (A k) (fun a => if a = j then 1 else 0) else 0) -
      (if k = x then switchObs (A i) (A k) (fun a => if a = j then 1 else 0) else 0))) =
    2 * n * centered d A x j := by
  classical
  obtain ⟨row,col⟩ := (Finset.mem_filter.mp h).2
  have pair (i k : Fin n) : switchObs (A i) (A k) (fun a => if a = j then 1 else 0) =
      (if j ∈ A i then 1 else (0 : ℝ)) - (if j ∈ A k then 1 else 0) := by
    rw [pair_mean _ _ ((row i).trans (row k).symm)]
    simp
  simp only [pair,aggregate]
  have degree : (∑ i, if j ∈ A i then (1 : ℝ) else 0) = d := by
    rw [← col j]
    simp [Finset.sum_boole]
  have nonzero : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [degree]
  unfold centered
  field_simp

end BipartiteSwitch

theorem OMA.solution : OMA.R_mo_193713_R1.H1 := by
  intro n d hn A h x j
  exact BipartiteSwitch.regression hn A h x j
