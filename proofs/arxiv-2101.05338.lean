import OMAStatements.S_arxiv_2101_05338
import Mathlib

namespace OMA_H_S

theorem cmp {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}
    (A : Fin k → Fin k → K) (z x y : Fin k → K) (hOff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hz : ∀ i, 0 < z i) (hAz : ∀ i, ∑ j, A i j * z j < 0)
    (h : ∀ i, y i < x i → ∑ j, A i j * y j ≤ ∑ j, A i j * x j) (i) : x i ≤ y i := by
  by_contra! hi
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => (x j - y j) / z j) ⟨i, Finset.mem_univ i⟩
  have ht : 0 < (x m - y m) / z m := (div_pos (sub_pos.2 hi) (hz i)).trans_le (hm i (Finset.mem_univ i))
  have e : (x m - y m) / z m * z m = x m - y m := div_mul_cancel₀ _ (hz m).ne'
  have : ∑ j, A m j * x j - ∑ j, A m j * y j ≤ (x m - y m) / z m * ∑ j, A m j * z j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub, mul_left_comm]
    rcases eq_or_ne m j with rfl | h
    · rw [e]
    · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hz j)).1 (hm j (Finset.mem_univ j))) (hOff m j h)
  linarith [h m (by linarith [mul_pos ht (hz m)]), mul_neg_of_pos_of_neg ht (hAz m)]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_05338.main := by
  intro k A d _ hNeg hOff
  classical
  have N : ∀ v : Fin k → ℚ, (∀ i, 0 ≤ v i * ∑ j, A i j * v j) → v = 0 := fun v h =>
    not_not.1 fun hv => (Finset.sum_nonneg fun i _ => by simpa [Finset.mul_sum, mul_assoc] using h i).not_gt (hNeg v hv)
  have solve : ∀ (S : Finset (Fin k)) (c : Fin k → ℚ), ∃ a : Fin k → ℚ,
      (∀ i, i ∉ S → a i = 0) ∧ ∀ i ∈ S, ∑ j, A i j * a j = c i := by
    intro S c
    let B := Matrix.of fun i j => if i ∈ S then A i j else if i = j then 1 else 0
    have hB : ∀ x i, B.mulVec x i = if i ∈ S then ∑ j, A i j * x j else x i := fun x i => by
      by_cases h : i ∈ S <;> simp [B, Matrix.mulVec, dotProduct, h]
    obtain ⟨a, ha⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (B.isUnit_iff_isUnit_det.2 (Ne.isUnit fun h => by
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      exact hv (N v fun i => by have := hB v i ▸ congrFun hv0 i; split_ifs at this <;> simp [this])))
        fun i => if i ∈ S then c i else 0
    refine ⟨a, fun i hi => ?_, fun i hi => ?_⟩ <;> simpa [hi, hB] using congrFun ha i
  obtain ⟨z, -, hz⟩ := solve Finset.univ fun _ => -1
  have hAz : ∀ i, ∑ j, A i j * z j < 0 := fun i => by simp [hz]
  have hz0 : ∀ i, 0 ≤ z i := by
    have := N (fun i => max (-z i) 0) fun i => by
      rcases le_or_gt 0 (z i) with h | h
      · simp [max_eq_right (neg_nonpos.2 h)]
      refine mul_nonneg (le_max_right _ _) ?_
      have : ∑ j, A i j * -z j ≤ ∑ j, A i j * max (-z j) 0 := Finset.sum_le_sum fun j _ => by
        rcases eq_or_ne i j with rfl | e
        · rw [max_eq_left (by linarith)]
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hOff i j e)
      simp [hz] at this
      linarith
    exact fun i => by simpa using congrFun this i
  have hzp : ∀ i, 0 < z i := fun i => (hz0 i).lt_of_ne fun h => (hAz i).not_ge (Finset.sum_nonneg fun j _ => by
    rcases eq_or_ne i j with rfl | e
    · simp [← h]
    · exact mul_nonneg (hOff i j e) (hz0 j))
  have ex : ∀ (S : Finset (Fin k)) (a : Fin k → ℚ), (∀ i, 0 ≤ a i) → (∀ i, i ∉ S → a i = 0) →
      (∀ i ∈ S, ∑ j, A i j * a j = d i) → ∃ a, OMA.S_arxiv_2101_05338.IsRelZariskiNeg A d a := by
    intro S
    induction S using WellFoundedGT.induction with
    | _ S ih =>
    intro a h0 hout hin
    by_cases h : ∀ i, 0 ≤ d i - ∑ j, A i j * a j
    · exact ⟨a, h0, h, fun i hi => by rw [hin i (Not.imp_symm (hout i) hi.ne'), sub_self]⟩
    obtain ⟨m, hm⟩ := not_forall.1 h
    obtain ⟨a', hout', hin'⟩ := solve (insert m S) d
    refine ih _ (Finset.ssubset_insert fun hc => by simp [hin m hc] at hm) a'
      (fun i => (h0 i).trans (OMA_H_S.cmp A z a a' hOff hzp hAz (fun i hi => ?_) i)) hout' hin'
    by_cases hiS : i ∈ insert m S
    · rw [hin' i hiS]
      rcases Finset.mem_insert.1 hiS with rfl | q
      · linarith
      · rw [hin i q]
    · simp [hout' i hiS, hout i (mt Finset.mem_insert_of_mem hiS)] at hi
  refine ⟨?_, fun a ha => ⟨Finset.sum_eq_zero fun i _ => mul_eq_zero.2 ((ha.1 i).eq_or_lt.imp Eq.symm (ha.2.2 i)),
    fun b r hb hr h => OMA_H_S.cmp (fun i j => (A i j : ℝ)) (fun i => (z i : ℝ)) (fun i => (a i : ℝ)) b
      (fun i j e => by exact_mod_cast hOff i j e) (fun i => by exact_mod_cast hzp i)
      (fun i => by exact_mod_cast hAz i) fun i hi => ?_⟩⟩
  · obtain ⟨a, ha⟩ := ex ∅ 0 (by simp) (by simp) (by simp)
    exact ⟨a, ha, fun y hy => funext fun i => le_antisymm
      (OMA_H_S.cmp A z y a hOff hzp hAz (fun i hi => by linarith [hy.2.2 i (by linarith [ha.1 i]), ha.2.1 i]) i)
      (OMA_H_S.cmp A z a y hOff hzp hAz (fun i hi => by linarith [ha.2.2 i (by linarith [hy.1 i]), hy.2.1 i]) i)⟩
  · have : (d i : ℝ) - ∑ j, (A i j : ℝ) * a j = 0 := by
      exact_mod_cast ha.2.2 i (by exact_mod_cast (hb i).trans_lt hi)
    linarith [h i, hr i]
