import OMAStatements.S_arxiv_2101_05338
import Mathlib

namespace OMA_H_S

theorem cmp {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}
    (A : Fin k → Fin k → K) (hOff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (z : Fin k → K) (hz : ∀ i, 0 < z i) (hAz : ∀ i, ∑ j, A i j * z j < 0)
    (x : Fin k → K) (hx : ∀ i, 0 < x i → 0 ≤ ∑ j, A i j * x j) : ∀ i, x i ≤ 0 := by
  intro i
  by_contra hi
  push Not at hi
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => x j / z j) ⟨i, Finset.mem_univ i⟩
  have ht : 0 < x m / z m := lt_of_lt_of_le (div_pos hi (hz i)) (hm i (Finset.mem_univ i))
  have hxm : x m = x m / z m * z m := (div_mul_cancel₀ _ (hz m).ne').symm
  have hxm0 : 0 < x m := by rw [hxm]; exact mul_pos ht (hz m)
  have h1 : ∑ j, A m j * x j ≤ ∑ j, A m j * (x m / z m * z j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : m = j
    · subst h; rw [← hxm]
    · apply mul_le_mul_of_nonneg_left _ (hOff m j h)
      exact (div_le_iff₀ (hz j)).1 (hm j (Finset.mem_univ j))
  have h2 : ∑ j, A m j * (x m / z m * z j) = x m / z m * ∑ j, A m j * z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have h3 := mul_neg_of_pos_of_neg ht (hAz m)
  exact absurd (hx m hxm0) (not_le.2 (by linarith))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_05338.main := by
  intro k A d _ hNeg hOff
  classical
  have solve : ∀ (S : Finset (Fin k)) (c : Fin k → ℚ), ∃ a : Fin k → ℚ,
      (∀ i, i ∉ S → a i = 0) ∧ (∀ i ∈ S, ∑ j, A i j * a j = c i) := by
    intro S c
    let B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => if i ∈ S then A i j else if i = j then 1 else 0
    have hB : ∀ x i, B.mulVec x i = if i ∈ S then ∑ j, A i j * x j else x i := by
      intro x i
      by_cases h : i ∈ S <;> simp [B, Matrix.mulVec, dotProduct, h]
    have hdet : B.det ≠ 0 := by
      intro h
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      have key : ∀ i, v i * ∑ j, A i j * v j = 0 := by
        intro i
        have := congrFun hv0 i
        rw [hB] at this
        split_ifs at this with hi
        · rw [this]; simp
        · rw [this]; simp
      have := hNeg v hv
      have e : ∑ i, ∑ j, v i * A i j * v j = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [← key i, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith
    let a := B⁻¹.mulVec (fun i => if i ∈ S then c i else 0)
    have ha : B.mulVec a = fun i => if i ∈ S then c i else 0 := by
      simp only [a]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    refine ⟨a, fun i hi => ?_, fun i hi => ?_⟩
    · have := congrFun ha i
      rw [hB] at this
      simpa [hi] using this
    · have := congrFun ha i
      rw [hB] at this
      simpa [hi] using this
  obtain ⟨z, _, hz⟩ := solve Finset.univ (fun _ => -1)
  have hAz : ∀ i, ∑ j, A i j * z j < 0 := fun i => by
    rw [hz i (Finset.mem_univ i)]; norm_num
  have hz0 : ∀ i, 0 ≤ z i := by
    by_contra h
    push Not at h
    obtain ⟨i0, hi0⟩ := h
    let u : Fin k → ℚ := fun i => max (-z i) 0
    have hu : u ≠ 0 := by
      intro h
      have := congrFun h i0
      simp only [u, Pi.zero_apply] at this
      have := le_max_left (-z i0) 0
      linarith
    have h1 := hNeg u hu
    have h2 : 0 ≤ ∑ i, ∑ j, u i * A i j * u j := by
      apply Finset.sum_nonneg
      intro i _
      have e : ∑ j, u i * A i j * u j = u i * ∑ j, A i j * u j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e]
      by_cases hi : z i < 0
      · apply mul_nonneg (le_max_right _ _)
        have hle : ∑ j, A i j * (-z j) ≤ ∑ j, A i j * u j := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h : i = j
          · subst h
            have : u i = -z i := max_eq_left (by linarith)
            rw [this]
          · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hOff i j h)
        have : ∑ j, A i j * (-z j) = -∑ j, A i j * z j := by
          simp [mul_neg, Finset.sum_neg_distrib]
        have := hAz i
        linarith
      · have : u i = 0 := max_eq_right (by linarith [not_lt.1 hi])
        simp [this]
    linarith
  have hzp : ∀ i, 0 < z i := by
    intro i
    refine lt_of_le_of_ne (hz0 i) (fun h => ?_)
    have : 0 ≤ ∑ j, A i j * z j := by
      apply Finset.sum_nonneg
      intro j _
      by_cases e : i = j
      · subst e; rw [← h]; simp
      · exact mul_nonneg (hOff i j e) (hz0 j)
    exact absurd (hAz i) (not_lt.2 this)
  have ex : ∀ (n : ℕ) (S : Finset (Fin k)) (a : Fin k → ℚ), (Finset.univ \ S).card = n →
      (∀ i, 0 ≤ a i) → (∀ i, i ∉ S → a i = 0) → (∀ i ∈ S, d i - ∑ j, A i j * a j = 0) →
      ∃ a, OMA.S_arxiv_2101_05338.IsRelZariskiNeg A d a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S a hn h0 hout hin
      by_cases h : ∀ i, 0 ≤ d i - ∑ j, A i j * a j
      · refine ⟨a, h0, h, fun i hi => hin i ?_⟩
        by_contra hc
        rw [hout i hc] at hi
        exact lt_irrefl _ hi
      · push Not at h
        obtain ⟨m, hm⟩ := h
        have hmS : m ∉ S := fun hc => by rw [hin m hc] at hm; exact lt_irrefl _ hm
        obtain ⟨a', hout', hin'⟩ := solve (insert m S) d
        have hge : ∀ i, a i - a' i ≤ 0 := by
          apply OMA_H_S.cmp A hOff z hzp hAz
          intro i hi
          have hiS : i ∈ insert m S := by
            by_contra hc
            rw [hout' i hc, hout i (fun q => hc (Finset.mem_insert_of_mem q))] at hi
            simp at hi
          have e : ∑ j, A i j * (a j - a' j) = ∑ j, A i j * a j - d i := by
            simp only [mul_sub, Finset.sum_sub_distrib, hin' i hiS]
          rw [e]
          rcases Finset.mem_insert.1 hiS with q | q
          · subst q; linarith
          · have := hin i q; linarith
        refine ih _ ?_ (insert m S) a' rfl (fun i => by linarith [hge i, h0 i]) hout'
          (fun i hi => by rw [hin' i hi]; ring)
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (subset_refl _) (Finset.subset_insert _ _))]
        exact ⟨m, by simp [hmS], by simp⟩
  have comp : ∀ a, OMA.S_arxiv_2101_05338.IsRelZariskiNeg A d a → ∀ b r : Fin k → ℝ,
      (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ r i) →
      (∀ i, 0 ≤ (d i : ℝ) - ∑ j, (A i j : ℝ) * b j - r i) → ∀ i, (a i : ℝ) ≤ b i := by
    intro a ha b r hb hr h i
    have := OMA_H_S.cmp (K := ℝ) (fun i j => (A i j : ℝ))
      (fun i j e => by exact_mod_cast hOff i j e) (fun i => (z i : ℝ))
      (fun i => by exact_mod_cast hzp i) (fun i => by exact_mod_cast hAz i)
      (fun i => (a i : ℝ) - b i) (by
        intro i hi
        have hai : 0 < a i := by
          have : (0:ℝ) < a i := by linarith [hb i]
          exact_mod_cast this
        have e1 : (d i : ℝ) - ∑ j, (A i j : ℝ) * (a j : ℝ) = 0 := by
          exact_mod_cast ha.2.2 i hai
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith [h i, hr i]) i
    linarith
  refine ⟨?_, fun a ha => ⟨?_, comp a ha⟩⟩
  · obtain ⟨a, ha⟩ := ex _ ∅ 0 rfl (by simp) (by simp) (by simp)
    refine ⟨a, ha, fun a' ha' => ?_⟩
    have le : ∀ x y, OMA.S_arxiv_2101_05338.IsRelZariskiNeg A d x →
        OMA.S_arxiv_2101_05338.IsRelZariskiNeg A d y → ∀ i, x i ≤ y i := by
      intro x y hx hy i
      have := comp x hx (fun j => (y j : ℝ)) 0 (fun j => by exact_mod_cast hy.1 j) (by simp)
        (fun j => by
          have : (0:ℝ) ≤ (d j : ℝ) - ∑ l, (A j l : ℝ) * (y l : ℝ) := by exact_mod_cast hy.2.1 j
          simpa using this) i
      exact_mod_cast this
    funext i
    exact le_antisymm (le a' a ha' ha i) (le a a' ha ha' i)
  · apply Finset.sum_eq_zero
    intro i _
    rcases (ha.1 i).lt_or_eq with h | h
    · rw [ha.2.2 i h, mul_zero]
    · rw [← h, zero_mul]
