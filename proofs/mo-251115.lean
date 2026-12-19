import OMAStatements.S_mo_251115
import Mathlib

open OMA.S_mo_251115

theorem k1 {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hw : Feasible w) (i : Fin n) (hm : ∀ j, x i ≤ x j) :
    x i ≤ obj x w ∧ (obj x w ≤ x i → ∃ j, w = Pi.single j 1 ∧ x j = x i) := by
  have h1 : ∀ k, w k ≤ 1 := fun k => by
    nlinarith [hw.1 k, hw.2 ▸ Finset.single_le_sum (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k)]
  have ht : ∀ k ∈ Finset.univ, 0 ≤ w k * (1 - w k) * x k + w k ^ 2 * (x k - x i) := fun k _ => by
    have := hw.1 k
    have := h1 k
    have := hm k
    have := hx k
    positivity
  have e : ∑ k, (w k * (1 - w k) * x k + w k ^ 2 * (x k - x i)) = obj x w - x i := by
    rw [obj, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) (hx k).le)]
    simp only [show ∀ k, w k * (1 - w k) * x k + w k ^ 2 * (x k - x i) = w k * x k - w k ^ 2 * x i from fun k => by ring, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
  refine ⟨by linarith [Finset.sum_nonneg ht], fun h => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg ht).1 (by linarith [Finset.sum_nonneg ht])
  have h01 : ∀ k, (w k = 0 ∨ w k = 1) ∧ (w k = 1 → x k = x i) := fun k => by
    have e1 := hz k (Finset.mem_univ k)
    have a : w k * (1 - w k) * x k = 0 := by nlinarith [mul_nonneg (mul_nonneg (hw.1 k) (sub_nonneg.2 (h1 k))) (hx k).le, mul_nonneg (sq_nonneg (w k)) (sub_nonneg.2 (hm k))]
    refine ⟨?_, fun h => by simp [h] at e1; linarith⟩
    rcases mul_eq_zero.1 a with a | a
    · rcases mul_eq_zero.1 a with a | a
      · exact .inl a
      · exact .inr (by linarith)
    · linarith [hx k]
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    simpa [h] using hw.2
  have hj1 := (h01 j).1.resolve_left hj
  refine ⟨j, funext fun k => ?_, (h01 j).2 hj1⟩
  by_cases hk : k = j
  · simp [hk, hj1]
  rw [Pi.single_apply, if_neg hk]
  refine (h01 k).1.resolve_right fun h => ?_
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, k}) (fun l _ _ => sq_nonneg (w l))
  rw [Finset.sum_pair (Ne.symm hk), hw.2, hj1, h] at this
  norm_num at this

theorem k2 {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hw : Feasible w) :
    ((∀ v, Feasible v → obj x w ≤ obj x v) ↔ ∃ i, w = Pi.single i 1 ∧ ∀ j, |x i| ≤ |x j|) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (by rintro rfl; simp [Feasible] at hw)⟩⟩
  obtain ⟨i, hm⟩ := Finite.exists_min x
  have hf : ∀ j, Feasible (Pi.single j (1 : ℝ)) ∧ obj x (Pi.single j 1) = x j := fun j =>
    ⟨⟨fun k => by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp [Pi.single_apply]⟩, by simp [obj, Pi.single_apply, abs_of_pos (hx j)]⟩
  simp only [abs_of_pos (hx _)]
  constructor
  · intro h
    obtain ⟨j, rfl, e⟩ := (k1 hx hw i hm).2 ((h _ (hf i).1).trans (hf i).2.le)
    exact ⟨j, rfl, fun k => e ▸ hm k⟩
  · rintro ⟨j, rfl, hj⟩ v hv
    exact (hf j).2 ▸ (k1 hx hv j hj).1

theorem OMA.solution : type_of% @OMA.S_mo_251115.main := by
  intro n x
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨?_, fun _ ⟨v, _, hv⟩ => hv ▸ abs_nonneg _⟩, fun hs w hw => ?_⟩
  · rcases hi.lt_or_eq with hi | hi
    · have hij : i ≠ j := by rintro rfl; linarith
      obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = x j ^ 2 + x i ^ 2 := ⟨_, Real.sqrt_pos.2 (by nlinarith), Real.sq_sqrt (by positivity)⟩
      have hs := Fintype.sum_eq_add i j hij (f := fun k => (if k = i then x j / r else if k = j then -x i / r else 0) ^ 2) (fun k ⟨h1, h2⟩ => by simp [h1, h2])
      have ho := Fintype.sum_eq_add i j hij (f := fun k => (if k = i then x j / r else if k = j then -x i / r else 0) * x k) (fun k ⟨h1, h2⟩ => by simp [h1, h2])
      refine ⟨fun k => if k = i then x j / r else if k = j then -x i / r else 0, ⟨fun k => ?_, ?_⟩, ?_⟩
      · dsimp only
        split_ifs
        · exact div_nonneg hj hr.le
        · exact div_nonneg (by linarith) hr.le
        · rfl
      · simp only at hs ⊢
        rw [hs]
        simp [hij.symm]
        field_simp
        linarith
      · simp only [obj] at ho ⊢
        rw [ho]
        simp [hij.symm]
        field_simp
        ring
    · exact ⟨Pi.single i 1, ⟨fun k => by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp [Pi.single_apply]⟩, by simp [obj, Pi.single_apply, hi]⟩
  · rcases hs with hp | hn
    · exact k2 hp hw
    · simpa [obj, Finset.sum_neg_distrib, abs_neg] using k2 (x := -x) (fun i => neg_pos.2 (hn i)) hw
