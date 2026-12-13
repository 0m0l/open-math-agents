import OMAStatements.S_mo_335396
import Mathlib

lemma OMA.sumsq_pos_335396 {n : ℕ} (h : Fin n → Fin n → ℝ) (hh : h ≠ 0) :
    0 < ∑ i, ∑ j, h i j * h i j := by
  obtain ⟨a, ha⟩ : ∃ a, h a ≠ 0 := by
    by_contra hc; push_neg at hc; exact hh (funext hc)
  obtain ⟨b, hb⟩ : ∃ b, h a b ≠ 0 := by
    by_contra hc; push_neg at hc; exact ha (funext hc)
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  refine ⟨a, Finset.mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
  exact ⟨b, Finset.mem_univ _, mul_self_pos.mpr hb⟩

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  intro n ε hε q R W D
  have hD : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    simp only [D, R, W, q]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have htot : ∀ ξ h, ∑ i, ∑ j, h i j * D ξ h i j = q ξ * ∑ i, ∑ j, h i j * h i j := by
    intro ξ h
    simp only [hD]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨hD, ⟨?_, ?_⟩, ?_⟩
  · intro H i
    rcases hε i with h1 | h1
    · exact h1
    · exfalso
      set ξ : Fin n → ℝ := fun k => if k = i then 1 else 0 with hξ
      have hξ0 : ξ ≠ 0 := by
        intro h0; have := congrFun h0 i; simp [hξ] at this
      have hq : q ξ = -1 := by
        simp only [q, hξ]
        have : ∀ k, ε k * (if k = i then (1 : ℝ) else 0) ^ 2 = if k = i then ε i else 0 := by
          intro k; by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_ite_eq']
        simp [h1]
      set h : Fin n → Fin n → ℝ := fun a b => ξ a * ξ b with hh
      have hsym : ∀ a b, h a b = h b a := fun a b => by simp only [hh]; ring
      have hne : h ≠ 0 := by
        intro h0; have := congrFun (congrFun h0 i) i; simp [hh, hξ] at this
      have := H ξ hξ0 h hsym hne
      rw [htot, hq] at this
      have := OMA.sumsq_pos_335396 h hne
      linarith
  · intro hall ξ hξ h _ hh
    rw [htot]
    apply mul_pos _ (OMA.sumsq_pos_335396 h hh)
    simp only [q, hall, one_mul]
    obtain ⟨a, ha⟩ : ∃ a, ξ a ≠ 0 := by
      by_contra hc; push_neg at hc; exact hξ (funext hc)
    apply Finset.sum_pos' (fun k _ => sq_nonneg _)
    exact ⟨a, Finset.mem_univ _, by positivity⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      intro h; subst h; rw [hi] at hj; norm_num at hj
    refine ⟨fun k => if k = i ∨ k = j then 1 else 0, ?_, ?_⟩
    · intro h0; have := congrFun h0 i; simp at this
    · simp only [q]
      have : ∀ k, ε k * (if k = i ∨ k = j then (1 : ℝ) else 0) ^ 2 =
          (if k = i then ε i else 0) + (if k = j then ε j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp [hi, hj]
