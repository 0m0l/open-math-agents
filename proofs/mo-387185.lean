import OMAStatements.S_mo_387185
import Mathlib
open OMA.S_mo_387185 in
theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  have hrow : ∀ (v : Fin (m+1) → ℤ) (i : Fin m),
      (A m).mulVec v i = v (Fin.succ i) - 2 * v (Fin.castSucc i) := by
    intro v i
    have hne : Fin.castSucc i ≠ Fin.succ i := Fin.castSucc_lt_succ.ne
    have : ∀ j, A m i j * v j =
        (if j = Fin.castSucc i then -2 * v j else 0) + (if j = Fin.succ i then v j else 0) := by
      intro j
      simp only [A]
      by_cases h1 : j = Fin.castSucc i
      · subst h1; simp [hne]
      · by_cases h2 : j = Fin.succ i
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    simp only [Matrix.mulVec, dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hker : ∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 → v = v 0 • g m := by
    intro v hv
    have hs : ∀ i : Fin m, v (Fin.succ i) = 2 * v (Fin.castSucc i) := by
      intro i
      have := congrFun hv i
      rw [hrow] at this
      simp at this
      linarith
    have key : ∀ k (hk : k < m + 1), v ⟨k, hk⟩ = v 0 * 2 ^ k := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have h1 := hs ⟨k, by omega⟩
        have e1 : (Fin.succ ⟨k, by omega⟩ : Fin (m+1)) = ⟨k+1, hk⟩ := rfl
        have e2 : (Fin.castSucc ⟨k, by omega⟩ : Fin (m+1)) = ⟨k, by omega⟩ := rfl
        rw [e1, e2, ih (by omega)] at h1
        rw [h1]; ring
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, g]
    exact key i.val i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    calc (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card
        ≤ ({Fin.castSucc i, Fin.succ i} : Finset (Fin (m+1))).card := by
          apply Finset.card_le_card
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          simp only [A] at hj'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push Not at h
          simp [h.1, h.2] at hj'
      _ ≤ 2 := Finset.card_le_two
  · intro j
    calc (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card
        ≤ (Finset.univ.filter (fun i : Fin m => i.val = j.val) ∪
            Finset.univ.filter (fun i : Fin m => i.val + 1 = j.val)).card := by
          apply Finset.card_le_card
          intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [A] at hi'
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : j = Fin.castSucc i
          · left; rw [h1]; rfl
          · by_cases h2 : j = Fin.succ i
            · right; rw [h2]; rfl
            · simp [h1, h2] at hi'
      _ ≤ 1 + 1 := by
          refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_) <;>
          · apply Finset.card_le_one.mpr
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
  · intro v hv
    exact ⟨v 0, hker v hv⟩
  · intro v hv hne
    have hv' := hker v hv
    have h0 : v 0 ≠ 0 := by
      intro h; apply hne; rw [hv', h, zero_smul]
    have hl : (v (Fin.last m)) ^ 2 ≥ 4 ^ m := by
      rw [hv']
      simp only [Pi.smul_apply, smul_eq_mul, g, Fin.val_last]
      have : (1:ℤ) ≤ v 0 ^ 2 := by
        have := sq_pos_of_ne_zero h0
        omega
      have e : (v 0 * 2 ^ m) ^ 2 = v 0 ^ 2 * 4 ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      rw [e]
      have : (0:ℤ) ≤ 4 ^ m := by positivity
      nlinarith
    calc (∑ i : Fin (m+1), (v i)^2) ≥ (v (Fin.last m))^2 :=
          Finset.single_le_sum (f := fun i => (v i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
      _ ≥ 4 ^ m := hl
  · funext i
    rw [hrow]
    simp [g, pow_succ]
    ring
