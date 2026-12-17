import OMAStatements.S_mo_309424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => hp i j
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hp i j
  have hq0 : ∀ a, 0 ≤ q a := fun a => mul_nonneg (hr0 a.1) (hc0 a.2)
  have hsumc : ∑ j, c j = 1 := ht
  have hsumr : ∑ i, r i = 1 := by
    show ∑ i, ∑ j, p i j = 1
    rw [Finset.sum_comm]; exact ht
  have hterm : ∀ a : S, 0 ≤ (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val :=
    fun a => div_nonneg (sq_nonneg _) (hq0 _)
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro h i j
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm a)).mp h
      by_cases hq : 0 < q (i, j)
      · have := hz ⟨(i, j), hq⟩ (Finset.mem_univ _)
        simp only at this
        rw [div_eq_zero_iff] at this
        rcases this with h' | h'
        · have : p i j - q (i, j) = 0 := by simpa using h'
          have : p i j = q (i, j) := by linarith
          exact this
        · linarith
      · have hq' : r i * c j = 0 := le_antisymm (not_lt.mp hq) (hq0 (i, j))
        rcases mul_eq_zero.mp hq' with h' | h'
        · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp h' j (Finset.mem_univ _)
          rw [this, hq']
        · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i j)).mp h' i (Finset.mem_univ _)
          rw [this, hq']
    · intro h
      apply Finset.sum_eq_zero
      intro a _
      have : p a.val.1 a.val.2 = q a.val := h _ _
      rw [this, sub_self]; simp
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro a _
    have hqa : 0 < q a.val := a.2
    have hs : Real.sqrt (q a.val) ^ 2 = q a.val := Real.sq_sqrt hqa.le
    simp only [embed, PiLp.toLp_apply]
    rw [Real.dist_eq, sq_abs]
    calc (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val
        = q a.val * ((p a.val.1 a.val.2 - q a.val) / q a.val) ^ 2 := by
          field_simp
      _ = Real.sqrt (q a.val) ^ 2 * (p a.val.1 a.val.2 / q a.val - 1) ^ 2 := by
          rw [hs]; congr 2; field_simp
      _ = _ := by ring
  · rw [h2]
    constructor
    · intro h
      exact ⟨r, hr0, hsumr, fun i j => by rw [h i j]; ring⟩
    · rintro ⟨v, -, -, hv⟩ i j
      have hri : r i = v i := by
        show ∑ j, p i j = v i
        simp_rw [hv i]
        rw [← Finset.sum_mul, hsumc, one_mul]
      rw [hv i j, hri]; ring
  · intro l u hl hu hb
    constructor
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) a.2 (hb a).2
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1
