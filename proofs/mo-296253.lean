import OMAStatements.S_mo_296253

open OMA.S_mo_296253

namespace OMA.P_mo_296253

lemma entry_through {k n : ℕ} (p : Equiv.Perm (Fin k)) (a b : Fin k → Fin n) :
    entry (through p) a b = if (∀ i, b (p i) = a i) then 1 else 0 := by
  unfold entry
  have hc : (∀ v, Sum.elim a b ((through p).val v) = Sum.elim a b v) ↔ ∀ i, b (p i) = a i := by
    constructor
    · intro h i
      simpa [through] using h (Sum.inl i)
    · intro h v
      cases v with
      | inl i => simpa [through] using h i
      | inr j => simpa [through] using (h (p.symm j)).symm
  exact if_congr hc rfl rfl

lemma through_inj {k : ℕ} {p q : Equiv.Perm (Fin k)} (h : through p = through q) : p = q := by
  refine Equiv.ext fun i => ?_
  have := congrArg (fun d : Diagram k => d.val (Sum.inl i)) h
  simpa [through] using this

lemma key {k n : ℕ} (hnk : n < k) (a b : Fin k → Fin n) :
    ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b = 0 := by
  obtain ⟨i, j, hij, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simpa using hnk)
  have hτ : ∀ x, b (Equiv.swap i j x) = b x := by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact hb.symm
    · rw [h2]; exact hb
    · rfl
  set S := ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b with hS
  have hS2 : S = ∑ p : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign (Equiv.swap i j * p) : ℤ) : ℚ) * entry (through (Equiv.swap i j * p)) a b :=
    (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
      (fun p => ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b)).symm
  have hS3 : S = -S := by
    nth_rewrite 1 [hS2]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, entry_through, entry_through]
    have hc : (∀ x, b ((Equiv.swap i j * p) x) = a x) ↔ ∀ x, b (p x) = a x := by
      simp only [Equiv.Perm.mul_apply, hτ]
    rw [if_congr hc rfl rfl]
    split_ifs <;> simp
  linarith

end OMA.P_mo_296253

theorem OMA.solution : type_of% @OMA.S_mo_296253.main := by
  intro n k hnk
  constructor
  · have h1 : antisym k (through 1) = 1 := by
      classical
      unfold antisym
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
      · simp
      · intro p _ hp
        rw [Finsupp.single_apply, if_neg]
        intro h
        exact hp (OMA.P_mo_296253.through_inj h)
      · simp
    intro h
    rw [h] at h1
    simp at h1
  · intro e
    unfold antisym
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    simp only [Finsupp.sum_single_index, zero_mul]
    unfold pairing
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, OMA.P_mo_296253.key hnk a b, zero_mul]
