import OMAReductions.R_oeis_a354687_R1

-- Source: Scott R. Shannon, OEIS A354687.
-- Credit: Sudharsan Rajendiran (statement), @eltociear (R1 and the large multiple argument).
open OMA.S_oeis_a354687

private theorem cap (l : List ℕ) : ∃ b : ℕ, ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max a b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_max_left _ _
    · exact (hb x hm).trans (le_max_right _ _)

private theorem step_admissible (l : List ℕ) (hh : 2 ≤ l.getD 0 0) :
    2 ≤ next l ∧ next l ∉ l := by
  let h := l.getD 0 0
  have hp : 0 < h := by unfold h; omega
  obtain ⟨b, hb⟩ := cap (l ++ diffs l)
  let S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k h ∧
    Int.natAbs ((k : ℤ) - h) ∉ diffs l}
  have witness : S.Nonempty := by
    let k := (b+1)*h + h
    have big : b < (b+1)*h := by
      have := Nat.mul_le_mul_left (b+1) hp
      omega
    have hk : h ∣ k := dvd_add (dvd_mul_left _ _) (dvd_refl _)
    refine ⟨k, by unfold k; omega, ?_, ?_, ?_⟩
    · intro hm
      have := hb k (List.mem_append.mpr (.inl hm))
      unfold k at *
      omega
    · rw [Nat.gcd_eq_right hk]
      exact hh
    · intro hm
      have := hb _ (List.mem_append.mpr (.inr hm))
      unfold k at *
      omega
  have hm : next l ∈ S := Nat.sInf_mem witness
  exact ⟨hm.2.2.1.trans_le (Nat.le_of_dvd hm.1 (Nat.gcd_dvd_left _ _)), hm.2.1⟩

private theorem front (n : ℕ) : 2 ≤ (terms n).getD 0 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact (step_admissible _ ih).1

private theorem size (n : ℕ) : (terms n).reverse.length = n + 2 := by
  simp only [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih, Nat.add_assoc]

private theorem positive_terms (n : ℕ) : ∀ x ∈ terms n, 1 ≤ x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hm
    · exact le_trans (by decide : 1 ≤ 2) (step_admissible _ (front n)).1
    · exact ih x hm

theorem OMA.solution : OMA.R_oeis_a354687_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  have hi : n - 1 < (terms n).reverse.length := by rw [size]; omega
  rw [a, if_neg (by omega : n ≠ 0), List.getD_eq_getElem _ _ hi]
  exact positive_terms n _ (List.mem_reverse.mp (List.getElem_mem hi))
