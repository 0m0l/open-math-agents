import OMAReductions.R_oeis_a253279_R1

-- Credit: @qwe75983

/-!
# Greedy filling of the A253279 spiral

After segment five each edge stays at least two units from the origin
in one coordinate. Thus a nonpreset step never has to share a factor
with 1. A large factorial works simultaneously for all known neighbors.
-/

open OMA.S_oeis_a253279

namespace A253279

private def corner (m : ℕ) : ℤ × ℤ :=
  let z : ℤ := ↑(m / 4)
  if m % 4 = 0 then (-z, z)
  else if m % 4 = 1 then (z + 1, z)
  else if m % 4 = 2 then (z + 1, -(z + 1))
  else (-(z + 1), -(z + 1))

private theorem segment (m : ℕ) :
    steps (m + 1) = steps m ++ List.replicate ((m + 2) / 2) (dir (m + 1)) := by
  simp [steps, List.range_succ]

private theorem directions (m : ℕ) :
    (m % 4 = 0 ∧ (m + 1) % 4 = 1) ∨ (m % 4 = 1 ∧ (m + 1) % 4 = 2) ∨
    (m % 4 = 2 ∧ (m + 1) % 4 = 3) ∨ (m % 4 = 3 ∧ (m + 1) % 4 = 0) := by omega

private theorem endpoint (m : ℕ) : (steps m).sum = corner m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [segment, List.sum_append, ih, List.sum_replicate]
    rcases directions m with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;>
      simp [Prod.ext_iff, dir, corner, h, k] <;> omega

private theorem away (m j : ℕ) (hm : 5 ≤ m) :
    ¬ Adj (0, 0) (corner m + j • dir (m + 1)) := by
  intro h
  let z := corner m + j • dir (m + 1)
  change |(0 : ℤ) - z.1| + |(0 : ℤ) - z.2| = 1 at h
  simp only [zero_sub, abs_neg] at h
  have bounds : -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1 := by
    have := le_abs_self z.1
    have := le_abs_self z.2
    have := neg_le_abs z.1
    have := neg_le_abs z.2
    omega
  rcases directions m with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ <;>
    simp [z, dir, corner, e, k] at bounds <;> omega

private theorem outside (m k : ℕ) (hm : 5 ≤ m) (hk : 9 ≤ k) :
    ¬ Adj (0, 0) (((steps m).take k).sum) := by
  induction hm with
  | refl =>
    rw [List.take_of_length_le (show (steps 5).length ≤ k from
      (show (steps 5).length ≤ 9 by decide).trans hk)]
    unfold Adj
    decide
  | @step m h ih =>
    rw [segment]
    by_cases b : k ≤ (steps m).length
    · rwa [List.take_append_of_le_length b]
    rw [List.take_append, List.take_of_length_le (by omega : (steps m).length ≤ k),
      List.take_replicate, List.sum_append, List.sum_replicate, endpoint]
    exact away _ _ h

private theorem origin (n : ℕ) (hn : 3 ≤ n) (hp : preset n = 0) :
    ¬ Adj (pos 1) (pos n) := by
  by_cases h : n ≤ 9
  · unfold Adj
    interval_cases n <;> first | decide | exact absurd hp (by decide)
  exact outside n (n - 1) (by omega) (by omega)

private def Good (l : List ℕ) : Prop :=
  2 ≤ l.length ∧ l.getD 0 0 = 1 ∧ ∀ i, 0 < i → i < l.length → 1 < l.getD i 0

private theorem available (l : List ℕ) (hl : Good l) :
    1 < OMA.S_oeis_a253279.next l := by
  obtain ⟨len, one, rest⟩ := hl
  unfold OMA.S_oeis_a253279.next
  by_cases h : preset (l.length + 1) ≠ 0
  · rw [if_pos h]
    unfold preset at h ⊢
    split_ifs at h ⊢ <;> omega
  rw [if_neg h]
  have hp := not_not.mp h
  have big : l.sum + 5 < (l.sum + 6).factorial := Nat.self_le_factorial _
  have ex : {m : ℕ | 0 < m ∧ m ∉ l ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
      ∀ q : ℕ, 1 ≤ q → q ≠ l.length + 1 → Adj (pos q) (pos (l.length + 1)) →
        val l q ≠ 0 → 1 < Nat.gcd m (val l q)}.Nonempty := by
    refine ⟨(l.sum + 6).factorial, by omega, ?_, by omega, by omega, by omega, ?_⟩
    · intro hm
      have := List.le_sum_of_mem hm
      omega
    intro q hq _ adj nz
    have bounds : 1 < val l q ∧ val l q ≤ l.sum + 6 := by
      have ne : q ≠ 1 := by
        rintro rfl
        exact origin _ (by omega) hp adj
      rw [val, if_neg (by omega)] at nz ⊢
      by_cases hq' : q ≤ l.length
      · rw [if_pos hq']
        have b : q - 1 < l.length := by omega
        refine ⟨rest _ (by omega) b, ?_⟩
        rw [List.getD_eq_getElem _ 0 b]
        exact (List.le_sum_of_mem (List.getElem_mem b)).trans (Nat.le_add_right _ _)
      · rw [if_neg hq'] at nz ⊢
        unfold preset at nz ⊢
        split_ifs at nz ⊢ <;> omega
    rw [Nat.gcd_eq_right (Nat.dvd_factorial (Nat.zero_lt_of_lt bounds.1) bounds.2)]
    exact bounds.1
  have mem : 1 ∈ l := by
    rw [List.getD_eq_getElem _ 0 (by omega : 0 < l.length)] at one
    exact one ▸ List.getElem_mem (by omega : 0 < l.length)
  have pos := (Nat.sInf_mem ex).1
  have ne := ne_of_mem_of_not_mem mem (Nat.sInf_mem ex).2.1
  omega

private theorem history (n : ℕ) : Good (build n) ∧ (build n).length = n + 2 := by
  induction n with
  | zero =>
    refine ⟨⟨by decide, rfl, ?_⟩, rfl⟩
    intro i hi b
    change i < 2 at b
    have : i = 1 := by omega
    subst i
    decide
  | succ n ih =>
    obtain ⟨hl, len⟩ := ih
    have large := available _ hl
    obtain ⟨_, one, rest⟩ := hl
    rw [build]
    refine ⟨⟨by simp [len], ?_, ?_⟩, by simp [len]⟩
    · rw [List.getD_append _ _ _ _ (by omega : 0 < (build n).length), one]
    intro i hi b
    by_cases h : i < (build n).length
    · rw [List.getD_append _ _ _ _ h]
      exact rest _ hi h
    · rw [List.getD_eq_getElem _ 0 b, List.getElem_append_right (Nat.le_of_not_lt h)]
      simp only [List.length_append, List.length_singleton] at b
      have he : i = (build n).length := by omega
      subst i
      simpa using large

end A253279

theorem OMA.solution : OMA.R_oeis_a253279_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (build n).getD (n - 1) 0
  obtain ⟨⟨_, one, rest⟩, len⟩ := A253279.history n
  by_cases h : n - 1 = 0
  · rw [h, one]
  exact Nat.le_of_lt (rest _ (by omega) (by omega))
