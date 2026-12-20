import OMAReductions.R_oeis_a055176_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a055176

private theorem two_mem (n : ℕ) : 2 ∈ stage n := by
  induction n with
  | zero => simp [stage]
  | succ n ih => exact List.mem_append_left _ ih

private theorem count_mem (n : ℕ) : (stage n).count 2 ∈ stage (n + 1) := by
  have h : (stage n).count 2 ∈ nextSegment (stage n) := by
    unfold nextSegment
    apply List.mem_flatMap.mpr
    exact ⟨2, by simpa using two_mem n, by simp⟩
  exact List.mem_append_right _ h

private theorem count_strict : StrictMono (fun n => (stage n).count 2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : 2 ∈ nextSegment (stage n) := by
    unfold nextSegment
    apply List.mem_flatMap.mpr
    exact ⟨2, by simpa using two_mem n, by simp⟩
  have hp := List.count_pos_iff.mpr h
  simpa [stage, List.count_append] using
    (show (stage n).count 2 < (stage n).count 2 + (nextSegment (stage n)).count 2 by omega)

private theorem stage_mono {i k : ℕ} (h : i ≤ k) : ∀ {x : ℕ}, x ∈ stage i → x ∈ stage k := by
  induction k, h using Nat.le_induction with
  | base => exact fun hx => hx
  | succ k h ih => exact fun hx => List.mem_append_left _ (ih hx)

private theorem many (n : ℕ) : n < (stage (n + 1)).eraseDups.length := by
  classical
  let f := fun i => (stage i).count 2
  have hs : (Finset.range (n + 1)).image f ⊆ (stage (n + 1)).toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i + 1 ≤ n + 1 := by simpa using (Finset.mem_range.mp hi)
    exact List.mem_toFinset.mpr (stage_mono hi' (count_mem i))
  have hc := Finset.card_le_card hs
  have he : (stage (n + 1)).toFinset.card ≤ (stage (n + 1)).eraseDups.length := by
    have h := (stage (n + 1)).eraseDups.toFinset_card_le
    have heq : (stage (n + 1)).eraseDups.toFinset = (stage (n + 1)).toFinset := by
      ext x
      simp
    rwa [heq] at h
  rw [Finset.card_image_of_injective _ count_strict.injective, Finset.card_range] at hc
  omega

private theorem stage_pos (n : ℕ) : ∀ x ∈ stage n, 0 < x := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
      have hy' : y ∈ stage n := by simpa using hy
      simp at hx
      rcases hx with h | h
      · simpa [h] using ih y hy'
      · subst x
        exact List.count_pos_iff.mpr hy'

theorem OMA.solution : OMA.R_oeis_a055176_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (stage (sInf {k : ℕ | n - 1 < (stage k).eraseDups.length})).eraseDups.getD (n - 1) 0
  have he : {k : ℕ | n - 1 < (stage k).eraseDups.length}.Nonempty :=
    ⟨n + 1, lt_of_le_of_lt (Nat.sub_le n 1) (many n)⟩
  have hi := Nat.sInf_mem he
  rw [List.getD_eq_getElem _ _ hi]
  apply stage_pos
  exact List.mem_eraseDups.mp (List.getElem_mem hi)

