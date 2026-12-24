import OMAReductions.R_oeis_a055182_R1

open OMA.S_oeis_a055182

private lemma mem_stage_of_le {m k x : ℕ} (h : m ≤ k) (hx : x ∈ stage m) : x ∈ stage k := by
  induction h with
  | refl => exact hx
  | step _ ih =>
    simp only [stage, List.mem_append]
    exact Or.inl ih

private lemma four_mem_stage (k : ℕ) : 4 ∈ stage k :=
  mem_stage_of_le (Nat.zero_le k) (by simp [stage])

private lemma stage_pos (k x : ℕ) (hx : x ∈ stage k) : 1 ≤ x := by
  induction k generalizing x with
  | zero =>
    simp only [stage, List.mem_singleton] at hx
    omega
  | succ k ih =>
    simp only [stage, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · simp only [nextSegment, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨y, hy, rfl | rfl⟩
      · exact ih x (List.mem_eraseDups.mp hy)
      · exact List.count_pos_iff.mpr (List.mem_eraseDups.mp hy)

private lemma count_four_lt_succ (k : ℕ) :
    (stage k).count 4 < (stage (k + 1)).count 4 := by
  simp only [stage, List.count_append]
  have hmem : 4 ∈ nextSegment (stage k) := by
    simp only [nextSegment, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨4, List.mem_eraseDups.mpr (four_mem_stage k), Or.inl rfl⟩
  have hpos : 0 < (nextSegment (stage k)).count 4 := List.count_pos_iff.mpr hmem
  omega

private lemma count_four_strictMono : StrictMono (fun k => (stage k).count 4) :=
  strictMono_nat_of_lt_succ count_four_lt_succ

private lemma count_four_mem_stage_succ (k : ℕ) : (stage k).count 4 ∈ stage (k + 1) := by
  simp only [stage, List.mem_append, nextSegment, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr ⟨4, List.mem_eraseDups.mpr (four_mem_stage k), Or.inr rfl⟩

private lemma le_eraseDups_length (k : ℕ) : k ≤ (stage k).eraseDups.length := by
  let f := fun m => (stage m).count 4
  have hsub : (Finset.range k).image f ⊆ (stage k).eraseDups.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨m, hm, rfl⟩
    simp only [List.mem_toFinset]
    exact List.mem_eraseDups.mpr (mem_stage_of_le (Nat.succ_le_of_lt hm) (count_four_mem_stage_succ m))
  calc
    k = (Finset.range k).card := (Finset.card_range k).symm
    _ = ((Finset.range k).image f).card := (Finset.card_image_of_injective _ count_four_strictMono.injective).symm
    _ ≤ (stage k).eraseDups.toFinset.card := Finset.card_le_card hsub
    _ ≤ (stage k).eraseDups.length := List.toFinset_card_le _

theorem OMA.solution : OMA.R_oeis_a055182_R1.H1 := by
  intro n hn
  change 1 ≤ a n
  unfold a
  set S : Set ℕ := {k : ℕ | n - 1 < (stage k).eraseDups.length}
  have hne : S.Nonempty := ⟨n, lt_of_lt_of_le (Nat.sub_lt hn Nat.one_pos) (le_eraseDups_length n)⟩
  have hlt : n - 1 < (stage (sInf S)).eraseDups.length := Nat.sInf_mem hne
  have hget :
      (stage (sInf S)).eraseDups.getD (n - 1) 0 = (stage (sInf S)).eraseDups[n - 1]'hlt := by
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget]
  exact stage_pos (sInf S) _ (List.mem_eraseDups.mp (List.getElem_mem hlt))
