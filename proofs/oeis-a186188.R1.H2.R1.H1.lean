import OMAReductions.R_oeis_a186188_R1_H2_R1

-- Credit: @manolosake

open OMA.S_oeis_a186188 OMA.R_oeis_a186188_R1_H2_R1

private theorem nextIndex (t : ℕ) :
    (kolStep^[t] ([1, 2, 2], 2)).2 = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply', kolStep, ih, Nat.add_assoc]

private theorem wordStep (t : ℕ) : kolList (t + 1) = kolList t ++
    List.replicate ((kolList t).getD (t + 2) 1) (if (t + 2) % 2 = 0 then 1 else 2) := by
  simp only [kolList, Function.iterate_succ_apply', kolStep, nextIndex]

private theorem lettersPositive (t : ℕ) : ∀ a ∈ kolList t, 0 < a := by
  induction t with
  | zero => simp [kolList]
  | succ t ih =>
    intro a ha
    rw [wordStep, List.mem_append] at ha
    rcases ha with h | h
    · exact ih _ h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      split <;> decide

private theorem readPositive (t i : ℕ) : 0 < (kolList t).getD i 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < (kolList t).length
  · rw [List.getElem?_eq_getElem h]
    exact lettersPositive t _ (List.getElem_mem h)
  · simp [List.getElem?_eq_none (by omega : (kolList t).length ≤ i)]

private theorem wordLength (t : ℕ) : t + 3 ≤ (kolList t).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [wordStep, List.length_append, List.length_replicate]
    have := readPositive t (t + 2)
    omega

private theorem wordsExtend (t u : ℕ) (h : t ≤ u) : kolList t <+: kolList u := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ k _ ih => rw [wordStep]; exact ih.trans (List.prefix_append _ _)

/-- The next even-numbered run exposes a new one beyond any requested position. -/
private theorem laterOne (n : ℕ) : ∃ p, n < p ∧ kol p = 1 := by
  let t := 2 * n
  let p := (kolList t).length + 1
  have lengthBound := wordLength t
  have parity : (t + 2) % 2 = 0 := by dsimp [t]; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (readPositive t (t + 2)).ne'
  have step : kolList (t+1) = kolList t ++ 1 :: List.replicate d 1 := by
    rw [wordStep, if_pos parity, hd, List.replicate_succ]
  have hp : t + 1 ≤ p := by dsimp [p]; omega
  obtain ⟨tail, htail⟩ := wordsExtend (t + 1) p hp
  refine ⟨p, ?_, ?_⟩
  · dsimp [p, t] at *; omega
  · rw [kol, ← htail, step, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by dsimp [p]; omega)]
    simp [p]

private theorem prefixSubset {n m : ℕ} (hnm : n ≤ m) :
    ((Finset.Icc 1 n).filter (fun k => kol k = 1)) ⊆
      ((Finset.Icc 1 m).filter (fun k => kol k = 1)) :=
  Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm)

private theorem unboundedCount (t : ℕ) : ∃ n, t ≤ A156077 n := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨p, hp, hone⟩ := laterOne n
    have inside : p ∈ (Finset.Icc 1 p).filter (fun k => kol k = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hone⟩
    have outside : p ∉ (Finset.Icc 1 n).filter (fun k => kol k = 1) :=
      fun h => hp.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    have strict := Finset.ssubset_iff_subset_ne.mpr
      ⟨prefixSubset hp.le, fun eq => outside (eq ▸ inside)⟩
    exact ⟨p, Nat.succ_le_of_lt (hn.trans_lt (Finset.card_lt_card strict))⟩

theorem OMA.solution : OMA.R_oeis_a186188_R1_H2_R1.H1 := by
  intro t n
  have existsCount : ({m : ℕ | t ≤ A156077 m} : Set ℕ).Nonempty := unboundedCount t
  constructor
  · intro h
    exact (Nat.sInf_mem existsCount : t ≤ A156077 (sInf {m : ℕ | t ≤ A156077 m})).trans
      (Finset.card_le_card (prefixSubset h))
  · intro h
    exact Nat.sInf_le (show n ∈ {m : ℕ | t ≤ A156077 m} from h)
