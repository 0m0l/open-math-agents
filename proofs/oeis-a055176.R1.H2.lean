import OMAReductions.R_oeis_a055176_R1

-- Step oeis-a055176.R1.H2: hypothesis H2 of reduction oeis-a055176.R1
-- Credit: @survexman
-- H2 := Set.InjOn a (Set.Ici 1)
-- Proof: stage k is a prefix of stage (k+1) and eraseDups preserves prefixes, so the lists of
-- distinct values form a prefix chain; the count of 2 strictly increases and every count value is
-- written in the next stage, so the number of distinct values is unbounded. Two equal terms are
-- then two entries of one duplicate-free list.

open OMA.S_oeis_a055176

theorem X_nodup : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup := by
  intro n
  induction n with
  | zero => intro l hl; simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      constructor
      · rw [List.mem_eraseDups, List.mem_filter]; simp
      · apply ih
        have := List.length_filter_le (fun b => !b == x) xs
        simp at hl; omega

theorem X_pre (k : ℕ) : (stage k).eraseDups <+: (stage (k+1)).eraseDups := by
  rw [stage, List.eraseDups_append]
  exact List.prefix_append _ _

theorem X_mono {k k' : ℕ} (h : k ≤ k') : (stage k).eraseDups <+: (stage k').eraseDups := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (X_pre k')

theorem X_smono {k k' : ℕ} (h : k ≤ k') : stage k <+: stage k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (List.prefix_append _ _)

theorem X_two (k : ℕ) : 2 ∈ stage k :=
  (X_smono (Nat.zero_le k)).subset (by simp [stage])

theorem X_mem_next (k : ℕ) : 2 ∈ nextSegment (stage k) ∧ (stage k).count 2 ∈ nextSegment (stage k) := by
  have h2 : 2 ∈ (stage k).eraseDups := List.mem_eraseDups.mpr (X_two k)
  constructor
  · exact List.mem_flatMap.mpr ⟨2, h2, by simp⟩
  · exact List.mem_flatMap.mpr ⟨2, h2, by simp⟩

theorem X_count_lt (k : ℕ) : (stage k).count 2 < (stage (k+1)).count 2 := by
  rw [stage, List.count_append]
  have := List.count_pos_iff.mpr (X_mem_next k).1
  omega

theorem X_len (n : ℕ) : n < (stage (n+1)).eraseDups.length := by
  let c : ℕ → ℕ := fun k => (stage k).count 2
  have hc : StrictMono c := strictMono_nat_of_lt_succ X_count_lt
  have hsub : (Finset.range (n+1)).image c ⊆ (stage (n+1)).eraseDups.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [List.mem_toFinset, List.mem_eraseDups]
    have h1 : c j ∈ stage (j+1) := by
      show (stage j).count 2 ∈ stage (j+1)
      rw [stage]; exact List.mem_append_right _ (X_mem_next j).2
    exact (X_smono (by omega : j + 1 ≤ n + 1)).subset h1
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hc.injective, Finset.card_range] at this
  have := List.toFinset_card_le (stage (n+1)).eraseDups
  omega

theorem X_get (m : ℕ) : ∃ K, ∀ K', K ≤ K' → m - 1 < (stage K').eraseDups.length ∧
    a m = ((stage K').eraseDups)[m-1]?.getD 0 := by
  have hne : {k : ℕ | m - 1 < (stage k).eraseDups.length}.Nonempty := ⟨m - 1 + 1, X_len (m-1)⟩
  refine ⟨sInf {k : ℕ | m - 1 < (stage k).eraseDups.length}, fun K' hK' => ?_⟩
  have hmem := Nat.sInf_mem hne
  have hp := X_mono hK'
  simp only [Set.mem_ofPred_eq] at hmem
  refine ⟨lt_of_lt_of_le hmem hp.length_le, ?_⟩
  unfold a
  rw [List.getD_eq_getElem?_getD]
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left hmem]

theorem OMA.solution : OMA.R_oeis_a055176_R1.H2 := by
  intro m hm n hn hmn
  simp only [Set.mem_Ici] at hm hn
  obtain ⟨K1, h1⟩ := X_get m
  obtain ⟨K2, h2⟩ := X_get n
  obtain ⟨hlm, hm'⟩ := h1 (max K1 K2) (le_max_left _ _)
  obtain ⟨hln, hn'⟩ := h2 (max K1 K2) (le_max_right _ _)
  rw [hm', hn', List.getElem?_eq_getElem hlm, List.getElem?_eq_getElem hln] at hmn
  simp only [Option.getD_some] at hmn
  have hnd := X_nodup _ (stage (max K1 K2)) le_rfl
  have := (hnd.getElem_inj_iff).mp hmn
  omega
