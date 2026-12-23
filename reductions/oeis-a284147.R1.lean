import OMAStatements.S_oeis_a284147

-- Reduction oeis-a284147.R1 of A284147: 3-untouchable numbers.
-- Credit: @gawydion
-- Since s^[3] n = s^[2] (s n), the image of s^[3] is a subset of the image of s^[2].
-- Hence the set of 3-untouchable numbers is Im(s^[2]) \ Im(s^[3]), and existence of
-- its natural asymptotic density reduces to existence of the natural asymptotic densities
-- of Im(s^[2]) (H1) and Im(s^[3]) (H2).

namespace OMA.R_oeis_a284147_R1

private lemma img3_subset_img2 (x : ℕ) :
    {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[3] n = m} ⊆
      {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[2] n = m} := by
  rintro m ⟨hle, n, hn⟩
  refine ⟨hle, OMA.S_oeis_a284147.s n, ?_⟩
  simpa [Function.iterate_succ_apply] using hn

private lemma untouchable3_eq_diff (x : ℕ) :
    {m : ℕ | m ≤ x ∧ OMA.S_oeis_a284147.IsUntouchable3 m} =
      {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[2] n = m} \
      {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[3] n = m} := by
  ext m
  constructor
  · rintro ⟨hle, h2, h3⟩
    exact ⟨⟨hle, h2⟩, fun h => h3 h.2⟩
  · rintro ⟨⟨hle, h2⟩, h3⟩
    exact ⟨hle, h2, fun h => h3 ⟨hle, h⟩⟩

private lemma ncard_untouchable3_div_eq (x : ℕ) :
    (Set.ncard {m : ℕ | m ≤ x ∧ OMA.S_oeis_a284147.IsUntouchable3 m} : ℝ) / (x : ℝ) =
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[2] n = m} : ℝ) / (x : ℝ) -
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[3] n = m} : ℝ) / (x : ℝ) := by
  rw [untouchable3_eq_diff x]
  have hfin : {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[2] n = m}.Finite :=
    (Set.finite_le_nat x).subset (fun _ hm => hm.1)
  rw [Set.cast_ncard_sdiff (R := ℝ) (img3_subset_img2 x) hfin, sub_div]

/-- The image of the second iterate `s^[2]` has a natural asymptotic density. -/
def H1 : Prop :=
  ∃ d2 : ℝ, Filter.Tendsto
    (fun x : ℕ =>
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[2] n = m} : ℝ) / (x : ℝ))
    Filter.atTop (nhds d2)

/-- The image of the third iterate `s^[3]` has a natural asymptotic density. -/
def H2 : Prop :=
  ∃ d3 : ℝ, Filter.Tendsto
    (fun x : ℕ =>
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284147.s^[3] n = m} : ℝ) / (x : ℝ))
    Filter.atTop (nhds d3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284147.main := by
  rintro ⟨d2, hd2⟩ ⟨d3, hd3⟩
  refine ⟨d2 - d3, ?_⟩
  exact (hd2.sub hd3).congr (fun x => (ncard_untouchable3_div_eq x).symm)

end OMA.R_oeis_a284147_R1
