import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1.H2.R2
-- Credit: @mkahugu
-- Method: Verify primality of 111084983 via norm_num, then split m ∈ [12339873448110272, 12339873448110289]
-- via interval_cases and factor each integer into positive factors ≤ 111084983 so any prime divisor is ≤ 111084983.
-- Reuses the factor-bounding lemma and compact factorizations from
-- proofs/Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H2.R1.H1.lean (credit: @dogaozden).
-- H1 := Nat.Prime 111084983 ∧     ∀ m ∈ Finset.Icc (12339873448110272 : ℕ) 12339873448110289,       ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 111084983

/-- A prime dividing a product of positive factors at most `B` is at most `B`. -/
private lemma le_of_factors {q m B : ℕ} (hq : q.Prime) (hd : q ∣ m) (fs : List ℕ)
    (hm : m = fs.prod) (hfs : ∀ a ∈ fs, 0 < a ∧ a ≤ B) : q ≤ B := by
  subst hm
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hfs a ha).1 hqa).trans (hfs a ha).2

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm q hq hqm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · exact le_of_factors hq hqm [8128, 414503, 3662683] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [4603209, 1279, 2095943] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [242, 478063, 106662119] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [13844575, 16843, 52919] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [348, 4387367, 8082161] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [13451, 298799, 3070273] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [20314, 9377, 64781551] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [2000151, 409, 15084281] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [1425080, 1559, 5554249] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [30463, 14489, 27957583] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [98058, 22699, 5543971] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [149, 3268103, 25341289] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [4, 44332831, 69586541] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [9398235, 19609, 66959] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [30862, 21397, 18686749] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [599, 195127, 105576319] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [52813008, 7753, 30137] (by norm_num) (by decide)
  · exact le_of_factors hq hqm [111084983, 111084983] (by norm_num) (by decide)

