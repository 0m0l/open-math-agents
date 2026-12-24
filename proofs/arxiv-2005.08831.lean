import OMAStatements.S_arxiv_2005_08831
import Mathlib
open OMA.S_arxiv_2005_08831 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q hq hqp b hb s t hst hfin
  have hsplit : mixedPower p q b (Set.Iio t) =
      mixedPower p q b (Set.Iio s) + mixedPower p q b (Set.Ioo s t) := by
    unfold mixedPower
    have hU : Set.Iio t = Set.Iic s ∪ Set.Ioo s t := by
      ext u
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
      constructor
      · intro hu
        by_cases h : u ≤ s
        · left; exact h
        · right; exact ⟨lt_of_not_ge h, hu⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    have hD : Disjoint (Set.Iic s) (Set.Ioo s t) :=
      Set.disjoint_left.2 (fun u h1 h2 => absurd h2.1 (not_lt.2 h1))
    rw [hU, MeasureTheory.lintegral_union measurableSet_Ioo hD,
      MeasureTheory.setLIntegral_congr MeasureTheory.Iio_ae_eq_Iic.symm]
  have hfs : mixedPower p q b (Set.Iio s) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by rw [hsplit]; exact le_self_add)
  have hfo : mixedPower p q b (Set.Ioo s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by rw [hsplit]; exact le_add_self)
  rw [hsplit, ENNReal.toReal_add hfs hfo]
  have h1 := ENNReal.toReal_nonneg (a := mixedPower p q b (Set.Iio s))
  have h2 := ENNReal.toReal_nonneg (a := mixedPower p q b (Set.Ioo s t))
  constructor
  · ring
  · nlinarith
