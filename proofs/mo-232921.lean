import OMAStatements.S_mo_232921
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_232921.main := by
  intro Ω _ μ U K a ε m x hx
  have hsub :
      {ω | U (K ω) ω < x * Real.sqrt (K ω)} ⊆
        ({ω | K ω ∉ Ioo ((1 - ε) * a) ((1 + ε) * a)} ∪
         {ω | U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)}) ∪
        {ω | ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
          |U s ω - U a ω| > m * Real.sqrt (ε * a)} := by
    intro ω hω
    change U (K ω) ω < x * Real.sqrt (K ω) at hω
    by_cases hI : K ω ∈ Ioo ((1 - ε) * a) ((1 + ε) * a)
    · by_cases hL : ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
          |U s ω - U a ω| > m * Real.sqrt (ε * a)
      · exact Or.inr hL
      · left; right
        push Not at hL
        have hdiff : |U (K ω) ω - U a ω| ≤ m * Real.sqrt (ε * a) := hL (K ω) hI
        have hUa : U a ω ≤ U (K ω) ω + m * Real.sqrt (ε * a) := by
          linarith [(abs_le.mp hdiff).1]
        have hsqrt : Real.sqrt (K ω) ≤ Real.sqrt ((1 + ε) * a) :=
          Real.sqrt_le_sqrt hI.2.le
        have hxmul : x * Real.sqrt (K ω) ≤ x * Real.sqrt ((1 + ε) * a) :=
          mul_le_mul_of_nonneg_left hsqrt hx
        change U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)
        linarith
    · left; left; exact hI
  calc
    μ {ω | U (K ω) ω < x * Real.sqrt (K ω)}
      ≤ μ (({ω | K ω ∉ Ioo ((1 - ε) * a) ((1 + ε) * a)} ∪
            {ω | U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)}) ∪
           {ω | ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
             |U s ω - U a ω| > m * Real.sqrt (ε * a)}) := measure_mono hsub
    _ ≤ μ ({ω | K ω ∉ Ioo ((1 - ε) * a) ((1 + ε) * a)} ∪
           {ω | U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)}) +
        μ {ω | ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
          |U s ω - U a ω| > m * Real.sqrt (ε * a)} := measure_union_le _ _
    _ ≤ μ {ω | K ω ∉ Ioo ((1 - ε) * a) ((1 + ε) * a)} +
        μ {ω | U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)} +
        μ {ω | ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
          |U s ω - U a ω| > m * Real.sqrt (ε * a)} := by
        gcongr
        exact measure_union_le _ _
