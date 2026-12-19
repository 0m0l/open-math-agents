import OMAReductions.R_oeis_a038664_R1
import Mathlib.Tactic

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  interval_cases n
  · refine ⟨3, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨7, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨23, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨89, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨139, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨199, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨113, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1831, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨523, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨887, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1129, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1669, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨2477, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨2971, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨4297, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨5591, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1327, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨9551, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨30593, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨19333, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨16141, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨15683, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨81463, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨28229, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨31907, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨19609, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨35617, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨82073, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨44293, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨43331, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨34061, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨89689, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨162143, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨134513, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨173359, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨31397, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨404597, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨212701, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨188029, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨542603, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
