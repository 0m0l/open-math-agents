import OMAReductions.R_oeis_a401805_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Reduction oeis-a401805.R1.H2.R1: certify the next interval through 52000.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a401805_R1_H2_R1

private abbrev Witness (p : ℕ) : Prop :=
  ∃ m : ℕ, (3*m+1)*(3*m+2)+5 ≤ p ∧
    (p-(3*m+1)*(3*m+2)).Prime ∧ (p-(3*m+1)*(3*m+2)+2).Prime

private theorem block0 (q : ℕ) (hl : 7802 ≤ q) (hu : q ≤ 7833)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block1 (q : ℕ) (hl : 7834 ≤ q) (hu : q ≤ 7865)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block2 (q : ℕ) (hl : 7866 ≤ q) (hu : q ≤ 7897)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block3 (q : ℕ) (hl : 7898 ≤ q) (hu : q ≤ 7929)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block4 (q : ℕ) (hl : 7930 ≤ q) (hu : q ≤ 7961)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block5 (q : ℕ) (hl : 7962 ≤ q) (hu : q ≤ 7993)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h

private theorem block6 (q : ℕ) (hl : 7994 ≤ q) (hu : q ≤ 8025)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block7 (q : ℕ) (hl : 8026 ≤ q) (hu : q ≤ 8057)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block8 (q : ℕ) (hl : 8058 ≤ q) (hu : q ≤ 8089)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h

private theorem block9 (q : ℕ) (hl : 8090 ≤ q) (hu : q ≤ 8121)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block10 (q : ℕ) (hl : 8122 ≤ q) (hu : q ≤ 8153)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h

private theorem block11 (q : ℕ) (hl : 8154 ≤ q) (hu : q ≤ 8185)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block12 (q : ℕ) (hl : 8186 ≤ q) (hu : q ≤ 8217)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block13 (q : ℕ) (hl : 8218 ≤ q) (hu : q ≤ 8249)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block14 (q : ℕ) (hl : 8250 ≤ q) (hu : q ≤ 8281)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block15 (q : ℕ) (hl : 8282 ≤ q) (hu : q ≤ 8313)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block16 (q : ℕ) (hl : 8314 ≤ q) (hu : q ≤ 8345)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block17 (q : ℕ) (hl : 8346 ≤ q) (hu : q ≤ 8377)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩

private theorem block18 (q : ℕ) (hl : 8378 ≤ q) (hu : q ≤ 8409)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block19 (q : ℕ) (hl : 8410 ≤ q) (hu : q ≤ 8441)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩

private theorem block20 (q : ℕ) (hl : 8442 ≤ q) (hu : q ≤ 8473)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩

private theorem block21 (q : ℕ) (hl : 8474 ≤ q) (hu : q ≤ 8505)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩

private theorem block22 (q : ℕ) (hl : 8506 ≤ q) (hu : q ≤ 8537)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h

private theorem block23 (q : ℕ) (hl : 8538 ≤ q) (hu : q ≤ 8569)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

private theorem block24 (q : ℕ) (hl : 8570 ≤ q) (hu : q ≤ 8601)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩

private theorem block25 (q : ℕ) (hl : 8602 ≤ q) (hu : q ≤ 8633)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h

private theorem block26 (q : ℕ) (hl : 8634 ≤ q) (hu : q ≤ 8665)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h
  · norm_num at h
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · norm_num at h
  · norm_num at h
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩

private theorem block27 (q : ℕ) (hl : 8666 ≤ q) (hu : q ≤ 8666)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  interval_cases q
  · norm_num at h

private theorem checked (q : ℕ) (hl : 7802 ≤ q) (hu : q ≤ 8666)
    (h : (6*q+1).Prime) : Witness (6*q+1) := by
  by_cases h0 : q ≤ 7833
  · exact block0 q (by omega) h0 h
  by_cases h1 : q ≤ 7865
  · exact block1 q (by omega) h1 h
  by_cases h2 : q ≤ 7897
  · exact block2 q (by omega) h2 h
  by_cases h3 : q ≤ 7929
  · exact block3 q (by omega) h3 h
  by_cases h4 : q ≤ 7961
  · exact block4 q (by omega) h4 h
  by_cases h5 : q ≤ 7993
  · exact block5 q (by omega) h5 h
  by_cases h6 : q ≤ 8025
  · exact block6 q (by omega) h6 h
  by_cases h7 : q ≤ 8057
  · exact block7 q (by omega) h7 h
  by_cases h8 : q ≤ 8089
  · exact block8 q (by omega) h8 h
  by_cases h9 : q ≤ 8121
  · exact block9 q (by omega) h9 h
  by_cases h10 : q ≤ 8153
  · exact block10 q (by omega) h10 h
  by_cases h11 : q ≤ 8185
  · exact block11 q (by omega) h11 h
  by_cases h12 : q ≤ 8217
  · exact block12 q (by omega) h12 h
  by_cases h13 : q ≤ 8249
  · exact block13 q (by omega) h13 h
  by_cases h14 : q ≤ 8281
  · exact block14 q (by omega) h14 h
  by_cases h15 : q ≤ 8313
  · exact block15 q (by omega) h15 h
  by_cases h16 : q ≤ 8345
  · exact block16 q (by omega) h16 h
  by_cases h17 : q ≤ 8377
  · exact block17 q (by omega) h17 h
  by_cases h18 : q ≤ 8409
  · exact block18 q (by omega) h18 h
  by_cases h19 : q ≤ 8441
  · exact block19 q (by omega) h19 h
  by_cases h20 : q ≤ 8473
  · exact block20 q (by omega) h20 h
  by_cases h21 : q ≤ 8505
  · exact block21 q (by omega) h21 h
  by_cases h22 : q ≤ 8537
  · exact block22 q (by omega) h22 h
  by_cases h23 : q ≤ 8569
  · exact block23 q (by omega) h23 h
  by_cases h24 : q ≤ 8601
  · exact block24 q (by omega) h24 h
  by_cases h25 : q ≤ 8633
  · exact block25 q (by omega) h25 h
  by_cases h26 : q ≤ 8665
  · exact block26 q (by omega) h26 h
  exact block27 q (by omega) hu h

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 1 → 52000 < p →
  ∃ m : ℕ, (3*m+1)*(3*m+2)+5 ≤ p ∧
    (p-(3*m+1)*(3*m+2)).Prime ∧ (p-(3*m+1)*(3*m+2)+2).Prime

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 7 → 52000 < p →
  ∃ m : ℕ, (3*m+1)*(3*m+2)+5 ≤ p ∧
    (p-(3*m+1)*(3*m+2)).Prime ∧ (p-(3*m+1)*(3*m+2)+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a401805_R1.H2 := by
  intro h1 h2 p hp hm hlo
  by_cases hb : p ≤ 52000
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, p = 6*q+1 := ⟨p/6, by omega⟩
    subst p
    exact checked q (by omega) (by omega) hp
  · have hmod : p % 12 = 1 ∨ p % 12 = 7 := by omega
    exact hmod.elim (fun h => h1 p hp h (by omega)) (fun h => h2 p hp h (by omega))

end OMA.R_oeis_a401805_R1_H2_R1
