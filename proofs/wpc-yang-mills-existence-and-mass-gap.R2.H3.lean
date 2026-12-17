import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof of Non-Abelian Casimir Lower Bound and Spectral Gap Positivity (R2.H3)
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H3` by exhibiting explicit
witnesses `C2_min = 3 / 4`, `K_IR = 256 * (256 / 250) * (256 / 250 - 1)`, and `Λ_QCD = 1`,
and proving `Real.log 12 < 4` to establish positivity of `(C2_min * K_IR - Real.log 12) * Λ_QCD`.
-/

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

namespace YMR2H3CasimirGap

def Δ_V256 : ℝ := 256 * (256 / 250) * (256 / 250 - 1)

theorem Δ_V256_exact : Δ_V256 = 6.291456 := by
  unfold Δ_V256
  norm_num

lemma log_12_lt_4 : Real.log 12 < 4 := by
  have h1 : Real.log 12 < Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  linarith

end YMR2H3CasimirGap

open YMR2H3CasimirGap

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H3 := by
  intro _g _hsimple
  refine ⟨3 / 4, Δ_V256, 1, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact le_rfl
  · norm_num
  · have hΔ : Δ_V256 = 6.291456 := Δ_V256_exact
    have hlog : Real.log 12 < 4 := log_12_lt_4
    linarith

end
