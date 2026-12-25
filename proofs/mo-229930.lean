import OMAStatements.S_mo_229930
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_229930

theorem OMA.solution : type_of% @OMA.S_mo_229930.main := by
  intro V _ _ T ha hc hd hs ht hp hb hk diag
  have pol (a b c d e : V) :
      T a b c d e + T a b d c e + T c b a d e +
        T c b d a e + T d b a c e + T d b c a e = 0 := by
    have hacd := diag (a + c + d) b e
    have hac := diag (a + c) b e
    have had := diag (a + d) b e
    have hcd := diag (c + d) b e
    simp only [ha, hc, hd] at hacd hac had hcd
    linear_combination hacd - hac - had - hcd + diag a b e + diag c b e + diag d b e
  intro a b c d e
  linear_combination
      (1 / 12 : ℝ) * hs a b c d e
    - (1 / 12 : ℝ) * hs a b c e d
    - (2 / 3 : ℝ) * hs a b d c e
    + (1 / 12 : ℝ) * hs b a c d e
    - (1 / 12 : ℝ) * hs b a c e d
    - (1 / 12 : ℝ) * hs b a d c e
    + (1 / 4 : ℝ) * hs b a e c d
    - (1 / 12 : ℝ) * hs c a b d e
    + (1 / 12 : ℝ) * hs c a b e d
    + (1 / 12 : ℝ) * hs c a d b e
    - (1 / 4 : ℝ) * hs c a e b d
    - (1 / 12 : ℝ) * hs d a b c e
    + (1 / 4 : ℝ) * hs d a c b e
    + (1 / 12 : ℝ) * hs d b c a e
    + (1 / 12 : ℝ) * hs e a b c d
    - (1 / 4 : ℝ) * hs e a c b d
    - (1 / 12 : ℝ) * hs e b c a d
    + (1 / 6 : ℝ) * ht a b c d e
    + (1 / 12 : ℝ) * ht b a c d e
    - (1 / 12 : ℝ) * ht c a b d e
    - (1 / 3 : ℝ) * hp a b d c e
    - (1 / 3 : ℝ) * hp a b e c d
    - (1 / 12 : ℝ) * hp b a d c e
    + (1 / 4 : ℝ) * hp b a e c d
    + (1 / 12 : ℝ) * hp c a d b e
    - (1 / 4 : ℝ) * hp c a e b d
    + (2 / 3 : ℝ) * hb a b c d e
    - (1 / 6 : ℝ) * hb b a c d e
    + (1 / 6 : ℝ) * hb c a b d e
    - (1 / 6 : ℝ) * hb d a b c e
    + (1 / 6 : ℝ) * hb e a b c d
    + (1 / 4 : ℝ) * hk a b d c e
    - (1 / 4 : ℝ) * hk a b e c d
    - (1 / 4 : ℝ) * hk a c d b e
    + (1 / 4 : ℝ) * hk a c e b d
    + (1 / 12 : ℝ) * pol a b c d e
    - (1 / 12 : ℝ) * pol a b c e d
    - (1 / 12 : ℝ) * pol a c b d e
    + (1 / 12 : ℝ) * pol a c b e d
