import OMAStatements.S_mo_127241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127241.main := by
  intro F P arr bot box mp hK hS hEFQ hN hD hD4 hG
  -- (ii) from P(a→(b→c)) and P(a→b) get P(a→c)
  have r2 : ∀ a b c, P (arr a (arr b c)) → P (arr a b) → P (arr a c) := by
    intro a b c h1 h2
    exact mp _ _ (mp _ _ (hS a b c) h1) h2
  -- (i) from P(a→b) and P(b→c) get P(a→c)
  have r1 : ∀ a b c, P (arr a b) → P (arr b c) → P (arr a c) := by
    intro a b c h1 h2
    exact r2 a b c (mp _ _ (hK (arr b c) a) h2) h1
  constructor
  · intro hCon
    obtain ⟨g, hg1, hg2⟩ := hG
    have s1 : P (box (arr g (arr (box g) bot))) := hN _ hg1
    have s2 : P (arr (box g) (box (arr (box g) bot))) := mp _ _ (hD _ _) s1
    have s3 : P (arr (box (arr (box g) bot)) (arr (box (box g)) (box bot))) := hD _ _
    have s4 : P (arr (box g) (arr (box (box g)) (box bot))) := r1 _ _ _ s2 s3
    have s5 : P (arr (box g) (box bot)) := r2 _ _ _ s4 (hD4 g)
    have s6 : P (arr (box g) bot) := r1 _ _ _ s5 hCon
    have s7 : P g := mp _ _ hg2 s6
    have s8 : P (box g) := hN _ s7
    exact mp _ _ s6 s8
  · intro hb
    exact mp _ _ (hEFQ _) hb
