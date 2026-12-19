import OMAStatements.S_arxiv_2501_11654
import Mathlib

open Set
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hderiv hweak t ht
  have hstrong : ∀ s ∈ Ici (0 : ℝ), dB s + curl (E s) = 0 := by
    intro s hs
    have h1 := hweak s hs (dB s + curl (E s))
    rw [← inner_add_left] at h1
    exact inner_self_eq_zero.mp h1
  have hdiv_zero : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r => div (B r)) 0 (Ici 0) s := by
    intro s hs
    have hd := div.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
    have hds : dB s = - curl (E s) := eq_neg_of_add_eq_zero_left (hstrong s hs)
    have hval : div (dB s) = 0 := by
      rw [hds, map_neg, hcomplex (E s), neg_zero]
    exact hval ▸ hd
  have hconst : div (B t) = div (B 0) := by
    have hL : LipschitzOnWith 0 (fun r => div (B r)) (Ici 0) :=
      (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hdiv_zero (fun _ _ => by simp)
    have hdist := hL.dist_le_mul t ht 0 (mem_Ici.mpr le_rfl)
    simp at hdist
    exact hdist
  have hdivBt : div (B t) = div B₀ := by simpa [hB₀] using hconst
  have hdivBt0 : div (B t) = 0 := hdivBt.trans hdiv₀
  exact ⟨hstrong t ht, hdivBt, hdivBt0, hexact (B t) hdivBt0⟩
