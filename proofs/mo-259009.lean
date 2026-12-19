import OMAStatements.S_mo_259009
import Mathlib
open OMA.S_mo_259009
open scoped symmDiff
 theorem OMA.solution : type_of% @OMA.S_mo_259009.main := by
  intro G _ _ f _ h
  have hf : Finite G := by
    by_contra! hi
    obtain ⟨n, hn⟩ := exists_nat_gt (f (1/2))
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq G (n*n+1)
    obtain ⟨F, hF, hb, hd⟩ := h (1/2) (by norm_num) A
    have hsub : A ⊆ (F ×ˢ F).image (fun p => p.1 / p.2) := by
      intro g hg
      have hex : ∃ x ∈ F, g*x ∈ F := by
        by_contra! hh
        have hs : F ⊆ ((F.image (g * ·)) ∆ F) := by
          intro y hy
          apply Finset.mem_symmDiff.mpr
          right
          refine ⟨hy, ?_⟩
          intro hym
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hym
          exact hh x hx hy
        have hc : (F.card : ℝ) ≤ (((F.image (g * ·)) ∆ F).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
        have hp : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
        linarith [hd g hg]
      obtain ⟨x,hx,hgx⟩ := hex
      exact Finset.mem_image.mpr ⟨(g*x,x), Finset.mem_product.mpr ⟨hgx,hx⟩, mul_div_cancel_right _ _⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product, hA] at hc
    have hfn : F.card ≤ n := by exact_mod_cast (le_trans hb hn.le)
    have := Nat.mul_le_mul hfn hfn
    omega
  letI := hf
  exact ⟨hf, ⊥, inferInstance, ⟨0, Subsingleton.elim _ _⟩⟩
