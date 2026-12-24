import OMAStatements.S_arxiv_2308_16164
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2308_16164
variable (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

lemma mono (n p q : ℤ) (h : p ≤ q) : twoPieceFilt V₁ V₂ n q ≤ twoPieceFilt V₁ V₂ n p := by
  unfold twoPieceFilt
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; omega)

lemma eqn (n : ℤ) (hn : 2 ≤ n) : endFilt V₁ V₂ n (-1) = endFilt V₁ V₂ n 0 := by
  apply le_antisymm
  · intro T hT p v hv
    rw [add_zero]
    by_cases h0 : p ≤ 0
    · simp [twoPieceFilt, h0]
    by_cases h1 : p ≤ n
    · have hv' : v ∈ twoPieceFilt V₁ V₂ n n := by
        have a : ¬ n ≤ 0 := by omega
        simpa [twoPieceFilt, h0, h1, a] using hv
      have := hT n v hv'
      have a : ¬ n + -1 ≤ 0 := by omega
      have b : n + -1 ≤ n := by omega
      unfold twoPieceFilt at this ⊢
      rw [if_neg a, if_pos b] at this
      rwa [if_neg h0, if_pos h1]
    · have : v = 0 := by simpa [twoPieceFilt, h0, h1] using hv
      subst this; simp
  · intro T hT p v hv
    exact mono V₁ V₂ n (p + -1) (p + 0) (by omega) (hT p v hv)

end OMA_H_S

open OMA.S_arxiv_2308_16164 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16164.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝔤 _ _ _ F0 Fm1 h flagDim horizDim hcodim
    have a := Submodule.finrank_quotient_add_finrank F0
    have b := Submodule.finrank_quotient_add_finrank Fm1
    have c := Submodule.finrank_quotient_add_finrank (F0.comap Fm1.subtype)
    have d := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
    have e := Submodule.finrank_mono h
    have f := Submodule.finrank_le Fm1
    have h1 : flagDim = Module.finrank ℂ 𝔤 - Module.finrank ℂ F0 := by simp only [flagDim]; omega
    have h2 : horizDim = Module.finrank ℂ Fm1 - Module.finrank ℂ F0 := by simp only [horizDim]; omega
    have h3 : hcodim = Module.finrank ℂ 𝔤 - Module.finrank ℂ Fm1 := by simp only [hcodim]; omega
    have h4 : flagDim = horizDim + hcodim := by omega
    have h5 : hcodim = 0 ↔ Fm1 = ⊤ := by
      constructor
      · intro h0
        exact Submodule.eq_top_of_finrank_eq (by omega)
      · intro h0
        have : Module.finrank ℂ Fm1 = Module.finrank ℂ 𝔤 := by rw [h0]; exact finrank_top ℂ 𝔤
        omega
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · constructor
      · intro h0
        exact (Submodule.eq_of_le_of_finrank_le h (by omega)).symm
      · intro h0
        have : Module.finrank ℂ Fm1 = Module.finrank ℂ F0 := by rw [h0]
        omega
    · intro x y hx hy; omega
    · intro x y hx hf hy; exact h5.1 (by omega)
  · intro V₁ V₂ _ _ _ _ _ _
    have key : endFilt V₁ V₂ 1 (-1) = ⊤ := by
      rw [eq_top_iff]
      intro T _ p v hv
      by_cases h1 : p ≤ 1
      · have : p + -1 ≤ 0 := by omega
        simp [twoPieceFilt, this]
      · have h0 : ¬ p ≤ 0 := by omega
        have : v = 0 := by simpa [twoPieceFilt, h0, h1] using hv
        subst this; simp
    refine ⟨key, ?_⟩
    rw [key]
    exact Module.finrank_zero_of_subsingleton
  · intro V₁ V₂ _ _ _ _ _ _ n Fm1 F0 hn h1 h2
    have e : Fm1 = F0 := by rw [h1, h2]; exact OMA_H_S.eqn V₁ V₂ n hn
    subst e
    have t : Fm1.comap Fm1.subtype = ⊤ := Submodule.comap_subtype_self _
    refine ⟨rfl, t, ?_, rfl⟩
    intro Q _ _ π hs hk
    rw [t, LinearMap.ker_eq_top] at hk
    have : Subsingleton Q := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hs a
      obtain ⟨y, rfl⟩ := hs b
      simp [hk]⟩
    exact Module.finrank_zero_of_subsingleton
