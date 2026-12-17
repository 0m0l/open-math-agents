import OMAStatements.S_arxiv_2409_17009
import Mathlib

open OMA.S_arxiv_2409_17009 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009.main := by
  intro I hfin hup hstab
  refine ⟨?_, ?_⟩
  · intro m hm
    set S : Set ℕ := {δ | zPower m δ ∉ I} with hS
    have hinj : Function.Injective (fun δ : ℕ => zPower m δ) := by
      intro a b hab
      have := congrFun hab 2
      simpa [zPower] using this
    have hSfin : S.Finite := by
      have : S = (fun δ : ℕ => zPower m δ) ⁻¹' Iᶜ := rfl
      rw [this]
      exact hfin.preimage hinj.injOn
    have h0 : (0 : ℕ) ∈ S := by
      show zPower m 0 ∉ I
      simpa [zPower] using hm
    refine ⟨sSup S, Nat.sSup_mem ⟨0, h0⟩ hSfin.bddAbove, fun δ hδ => ?_⟩
    exact le_csSup hSfin.bddAbove hδ
  · intro m
    constructor
    · rintro ⟨hm, hall⟩
      refine ⟨m, 0, hm, by simp [zPower], hm, fun δ hδ => ?_⟩
      by_contra hne
      apply hδ
      apply hup _ (hall 2)
      intro i
      simp only [mulVar, zPower, Pi.add_apply]
      by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [Pi.single_apply, hi]
    · rintro ⟨m', γ, _, rfl, hm, hmax⟩
      have h2 : mulVar (zPower m' γ) 2 ∈ I := by
        by_contra hc
        have : zPower m' (γ + 1) ∉ I := by
          have e : zPower m' (γ + 1) = mulVar (zPower m' γ) 2 := by
            ext i
            simp only [mulVar, zPower, Pi.add_apply]
            by_cases hi : i = 2
            · subst hi; simp; omega
            · simp [Pi.single_apply, hi]
          rw [e]; exact hc
        have := hmax _ this
        omega
      refine ⟨hm, fun i => ?_⟩
      fin_cases i
      · exact hstab _ 0 2 (by decide) h2
      · exact hstab _ 1 2 (by decide) h2
      · exact h2
