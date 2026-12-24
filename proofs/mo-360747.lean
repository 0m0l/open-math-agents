import OMAStatements.S_mo_360747
import Mathlib

open OMA.S_mo_360747 in
theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v M
  have hw : ∑ e ∈ E, w e * bit (b e) = ∑ e ∈ M, w e := by
    simp only [M]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro e _
    cases b e <;> simp [bit]
  have hp : ∀ y : L × R → L × R → ℝ, (∀ e ∈ E, ∀ f ∈ E.erase e, y e f = bit (b e) * bit (b f)) →
      ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * y e f = ∑ e ∈ M, ∑ f ∈ M.erase e, p e f := by
    intro y hy
    simp only [M]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [← Finset.filter_erase, Finset.sum_filter]
    split_ifs with hbe
    · refine Finset.sum_congr rfl ?_
      intro f hf
      rw [hy e he f hf, hbe]
      cases b f <;> simp [bit]
    · apply Finset.sum_eq_zero
      intro f hf
      rw [hy e he f hf]
      simp [bit, hbe]
  have hforce : ∀ (x z : Bool) (t : ℝ), 0 ≤ t → t ≤ bit x → t ≤ bit z → bit x + bit z - 1 ≤ t →
      t = bit x * bit z := by
    intro x z t h1 h2 h3 h4
    cases x <;> cases z <;> simp [bit] at * <;> linarith
  constructor
  · rintro ⟨hM, hv⟩
    refine ⟨?_, fun e f => bit (b e) * bit (b f), ?_, ?_⟩
    · intro e he f hf hne hsh
      cases hbe : b e <;> cases hbf : b f <;> simp [bit]
      have hm := hM e (by simp only [M, Finset.mem_filter]; exact ⟨he, hbe⟩)
        f (by simp only [M, Finset.mem_filter]; exact ⟨hf, hbf⟩) hne
      rcases hsh with h | h
      · exact absurd h hm.1
      · exact absurd h hm.2
    · intro e _ f _
      cases hbe : b e <;> cases hbf : b f <;> simp [bit, hbe, hbf]
    · rw [hv, hw, hp _ (fun e _ f _ => rfl)]
  · rintro ⟨hc, y, hyb, hv⟩
    refine ⟨?_, ?_⟩
    · intro e he f hf hne
      simp only [M, Finset.mem_filter] at he hf
      have := hc e he.1 f hf.1 hne
      rw [he.2, hf.2] at this
      simp [bit] at this
      norm_num at this
      tauto
    · rw [hv, hw, hp y (fun e he f hf => by
        obtain ⟨h1, h2, h3, h4⟩ := hyb e he f hf
        exact hforce _ _ _ h1 h2 h3 h4)]
