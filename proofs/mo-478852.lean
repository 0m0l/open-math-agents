import OMAStatements.S_mo_478852
import Mathlib
open OMA.S_mo_478852 Filter Topology
private lemma mapLine (r : ℕ) (v : V) : (line v).map (proj r) = line (proj r v) := by
  simp [line, Submodule.map_span]
private lemma coord (a b : ℂ) : (a,b) ∈ slice ↔ b ≠ 0 ∨ a = 0 := by
  change incidence _ _ _ ↔ _
  unfold incidence
  rw [mapLine, mapLine]
  have h₁ : proj 1 ![a,1,0] = a • (![1,0,0] : V) := by ext i; fin_cases i <;> simp [proj]
  have h₂ : proj 2 ![b,0,1] = b • (![1,0,0] : V) := by ext i; fin_cases i <;> simp [proj]
  rw [h₁,h₂]
  unfold line
  simp only [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨c,h⟩,_⟩
    by_cases hb : b = 0
    · exact Or.inr (by simpa [hb] using (congrFun h 0).symm)
    · exact Or.inl hb
  · intro h
    refine ⟨?_, ⟨b,rfl⟩⟩
    rcases h with hb | ha
    · exact ⟨a / b, by rw [smul_smul, div_mul_cancel₀ _ hb]⟩
    · exact ⟨0, by simp [ha]⟩
private lemma axis (F : Set (ℂ × ℂ)) (hf : IsClosed F) (h : slice ⊆ F) (a : ℂ) : (a,0) ∈ F := by
  apply hf.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) (f := fun b => (a,b))
  · exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact h ((coord a b).2 (Or.inl hb))
theorem OMA.solution : type_of% @OMA.S_mo_478852.main := by
  rintro ⟨U,F,hu,hf,he⟩
  have hh : slice ⊆ F := he ▸ Set.inter_subset_right
  have hz : ((0,0) : ℂ × ℂ) ∈ U := by
    have := (coord 0 0).2 (Or.inr rfl)
    rw [he] at this
    exact this.1
  have hc : Continuous (fun a : ℂ => (a,(0:ℂ))) := continuous_id.prodMk continuous_const
  have hn := (hu.preimage hc).mem_nhds hz
  have ht : ∀ᶠ a in 𝓝[≠] (0:ℂ), (a,(0:ℂ)) ∈ U := mem_nhdsWithin_of_mem_nhds hn
  have hne : ∀ᶠ a in 𝓝[≠] (0 : ℂ), a ≠ 0 := self_mem_nhdsWithin
  have hev : ∀ᶠ a in 𝓝[≠] (0 : ℂ), a ≠ 0 ∧ (a,(0:ℂ)) ∈ U :=
    hne.and ht
  obtain ⟨a,⟨ha,hau⟩⟩ := hev.exists
  have hs : (a,0) ∈ slice := he ▸ ⟨hau, axis F hf hh a⟩
  rcases (coord a 0).1 hs with h | h
  · exact h rfl
  · exact ha h
