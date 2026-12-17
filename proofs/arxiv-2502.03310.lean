import OMAStatements.S_arxiv_2502_03310
import Mathlib

open OMA.S_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  have hresp : ∀ a b : G, a⁻¹ * b ∈ H → (σ a)⁻¹ * σ b ∈ H := by
    intro a b h
    rw [← map_inv, ← map_mul]
    exact hH _ h
  let descend : G ⧸ H → G ⧸ H := Quotient.map' σ (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact hresp a b h)
  let incl : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
    Quotient.map' (fun g => (g : G)) (fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa [Subgroup.mem_subgroupOf] using h)
  have hdesc : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := fun _ => rfl
  have hincl : ∀ g : fixedSubgroup σ, incl (QuotientGroup.mk g) = QuotientGroup.mk (g : G) :=
    fun _ => rfl
  have hfixed : ∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ g⁻¹ * σ g ∈ H := by
    intro g
    rw [hdesc, QuotientGroup.eq]
    constructor
    · intro h
      have := H.inv_mem h
      simpa using this
    · intro h
      have := H.inv_mem h
      simpa using this
  refine ⟨descend, incl, hdesc, ?_, hincl, ?_, ?_⟩
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hdesc, hdesc, hσ]
  · intro a b h
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
    rw [hincl, hincl, QuotientGroup.eq] at h
    rw [QuotientGroup.eq, Subgroup.mem_comap]
    simpa using h
  · constructor
    · intro hR
      ext c
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), ⟨h, rfl⟩⟩
      · rintro ⟨hcH, g, rfl⟩
        have hfix : descend (QuotientGroup.mk g) = QuotientGroup.mk g := (hfixed g).2 hcH
        have hmem : QuotientGroup.mk g ∈ Set.range incl := by
          rw [hR]
          exact hfix
        obtain ⟨q, hq⟩ := hmem
        induction q using QuotientGroup.induction_on with
        | H f =>
        rw [hincl, QuotientGroup.eq] at hq
        have hf : σ (f : G) = f := f.2
        refine ⟨(f : G)⁻¹ * g, hq, ?_⟩
        unfold coboundary
        rw [map_mul, map_inv, hf]
        group
    · intro hC
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
      constructor
      · rintro ⟨q', hq'⟩
        induction q' using QuotientGroup.induction_on with
        | H f =>
        show descend (QuotientGroup.mk g) = QuotientGroup.mk g
        rw [hincl] at hq'
        rw [← hq', hdesc]
        rw [show σ (f : G) = f from f.2]
      · intro hfix
        have hc : coboundary σ g ∈ (H : Set G) ∩ Set.range (coboundary σ) :=
          ⟨(hfixed g).1 hfix, g, rfl⟩
        rw [← hC] at hc
        obtain ⟨h, hh, hhc⟩ := hc
        unfold coboundary at hhc
        have hfx : σ (g * h⁻¹) = g * h⁻¹ := by
          rw [map_mul, map_inv]
          have : σ g = g * h⁻¹ * σ h := by
            calc σ g = g * (g⁻¹ * σ g) := by group
              _ = g * (h⁻¹ * σ h) := by rw [hhc]
              _ = g * h⁻¹ * σ h := by group
          rw [this]
          group
        refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hfx⟩, ?_⟩
        rw [hincl, QuotientGroup.eq]
        simpa using hh
