import OMAStatements.S_mo_287681
import Mathlib

open Set OMA.S_mo_287681 in
theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  have hol : holDomain (univ : Set ℂ) := by
    refine ⟨isOpen_univ, isConnected_univ, ?_⟩
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : hull univ {g | DifferentiableOn ℂ g univ} K =
          ⋂ (g : ℂ → ℂ) (_ : g ∈ {g : ℂ → ℂ | DifferentiableOn ℂ g univ}) (r : ℝ)
            (_ : ∀ w ∈ K, ‖g w‖ ≤ r), {z | ‖g z‖ ≤ r} := by
        ext z; simp [hull]
      rw [e]
      refine isClosed_biInter (fun g hg => isClosed_iInter (fun r => isClosed_iInter
        (fun _ => ?_)))
      exact isClosed_le (continuous_norm.comp (differentiableOn_univ.mp hg).continuous)
        continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
      intro z hz
      have h1 := hz.2 id differentiableOn_id R (fun w hw => hR w hw)
      simpa using h1
  refine ⟨⟨univ, fun z => z ^ 2, hol, ?_, ?_, ?_⟩, ?_⟩
  · exact (differentiable_id.pow 2).differentiableOn
  · have h2 : (fun z : ℂ => z ^ 2) '' univ = univ := by
      rw [image_univ, range_eq_univ]
      intro w
      exact IsAlgClosed.exists_pow_nat_eq w (by norm_num)
    rw [h2]; exact hol
  · intro h
    have h3 := h (mem_univ (1 : ℂ)) (mem_univ (-1 : ℂ)) (by norm_num)
    norm_num at h3
  · intro D F G e hF hconv K hKD hK
    have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    have hK'D : e.symm '' K ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hKD hw
      simpa using hd
    have hc := hconv _ hK'D hK'
    have eq : hull (e '' D) G K = e '' hull D F (e.symm '' K) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        intro g' hg' r hr
        rw [hF] at hg'
        obtain ⟨g, hg, rfl⟩ := hg'
        apply hz g hg r
        intro w hw
        have h4 := hr (e.symm w) ⟨w, hw, rfl⟩
        simpa using h4
      · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        intro g hg r hr
        have hg' : (g ∘ e) ∈ F := by rw [hF]; exact ⟨g, hg, rfl⟩
        apply hxh (g ∘ e) hg' r
        rintro _ ⟨w, hw, rfl⟩
        simpa using hr w hw
    rw [eq]
    exact hc.image e.continuous
