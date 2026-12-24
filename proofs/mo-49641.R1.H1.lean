import OMAReductions.R_mo_49641_R1

-- Credit: @bigdegenenergy

open Set
open scoped Manifold ContDiff
open OMA.S_mo_49641 (SteinOn)

theorem OMA.solution : OMA.R_mo_49641_R1.H1 := by
  classical
  intro n X _ _ a b hΩ hselector
  obtain ⟨g, hg, hgmem⟩ := hselector
  let Ω : Set (ℂ × X) := {q | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2}
  let I := 𝓘(ℂ, Fin n → ℂ)
  let J := 𝓘(ℂ).prod I
  change SteinOn J Ω at hΩ
  change SteinOn I (univ : Set X)
  obtain ⟨_, hT, hsep, hcomp⟩ := hΩ
  let e : X → ℂ × X := fun x => (g x, x)
  have he : ContMDiff I J ∞ e := hg.prodMk contMDiff_id
  have hemem (x : X) : e x ∈ Ω := hgmem x
  have heinj : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  letI : T2Space Ω := hT
  let es : X → Ω := fun x => ⟨e x, hemem x⟩
  letI : T2Space X := T2Space.of_injective_continuous (f := es)
    (fun _ _ h => heinj (congrArg Subtype.val h)) (he.continuous.subtype_mk hemem)
  have restrict_holo (f : ℂ × X → ℂ) (hf : ContMDiffOn J 𝓘(ℂ) ∞ f Ω) :
      ContMDiffOn I 𝓘(ℂ) ∞ (f ∘ e) univ :=
    hf.comp he.contMDiffOn (fun x _ => hemem x)
  refine ⟨isOpen_univ, inferInstance, ?_, ?_⟩
  · intro x _ y _ hxy
    obtain ⟨f, hf, hfxy⟩ := hsep (e x) (hemem x) (e y) (hemem y) (fun h => hxy (heinj h))
    exact ⟨f ∘ e, restrict_holo f hf, hfxy⟩
  · intro K _ hK
    let L : Set (ℂ × X) := {q ∈ Ω | ∀ f : ℂ × X → ℂ, ContMDiffOn J 𝓘(ℂ) ∞ f Ω →
      ∃ r ∈ e '' K, ‖f q‖ ≤ ‖f r‖}
    have hL : IsCompact L := hcomp (e '' K) (by
      rintro _ ⟨x, _, rfl⟩
      exact hemem x) (hK.image he.continuous)
    have hproj : ContMDiff J I ∞ (@Prod.snd ℂ X) := contMDiff_snd
    have hEq : Prod.snd '' L = {x ∈ (univ : Set X) | ∀ f : X → ℂ,
        ContMDiffOn I 𝓘(ℂ) ∞ f univ → ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        change q ∈ Ω ∧ _ at hq
        refine ⟨mem_univ _, ?_⟩
        intro f hf
        have hp : ContMDiffOn J 𝓘(ℂ) ∞ (f ∘ Prod.snd) Ω :=
          hf.comp hproj.contMDiffOn (fun _ _ => mem_univ _)
        obtain ⟨_, ⟨y, hy, rfl⟩, hle⟩ := hq.2 _ hp
        exact ⟨y, hy, hle⟩
      · rintro ⟨_, hx⟩
        refine ⟨e x, ?_, rfl⟩
        refine ⟨hemem x, ?_⟩
        intro f hf
        obtain ⟨y, hy, hle⟩ := hx (f ∘ e) (restrict_holo f hf)
        exact ⟨e y, mem_image_of_mem e hy, hle⟩
    rw [← hEq]
    exact hL.image continuous_snd
