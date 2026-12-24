import OMAStatements.S_mo_515360
import Mathlib

open CategoryTheory Opposite
open OMA.S_mo_515360

theorem OMA.solution : type_of% @OMA.S_mo_515360.main := by
  intro C _ J hJ
  have hsup_pb : ∀ ⦃c c' : C⦄ (f : c' ⟶ c) ⦃U : Sieve c⦄,
      U ∈ supersetClosure J c → U.pullback f ∈ supersetClosure J c' := by
    rintro c c' f U' ⟨U, hU, hle⟩
    obtain ⟨V, hV, hVle⟩ := hJ f hU
    exact ⟨V, hV, hVle.trans (Sieve.pullback_monotone f hle)⟩
  have hc216 : ∀ (A : Cᵒᵖ ⥤ Type _), IsCoverageSheaf J A →
      ∀ ⦃c : C⦄ ⦃U U' : Sieve c⦄, U ∈ J c → U ≤ U' → Presieve.IsSheafFor A (U' : Presieve c) := by
    intro A hA c U U' hU hle x hx
    let xU : Presieve.FamilyOfElements A (U : Presieve c) := fun _ f hf => x f (hle _ hf)
    have hxU : xU.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ hw =>
      hx g₁ g₂ (hle _ hf₁) (hle _ hf₂) hw
    obtain ⟨t, ht, huniq⟩ := hA hU xU hxU
    refine ⟨t, ?_, fun t' ht' => huniq t' (fun _ f hf => ht' f (hle _ hf))⟩
    intro d f hf
    obtain ⟨V, hV, hVle⟩ := hJ f hU
    let y : Presieve.FamilyOfElements A (V : Presieve d) :=
      fun _ g hg => x (g ≫ f) (hVle _ hg |> fun hmem => hle _ hmem)
    have hy : y.Compatible := fun _ _ _ k₁ k₂ g₁ g₂ hg₁ hg₂ hw => by
      have hw' : k₁ ≫ (g₁ ≫ f) = k₂ ≫ (g₂ ≫ f) := by
        rw [← Category.assoc, ← Category.assoc, hw]
      exact hx k₁ k₂ (hle _ (hVle _ hg₁)) (hle _ (hVle _ hg₂)) hw'
    obtain ⟨_, _, hVuniq⟩ := hA hV y hy
    have h1 : y.IsAmalgamation (A.map f.op t) := fun e g hg => by
      have hmap : A.map g.op (A.map f.op t) = A.map (g ≫ f).op t := by
        rw [op_comp, A.map_comp, types_comp_apply]
      exact hmap.trans (ht (g ≫ f) (hVle _ hg))
    have h2 : y.IsAmalgamation (x f hf) := fun e g hg => by
      have hcomp := hx g (𝟙 e) hf (hle _ (hVle _ hg)) (by simp)
      have hid : A.map (𝟙 e).op (x (g ≫ f) (hle _ (hVle _ hg))) =
          x (g ≫ f) (hle _ (hVle _ hg)) := by
        rw [op_id, A.map_id]; rfl
      exact hcomp.trans hid
    exact (hVuniq _ h1).trans (hVuniq _ h2).symm
  have hsup_iff : ∀ (A : Cᵒᵖ ⥤ Type _), IsCoverageSheaf (supersetClosure J) A ↔ IsCoverageSheaf J A :=
    fun A => ⟨fun h c U hU => h ⟨U, hU, le_rfl⟩,
      fun h c U' ⟨U, hU, hle⟩ => hc216 A h hU hle⟩
  have hpb_iff : ∀ (A : Cᵒᵖ ⥤ Type _), IsCoverageSheaf (pullbackClosure J) A ↔ IsCoverageSheaf J A := by
    intro A; constructor
    · intro h c U hU
      have hmem : U ∈ pullbackClosure J c := ⟨c, 𝟙 c, U, hU, Sieve.pullback_id.symm⟩
      exact h hmem
    · rintro h c _ ⟨d, f, U, hU, rfl⟩
      obtain ⟨V, hV, hVle⟩ := hJ f hU
      exact hc216 A h hV hVle
  exact ⟨hsup_pb, hc216, hsup_iff, hpb_iff⟩
