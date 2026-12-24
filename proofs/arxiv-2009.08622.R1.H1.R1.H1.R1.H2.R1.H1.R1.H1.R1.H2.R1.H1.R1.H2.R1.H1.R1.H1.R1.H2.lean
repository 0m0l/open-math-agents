import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.FieldTheory.Galois.Basic

-- Credit: @bigdegenenergy

open scoped Classical

noncomputable section

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

-- Record which automorphisms fix a chosen square root.
-- Equal records make the quotient of two roots fixed by every automorphism.
private theorem finiteRepresentatives (K E U : Type) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (g : U → Kˣ) (P : U → Prop)
    (hroots : ∀ x, P x → IsSquare (Units.map (algebraMap K E).toMonoidHom (g x))) :
    ∃ F : Finset U, ∀ x, P x → ∃ y ∈ F, IsSquare (g x / g y) := by
  let A := {x : U // P x}
  let root (x : A) : Eˣ := (hroots x.1 x.2).exists_sq.choose
  have hroot (x : A) : algebraMap K E (g x.1 : K) = (root x : E) ^ 2 :=
    congrArg Units.val (hroots x.1 x.2).exists_sq.choose_spec
  let profile (x : A) (σ : E ≃ₐ[K] E) : Bool := decide (σ (root x : E) = (root x : E))
  let B := Set.range profile
  let rep (p : B) := p.property.choose
  let F := Finset.univ.image (fun p : B => (rep p).val)
  refine ⟨F, fun x hx => ?_⟩
  let a : A := ⟨x, hx⟩
  let p : B := ⟨profile a, ⟨a, rfl⟩⟩
  let b := rep p
  have he : profile b = profile a := p.property.choose_spec
  have hmem : b.val ∈ F := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  refine ⟨b, hmem, (isSquare_iff_exists_sq _).mpr ?_⟩
  let r : E := (root a : E) / (root b : E)
  have hσ (σ : E ≃ₐ[K] E) (u : A) : σ (root u : E) = (root u : E) ∨
      σ (root u : E) = -(root u : E) := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [← map_pow, ← hroot, AlgEquiv.commutes, hroot]
  have hfixed (σ : E ≃ₐ[K] E) : σ r = r := by
    have hab : (σ (root b : E) = (root b : E)) ↔ (σ (root a : E) = (root a : E)) := by
      exact decide_eq_decide.mp (congrFun he σ)
    change σ.toRingEquiv ((root a : E) / (root b : E)) = _
    rw [map_div₀ σ.toRingEquiv]
    change σ (root a : E) / σ (root b : E) = r
    by_cases ha : σ (root a : E) = (root a : E)
    · rw [ha, hab.mpr ha]
    · have ha' := (hσ σ a).resolve_left ha
      have hb' := (hσ σ b).resolve_left (fun h => ha (hab.mp h))
      rw [ha', hb', neg_div_neg_eq]
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed r).mpr hfixed
  have hr : r ≠ 0 := div_ne_zero (root a).ne_zero (root b).ne_zero
  have hz0 : z ≠ 0 := fun h => hr (by simpa [h] using hz.symm)
  refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
  apply (algebraMap K E).injective
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0]
  change algebraMap K E ((g a.val : K) / (g b.val : K)) = algebraMap K E (z ^ 2)
  rw [map_div₀, map_pow, hz, hroot, hroot, div_pow]

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro K E U _ _ _ _ _ g P h
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.finiteRepresentatives K E U g P h
