import OMAStatements.S_mo_310537
import Mathlib

open OMA.S_mo_310537

theorem OMA.solution : type_of% @OMA.S_mo_310537.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Chain complex identity, unobstructedness equivalence, Dbar sufficiency
    intro L0 L1a L1b L2 _ _ _ _ _ _ _ _ dbar df0 df1 Dbar hcomm
    refine ⟨?_, ?_, ?_⟩
    · ext v
      have hv := congr_arg (fun f => f v) hcomm
      simp [defD0, defD1, LinearMap.comp_apply] at hv ⊢
      rw [← hv, add_neg_cancel]
    · constructor
      · intro hsurj
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq]
        exact hsurj (x - y)
      · intro hsub y
        have h0 : (Submodule.Quotient.mk y : L2 ⧸ LinearMap.range (defD1 df1 Dbar)) = 0 :=
          Subsingleton.elim _ _
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
    · intro hsurj y
      obtain ⟨ξ, hξ⟩ := hsurj y
      exact ⟨(0, ξ), by simp [defD1, LinearMap.coprod_apply, hξ]⟩
  · -- (2) Separation: Dbar not surjective yet d1 surjective
    refine ⟨LinearMap.id, 0, ?_, ?_⟩
    · intro h; obtain ⟨x, hx⟩ := h 1; simp at hx
    · intro y; exact ⟨(y, 0), by simp [defD1, LinearMap.coprod_apply]⟩
  · -- (3) Euler characteristic identity for finite-dimensional L•
    intro L0 L1a L1b L2 _ _ _ _ _ _ _ _ _ _ _ _ dbar df0 df1 Dbar hcomm
    dsimp only
    let d0 := defD0 dbar df0
    let d1 := defD1 df1 Dbar
    have hcomp : d1.comp d0 = 0 := by
      ext v
      have hv := congr_arg (fun f => f v) hcomm
      simp [d0, d1, defD0, defD1, LinearMap.comp_apply] at hv ⊢
      rw [← hv, add_neg_cancel]
    have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
      rintro _ ⟨v, rfl⟩
      show d1 (d0 v) = 0
      exact congr_arg (fun f => f v) hcomp
    have hrn0 : Module.finrank ℝ (LinearMap.range d0) + Module.finrank ℝ (LinearMap.ker d0) =
        Module.finrank ℝ L0 := LinearMap.finrank_range_add_finrank_ker d0
    have hrn1 : Module.finrank ℝ (LinearMap.range d1) + Module.finrank ℝ (LinearMap.ker d1) =
        Module.finrank ℝ L1a + Module.finrank ℝ L1b := by
      have h := LinearMap.finrank_range_add_finrank_ker d1
      rwa [Module.finrank_prod] at h
    have hq1 : Module.finrank ℝ (LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype) +
        Module.finrank ℝ ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
        Module.finrank ℝ (LinearMap.ker d1) :=
      Submodule.finrank_quotient_add_finrank _
    have hcomap_eq : Module.finrank ℝ ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
        Module.finrank ℝ (LinearMap.range d0) := by
      have he : (LinearMap.range d0).comap (LinearMap.ker d1).subtype ≃ₗ[ℝ] LinearMap.range d0 := by
        refine LinearEquiv.ofBijective
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          ⟨fun x y h => Subtype.ext (Subtype.ext (by
              have hv := congr_arg (fun z : LinearMap.range d0 => z.1) h
              exact hv)),
           fun y => ⟨⟨⟨y.1, hle y.2⟩, y.2⟩, rfl⟩⟩
      exact he.finrank_eq
    have hq2 : Module.finrank ℝ (L2 ⧸ LinearMap.range d1) + Module.finrank ℝ (LinearMap.range d1) =
        Module.finrank ℝ L2 :=
      Submodule.finrank_quotient_add_finrank _
    rw [hcomap_eq] at hq1
    dsimp only [d0, d1] at hrn0 hrn1 hq1 hq2
    refine ⟨by omega, fun h0 h2 => by omega⟩
  · -- (4) Riemann-Roch virtual real dimension arithmetic
    intro l0 l1a l1b l2 g n m c1 h1 h2
    linarith
