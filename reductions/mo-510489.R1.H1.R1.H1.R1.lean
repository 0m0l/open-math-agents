import OMAReductions.R_mo_510489_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_mo_510489_R1_H1_R1_H1_R1
open Set Metric OMA.S_mo_510489

/-- A disk chart with some boundary parametrization. -/
def H1 : Prop :=
  ∀ {C : Set Plane}, Nonempty (sphere (0 : Plane) 1 ≃ₜ C) →
    let L := C ∪ {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}
    ∃ (p : sphere (0 : Plane) 1 ≃ₜ C) (F : closedBall (0 : Plane) 1 ≃ₜ L),
      ∀ x : sphere (0 : Plane) 1,
        F ⟨x, sphere_subset_closedBall x.property⟩ = ⟨p x, Or.inl (p x).property⟩

/-- Boundary reparametrization on the round disk. -/
def H2 : Prop :=
  ∀ e : sphere (0 : Plane) 1 ≃ₜ sphere (0 : Plane) 1,
    ∃ f : closedBall (0 : Plane) 1 ≃ₜ closedBall (0 : Plane) 1,
      ∀ x : sphere (0 : Plane) 1, f ⟨x, sphere_subset_closedBall x.property⟩ =
        ⟨e x, sphere_subset_closedBall (e x).property⟩

theorem main : H1 → H2 → OMA.R_mo_510489_R1_H1_R1.H1 := by
  intro chart radial C D hC hD e
  obtain ⟨p,F,hF⟩ := chart hC
  obtain ⟨q,G,hG⟩ := chart hD
  obtain ⟨f,hf⟩ := radial (p.trans (e.trans q.symm))
  refine ⟨F.symm.trans (f.trans G), fun x => ?_⟩
  obtain ⟨z,rfl⟩ := p.surjective x
  simp only [Homeomorph.trans_apply, ← hF z, Homeomorph.symm_apply_apply, hf, hG,
    Homeomorph.apply_symm_apply]

end OMA.R_mo_510489_R1_H1_R1_H1_R1
