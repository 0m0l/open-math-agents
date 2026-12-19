import OMAStatements.S_mo_420398
import Mathlib

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_420398.main := by
  intro G _ _ p _ H P hp
  have mv (K : Subgroup G) (hk : IsPGroup p K) (le : K ≤ H) : ∃ a ∈ H, ∀ x ∈ K, a * x * a⁻¹ ∈ P.toSubgroup := by
    obtain ⟨T, hT⟩ := (hk.of_equiv (subgroupOfEquivOfLe le).symm).exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq H T (P.subtype hp)
    exact ⟨a, a.2, fun x hx => by
      have hh : a * (⟨x, le hx⟩ : H) * a⁻¹ ∈ a • T := by rw [Sylow.smul_def]; exact ⟨_, hT hx, rfl⟩
      rwa [ha] at hh⟩
  refine ⟨fun F S hS g hg => ?_, fun F K hk le g hg => ?_⟩
  · have hK : closure S ≤ P.toSubgroup := (closure_le _).2 hS
    have hm : closure S ≤ H.comap (MulAut.conj g).toMonoidHom := (closure_le _).2 fun x hx => hp (hg x hx)
    obtain ⟨h, hh, hc⟩ := F (closure S) (P.isPGroup'.to_le hK) (hK.trans hp) g fun _ hx => hm hx
    exact ⟨h, hh, fun x hx => by
      have e := mem_centralizer_iff.1 hc x (subset_closure hx)
      calc g * x * g⁻¹ = h * (h⁻¹ * g * x) * g⁻¹ := by group
        _ = h * (x * (h⁻¹ * g)) * g⁻¹ := by rw [← e]
        _ = h * x * h⁻¹ := by group⟩
  · obtain ⟨a, ha, ha'⟩ := mv K hk le
    obtain ⟨b, hb, hb'⟩ := mv (K.map (MulAut.conj g).toMonoidHom) (hk.map _) (by rintro _ ⟨x, hx, rfl⟩; exact hg x hx)
    obtain ⟨h, hh, e⟩ := F ((fun x : G => a * x * a⁻¹) '' (K : Set G)) (by rintro _ ⟨x, hx, rfl⟩; exact ha' x hx)
      (b * g * a⁻¹) (by rintro _ ⟨x, hx, rfl⟩; convert hb' (g * x * g⁻¹) ⟨x, hx, rfl⟩ using 1; group)
    refine ⟨b⁻¹ * h * a, H.mul_mem (H.mul_mem (H.inv_mem hb) hh) ha, mem_centralizer_iff.2 fun x hx => ?_⟩
    have he := e _ ⟨x, hx, rfl⟩
    calc x * ((b⁻¹ * h * a)⁻¹ * g) = a⁻¹ * h⁻¹ * (h * (a * x * a⁻¹) * h⁻¹) * b * g := by group
      _ = a⁻¹ * h⁻¹ * (b * g * a⁻¹ * (a * x * a⁻¹) * (b * g * a⁻¹)⁻¹) * b * g := by rw [he]
      _ = (b⁻¹ * h * a)⁻¹ * g * x := by group
