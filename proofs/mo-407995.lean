import OMAStatements.S_mo_407995
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open scoped TensorProduct
open OMA.S_mo_407995

theorem OMA.solution : type_of% @OMA.S_mo_407995.main := by
  intro ι V _ _ _ b
  let B := b.tensorProduct b
  let τ := TensorProduct.comm (ZMod 2) V V
  have bt (i j : ι) : B (i, j) = b i ⊗ₜ[ZMod 2] b j :=
    Module.Basis.tensorProduct_apply b b i j
  have sw (i j : ι) : τ (b i ⊗ₜ[ZMod 2] b j) = b j ⊗ₜ[ZMod 2] b i :=
    TensorProduct.comm_tmul (ZMod 2) V V (b i) (b j)
  refine ⟨?_, ?_, ?_⟩
  · let D : Set (ι × ι) := {p | p.1 = p.2}
    have hd : B '' D = Set.range (fun i : ι => b i ⊗ₜ[ZMod 2] b i) := by
      ext x
      constructor
      · rintro ⟨⟨i,j⟩, h, rfl⟩
        change i = j at h
        subst j
        exact ⟨i, (bt i i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(i,i), rfl, bt i i⟩
    have ho : B '' Dᶜ = {x | ∃ i j : ι, i ≠ j ∧ x = b i ⊗ₜ[ZMod 2] b j} := by
      ext x
      constructor
      · rintro ⟨⟨i,j⟩, h, rfl⟩
        exact ⟨i,j,h,bt i j⟩
      · rintro ⟨i,j,h,rfl⟩
        exact ⟨(i,j),h,bt i j⟩
    unfold diagSubmodule offDiagSubmodule
    rw [← hd, ← ho]
    exact B.linearIndependent.isCompl_span_image B.span_eq (isCompl_compl)
  · intro x hx
    change τ x = x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact sw i i
    | zero => exact map_zero τ
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  · ext x
    change (x ∈ offDiagSubmodule b ∧ τ x = x) ↔ x ∈ symOffDiagSubmodule b
    constructor
    · rintro ⟨hx, hfix⟩
      let P := B.constr (ZMod 2) (fun p => if p.1 < p.2 then B p else 0)
      have proj (i j : ι) : P (b i ⊗ₜ[ZMod 2] b j) =
          if i < j then b i ⊗ₜ[ZMod 2] b j else 0 := by
        rw [← bt]
        exact B.constr_basis (ZMod 2) _ (i,j)
      have split : x = P x + τ (P (τ x)) ∧ P x + τ (P x) ∈ symOffDiagSubmodule b := by
        clear hfix
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i,j,h,rfl⟩ := hx
          rcases lt_or_gt_of_ne h with hij | hji
          · rw [sw, proj, proj, if_pos hij, if_neg (not_lt.mpr hij.le), map_zero, add_zero, sw]
            exact ⟨rfl, Submodule.subset_span ⟨i,j,hij,rfl⟩⟩
          · rw [sw, proj, proj, if_neg (not_lt.mpr hji.le), if_pos hji, sw, zero_add,
              map_zero, zero_add]
            exact ⟨rfl, Submodule.zero_mem _⟩
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [map_add]
          constructor
          · rw [add_add_add_comm (P x) (P y), ← hx.1, ← hy.1]
          · rw [add_add_add_comm]
            exact Submodule.add_mem _ hx.2 hy.2
        | smul a x _ hx =>
          simp only [map_smul, ← smul_add]
          exact ⟨congrArg (fun z => a • z) hx.1, Submodule.smul_mem _ a hx.2⟩
      rw [hfix] at split
      exact split.1.symm ▸ split.2
    · intro hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,j,h,rfl⟩ := hx
        constructor
        · exact Submodule.add_mem _ (Submodule.subset_span ⟨i,j,h.ne,rfl⟩)
            (Submodule.subset_span ⟨j,i,h.ne',rfl⟩)
        · rw [map_add, sw, sw, add_comm]
      | zero => exact ⟨Submodule.zero_mem _, map_zero τ⟩
      | add x y _ _ hx hy =>
        exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩
      | smul a x _ hx =>
        exact ⟨Submodule.smul_mem _ a hx.1, by rw [map_smul, hx.2]⟩
