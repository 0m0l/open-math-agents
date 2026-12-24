import OMAStatements.S_mo_196419
import Mathlib

open Finset OMA.S_mo_196419

private theorem valid_relabel {n k : ℕ} (π : Equiv.Perm (Fin n)) {m : Table n k} (h : valid m) :
    valid (relabel π m) := by
  obtain ⟨hsize,hodd,hlam,hcov⟩ := h
  refine ⟨(π.symm.finsetCongr.sum_comp (fun S => (m S).val)).trans hsize, ?_, ?_, ?_⟩
  · intro S hs
    simpa using hodd _ hs
  · intro S T hs ht
    simpa using hlam _ _ hs ht
  · intro i
    obtain ⟨S,hi,hp⟩ := hcov (π.symm i)
    refine ⟨S.map π.toEmbedding, mem_map.mpr ⟨π.symm i, hi, π.apply_symm_apply i⟩, ?_⟩
    simpa [relabel, map_map] using hp

local instance {n k : ℕ} : MulAction (Equiv.Perm (Fin n)) (Config n k) where
  smul π m := ⟨relabel π m.val, valid_relabel _ m.property⟩
  one_smul m := by
    apply Subtype.ext
    funext S
    change m.val (S.map (Function.Embedding.refl _)) = m.val S
    rw [map_refl]
  mul_smul π τ m := by
    apply Subtype.ext
    funext S
    change relabel (π*τ) m.val S = relabel π (relabel τ m.val) S
    simp only [relabel, map_map]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_196419.main := by
  classical
  intro n k
  let G := Equiv.Perm (Fin n)
  let C := Config n k
  let O := Quotient (MulAction.orbitRel G C)
  let : Fintype C := Fintype.ofFinite _
  let : Fintype O := Fintype.ofFinite _
  have hf (π : G) : Fintype.card (MulAction.fixedBy C π) = fixedCount k π := by
    rw [fixedCount, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine { toFun := fun m => ⟨m.val.val, ?_⟩
             invFun := fun m => ⟨⟨m.val, (mem_filter.mp m.property).2.1⟩, ?_⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
    · apply mem_filter.mpr
      refine ⟨mem_univ _, m.val.property, ?_⟩
      exact congrFun (congrArg Subtype.val m.property)
    · apply Subtype.ext
      exact funext (mem_filter.mp m.property).2.2
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G C
  simp_rw [hf] at h
  rw [h]
  have equiv : Quot (@isoRel n k) ≃ O := Quot.congrRight (fun x y => by
    change (∃ π : G, relabel π y.val = x.val) ↔ ∃ π : G, π • y = x
    simp only [Subtype.ext_iff]; rfl)
  unfold typeCount
  rw [Nat.card_congr equiv]
  change Nat.card O = Fintype.card O * Fintype.card (Equiv.Perm (Fin n)) / n.factorial
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial_pos]
