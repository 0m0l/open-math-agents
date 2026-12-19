import OMAStatements.S_mo_308706
import Mathlib

open Equiv

abbrev OMA.m308706x : Perm (Fin 4) := swap 0 1 * swap 2 3

def OMA.m308706K1 : Subgroup (Perm (Fin 4)) where
  carrier := {σ | σ ∈ ({1, OMA.m308706x, swap 0 2, swap 1 3, swap 0 2 * swap 1 3,
     swap 0 3 * swap 1 2, OMA.m308706x * swap 0 2, swap 0 2 * OMA.m308706x} : Finset (Perm (Fin 4)))}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

def OMA.m308706K2 : Subgroup (Perm (Fin 4)) where
  carrier := {σ | σ ∈ ({1, OMA.m308706x, swap 0 1, swap 2 3, swap 0 2 * swap 1 3,
     swap 0 3 * swap 1 2, swap 0 1 * (swap 0 2 * swap 1 3), (swap 0 2 * swap 1 3) * swap 0 1} : Finset (Perm (Fin 4)))}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

instance OMA.m308706dec1 : DecidablePred (· ∈ OMA.m308706K1) := fun σ =>
  show Decidable (σ ∈ ({1, OMA.m308706x, swap 0 2, swap 1 3, swap 0 2 * swap 1 3,
     swap 0 3 * swap 1 2, OMA.m308706x * swap 0 2, swap 0 2 * OMA.m308706x} : Finset (Perm (Fin 4)))) from inferInstance

instance OMA.m308706dec2 : DecidablePred (· ∈ OMA.m308706K2) := fun σ =>
  show Decidable (σ ∈ ({1, OMA.m308706x, swap 0 1, swap 2 3, swap 0 2 * swap 1 3,
     swap 0 3 * swap 1 2, swap 0 1 * (swap 0 2 * swap 1 3), (swap 0 2 * swap 1 3) * swap 0 1} : Finset (Perm (Fin 4)))) from inferInstance

lemma OMA.m308706nil (K : Subgroup (Perm (Fin 4))) (hK : ∀ σ : Perm (Fin 4), σ ∈ K → σ ^ 2 ^ 3 = 1)
    (g : Perm (Fin 4)) (hx : OMA.m308706x ∈ K) (hg : g ∈ K) :
    g ∈ OMA.S_mo_308706.nilpotentizer OMA.m308706x := by
  have hle : Subgroup.closure ({OMA.m308706x, g} : Set (Perm (Fin 4))) ≤ K := by
    rw [Subgroup.closure_le]; intro y hy
    rcases hy with rfl | rfl <;> assumption
  have hP : IsPGroup 2 (Subgroup.closure ({OMA.m308706x, g} : Set (Perm (Fin 4)))) := by
    intro y; exact ⟨3, Subtype.ext (by simpa using hK y (hle y.2))⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsPGroup.isNilpotent (p := 2) hP

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have h1 : swap 0 2 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact OMA.m308706nil OMA.m308706K1 (by decide) _ (by decide) (by decide)
  have h2 : swap 0 1 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact OMA.m308706nil OMA.m308706K2 (by decide) _ (by decide) (by decide)
  have h3 := H.mul_mem h1 h2
  rw [← SetLike.mem_coe, hH] at h3
  set L := Subgroup.closure ({OMA.m308706x, swap 0 2 * swap 0 1} : Set (Perm (Fin 4)))
  have hc : ∀ z : Perm (Fin 4), z * OMA.m308706x = OMA.m308706x * z →
      z * (swap 0 2 * swap 0 1) = (swap 0 2 * swap 0 1) * z → z = 1 := by decide
  haveI : Group.IsNilpotent L := h3
  have hxL : OMA.m308706x ∈ L := Subgroup.subset_closure (by simp)
  have hcL : swap 0 2 * swap 0 1 ∈ L := Subgroup.subset_closure (by simp)
  haveI : Nontrivial L := ⟨⟨⟨OMA.m308706x, hxL⟩, 1,
    fun h => absurd (congrArg Subtype.val h) (show OMA.m308706x ≠ 1 by decide)⟩⟩
  apply Group.IsNilpotent.center_ne_bot (G := L)
  rw [eq_bot_iff]; intro z hz
  rw [Subgroup.mem_center_iff] at hz
  have e1 := congrArg Subtype.val (hz ⟨OMA.m308706x, hxL⟩)
  have e2 := congrArg Subtype.val (hz ⟨_, hcL⟩)
  simp only [Subgroup.coe_mul] at e1 e2
  rw [Subgroup.mem_bot]; exact Subtype.ext (hc z.1 e1.symm e2.symm)
