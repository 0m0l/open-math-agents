import OMAStatements.S_mo_60836
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_60836.Aux

open scoped commutatorElement

theorem cube {G : Type*} [Group G] (a b c : G) (hca : c * a = a * c) (hcb : c * b = b * c)
    (hba : b * a = a * b * c) : (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by
  have h1 : ∀ X : G, b * (a * X) = a * (b * (c * X)) := fun X => by
    rw [← mul_assoc, hba]; simp only [mul_assoc]
  have h2 : ∀ X : G, c * (a * X) = a * (c * X) := fun X => by
    rw [← mul_assoc, hca, mul_assoc]
  have h3 : ∀ X : G, c * (b * X) = b * (c * X) := fun X => by
    rw [← mul_assoc, hcb, mul_assoc]
  have h4 : c * b = b * c := hcb
  simp only [pow_three, mul_assoc, h1, h2, h3, h4]

abbrev L : Subgroup (FreeGroup (Fin 2)) := (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2

theorem mem3 (x y z : FreeGroup (Fin 2)) : ⁅⁅x, y⁆, z⁆ ∈ L := by
  show _ ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1, ⊤⁆
  apply Subgroup.commutator_mem_commutator _ (Subgroup.mem_top _)
  rw [Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem key (c : FreeGroup (Fin 2)) (hc : ∃ x y : FreeGroup (Fin 2), c = ⁅x, y⁆)
    (hba : b * a = a * b * c ∨ b * a = c * (a * b)) :
    ∃ g₃ ∈ L, (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 * g₃ := by
  obtain ⟨x, y, rfl⟩ := hc
  refine ⟨(a ^ 3 * b ^ 3 * ⁅x, y⁆ ^ 3)⁻¹ * (a * b) ^ 3, ?_, by group⟩
  rw [← QuotientGroup.eq_one_iff (N := L)]
  have comm : ∀ z : FreeGroup (Fin 2), (QuotientGroup.mk ⁅x, y⁆ : FreeGroup (Fin 2) ⧸ L) *
      QuotientGroup.mk z = QuotientGroup.mk z * QuotientGroup.mk ⁅x, y⁆ := by
    intro z
    rw [← commutatorElement_eq_one_iff_mul_comm]
    have := map_commutatorElement (QuotientGroup.mk' L) ⁅x, y⁆ z
    simp only [QuotientGroup.mk'_apply] at this
    rw [← this, QuotientGroup.eq_one_iff]
    exact mem3 x y z
  have hba' : (QuotientGroup.mk b : FreeGroup (Fin 2) ⧸ L) * QuotientGroup.mk a =
      QuotientGroup.mk a * QuotientGroup.mk b * QuotientGroup.mk ⁅x, y⁆ := by
    rcases hba with h | h
    · rw [← QuotientGroup.mk_mul, h]; rfl
    · rw [← QuotientGroup.mk_mul, h, QuotientGroup.mk_mul, comm, QuotientGroup.mk_mul]
  have := cube _ _ _ (comm a) (comm b) hba'
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, this]
  group

theorem solve :
    (∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * (b⁻¹ * a⁻¹ * b * a) ^ 3 * g₃) ∧
    (∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * (b * a * b⁻¹ * a⁻¹) ^ 3 * g₃) := by
  constructor
  · apply key
    · exact ⟨b⁻¹, a⁻¹, by simp [commutatorElement_def]⟩
    · left; group
  · apply key
    · exact ⟨b, a, by simp [commutatorElement_def]⟩
    · right; group

end OMA.S_mo_60836.Aux

theorem OMA.solution : type_of% @OMA.S_mo_60836.main := OMA.S_mo_60836.Aux.solve
