import OMAStatements.S_mo_328171
import Mathlib

namespace OMA.S_mo_328171
variable {G : Type*} [Group G]
private lemma varconj (a b : MulAut G) (hb : b ∈ absCentralAut G) : a*b*a⁻¹ ∈ absCentralAut G := by
  intro x c
  have h := hb (a.symm x) a
  have k := hb (a.symm x) c
  have e : x⁻¹ * (a*b*a⁻¹) x = (a.symm x)⁻¹ * b (a.symm x) := by
    simpa [MulAut.mul_apply, MulAut.inv_apply] using h
  rw [e]
  exact k
private lemma centconj (a b : MulAut G) (hb : b ∈ centVar G) : a*b*a⁻¹ ∈ centVar G := by
  intro c hc
  have h := hb _ (varconj a⁻¹ c hc)
  simp only [inv_inv] at h
  calc
    _ = a*(b*(a⁻¹*c*a))*a⁻¹ := by group
    _ = _ := by rw [h]; group
private lemma innercent (x : G) : MulAut.conj x ∈ centVar G := by
  intro b hb
  ext y
  change x * b y * x⁻¹ = b (x*y*x⁻¹)
  rw [map_mul, map_mul, map_inv]
  have h := hb x (MulAut.conj (b y))
  change b y * (x⁻¹*b x) * (b y)⁻¹ = x⁻¹*b x at h
  calc
    _ = x * (b y * (x⁻¹*b x) * (b y)⁻¹) * b y * (b x)⁻¹ := by group
    _ = _ := by rw [h]; group
end OMA.S_mo_328171
open OMA.S_mo_328171

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  constructor
  · apply Subgroup.characteristic_iff_le_comap.mpr
    intro a
    apply (Subgroup.closure_le _).2
    rintro _ ⟨x,b,hb,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨a x,a*b*a⁻¹,centconj a b hb, ?_⟩
    simp [MulAut.mul_apply, MulAut.inv_apply]
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    apply Subgroup.subset_closure
    refine ⟨x⁻¹,MulAut.conj y,innercent y, ?_⟩
    simp [commutatorElement_def, MulAut.conj_apply, mul_assoc]
