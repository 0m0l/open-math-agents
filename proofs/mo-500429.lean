import OMAStatements.S_mo_500429
import Mathlib

namespace OMA.W3010.mo500429

open CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

/-- The graded module with a copy of the integers in every degree. -/
def gZ : ℤ → ModuleCat.{0} ℤ := fun _ => ModuleCat.of ℤ ℤ

lemma id_ne_zero : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) h
  simp only [ModuleCat.hom_id, ModuleCat.hom_zero] at h1
  exact one_ne_zero h1

/-- The degreewise idempotent endomorphism selected by a set of degrees. -/
noncomputable def sel (S : Set ℤ) : Discrete.functor gZ ⟶ Discrete.functor (fun i => gZ (i + 0)) := by
  classical
  exact Discrete.natTrans (fun i => if i.as ∈ S then 𝟙 (ModuleCat.of ℤ ℤ) else 0)

lemma sel_app (S : Set ℤ) (i : ℤ) [Decidable (i ∈ S)] :
    (sel S).app ⟨i⟩ = if i ∈ S then 𝟙 (ModuleCat.of ℤ ℤ) else 0 := by
  unfold sel
  simp only [Discrete.natTrans_app]
  congr 1

lemma sel_inj : Function.Injective sel := by
  classical
  intro S T h
  ext i
  have h1 := congrArg (fun τ : Discrete.functor gZ ⟶ Discrete.functor (fun i => gZ (i + 0)) =>
    τ.app ⟨i⟩) h
  simp only [sel_app] at h1
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT, if_true, if_false] at h1
  · exact iff_of_true hS hT
  · exact absurd h1 id_ne_zero
  · exact absurd h1.symm id_ne_zero
  · exact iff_of_false hS hT

lemma summand_countable : Countable (Ext (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 0) := by
  have hinj : Function.Injective (fun x : Ext (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 0 =>
      (Ext.addEquiv₀ x).hom (1 : ℤ)) := by
    intro x y hxy
    apply Ext.addEquiv₀.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact hxy
  exact hinj.countable

theorem aux : ¬ (∀ (R : Type) [CommRing R] (M N : ℤ → ModuleCat.{0} R) (p : ℕ) (q : ℤ),
      Nonempty (OMA.S_mo_500429.GradedExt M N p q ≃+
        (⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = q}, Ext (M ij.1.1) (N ij.1.2) p))) := by
  intro h
  obtain ⟨e⟩ := h ℤ gZ gZ 0 0
  have hc : Countable (⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 0}, Ext (gZ ij.1.1) (gZ ij.1.2) 0) := by
    have : ∀ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 0}, Countable (Ext (gZ ij.1.1) (gZ ij.1.2) 0) :=
      fun _ => summand_countable
    classical
    exact inferInstanceAs
      (Countable (Π₀ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 0}, Ext (gZ ij.1.1) (gZ ij.1.2) 0))
  have hinj : Function.Injective (fun S : Set ℤ => e (Ext.addEquiv₀.symm (sel S))) :=
    e.injective.comp (Ext.addEquiv₀.symm.injective.comp sel_inj)
  have hS : Countable (Set ℤ) := hinj.countable
  obtain ⟨f, hf⟩ := hS.exists_injective_nat
  exact Function.cantor_injective (fun S => (f S : ℤ)) (fun S T hST => hf (Nat.cast_injective hST))

end OMA.W3010.mo500429

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := OMA.W3010.mo500429.aux
