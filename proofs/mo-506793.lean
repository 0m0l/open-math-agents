import OMAStatements.S_mo_506793
import Mathlib

open scoped Manifold ContDiff

namespace OMA.P506793

def kx (a b : ZMod 4) : ZMod 4 := ((Nat.xor a.val b.val : ℕ) : ZMod 4)

theorem kx_assoc : ∀ a b c : ZMod 4, kx (kx a b) c = kx a (kx b c) := by decide
theorem kx_zero : ∀ a : ZMod 4, kx 0 a = a := by decide
theorem kx_zero' : ∀ a : ZMod 4, kx a 0 = a := by decide
theorem kx_self : ∀ a : ZMod 4, kx a a = 0 := by decide
theorem two_ne : (Multiplicative.ofAdd (1 : ZMod 4)) * Multiplicative.ofAdd 1 ≠ 1 := by decide

end OMA.P506793

open OMA.P506793 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro h
  let G := Multiplicative (ZMod 4)
  letI tG : TopologicalSpace G := ⊥
  haveI dG : DiscreteTopology G := ⟨rfl⟩
  haveI : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  haveI : Finite G := inferInstanceAs (Finite (Multiplicative (ZMod 4)))
  haveI : CompactSpace G := Finite.compactSpace
  haveI : SecondCountableTopology G := DiscreteTopology.secondCountableTopology_of_countable
  haveI : Unique (EuclideanSpace ℝ (Fin 0)) := inferInstance
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  haveI : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let law : OMA.S_mo_506793.ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) G :=
    { mul := fun _ a b => Multiplicative.ofAdd (kx (Multiplicative.toAdd a) (Multiplicative.toAdd b))
      inv := fun _ a => a
      one := fun _ => 1
      continuous_mul := (continuous_of_discreteTopology (f := fun q : G × G =>
          Multiplicative.ofAdd (kx (Multiplicative.toAdd q.1) (Multiplicative.toAdd q.2)))).comp
          continuous_snd
      continuous_inv := continuous_snd
      continuous_one := continuous_const
      mul_assoc := fun _ a b c => by simp [kx_assoc]
      one_mul := fun _ a => by simp [kx_zero]
      mul_one := fun _ a => by simp [kx_zero']
      mul_left_inv := fun _ a => by simp [kx_self] }
  obtain ⟨-, hf, -, -, hiso⟩ := h 0 0 G law
  obtain ⟨-, -, he⟩ := hiso 0
  set e := hf 0
  have hm : ∀ a : G, law.mul 0 a a = 1 := fun a => by simp [law, kx_self]
  have h1 : e 1 = 1 := by
    have := he 1 1
    rw [hm] at this
    exact left_eq_mul.mp this |>.symm ▸ rfl
  apply two_ne
  have := he (e.symm (Multiplicative.ofAdd 1)) (e.symm (Multiplicative.ofAdd 1))
  rw [hm, h1, Equiv.apply_symm_apply] at this
  exact this.symm
