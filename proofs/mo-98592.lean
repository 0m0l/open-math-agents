import OMAStatements.S_mo_98592
import Mathlib
open OMA.S_mo_98592

theorem OMA.solution : type_of% @OMA.S_mo_98592.main := by
  classical
  intro hs
  have hzo : ((0:ℂ) : P) ≠ ((1:ℂ) : P) := by simp
  have hc : Continuous fun y : Y => y.1.2 := continuous_snd.comp continuous_subtype_val
  have hA : IsClopen {y : Y | y.1.2 = ((0:ℂ) : P)} := ⟨isClosed_eq hc continuous_const, by
    convert (isClosed_eq hc (continuous_const (y := ((1:ℂ) : P)))).isOpen_compl using 1
    ext ⟨_, h | h⟩ <;> simp [h, hzo, hzo.symm]⟩
  obtain ⟨f, h⟩ := hs ((LocallyConstant.ofIsClopen hA).map fun i : Fin 2 => (i : ℤ)).toContinuousMap
  have := IsPreconnected.constant isPreconnected_univ f.continuous.continuousOn (Set.mem_univ (((0:ℂ) : P), ((0:ℂ) : P))) (Set.mem_univ (((0:ℂ) : P), ((1:ℂ) : P)))
  rw [show f (_, _) = _ from DFunLike.congr_fun h ⟨(((0:ℂ) : P), ((0:ℂ) : P)), Or.inl rfl⟩, show f (_, _) = _ from DFunLike.congr_fun h ⟨(((0:ℂ) : P), ((1:ℂ) : P)), Or.inr rfl⟩] at this
  simp [LocallyConstant.ofIsClopen, hzo.symm] at this
