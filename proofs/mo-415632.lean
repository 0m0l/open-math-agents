import OMAStatements.S_mo_415632
import Mathlib

open Polynomial

namespace ExampleIdeal

abbrev R := Polynomial ℤ

noncomputable def I : Ideal R :=
  Ideal.comap constantCoeff (Ideal.span {(2 : ℤ)})

noncomputable def x : I := ⟨X, by
  rw [I, Ideal.mem_comap, Ideal.mem_span_singleton]
  simp⟩

noncomputable def t : I := ⟨C 2, by
  rw [I, Ideal.mem_comap, Ideal.mem_span_singleton]
  simp⟩

lemma proper : (1 : R) ∉ I := by
  rw [I, Ideal.mem_comap, Ideal.mem_span_singleton, map_one]
  norm_num

lemma relation (f : Module.Dual R I) (y : I) :
    X * f y = (y : R) * f x := by
  have h : (X : R) • y = (y : R) • x := by
    apply Subtype.ext
    exact mul_comm _ _
  simpa only [map_smul, smul_eq_mul] using congrArg f h

lemma multiple (f : Module.Dual R I) : ∃ a : R, ∀ y : I, a * (y : R) = f y := by
  have h := congrArg (constantCoeff : R →+* ℤ) (relation f t)
  change constantCoeff (X * f t) = constantCoeff (C 2 * f x) at h
  simp at h
  have hd : X ∣ f x := X_dvd_iff.mpr (by simpa [constantCoeff_apply] using h)
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, fun y => mul_left_cancel₀ X_ne_zero ?_⟩
  rw [relation, ha, ← mul_assoc, mul_comm (X * a)]

noncomputable def equiv : R ≃ₗ[R] Module.Dual R I := by
  refine LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (Module.Dual R I) I.subtype) ⟨?_, ?_⟩
  · intro a b h
    have hh : a * (X : R) = b * X := DFunLike.congr_fun h x
    exact mul_right_cancel₀ X_ne_zero hh
  · intro f
    obtain ⟨a, ha⟩ := multiple f
    exact ⟨a, LinearMap.ext ha⟩

noncomputable def twice : Module.Dual R (Module.Dual R I) ≃ₗ[R] R :=
  (LinearEquiv.arrowCongr equiv.symm (LinearEquiv.refl R R)).trans
    (LinearMap.ringLmapEquivSelf R R R)

end ExampleIdeal

open ExampleIdeal

theorem OMA.solution : type_of% @OMA.S_mo_415632.main := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, I, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨equiv.symm.trans ((LinearMap.ringLmapEquivSelf R R R).symm.trans
      (LinearEquiv.arrowCongr twice.symm (LinearEquiv.refl R R)))⟩, ?_⟩
  constructor
  intro e
  let g := e.trans twice
  obtain ⟨y, hy⟩ := g.surjective 1
  obtain ⟨a, ha⟩ := multiple g.toLinearMap
  apply proper
  have h : a * (y : R) = 1 := (ha y).trans hy
  rw [← h]
  exact I.mul_mem_left a y.property
