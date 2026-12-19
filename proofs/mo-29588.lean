import OMAStatements.S_mo_29588
import Mathlib

open scoped TensorProduct

private abbrev C := PowerSeries ℚ
private abbrev D := PowerSeries C
private abbrev R := PowerSeries D

private noncomputable instance : Algebra R D := (PowerSeries.constantCoeff (R := D)).toAlgebra

private theorem counterexampleDepth :
    ∃ x y : IsLocalRing.maximalIdeal R,
      Function.Injective (fun m : D => (x : R) • m) ∧
      Function.Injective (fun q : D ⧸ (LinearMap.lsmul R D (x : R)).range => (y : R) • q) ∧
      Nontrivial ((D ⧸ (LinearMap.lsmul R D (x : R)).range) ⧸
        (LinearMap.lsmul R (D ⧸ (LinearMap.lsmul R D (x : R)).range) (y : R)).range) := by
  let x : R := PowerSeries.C PowerSeries.X
  let y : R := PowerSeries.C (PowerSeries.C PowerSeries.X)
  have hx : x ∈ IsLocalRing.maximalIdeal R := by
    simp [x, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  have hy : y ∈ IsLocalRing.maximalIdeal R := by
    simp [y, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  have hxs (d : D) : x • d = PowerSeries.X * d := by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, x]
  have hys (d : D) : y • d = PowerSeries.C PowerSeries.X * d := by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, y]
  let I := (LinearMap.lsmul R D x).range
  have hi (d : D) : d ∈ I ↔ PowerSeries.constantCoeff d = 0 := by
    change (∃ z : D, x • z = d) ↔ _
    simp only [hxs]
    rw [← PowerSeries.X_dvd_iff]
    exact exists_congr (fun z => eq_comm)
  let Q := D ⧸ I
  refine ⟨⟨x,hx⟩, ⟨y,hy⟩, ?_, ?_, ?_⟩
  · simp only [hxs]
    exact mul_right_injective₀ PowerSeries.X_ne_zero
  · intro p q
    induction p using Submodule.Quotient.induction_on with | _ p =>
    induction q using Submodule.Quotient.induction_on with | _ q =>
    intro h
    change (Submodule.Quotient.mk (y • p) : Q) = Submodule.Quotient.mk (y • q) at h
    rw [Submodule.Quotient.eq, hi, map_sub, hys, hys, map_mul, map_mul,
      PowerSeries.constantCoeff_C, sub_eq_zero] at h
    rw [Submodule.Quotient.eq, hi, map_sub, sub_eq_zero]
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h
  · let J := (LinearMap.lsmul R Q y).range
    let z := J.mkQ (I.mkQ (1 : D))
    refine ⟨⟨z, 0, ?_⟩⟩
    intro h
    obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    induction p using Submodule.Quotient.induction_on with | _ p =>
    change (Submodule.Quotient.mk (y • p) : Q) = Submodule.Quotient.mk (1 : D) at hp
    rw [Submodule.Quotient.eq, hi, map_sub, sub_eq_zero, hys, map_mul,
      PowerSeries.constantCoeff_C, map_one] at hp
    have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) hp
    simp at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29588.main) := by
  intro h
  let f : R →ₗ[R] D := (Algebra.ofId R D).toLinearMap
  have : Module.Finite R D := Module.Finite.of_surjective f fun d => ⟨PowerSeries.C d, by simp [f, RingHom.algebraMap_toAlgebra]⟩
  have ht := h R R D R counterexampleDepth (fun a ha => ha.left)
  let z : R ⊗[R] D := TensorProduct.tmul R (1 : R) (1 : D)
  have hX : IsRegular (PowerSeries.X : R) := IsRegular.of_ne_zero PowerSeries.X_ne_zero
  have hz : (PowerSeries.X : R) • z = (PowerSeries.X : R) • 0 := by
    simp [z, ← TensorProduct.tmul_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hz0 := ht PowerSeries.X hX hz
  have hz1 := congrArg (TensorProduct.lid R D) hz0
  simp [z, TensorProduct.lid_tmul] at hz1
