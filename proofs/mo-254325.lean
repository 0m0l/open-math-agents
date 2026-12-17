import OMAStatements.S_mo_254325

namespace OMA.P_mo_254325

open OMA.S_mo_254325
open MvPowerSeries

lemma nodeEquation {k : Type} [Field k] (a : k) :
    coordinate a 0 * coordinate a 1 =
      baseScalar a (parameter a) := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (nodeIdeal a) (X 0) * Ideal.Quotient.mk (nodeIdeal a) (X 1) -
    Ideal.Quotient.mk (nodeIdeal a) (C (parameter a)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (relation a))

lemma residue_coordinate {k : Type} [Field k] (a : k) (i : Fin 2) :
    residue a (coordinate a i) = 0 := by
  simp [coordinate, residue, seriesResidue, constantCoeff_X]

/-- Multiplication by the base parameter recovers the residue when its value is a base scalar. -/
lemma parameter_eq_residue {k : Type} [Field k] {a b : k} (z : Node a)
    (h : baseScalar a (parameter b) = z * epsilon a) :
    b = residue a z := by
  obtain ⟨lift, rfl⟩ := Ideal.Quotient.mk_surjective z
  let p : Series k := C (parameter b) - lift * C (DualNumber.eps : DualNumber k)
  have hp : p ∈ nodeIdeal a := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk (nodeIdeal a) (C (parameter b) -
      lift * C (DualNumber.eps : DualNumber k)) = 0
    rw [map_sub, map_mul]
    exact sub_eq_zero.mpr h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hp
  let reduction : Series k →+* MvPowerSeries (Fin 2) k :=
    MvPowerSeries.map (TrivSqZeroExt.fstHom k k k).toRingHom
  have hred : reduction q * (X 0 * X 1) = 0 := by
    simpa [reduction, relation, p, parameter] using congrArg reduction hq
  have hX (i : Fin 2) : (X i : MvPowerSeries (Fin 2) k) ≠ 0 := by
    intro e
    have hcoeff := congrArg (coeff (Finsupp.single i 1)) e
    simpa using hcoeff
  have hqred : reduction q = 0 :=
    (mul_eq_zero.mp hred).resolve_right (mul_ne_zero (hX 0) (hX 1))
  have hfq : (constantCoeff q).fst = 0 := by
    simpa [reduction] using congrArg constantCoeff hqred
  have hcoeff := congrArg (fun f : Series k => (constantCoeff f).snd) hq
  change b = (constantCoeff lift).fst
  have hd : (0 : k) = b - (constantCoeff lift).fst := by
    simpa [relation, p, parameter, DualNumber.snd_mul, hfq, constantCoeff_X] using hcoeff
  exact sub_eq_zero.mp hd.symm

end OMA.P_mo_254325

open OMA.S_mo_254325 OMA.P_mo_254325

theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k _ a₁ a₂ b atFirst _ firstLocal _ firstBranch _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp firstBranch
  have hparameter := congrArg atFirst (nodeEquation b)
  have hcomm : atFirst (baseScalar b (parameter b)) = baseScalar a₁ (parameter b) :=
    atFirst.commutes (parameter b)
  simp only [map_mul, hcomm] at hparameter
  have hb : b = 0 := by
    have h := parameter_eq_residue (atFirst (coordinate b 0) * w) (by
      rw [mul_assoc, hw]
      exact hparameter.symm)
    rw [map_mul] at h
    have hlocal : residue a₁ (atFirst (coordinate b 0)) = 0 := by
      simpa [residue_coordinate] using DFunLike.congr_fun firstLocal (coordinate b 0)
    simpa [hlocal] using h
  subst b
  exact ⟨AlgEquiv.refl⟩
