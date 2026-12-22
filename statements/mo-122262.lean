import Mathlib

/-!
# The degree-zero adelic centralizer quotient

Source: https://mathoverflow.net/questions/122262

The canonical map on right cosets (subgroup on the left) need not be
surjective. The example is the split group GL₂ over the function field
of the projective line over 𝔽₂. The character is determinant, the
generator of the character lattice of GL₂. The degree is the usual
sum of orders on the affine line weighted by residue field degree,
plus the order at infinity.
-/

open scoped BigOperators Matrix
open IsDedekindDomain

noncomputable section

namespace OMA.S_mo_122262

abbrev Constant := ZMod 2
abbrev Affine := Polynomial Constant
abbrev Global := RatFunc Constant
abbrev FiniteAdeles := FiniteAdeleRing Affine Global
scoped instance globalDecidableEq : DecidableEq Global := Classical.decEq _

abbrev Infinity := RatFunc.CompletionAtInfty Constant
abbrev Adeles := FiniteAdeles × Infinity
abbrev G := Matrix.GeneralLinearGroup (Fin 2) Adeles

def finiteTerm (a : FiniteAdelesˣ) (v : HeightOneSpectrum Affine) : ℤ :=
  -(Module.finrank Constant (Affine ⧸ v.asIdeal) : ℤ) *
    WithZero.log (Valued.v ((a : FiniteAdeles) v))

def finiteDegree : FiniteAdelesˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (∑ᶠ v, finiteTerm a v)
  map_one' := by
    change (∑ᶠ v, finiteTerm 1 v) = 0
    have h (v : HeightOneSpectrum Affine) : finiteTerm 1 v = 0 := by
      change -(Module.finrank Constant (Affine ⧸ v.asIdeal) : ℤ) *
        WithZero.log (Valued.v (1 : v.adicCompletion Global)) = 0
      simp
    simp_rw [h, finsum_zero]
  map_mul' a b := by
    have hfinite (u : FiniteAdelesˣ) : (Function.support (finiteTerm u)).Finite := by
      change {v | ¬ finiteTerm u v = 0}.Finite
      rw [← Filter.eventually_cofinite]
      filter_upwards [(FiniteAdeleRing.isUnit_iff.mp u.isUnit).2] with v hv
      simp [finiteTerm, hv]
    have hadd (v : HeightOneSpectrum Affine) : finiteTerm (a * b) v =
        finiteTerm a v + finiteTerm b v := by
      have ha := (FiniteAdeleRing.isUnit_iff.mp a.isUnit).1 v
      have hb := (FiniteAdeleRing.isUnit_iff.mp b.isUnit).1 v
      change -(Module.finrank Constant (Affine ⧸ v.asIdeal) : ℤ) *
          WithZero.log (Valued.v ((a : FiniteAdeles) v * (b : FiniteAdeles) v)) = _
      rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb), mul_add]
      rfl
    change (∑ᶠ v, finiteTerm (a * b) v) =
      (∑ᶠ v, finiteTerm a v) + (∑ᶠ v, finiteTerm b v)
    simp_rw [hadd]
    exact finsum_add_distrib (hfinite a) (hfinite b)

def infinityDegree : Infinityˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (-WithZero.log (Valued.v (a : Infinity)))
  map_one' := by
    change -WithZero.log (Valued.v (1 : Infinity)) = 0
    simp
  map_mul' a b := by
    change -WithZero.log (Valued.v ((a : Infinity) * (b : Infinity))) =
      -WithZero.log (Valued.v (a : Infinity)) + -WithZero.log (Valued.v (b : Infinity))
    rw [map_mul, WithZero.log_mul (by simp) (by simp), neg_add]

def ideleDegree : Adelesˣ →* Multiplicative ℤ :=
  (finiteDegree.comp (Units.map (RingHom.fst FiniteAdeles Infinity).toMonoidHom)) *
    (infinityDegree.comp (Units.map (RingHom.snd FiniteAdeles Infinity).toMonoidHom))

def degree : G →* Multiplicative ℤ := ideleDegree.comp Matrix.GeneralLinearGroup.det

abbrev DegreeZero := degree.ker

def gamma : G := Matrix.GeneralLinearGroup.upperRightHom (1 : Adeles)

def Centralizer : Subgroup G := Subgroup.centralizer {gamma}

def CentralizerZero : Subgroup DegreeZero := Centralizer.comap degree.ker.subtype

def cosetMap : Quotient (QuotientGroup.rightRel CentralizerZero) →
    Quotient (QuotientGroup.rightRel Centralizer) :=
  Quotient.map (fun x : DegreeZero => (x : G)) (by
    intro a b hab
    change QuotientGroup.rightRel CentralizerZero a b at hab
    change QuotientGroup.rightRel Centralizer (a : G) (b : G)
    have hm : b * a⁻¹ ∈ CentralizerZero := QuotientGroup.rightRel_apply.mp hab
    exact QuotientGroup.rightRel_apply.mpr (show ((b * a⁻¹ : DegreeZero) : G) ∈ Centralizer from hm))

theorem main : ¬ Function.Surjective cosetMap := by
  sorry

end OMA.S_mo_122262
