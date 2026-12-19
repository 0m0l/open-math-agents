import OMAStatements.S_mo_487643
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleRing.Field

open OMA.S_mo_487643

theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  classical
  intro p hp
  refine ⟨inferInstance, ?_, ?_⟩
  · have hcard : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by decide)
    have : Fintype (GaloisField p 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  · have hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 :=
      GaloisField.finrank p (by decide)
    let b : Module.Basis (Fin 2) (ZMod p) (GaloisField p 2) :=
      Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) hfr
    let f : GaloisField p 2 →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
      ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
        (Algebra.lmul (ZMod p) (GaloisField p 2))).toRingHom
    refine ⟨Units.map f.toMonoidHom, ?_⟩
    intro u v huv
    ext
    have hval : f u = f v := congrArg Units.val huv
    exact f.injective hval
