import OMAStatements.S_mo_490555
import Mathlib

open OMA.S_mo_490555

namespace OMA.P_mo_490555

def mkHom {R : Type*} [CommRing R] (e : R) (he : e * e = 0) :
    DualNumber ℤ →+* R :=
  (DualNumber.lift (R := ℤ) ⟨(Algebra.ofId ℤ R, e), he, fun _ => Commute.all _ _⟩).toRingHom

@[simp] lemma mkHom_eps {R : Type*} [CommRing R] (e : R) (he : e * e = 0) :
    mkHom e he DualNumber.eps = e := by
  exact DualNumber.lift_apply_eps (R := ℤ) (A := ℤ) (B := R) _

lemma hom_ext {R : Type*} [CommRing R] {f g : DualNumber ℤ →+* R}
    (h : f DualNumber.eps = g DualNumber.eps) : f = g :=
  DualNumber.ringHom_ext (Subsingleton.elim _ _) h

lemma test_eps : testMap DualNumber.eps = 0 := rfl

lemma nilpotent {R : Type*} [CommRing R] (f : DualNumber ℤ →+* R) :
    f DualNumber.eps * f DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

def special8 : Square testMap inputMap where
  top := mkHom (4 : ZMod 8) (by decide)
  bottom := Int.castRingHom _
  comm := by
    apply hom_ext
    simp only [test_eps, RingHom.comp_apply, mkHom_eps, map_zero]
    decide

def special4 : Square testMap secondMap where
  top := mkHom (2 : ZMod 4) (by decide)
  bottom := Int.castRingHom _
  comm := by
    apply hom_ext
    simp only [test_eps, RingHom.comp_apply, mkHom_eps, map_zero]
    decide

lemma first_kills (x : ZMod 8) (hx : x * x = 0) : firstMap x = 0 := by
  have h : ∀ y : ZMod 8, y * y = 0 → firstMap y = 0 := by decide
  exact h x hx

end OMA.P_mo_490555

open OMA.P_mo_490555

theorem OMA.solution : type_of% @OMA.S_mo_490555.main := by
  constructor
  · refine ⟨Subsingleton.elim _ _, fun _ => Int.castRingHom _, ?_, ?_⟩
    · intro s
      constructor
      · apply hom_ext
        simpa [RingHom.comp_apply, test_eps] using
          first_kills (s.top DualNumber.eps) (nilpotent s.top)
      · exact Subsingleton.elim _ _
    · intro D _ g v hv
      have hg : g (4 : ZMod 8) = 0 := by
        have H := RingHom.congr_fun (hv special8) DualNumber.eps
        simpa [special8, RingHom.comp_apply, test_eps] using H
      have h4 : (4 : D) = 0 := by
        simpa only [map_ofNat] using hg
      letI : CharP D (ringChar D) := ringChar.charP D
      have hd : ringChar D ∣ 4 := ringChar.dvd h4
      let h : ZMod 4 →+* D := ZMod.castHom hd D
      refine ⟨h, ⟨Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, ?_⟩
      intro y _
      exact Subsingleton.elim _ _
  · refine ⟨special4, ?_⟩
    rintro ⟨h, hh, _⟩
    have H := RingHom.congr_fun hh DualNumber.eps
    have hz : (0 : ZMod 4) = 2 := by
      simpa [special4, RingHom.comp_apply, test_eps] using H
    exact (by decide : (0 : ZMod 4) ≠ 2) hz
