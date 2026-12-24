import OMAStatements.S_mo_370003
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_370003

namespace CocycleProof

variable {G A : Type*} [Group G] [CommGroup A]

private lemma extFun {s t : NormCocycle G A} (h : ∀ p, s.toFun p = t.toFun p) :
    s = t := by
  cases s
  cases t
  have e := funext h
  dsimp at e
  cases e
  rfl

private def unitC : NormCocycle G A where
  toFun _ := 1
  cocycle _ _ _ := rfl
  one_left _ := rfl
  one_right _ := rfl

private def prodC (s t : NormCocycle G A) : NormCocycle G A where
  toFun p := s.toFun p * t.toFun p
  cocycle g h k := by
    rw [mul_mul_mul_comm, s.cocycle, t.cocycle, mul_mul_mul_comm]
  one_left g := by rw [s.one_left, t.one_left, one_mul]
  one_right g := by rw [s.one_right, t.one_right, one_mul]

private def invC (s : NormCocycle G A) : NormCocycle G A where
  toFun p := (s.toFun p)⁻¹
  cocycle g h k := by rw [← mul_inv, s.cocycle, mul_inv]
  one_left g := by rw [s.one_left, inv_one]
  one_right g := by rw [s.one_right, inv_one]

private def pointwise (G A : Type*) [Group G] [CommGroup A] :
    CommGroup (NormCocycle G A) where
  one := unitC
  mul := prodC
  inv := invC
  mul_assoc s t u := extFun fun p => mul_assoc (s.toFun p) (t.toFun p) (u.toFun p)
  one_mul s := extFun fun p => one_mul (s.toFun p)
  mul_one s := extFun fun p => mul_one (s.toFun p)
  inv_mul_cancel s := extFun fun p => inv_mul_cancel (s.toFun p)
  mul_comm s t := extFun fun p => mul_comm (s.toFun p) (t.toFun p)

private def twisted (s : NormCocycle G A) : Group (A × G) where
  one := (1, 1)
  mul x y := (x.1 * y.1 * s.toFun (x.2, y.2), x.2 * y.2)
  inv x := ((x.1 * s.toFun (x.2⁻¹, x.2))⁻¹, x.2⁻¹)
  one_mul := by
    intro x
    change (1 * x.1 * s.toFun (1, x.2), 1 * x.2) = x
    rw [s.one_left, one_mul, mul_one, one_mul]
  mul_one := by
    intro x
    change (x.1 * 1 * s.toFun (x.2, 1), x.2 * 1) = x
    rw [s.one_right, mul_one, mul_one, mul_one]
  inv_mul_cancel := by
    intro x
    change ((x.1 * s.toFun (x.2⁻¹, x.2))⁻¹ * x.1 * s.toFun (x.2⁻¹, x.2),
      x.2⁻¹ * x.2) = (1, 1)
    rw [mul_assoc, inv_mul_cancel, inv_mul_cancel]
  mul_assoc := by
    rintro ⟨a, g⟩ ⟨b, h⟩ ⟨c, k⟩
    change (a * b * s.toFun (g, h) * c * s.toFun (g * h, k), g * h * k) =
      (a * (b * c * s.toFun (h, k)) * s.toFun (g, h * k), g * (h * k))
    rw [mul_assoc g, mul_right_comm (a * b) (s.toFun (g, h)) c,
      mul_assoc (a * b * c), s.cocycle]
    simp only [mul_assoc]

end CocycleProof

open CocycleProof

theorem OMA.solution : type_of% @OMA.S_mo_370003.main := by
  intro G A _ _
  exact ⟨⟨pointwise G A, fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun s => ⟨twisted s, rfl, fun _ _ _ _ => rfl⟩⟩
