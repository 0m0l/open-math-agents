import OMAStatements.S_mo_424624
import Mathlib

namespace OMA.P_mo_424624

variable {N A : Type} [Group N] [CommGroup A] (T : Subgroup N) [hN : T.Normal]

/-- Conjugation `t ↦ x⁻¹ t x` on the normal subgroup. -/
def cj (x : N) (t : T) : T :=
  ⟨x⁻¹ * t.1 * x, by simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩

/-- The action of `N` on characters. -/
def act (x : N) (ξ : T →* A) : T →* A where
  toFun t := ξ (cj T x t)
  map_one' := by
    have : cj T x 1 = 1 := by ext; simp [cj]
    rw [this, map_one]
  map_mul' a b := by
    have : cj T x (a * b) = cj T x a * cj T x b := by ext; simp [cj, mul_assoc]
    rw [this, map_mul]

theorem act_one (ξ : T →* A) : act T 1 ξ = ξ := by
  ext t
  have : cj T 1 t = t := by ext; simp [cj]
  simp [act, this]

theorem act_mul (x y : N) (ξ : T →* A) : act T (x * y) ξ = act T x (act T y ξ) := by
  ext t
  have : cj T (x * y) t = cj T y (cj T x t) := by ext; simp [cj, mul_assoc]
  simp [act, this]

theorem act_mem (hc : ∀ a b : T, a * b = b * a) (s : N) (hs : s ∈ T) (ξ : T →* A) :
    act T s ξ = ξ := by
  ext t
  have : cj T s t = t := by
    have h := hc ⟨s, hs⟩ t
    have h' : s * t.1 = t.1 * s := congrArg Subtype.val h
    ext
    simp only [cj]
    rw [mul_assoc, ← h', inv_mul_cancel_left]
  simp [act, this]

/-- The action as a homomorphism to permutations. -/
def hom : N →* Equiv.Perm (T →* A) where
  toFun x :=
    { toFun := act T x
      invFun := act T x⁻¹
      left_inv := fun ξ => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun ξ => by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := by ext ξ : 1; exact act_one T ξ
  map_mul' x y := by ext ξ : 1; exact act_mul T x y ξ

end OMA.P_mo_424624

open OMA.P_mo_424624 in
/-- Conjugation gives a homomorphism N → Perm(Hom(T,A)) which is trivial on the abelian T, hence descends to N/T. -/
theorem OMA.solution : type_of% @OMA.S_mo_424624.main := by
  intro N A _ _ T hN hc
  have hker : T ≤ (hom (A := A) T).ker := by
    intro s hs
    rw [MonoidHom.mem_ker]
    ext ξ : 1
    exact act_mem T hc s hs ξ
  refine ⟨MulAction.compHom (T →* A) (QuotientGroup.lift T (hom (A := A) T) hker), ?_⟩
  intro x ξ t
  rfl
