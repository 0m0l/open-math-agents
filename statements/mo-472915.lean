import Mathlib

/-!
# Involution centralizers in the split projective conformal special orthogonal group

Source: https://mathoverflow.net/questions/472915

The question compares an interpretation of Table 4.5.1 of Gorenstein, Lyons and Solomon
with a Magma calculation for PCSO⁺(8,3). We formalize the centralizer-order prediction
that the question asks to check. The ten PCSO⁺(8,3)-conjugacy classes of involutions would
have centralizer orders 48,522,240 (three classes), 209,018,880 (three classes),
2,654,208, 8,294,400, and 2,073,600 (two classes).

We use the standard dot product on the eight-dimensional space over the field of three
elements. This form is split: in each of two orthogonal four-dimensional coordinate
blocks, the vectors (1,1,1,0) and (1,-1,0,1) span a totally isotropic plane.
For a similitude of multiplier c, the special conformal condition is det = c⁴.
Every nonzero c in this field satisfies c⁴ = 1. The projective quotient kills
the scalar maps, which are precisely the identity and its negative.
-/

namespace OMA.S_mo_472915

abbrev F := ZMod 3
abbrev V (n : ℕ) := Fin n → F
abbrev LinAut (n : ℕ) := V n ≃ₗ[F] V n

def dot {n : ℕ} (x y : V n) : F := ∑ i, x i * y i

def conformal (n : ℕ) : Subgroup (LinAut n × Fˣ) where
  carrier := {g | ∀ x y, dot (g.1 x) (g.1 y) = (g.2 : F) * dot x y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x y
    change dot (a.1 (b.1 x)) (a.1 (b.1 y)) = ((a.2 * b.2 : Fˣ) : F) * dot x y
    rw [ha, hb, Units.val_mul, mul_assoc]
  inv_mem' := by
    intro a ha x y
    have h := ha (a.1.symm x) (a.1.symm y)
    simp only [LinearEquiv.apply_symm_apply] at h
    change dot (a.1.symm x) (a.1.symm y) = (↑a.2⁻¹ : F) * dot x y
    rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

noncomputable def determinant (n : ℕ) : conformal n →* Fˣ :=
  LinearEquiv.det.comp ((MonoidHom.fst (LinAut n) Fˣ).comp (conformal n).subtype)

noncomputable def CSO : Subgroup (conformal 8) := (determinant 8).ker

noncomputable def negativeScalar : CSO := by
  let f : LinAut 8 := LinearEquiv.smulOfUnit (-1)
  have hform : (f, 1) ∈ conformal 8 := by
    intro x y
    change (∑ i, ((-1 : F) * x i) * ((-1 : F) * y i)) = 1 * dot x y
    simp [dot]
  refine ⟨⟨(f, 1), hform⟩, ?_⟩
  apply Units.ext
  change (↑(LinearEquiv.det f) : F) = 1
  rw [LinearEquiv.coe_det]
  change LinearMap.det ((-1 : F) • (LinearMap.id : V 8 →ₗ[F] V 8)) = 1
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi]
  norm_num

noncomputable def scalarCenter : Subgroup CSO := Subgroup.zpowers negativeScalar

instance : scalarCenter.Normal := by
  have hc : scalarCenter ≤ Subgroup.center CSO := by
    rw [scalarCenter, Subgroup.zpowers_le]
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · ext x i
      change g.val.val.1 ((-1 : F) • x) i = ((-1 : F) • g.val.val.1 x) i
      rw [map_smul]
    · change g.val.val.2 * 1 = 1 * g.val.val.2
      simp
  refine ⟨fun x hx g => ?_⟩
  have h := Subgroup.mem_center_iff.mp (hc hx) g
  rwa [h, mul_inv_cancel_right]

abbrev PCSO := CSO ⧸ scalarCenter

def predicted (i : Fin 10) : ℕ :=
  ![48522240, 209018880, 2654208, 8294400, 2073600, 2073600,
    48522240, 48522240, 209018880, 209018880] i

theorem main :
    ∃ r : Fin 10 → PCSO,
      (∀ i, orderOf (r i) = 2) ∧
      (∀ i j, IsConj (r i) (r j) → i = j) ∧
      (∀ g : PCSO, orderOf g = 2 → ∃ i, IsConj g (r i)) ∧
      (∀ i, Nat.card (Subgroup.centralizer ({r i} : Set PCSO)) = predicted i) := by
  sorry

end OMA.S_mo_472915
