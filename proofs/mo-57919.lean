import OMAStatements.S_mo_57919
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_57919

namespace OMA.P_mo_57919

private theorem diagonal {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (endA : ∀ f : A →+ A, ∃ a : ℤ, ∀ x, f x = a • x)
    (endB : ∀ f : B →+ B, ∃ b : ℤ, ∀ y, f y = b • y)
    (homAB : ∀ f : A →+ B, ∀ x, f x = 0)
    (homBA : ∀ f : B →+ A, ∀ y, f y = 0)
    (f : A × B →+ A × B) :
    ∃ a b : ℤ, ∀ x y, f (x, y) = (a • x, b • y) := by
  obtain ⟨a, ha⟩ := endA ((AddMonoidHom.fst A B).comp (f.comp (AddMonoidHom.inl A B)))
  obtain ⟨b, hb⟩ := endB ((AddMonoidHom.snd A B).comp (f.comp (AddMonoidHom.inr A B)))
  refine ⟨a, b, fun x y => ?_⟩
  have hx : f (x, 0) = (a • x, 0) :=
    Prod.ext (ha x) (homAB ((AddMonoidHom.snd A B).comp (f.comp (AddMonoidHom.inl A B))) x)
  have hy : f (0, y) = (0, b • y) :=
    Prod.ext (homBA ((AddMonoidHom.fst A B).comp (f.comp (AddMonoidHom.inr A B))) y) (hb y)
  calc
    f (x, y) = f ((x, 0) + (0, y)) := by simp
    _ = f (x, 0) + f (0, y) := map_add _ _ _
    _ = (a • x, b • y) := by simp [hx, hy]

private theorem sign_of_inverse {A : Type} [AddCommGroup A]
    (faith : ∀ m : ℤ, (∀ x : A, m • x = 0) → m = 0)
    {a c : ℤ} (h : ∀ x : A, c • (a • x) = x) :
    a = 1 ∨ a = -1 := by
  have hz : c * a - 1 = 0 := faith _ (fun x => by
    rw [sub_zsmul, mul_zsmul, h, one_zsmul, add_neg_cancel])
  have hmul : a * c = 1 := by rw [mul_comm]; omega
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmul

end OMA.P_mo_57919

open OMA.P_mo_57919

theorem OMA.solution : type_of% @OMA.S_mo_57919.main := by
  intro A B _ _ P Q ordP ordQ endA endB faithA faithB homAB homBA
  constructor
  · let f : A × B →+ A × B :=
      { toFun := fun p => (p.1, (2 : ℤ) • p.2)
        map_zero' := Prod.ext rfl (zsmul_zero _)
        map_add' := fun p q => Prod.ext rfl (zsmul_add _ _ _) }
    have hf : kerP P Q ≤ (kerP' P Q).comap f := by
      rintro p ⟨k, rfl⟩
      refine ⟨k, Prod.ext rfl ?_⟩
      change (2 : ℤ) • -(k • Q) = -(k • ((2 : ℤ) • Q))
      rw [zsmul_neg, zsmul_comm Q k 2]
    refine ⟨QuotientAddGroup.map _ _ f hf, ?_, fun x y => rfl⟩
    intro x
    change QuotientAddGroup.mk (x, (2 : ℤ) • (0 : B)) = QuotientAddGroup.mk (x, (0 : B))
    rw [zsmul_zero]
  · rintro ⟨e, he⟩
    obtain ⟨a, b, hab⟩ := diagonal endA endB homAB homBA e.toAddMonoidHom
    obtain ⟨c, d, hcd⟩ := diagonal endA endB homAB homBA e.symm.toAddMonoidHom
    have he' (x : A) (y : B) : e (x, y) = (a • x, b • y) := hab x y
    have hi (x : A) (y : B) : (c • (a • x), d • (b • y)) = (x, y) := by
      calc
        _ = e.symm (a • x, b • y) := (hcd _ _).symm
        _ = e.symm (e (x, y)) := by rw [he']
        _ = _ := e.symm_apply_apply _
    have sa := sign_of_inverse faithA (fun x => congrArg Prod.fst (hi x 0))
    have sb := sign_of_inverse faithB (fun y => congrArg Prod.snd (hi 0 y))
    have hp : (P, -Q) ∈ kerP P Q := ⟨1, by simp⟩
    obtain ⟨k, hk⟩ := he (P, -Q) hp
    rw [he'] at hk
    have hp' : a • P = k • P := congrArg Prod.fst hk
    have hq' : b • -Q = -(k • ((2 : ℤ) • Q)) := congrArg Prod.snd hk
    rw [zsmul_neg, ← mul_zsmul, neg_inj] at hq'
    have dp : (5 : ℤ) ∣ a - k := (ordP _).mp (by rw [sub_zsmul, hp', add_neg_cancel])
    have dq : (5 : ℤ) ∣ b - k * 2 := (ordQ _).mp (by rw [sub_zsmul, hq', add_neg_cancel])
    rcases sa with rfl | rfl <;> rcases sb with rfl | rfl <;> omega
