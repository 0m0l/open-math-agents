import OMAStatements.S_mo_342233
import Mathlib

namespace OMA.W254c

structure F4 where
  x : ZMod 2
  y : ZMod 2
deriving DecidableEq, Fintype

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Neg F4 := ⟨fun a => a⟩
instance : Mul F4 := ⟨fun a b => ⟨a.x * b.x + a.y * b.y, a.x * b.y + a.y * b.x + a.y * b.y⟩⟩
instance : Inv F4 := ⟨fun a => ⟨a.x + a.y, a.y⟩⟩

instance : Field F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

theorem two_eq : (2 : F4) = 0 := by
  rw [← one_add_one_eq_two]; decide

instance : CharP F4 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) two_eq

noncomputable instance : Algebra (ZMod 2) F4 := ZMod.algebra F4 2

def eFun (a : F4) : Fin 8 → ZMod 2 := fun i =>
  a.x * (![1, 1, 1, 1, 0, 0, 0, 0] : Fin 8 → ZMod 2) i +
    a.y * (![1, 1, 0, 0, 1, 1, 1, 1] : Fin 8 → ZMod 2) i

def w (a : F4) : ℤ := ((Finset.univ.filter (fun i : Fin 8 => eFun a i ≠ 0)).card : ℤ)

noncomputable def e : F4 →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := eFun, map_zero' := by decide, map_add' := by decide }

theorem e_apply (a : F4) : e a = eFun a := rfl

theorem w_val : ∀ a : F4, w a = if a = 0 then 0 else if a = 1 then 4 else 6 := by decide

theorem fr : Module.finrank (ZMod 2) F4 = 2 := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := F4)
  have h4 : Fintype.card F4 = 4 := by decide
  have h2 : Fintype.card (ZMod 2) = 2 := by decide
  rw [h4, h2] at h
  exact (Nat.pow_right_injective (le_refl 2) (by simpa using h)).symm

end OMA.W254c

open OMA.W254c in
theorem OMA.solution : type_of% @OMA.S_mo_342233.main := by
  intro h
  have hI : ∃ (m : ℕ) (e : F4 →ₗ[ZMod 2] (Fin m → ZMod 2)),
      Function.Injective e ∧
      (∀ x : F4, w x = ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
      (∀ x y : F4, (∑ i : Fin m, e x i * e y i) = 0) := by
    refine ⟨8, e, ?_, fun x => rfl, ?_⟩
    · have : Function.Injective eFun := by decide
      exact this
    · have : ∀ x y : F4, (∑ i : Fin 8, eFun x i * eFun y i) = 0 := by decide
      exact this
  have hII : ∀ (σ : F4 ≃+* F4) (x : F4), w (σ x) = w x := by
    intro σ x
    rw [w_val, w_val]
    have h0 : σ x = 0 ↔ x = 0 := by simp
    have h1 : σ x = 1 ↔ x = 1 := by
      constructor
      · intro hx; apply σ.injective; rw [hx, map_one]
      · intro hx; rw [hx, map_one]
    simp only [h0, h1]
  obtain ⟨b, -, hb⟩ := h 2 (by norm_num) F4 fr w hI hII
  have key : ∀ y : F4, w y = w 1 → y = 1 := by decide
  have hb1 : ∀ i, b i = 1 := fun i => key _ (by simpa using hb i 1)
  have := b.injective ((hb1 0).trans (hb1 1).symm)
  exact absurd this (by decide)
