import OMAStatements.S_mo_270916
import Mathlib
open OMA.S_mo_270916
private def f (i j : Fin 3) (x : W) : W := Multiplicative.ofAdd (Function.update x.toAdd i (x.toAdd i + x.toAdd j))
private theorem invf : ∀ (i j : Fin 3), i ≠ j → ∀ x : W, f i j (f i j x) = x := by decide
private def shear (i j : Fin 3) (h : i ≠ j) : W ≃* W :=
  { toFun := f i j
    invFun := f i j
    left_inv := invf i j h
    right_inv := invf i j h
    map_mul' := by intro x y; apply congrArg Multiplicative.ofAdd; ext k; by_cases hk : k = i <;> simp [f, hk, Function.update, add_add_add_comm] }
private def b (i : Fin 3) : W := Multiplicative.ofAdd (Pi.single i 1)
private theorem shearBasis : ∀ (i j : Fin 3) (h : i ≠ j), shear i j h (b j) = b i * b j := by decide
private theorem trivialAt (e : W ≃ CharW) (he : ∀ (a : W ≃* W) (x y : W), e (a x) (a y) = e x y) (x : W) (i j : Fin 3) (h : i ≠ j) (hx : shear i j h x = x) : e x (b i) = 1 := by
  have hh := he (shear i j h) x (b j)
  rw [hx,shearBasis,map_mul] at hh
  exact mul_eq_right.mp hh
private theorem spans : ∀ x : W, ∃ s : Finset (Fin 3), x = ∏ i ∈ s, b i := by decide
private theorem generated (c : CharW) (hc : ∀ i, c (b i) = 1) : c = 1 := by
  apply DFunLike.ext; intro x
  obtain ⟨s,rfl⟩ := spans x
  simp [map_prod,hc]
theorem OMA.solution : type_of% @OMA.S_mo_270916.main := by
  rintro ⟨e,he⟩
  have H (x : W) (hx : x = 1 ∨ x = b 0) : e x = 1 := by
    apply generated; intro i
    obtain ⟨j,h,hx'⟩ : ∃ j, ∃ h : i ≠ j, shear i j h x = x := by revert i; rcases hx with rfl | rfl <;> decide
    exact trivialAt e he x i j h hx'
  have hh := e.injective ((H 1 (Or.inl rfl)).trans (H (b 0) (Or.inr rfl)).symm)
  exact (by decide : (1 : W) ≠ b 0) hh
