import OMAStatements.S_arxiv_1801_06334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (‹AddCommGroup V›) with
      bracket := fun x y => p x y - p y x
      add_lie := by intros; simp only [map_add, LinearMap.add_apply]; abel
      lie_add := by intros; simp only [map_add, LinearMap.add_apply]; abel
      lie_self := by intros; simp
      leibniz_lie := by
        intro x y z
        have h1 := preLie x y z
        have h2 := preLie y z x
        have h3 := preLie z x y
        simp only [map_sub, LinearMap.sub_apply] at *
        rw [← sub_eq_zero] at h1 h2 h3 ⊢
        have : ∀ a b c : V, a = 0 → b = 0 → c = 0 → a + b + c = 0 := by intros; simp_all
        convert this _ _ _ h2 h1 h3 using 1
        abel }
  let M : @LieAlgebra K V _ L :=
    @LieAlgebra.mk K V _ L ‹Module K V› (by
      intro a x y
      show p x (a • y) - p (a • y) x = a • (p x y - p y x)
      simp [map_smul, smul_sub])
  exact ⟨L, M, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
