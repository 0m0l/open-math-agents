import Mathlib
/-! # Truncation and connected cover of spectra
https://mathoverflow.net/questions/282004

Use cohomological indexing on the Postnikov t-structure. For failure on full mapping spectra take a nonzero heart object A (e.g. Hℤ), and test degree -1 with target A[-1] or source A[1].
-/
namespace OMA.S_mo_282004
open CategoryTheory CategoryTheory.Triangulated
theorem main : ∀ {C : Type*} [Category C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C] (t : TStructure C),
  (∀ (n : ℤ) (X Y : C) (k : ℕ),
  (t.le (-n) X → Function.Bijective (fun f : X⟦(k : ℤ)⟧ ⟶ (t.truncLT (1-n)).obj Y => f ≫ (t.truncLTι (1-n)).app Y)) ∧
  (t.ge (-n) Y → Function.Bijective (fun f : (t.truncGE (-n)).obj X ⟶ Y⟦-(k : ℤ)⟧ => (t.truncGEπ (-n)).app X ≫ f))) ∧
  (∀ (A : C), t.le 0 A → t.ge 0 A → ¬ Limits.IsZero A →
  (¬ Function.Surjective (fun f : A⟦(-1 : ℤ)⟧ ⟶ (t.truncLT 1).obj (A⟦(-1 : ℤ)⟧) => f ≫ (t.truncLTι 1).app _)) ∧
  (¬ Function.Surjective (fun f : (t.truncGE 0).obj (A⟦(1 : ℤ)⟧) ⟶ A⟦(1 : ℤ)⟧ => (t.truncGEπ 0).app _ ≫ f))) := by sorry
end OMA.S_mo_282004
