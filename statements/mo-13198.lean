import Mathlib
/-! # Does the canonical basis of a tensor product of quantum group representations span the isotypic components of tilting modules?
https://mathoverflow.net/questions/13198

Test the assertion on the trivial isotypic component in the tensor square of the simple
natural module of quantum sl₂ at a primitive cube root. Coordinates are ++,+-,-+,--.
The coproducts are E⊗1+K⊗E and F⊗K⁻¹+1⊗F. Higher divided powers of order ≥3 vanish here.
The diamond basis has the single correction given by F(++). The premise asks that
the invariant line split off (a functional to the trivial module nonzero on invariants).
-/
namespace OMA.S_mo_13198
abbrev V := Fin 4 → ℂ
noncomputable def E (q : ℂ) (x : V) : V := ![q*x 1+x 2,x 3,q⁻¹*x 3,0]
noncomputable def F (q : ℂ) (x : V) : V := ![0,x 0,q⁻¹*x 0,q*x 1+x 2]
noncomputable def K (q : ℂ) (x : V) : V := ![q^2*x 0,x 1,x 2,(q⁻¹)^2*x 3]
noncomputable def invs (q : ℂ) : Set V := {x | E q x = 0 ∧ F q x = 0 ∧ K q x = x}
noncomputable def diamond (q : ℂ) : Fin 4 → V := ![![1,0,0,0],![0,1,q⁻¹,0],![0,0,1,0],![0,0,0,1]]
theorem main : ∀ q : ℂ, IsPrimitiveRoot q 3 →
    (∃ f : V →ₗ[ℂ] ℂ, (∀ x, f (E q x) = 0 ∧ f (F q x) = 0 ∧ f (K q x) = f x) ∧
      ∃ x ∈ invs q, f x ≠ 0) →
    ∃ s : Set (Fin 4), invs q = (Submodule.span ℂ (diamond q '' s) : Set V) := by sorry
end OMA.S_mo_13198
