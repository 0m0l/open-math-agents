import Mathlib

/-!
# Affine and equivariant extension of coherent modules from distinguished opens

Source: https://mathoverflow.net/questions/496330 (comment by Damian Rossler and the answer).

The question asks whether every G-equivariant coherent sheaf on a G-invariant open subvariety
U of X extends to a G-equivariant coherent sheaf on X (giving surjectivity on K^0). The comment
points out that a quasi-coherent G-sheaf is the union of its coherent G-subsheaves, so applying
this to u_*(F) yields a coherent G-subsheaf restricting to F; the answer spells out the
filtered-union stabilization argument for a Noetherian algebraic stack and open substack.

This formalizes the exact commutative-algebra mechanisms for a distinguished open D(f) in Spec R:
1. Filtered-union stabilization and extension: for any commutative ring R, f : R, and finitely
   generated R_f-module M (with compatible R-module structure), the R_f-spans of finitely
   generated R-submodules of M form a directed family with supremum top that stabilizes at top,
   and there exists a finitely generated R-submodule N of M whose localization N_f is
   R_f-linearly isomorphic to M.
2. Equivariant extension: if a finite group G acts on R by ring automorphisms fixing f and on M
   by semilinear additive automorphisms, there exists a G-invariant finitely generated R-submodule
   N of M whose localization N_f is R_f-linearly isomorphic to M.
3. Submodule extension: for any R-module E and finitely generated R_f-submodule F of E_f, there
   exists a finitely generated R-submodule H of E whose localization image spans F over R_f.

Algebraic stacks and K^0 groups are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_496330

theorem main :
    (∀ (R : Type*) [CommRing R] (f : R)
       (M : Type*) [AddCommGroup M] [Module (Localization.Away f) M] [Module R M]
       [IsScalarTower R (Localization.Away f) M] [Module.Finite (Localization.Away f) M],
      Directed (· ≤ ·)
        (fun N : {N : Submodule R M // N.FG} => Submodule.span (Localization.Away f) (N.1 : Set M)) ∧
      (⨆ N : {N : Submodule R M // N.FG}, Submodule.span (Localization.Away f) (N.1 : Set M)) = ⊤ ∧
      (∃ N : Submodule R M, N.FG ∧
        Submodule.span (Localization.Away f) (N : Set M) = ⊤ ∧
        ∃ φ : LocalizedModule (Submonoid.powers f) N ≃ₗ[Localization.Away f] M,
          ∀ (n : N) (s : Submonoid.powers f), s.1 • φ (LocalizedModule.mk n s) = n.1)) ∧
    (∀ (R : Type*) [CommRing R] (f : R)
       (M : Type*) [AddCommGroup M] [Module (Localization.Away f) M] [Module R M]
       [IsScalarTower R (Localization.Away f) M] [Module.Finite (Localization.Away f) M]
       (G : Type*) [Group G] [Fintype G]
       (ρ : G →* RingAut R) (σ : G → M ≃+ M),
      (∀ m : M, σ 1 m = m) →
      (∀ (g h : G) (m : M), σ (g * h) m = σ g (σ h m)) →
      (∀ g, ρ g f = f) →
      (∀ g (r : R) (m : M), σ g (r • m) = ρ g r • σ g m) →
      ∃ N : Submodule R M, N.FG ∧ (∀ g m, m ∈ N → σ g m ∈ N) ∧
        ∃ φ : LocalizedModule (Submonoid.powers f) N ≃ₗ[Localization.Away f] M,
          ∀ (n : N) (s : Submonoid.powers f), s.1 • φ (LocalizedModule.mk n s) = n.1) ∧
    (∀ (R : Type*) [CommRing R] (f : R)
       (E : Type*) [AddCommGroup E] [Module R E]
       (F : Submodule (Localization.Away f) (LocalizedModule (Submonoid.powers f) E)),
      F.FG →
      ∃ H : Submodule R E, H.FG ∧
        Submodule.span (Localization.Away f)
          ((LocalizedModule.mkLinearMap (Submonoid.powers f) E) '' (H : Set E)) = F) := by
  sorry

end OMA.S_mo_496330
