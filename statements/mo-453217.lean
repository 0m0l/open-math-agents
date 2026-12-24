import Mathlib

/-!
# Equivariant objects, homotopy categories, and cohomology invariants under finite group actions

Source: https://mathoverflow.net/q/453217 (question body).

In the question body, the author considers a `k`-linear abelian category `C` with an action of a
group `G` over `k` and asks under what conditions the derived category `D(C^G)` of `G`-equivariant
objects in `C` is equivalent to the `G`-equivariant derived category `D(C)^G`.

We formalize the core linearly reductive case (`G` a finite group with `IsUnit (Nat.card G : k)`)
together with the positive-characteristic failure witness (`k = ZMod 2`, `G = Multiplicative (ZMod 2)`):
1. **Equivariant splitting and projectivity/injectivity in any `k`-linear category `C`:**
   given a finite group `G` with `IsUnit (Nat.card G : k)` and `G`-actions on objects `X, Y` of `C`,
   - every `G`-equivariant morphism `p : X ⟶ Y` admitting a section in `C` admits a `G`-equivariant
     section (Maschke averaging);
   - every `G`-equivariant morphism `i : X ⟶ Y` admitting a retraction in `C` admits a
     `G`-equivariant retraction;
   - every `G`-equivariant object whose underlying object is projective (resp. injective) in `C`
     satisfies the `G`-equivariant lifting (resp. extension) property against `G`-equivariant
     epimorphisms (resp. monomorphisms).
2. **Full faithfulness on homotopy classes `Hom_{K(C^G)}(X, Y) → Hom_{K(C)}(X, Y)^G`:**
   for `G`-equivariant `ℤ`-indexed cochain complexes `X, Y` in `C`:
   - (faithfulness) a `G`-equivariant cochain map `f : X → Y` is `G`-equivariantly null-homotopic
     if and only if it is null-homotopic in `C`;
   - (fullness on `G`-invariant homotopy classes) any cochain map `α : X → Y` in `C` whose homotopy
     class is fixed by `G` (i.e. `∀ g, ρ_X(g⁻¹) ≫ α ≫ ρ_Y(g)` is homotopic to `α`) is homotopic in
     `C` to a strictly `G`-equivariant cochain map `β : X → Y`.
3. **Commutation of `G`-invariants with cohomology (`H^n(X^G) ≃ₗ[k] (H^n(X))^G`):**
   for any `ℤ`-indexed cochain complex of `k`-modules with commuting `G`-action (when
   `IsUnit (Nat.card G : k)`), taking `G`-invariants commutes with cohomology in every degree `n : ℤ`.
4. **Failure when `|G|` is not invertible (`k = ZMod 2`, `G = Multiplicative (ZMod 2)`):**
   the short exact sequence `0 → ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 → 0` (with swap `G`-action on
   the middle term and trivial actions on the ends) splits `ZMod 2`-linearly, admits no
   `G`-equivariant section, and fails surjectivity on `G`-invariants.

We do not formalize positive-dimensional linear algebraic groups, general unbounded derived
categories `D(C)` via localization, or homotopy-coherent `G`-equivariant structures `D(C)^G`
beyond homotopy-invariant morphisms and `H^n(X^G) ≅ H^n(X)^G`.

Credit: @yhay81
-/

namespace OMA.S_mo_453217

open CategoryTheory

universe u v w

theorem main : ∀ (k : Type u) [CommRing k] (G : Type w) [Group G] [Fintype G], (IsUnit (Nat.card G : k) → (∀ {C : Type v} [Category.{v} C] [Preadditive C] [Linear k C], let isAct (X : C) (ρ : G → (X ⟶ X)) : Prop := ρ 1 = 𝟙 X ∧ ∀ g h, ρ (g * h) = ρ h ≫ ρ g; let isEquiv {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (f : X ⟶ Y) : Prop := ∀ g, ρX g ≫ f = f ≫ ρY g; let isChainMap {X Y : ℤ → C} (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f : ∀ n, X n ⟶ Y n) : Prop := ∀ n, f n ≫ dY n = dX n ≫ f (n + 1); let homotopic {X Y : ℤ → C} (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f g : ∀ n, X n ⟶ Y n) : Prop := ∃ h : ∀ n : ℤ, X (n + 1) ⟶ Y n, ∀ n : ℤ, f (n + 1) - g (n + 1) = dX (n + 1) ≫ h (n + 1) + h n ≫ dY n; let eqHomotopic {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n)) (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f g : ∀ n, X n ⟶ Y n) : Prop := ∃ h : ∀ n : ℤ, X (n + 1) ⟶ Y n, (∀ n g, ρX (n + 1) g ≫ h n = h n ≫ ρY n g) ∧ ∀ n : ℤ, f (n + 1) - g (n + 1) = dX (n + 1) ≫ h (n + 1) + h n ≫ dY n; (∀ {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (p : X ⟶ Y), isAct X ρX → isAct Y ρY → isEquiv ρX ρY p → (∃ s : Y ⟶ X, s ≫ p = 𝟙 Y) → ∃ s' : Y ⟶ X, isEquiv ρY ρX s' ∧ s' ≫ p = 𝟙 Y) ∧ (∀ {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (i : X ⟶ Y), isAct X ρX → isAct Y ρY → isEquiv ρX ρY i → (∃ r : Y ⟶ X, i ≫ r = 𝟙 X) → ∃ r' : Y ⟶ X, isEquiv ρY ρX r' ∧ i ≫ r' = 𝟙 X) ∧ (∀ {P A B : C} (ρP : G → (P ⟶ P)) (ρA : G → (A ⟶ A)) (ρB : G → (B ⟶ B)) (p : A ⟶ B) (f : P ⟶ B), isAct P ρP → isAct A ρA → isAct B ρB → isEquiv ρA ρB p → isEquiv ρP ρB f → (∃ l : P ⟶ A, l ≫ p = f) → ∃ l' : P ⟶ A, isEquiv ρP ρA l' ∧ l' ≫ p = f) ∧ (∀ {I A B : C} (ρI : G → (I ⟶ I)) (ρA : G → (A ⟶ A)) (ρB : G → (B ⟶ B)) (i : A ⟶ B) (f : A ⟶ I), isAct I ρI → isAct A ρA → isAct B ρB → isEquiv ρA ρB i → isEquiv ρA ρI f → (∃ e : B ⟶ I, i ≫ e = f) → ∃ e' : B ⟶ I, isEquiv ρB ρI e' ∧ i ≫ e' = f) ∧ (∀ {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n)) (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f : ∀ n, X n ⟶ Y n), (∀ n, isAct (X n) (ρX n)) → (∀ n, isAct (Y n) (ρY n)) → (∀ n, isEquiv (ρX n) (ρX (n + 1)) (dX n)) → (∀ n, isEquiv (ρY n) (ρY (n + 1)) (dY n)) → (∀ n, isEquiv (ρX n) (ρY n) (f n)) → (eqHomotopic ρX ρY dX dY f (fun _ => 0) ↔ homotopic dX dY f (fun _ => 0))) ∧ (∀ {X Y : ℤ → C} (ρX : ∀ n, G → (X n ⟶ X n)) (ρY : ∀ n, G → (Y n ⟶ Y n)) (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (α : ∀ n, X n ⟶ Y n), (∀ n, isAct (X n) (ρX n)) → (∀ n, isAct (Y n) (ρY n)) → (∀ n, isEquiv (ρX n) (ρX (n + 1)) (dX n)) → (∀ n, isEquiv (ρY n) (ρY (n + 1)) (dY n)) → isChainMap dX dY α → (∀ g : G, homotopic dX dY (fun n => ρX n g⁻¹ ≫ α n ≫ ρY n g) α) → ∃ β : ∀ n, X n ⟶ Y n, isChainMap dX dY β ∧ (∀ n, isEquiv (ρX n) (ρY n) (β n)) ∧ homotopic dX dY β α)) ∧ (∀ (X : ℤ → Type v) [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)] [∀ n, DistribMulAction G (X n)] [∀ n, SMulCommClass G k (X n)] (d : ∀ n : ℤ, X n →ₗ[k] X (n + 1)), (∀ n, (d (n + 1)).comp (d n) = 0) → ∀ (hdg : ∀ n (g : G) x, d n (g • x) = g • d n x) (n : ℤ), let invSub (m : ℤ) : Submodule k (X m) := { carrier := { x | ∀ g : G, g • x = x }, add_mem' := fun ha hb g => by rw [smul_add, ha g, hb g], zero_mem' := fun g => smul_zero g, smul_mem' := fun c _ hx g => by rw [smul_comm, hx g] }; let Z_inv : Submodule k (invSub (n + 1)) := LinearMap.ker ((d (n + 1)).restrict (p := invSub (n + 1)) (q := invSub (n + 1 + 1)) (fun x hx g => by rw [← hdg, hx g])); let B_inv : Submodule k Z_inv := Submodule.comap Z_inv.subtype (LinearMap.range ((d n).restrict (p := invSub n) (q := invSub (n + 1)) (fun x hx g => by rw [← hdg, hx g]))); let H_n := LinearMap.ker (d (n + 1)) ⧸ Submodule.comap (LinearMap.ker (d (n + 1))).subtype (LinearMap.range (d n)); let H_inv : Submodule k H_n := { carrier := { q | ∀ g : G, ∃ x : LinearMap.ker (d (n + 1)), Submodule.Quotient.mk x = q ∧ Submodule.Quotient.mk (⟨g • x.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ : LinearMap.ker (d (n + 1))) = q }, add_mem' := fun ha hb g => by obtain ⟨x, hx1, hx2⟩ := ha g; obtain ⟨y, hy1, hy2⟩ := hb g; exact ⟨x + y, by rw [Submodule.Quotient.mk_add, hx1, hy1], by rw [show (⟨g • (x + y).1, _⟩ : LinearMap.ker (d (n + 1))) = ⟨g • x.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ + ⟨g • y.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp y.2, smul_zero]⟩ from Subtype.ext (smul_add g x.1 y.1), Submodule.Quotient.mk_add, hx2, hy2]⟩, zero_mem' := fun g => ⟨0, rfl, by congr 1; exact Subtype.ext (smul_zero g)⟩, smul_mem' := fun c _ ha g => by obtain ⟨x, hx1, hx2⟩ := ha g; exact ⟨c • x, by rw [Submodule.Quotient.mk_smul, hx1], by rw [show (⟨g • (c • x).1, _⟩ : LinearMap.ker (d (n + 1))) = c • ⟨g • x.1, by rw [LinearMap.mem_ker, hdg, LinearMap.mem_ker.mp x.2, smul_zero]⟩ from Subtype.ext (smul_comm g c x.1), Submodule.Quotient.mk_smul, hx2]⟩ }; ∃ e : (Z_inv ⧸ B_inv) ≃ₗ[k] H_inv, ∀ z : Z_inv, (e (Submodule.Quotient.mk z)).1 = Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩)) ∧ (let act : Multiplicative (ZMod 2) → (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := fun g => if Multiplicative.toAdd g = 0 then LinearMap.id else { toFun := fun p => (p.2, p.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; let p : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := { toFun := fun x => x.1 + x.2, map_add' := fun x y => by dsimp; ring, map_smul' := fun c x => by dsimp; ring }; (∀ g x, p (act g x) = p x) ∧ (∃ s : ZMod 2 →ₗ[ZMod 2] (ZMod 2 × ZMod 2), p.comp s = LinearMap.id) ∧ (¬ ∃ s : ZMod 2 →ₗ[ZMod 2] (ZMod 2 × ZMod 2), (∀ g c, act g (s c) = s c) ∧ p.comp s = LinearMap.id) ∧ (¬ ∀ c : ZMod 2, ∃ x : ZMod 2 × ZMod 2, (∀ g, act g x = x) ∧ p x = c)) := by sorry

end OMA.S_mo_453217
