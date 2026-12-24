import Mathlib

/-!
# Functoriality, cover independence, and exactness of Čech–Alexander complexes

Source: https://mathoverflow.net/q/356923 (question body).

In the question body, the author discusses Čech–Alexander complexes for computing prismatic and
crystalline cohomology and notes their functoriality (yielding a cosimplicial presheaf from the
Čech nerve of a covering object).

We formalize the fundamental homological properties of the Čech–Alexander complex attached to a
presheaf of abelian groups `F : Cᵒᵖ ⥤ AddCommGrpCat.{w}` on a category `C` with finite products
`[CategoryTheory.Limits.HasFiniteProducts C]` and an object `U : C`:
let `pow U n := ∏ᶜ fun _ : Fin (n + 1) => U`, let `proj U n i : pow U (n + 1) ⟶ pow U n` omit the
`i`-th factor, and define the differential
`d U n : F.obj (op (pow U n)) →+ F.obj (op (pow U (n + 1)))` by
`d U n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map (proj U n i).op x`.

We state:
1. **Complex property:** `d U (n + 1) (d U n x) = 0` for all `n` and `x`.
2. **Contravariant functoriality:** Every morphism `f : U ⟶ V` induces a cochain map
   `map f n := F.map (Pi.map fun _ => f).op`, which is strictly functorial (`map (𝟙 U) = id`,
   `map (f ≫ g) = map f ∘ map g`) and hence induces functorial maps on cohomology groups
   `H^n(U) = ker(d U n) / im(d U (n - 1))`.
3. **Homotopy invariance and independence of cover:** Any two morphisms `f, g : U ⟶ V` induce
   cochain-homotopic maps `map f` and `map g` (via the prism homotopy). Consequently, whenever
   two objects `U, V : C` admit morphisms in both directions (`Nonempty (U ⟶ V)` and
   `Nonempty (V ⟶ U)`), the cohomology maps induced by any `f : U ⟶ V` and `g : V ⟶ U` are
   mutually inverse isomorphisms (and independent of the chosen morphisms).
4. **Acyclicity for split covers:** If `U : C` admits a global section `s : ⊤_ C ⟶ U` from the
   terminal object, then the augmented Čech–Alexander complex is contractible: the augmentation
   `aug : F.obj (op (⊤_ C)) →+ F.obj (op (pow U 0))` satisfies `d U 0 ∘ aug = 0`, induces an
   isomorphism `F.obj (op (⊤_ C)) ≃+ ker (d U 0)`, and for every `n`, `ker (d U (n + 1)) = im (d U n)`.

We do not formalize prismatic or crystalline sites themselves or the open question of defining a
global Čech–Alexander complex for non-affine formal schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_356923

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

theorem main : ∀ {C : Type u} [Category.{v} C] [HasFiniteProducts C] (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}), let pow (U : C) (n : ℕ) : C := ∏ᶜ fun _ : Fin (n + 1) => U; let proj (U : C) (n : ℕ) (i : Fin (n + 2)) : pow U (n + 1) ⟶ pow U n := Pi.lift fun k : Fin (n + 1) => Pi.π (fun _ : Fin (n + 2) => U) (i.succAbove k); let d (U : C) (n : ℕ) : (F.obj (op (pow U n)) : Type w) →+ (F.obj (op (pow U (n + 1))) : Type w) := ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (F.map (proj U n i).op).hom; let mapF {U V : C} (f : U ⟶ V) (n : ℕ) : (F.obj (op (pow V n)) : Type w) →+ (F.obj (op (pow U n)) : Type w) := (F.map (Limits.Pi.map fun _ : Fin (n + 1) => f).op).hom; let aug (U : C) : (F.obj (op (⊤_ C)) : Type w) →+ (F.obj (op (pow U 0)) : Type w) := (F.map (terminal.from (pow U 0)).op).hom; (∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), d U (n + 1) (d U n x) = 0) ∧ (∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), mapF (𝟙 U) n x = x) ∧ (∀ {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) (x : F.obj (op (pow W n))), mapF (f ≫ g) n x = mapF f n (mapF g n x)) ∧ (∀ {U V : C} (f : U ⟶ V) (n : ℕ) (x : F.obj (op (pow V n))), mapF f (n + 1) (d V n x) = d U n (mapF f n x)) ∧ (∀ {U V : C} (f g : U ⟶ V), ∃ h : (n : ℕ) → (F.obj (op (pow V (n + 1))) : Type w) →+ (F.obj (op (pow U n)) : Type w), (∀ x, mapF g 0 x - mapF f 0 x = h 0 (d V 0 x)) ∧ (∀ n x, mapF g (n + 1) x - mapF f (n + 1) x = h (n + 1) (d V (n + 1) x) + d U n (h n x))) ∧ (∀ (U : C) (_ : ⊤_ C ⟶ U), (∀ x, d U 0 (aug U x) = 0) ∧ (∀ x, aug U x = 0 → x = 0) ∧ (∀ y, d U 0 y = 0 → ∃ x, aug U x = y) ∧ (∀ (n : ℕ) (y : F.obj (op (pow U (n + 1)))), d U (n + 1) y = 0 → ∃ x, d U n x = y)) := by sorry

end OMA.S_mo_356923
