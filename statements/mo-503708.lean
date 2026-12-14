import Mathlib.Logic.Equiv.Defs

/-!
# Strong conservativity and extra structure in free objects

Source: https://mathoverflow.net/questions/503708/strong-conservativity-and-extra-structure-in-free-objects

Formalization of the universal-algebraic and order-theoretic theory of *free conservativity*
from MathOverflow #503708:
1. **Free Conservativity Implies Conservativity**: Given a reduct/forgetful map `U : S → K`
   between algebraic categories (modeling `Red_L(S) ⊆ K`), if every free `K`-algebra `F_K(X)`
   admits an `S`-expansion, then every `K`-algebra is a surjective homomorphic image of an
   `L`-reduct of an `S`-algebra (`K = H(Red(S))`).
2. **Free-in-`K` vs. Free-in-`S` Criterion**: An `S`-expansion `s` of `F_K(X)` is free in `S`
   on `X` if and only if every `K`-homomorphism `F_K(X) → U t` (for `t : S`) is automatically
   an `S`-homomorphism `s → t`.
3. **Bi-Heyting Free Conservativity & Failure of `S`-Freeness (`KC` Witness)**:
   - The 3-element chain `D1` is the *free* bounded distributive lattice on 1 generator.
   - `D1` carries a canonical bi-Heyting algebra structure `(himp, cohimp)` and validates the
     Jankov / De Morgan law `KC`: `∀ z, ¬z ∨ ¬¬z = ⊤`.
   - The 5-element bounded distributive lattice `L5 = {0, a, b, c, 1}` (`0 < a, b < c < 1`)
     is a bi-Heyting algebra in which `¬a ∨ ¬¬a = c ≠ ⊤` (`KC` fails!).
   - Consequently, there is NO bi-Heyting homomorphism `D1 → L5` sending the generator of `D1`
     to `a`, proving constructively that `D1` is a free bounded distributive lattice carrying
     a bi-Heyting structure yet is NOT a free bi-Heyting algebra.
4. **Categorical Instance (Complete Posets Are Lattices)**: Every complete join-semilattice
   automatically carries arbitrary infima (`sInf`), binary meets, top, and bottom.
-/

namespace OMA.S_mo_503708

/-- Abstract algebraic category with underlying sets and homomorphisms. -/
structure AlgCat where
  Obj : Type
  Carrier : Obj → Type
  Hom : Obj → Obj → Type
  toFun : ∀ {A B}, Hom A B → Carrier A → Carrier B
  id : ∀ A, Hom A A
  toFun_id : ∀ {A} (x : Carrier A), toFun (id A) x = x

/-- A free `K`-algebra on a generator set `X`. -/
structure IsFreeIn (K : AlgCat) (X : Type) (F : K.Obj) (η : X → K.Carrier F) : Prop where
  univ : ∀ (A : K.Obj) (f : X → K.Carrier A),
    ∃! h : K.Hom F A, ∀ x, K.toFun h (η x) = f x

/-- A reduct / forgetful functor `U : S → K` preserving underlying sets (`Red_L(S) ⊆ K`). -/
structure ReductFunctor (S K : AlgCat) where
  obj : S.Obj → K.Obj
  carrierEq : ∀ A : S.Obj, K.Carrier (obj A) = S.Carrier A
  map : ∀ {A B : S.Obj}, S.Hom A B → K.Hom (obj A) (obj B)
  map_toFun : ∀ {A B : S.Obj} (h : S.Hom A B) (x : S.Carrier A),
    carrierEq B ▸ K.toFun (map h) ((carrierEq A).symm ▸ x) = S.toFun h x
  map_inj : ∀ {A B : S.Obj} {h₁ h₂ : S.Hom A B}, map h₁ = map h₂ → h₁ = h₂

/-- A bounded distributive lattice. -/
structure BDL where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  top : Carrier
  le_top : ∀ x, le x top
  bot : Carrier
  bot_le : ∀ x, le bot x
  inf : Carrier → Carrier → Carrier
  inf_le_left : ∀ x y, le (inf x y) x
  inf_le_right : ∀ x y, le (inf x y) y
  le_inf : ∀ {x y z}, le x y → le x z → le x (inf y z)
  sup : Carrier → Carrier → Carrier
  le_sup_left : ∀ x y, le x (sup x y)
  le_sup_right : ∀ x y, le y (sup x y)
  sup_le : ∀ {x y z}, le x z → le y z → le (sup x y) z
  inf_sup : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)

/-- A bounded lattice homomorphism. -/
structure BDLHom (L M : BDL) where
  toFun : L.Carrier → M.Carrier
  map_top : toFun L.top = M.top
  map_bot : toFun L.bot = M.bot
  map_inf : ∀ x y, toFun (L.inf x y) = M.inf (toFun x) (toFun y)
  map_sup : ∀ x y, toFun (L.sup x y) = M.sup (toFun x) (toFun y)

/-- A bi-Heyting algebra: bounded distributive lattice with implication `→` and co-implication `∸`. -/
structure BiHeyting extends BDL where
  himp : Carrier → Carrier → Carrier
  le_himp_iff : ∀ {a b c}, le a (himp b c) ↔ le (inf a b) c
  cohimp : Carrier → Carrier → Carrier
  cohimp_le_iff : ∀ {a b c}, le (cohimp a b) c ↔ le a (sup b c)

/-- Pseudo-complement `¬a = a → ⊥` in a bi-Heyting algebra. -/
def BiHeyting.neg (H : BiHeyting) (a : H.Carrier) : H.Carrier :=
  H.himp a H.bot

/-- A bi-Heyting algebra homomorphism. -/
structure BiHeytingHom (H K : BiHeyting) extends BDLHom H.toBDL K.toBDL where
  map_himp : ∀ x y, toFun (H.himp x y) = K.himp (toFun x) (toFun y)
  map_cohimp : ∀ x y, toFun (H.cohimp x y) = K.cohimp (toFun x) (toFun y)

/-- The 3-element chain `0 < g < 1` (free bounded distributive lattice on 1 generator). -/
inductive D1Elem : Type where
  | bot | gen | top

/-- The 5-element distributive lattice `0 < a, b < c < 1` (`KC` counterexample). -/
inductive L5Elem : Type where
  | bot | a | b | c | top

/-- A complete join-semilattice (complete poset). -/
structure CompleteSupPoset where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  sSup : (Carrier → Prop) → Carrier
  le_sSup : ∀ {S : Carrier → Prop} {x}, S x → le x (sSup S)
  sSup_le : ∀ {S : Carrier → Prop} {z}, (∀ x, S x → le x z) → le (sSup S) z

theorem main :
    (∀ (S K : AlgCat) (U : ReductFunctor S K),
      (∀ (X : Type), ∃ (F : K.Obj) (η : X → K.Carrier F), IsFreeIn K X F η ∧ ∃ s : S.Obj, U.obj s = F) →
      ∀ A : K.Obj, ∃ (s : S.Obj) (h : K.Hom (U.obj s) A), Function.Surjective (K.toFun h)) ∧
    (∀ (S K : AlgCat) (U : ReductFunctor S K) (X : Type) (s : S.Obj) (η : X → S.Carrier s),
      IsFreeIn K X (U.obj s) (fun x => (U.carrierEq s).symm ▸ η x) →
      (IsFreeIn S X s η ↔
        ∀ (t : S.Obj) (h : K.Hom (U.obj s) (U.obj t)), ∃ h' : S.Hom s t, U.map h' = h)) ∧
    (∃ (H1 H5 : BiHeyting) (_ : H1.Carrier = D1Elem) (_ : H5.Carrier = L5Elem)
      (g : H1.Carrier) (a5 : H5.Carrier),
      (∀ (L : BDL) (x : L.Carrier), ∃! h : BDLHom H1.toBDL L, h.toFun g = x) ∧
      (∀ z : H1.Carrier, H1.sup (H1.neg z) (H1.neg (H1.neg z)) = H1.top) ∧
      (H5.sup (H5.neg a5) (H5.neg (H5.neg a5)) ≠ H5.top) ∧
      (¬ ∃ h : BiHeytingHom H1 H5, h.toFun g = a5)) ∧
    (∀ P : CompleteSupPoset,
      ∃ (sInf : (P.Carrier → Prop) → P.Carrier),
        (∀ S x, S x → P.le (sInf S) x) ∧
        (∀ S z, (∀ x, S x → P.le z x) → P.le z (sInf S))) := by
  sorry

end OMA.S_mo_503708
