import Mathlib.Init

/-!
# MathOverflow 163258: Cardinals Below the Critical Point of a Generic Embedding

Formalizes the first-principles forcing, chain-condition, and ultrapower transfer theorems
answering MO-163258 ("Are the cardinals below the critical point of a precipitous ideal
embedding always absolute between the generic ultrapower and the generic extension?" and
its subproblem on whether a measurable ultrapower `j_U(P)` of a `ω₁`-preserving forcing `P`
can collapse `ω₁` in `V`):

1. **Łoś Transfer for Forcing Ultrapowers**: For any forcing poset `P` and ultrafilter `U`
   on `κ`, the diagonal embedding `j_U : P → Ult(P, U)` preserves and reflects the forcing
   order and compatibility/incompatibility.
2. **Chain-Condition Transfer under Completeness**: If `U` is `(I × I)`-complete and `P` has
   no `I`-indexed antichain (`HasCC P I`), then `Ult(P, U)` has no `I`-indexed antichain.
3. **Uncountability Preservation (c.c.c. & Complete Ultrapowers)**:
   - (3a) No nonempty c.c.c. forcing poset `P` can force a surjection `ω ↠ β` onto any
     uncountable type `β`.
   - (3b) Consequently, if `P` is a nonempty c.c.c. forcing poset, `β` is uncountable
     (e.g. `ω₁`), and `U` is `(β × β)`-complete (as holds for every `κ`-complete measurable
     ultrafilter with `κ > |β|`), then the ultrapower forcing `j_U(P) = Ult(P, U)` STILL
     cannot collapse `β` in `V`.
4. **Sharpness / Necessity of Completeness**: The concrete countable (hence c.c.c.) forcing
   poset `cantorAtomPoset` has no `(Nat → Bool)`-antichain, yet for every non-principal
   (cofinite-containing) ultrafilter `U` on `Nat`, `Ult(cantorAtomPoset, U)` acquires a
   continuum-sized (`Nat → Bool`-indexed) antichain.
-/

namespace OMA.S_mo_163258

/-- A forcing poset (preorder of forcing conditions, where `le q p` means `q` extends `p`). -/
structure ForcingPoset where
  P : Type
  le : P → P → Prop
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r

/-- Compatibility of two forcing conditions: they have a common extension. -/
def Compat (P : ForcingPoset) (p q : P.P) : Prop :=
  ∃ r : P.P, P.le r p ∧ P.le r q

/-- Incompatibility of two forcing conditions. -/
def Incompat (P : ForcingPoset) (p q : P.P) : Prop :=
  ¬ Compat P p q

/-- An `I`-indexed antichain in `P`: pairwise incompatible family. -/
def IsAntichain (P : ForcingPoset) {I : Type} (f : I → P.P) : Prop :=
  ∀ i j : I, i ≠ j → Incompat P (f i) (f j)

/-- The `I`-chain condition: `P` has no `I`-indexed antichain. -/
def HasCC (P : ForcingPoset) (I : Type) : Prop :=
  ¬ ∃ f : I → P.P, IsAntichain P f

/-- Countability of a predicate `S : α → Prop`. -/
def IsCountablePred {α : Type} (S : α → Prop) : Prop :=
  ∃ e : Nat → Option α, ∀ x : α, S x → ∃ n : Nat, e n = some x

/-- The countable chain condition (c.c.c.): every antichain predicate in `P` is countable. -/
def HasCCC (P : ForcingPoset) : Prop :=
  ∀ A : P.P → Prop,
    (∀ p q : P.P, A p → A q → p ≠ q → Incompat P p q) → IsCountablePred A

/-- Uncountability of a type `β`: no partial enumeration from `Nat` hits every element of `β`. -/
def IsUncountable (β : Type) : Prop :=
  ¬ ∃ e : Nat → Option β, ∀ b : β, ∃ n : Nat, e n = some b

/-- A `P`-name for a function `ω → β`, given by its forcing relation `forces p n b`
    ("`p` forces `f(n) = b`"), closed downward and single-valued on compatible conditions. -/
structure ForcingFunName (P : ForcingPoset) (β : Type) where
  forces : P.P → Nat → β → Prop
  forces_down : ∀ {p q : P.P} {n : Nat} {b : β}, P.le q p → forces p n b → forces q n b
  forces_unique : ∀ {p q : P.P} {n : Nat} {b1 b2 : β},
    forces p n b1 → forces q n b2 → Compat P p q → b1 = b2

/-- `N` forces a surjection `ω ↠ β` (every `b : β` is densely forced to lie in the range of `N`). -/
def ForcesSurj {P : ForcingPoset} {β : Type} (N : ForcingFunName P β) : Prop :=
  ∀ (b : β) (p : P.P), ∃ q : P.P, P.le q p ∧ ∃ n : Nat, N.forces q n b

/-- An ultrafilter `U` on an index set `κ`. -/
structure Ultrafilter (κ : Type) where
  sets : (κ → Prop) → Prop
  univ_mem : sets (fun _ => True)
  empty_not_mem : ¬ sets (fun _ => False)
  upward : ∀ {A B : κ → Prop}, sets A → (∀ α, A α → B α) → sets B
  inter_mem : ∀ {A B : κ → Prop}, sets A → sets B → sets (fun α => A α ∧ B α)
  ultra : ∀ A : κ → Prop, sets A ∨ sets (fun α => ¬ A α)

/-- `J`-completeness of an ultrafilter `U`: closed under `J`-indexed intersections. -/
def CompleteFor {κ : Type} (U : Ultrafilter κ) (J : Type) : Prop :=
  ∀ (A : J → κ → Prop), (∀ j : J, U.sets (A j)) → U.sets (fun α => ∀ j : J, A j α)

/-- Ultrapower equivalence relation on `κ → P.P`. -/
def UltEq (P : ForcingPoset) {κ : Type} (U : Ultrafilter κ) (f g : κ → P.P) : Prop :=
  U.sets (fun α => f α = g α)

/-- Preorder on raw functions `κ → P.P` modulo `U`. -/
def UltLeRel (P : ForcingPoset) {κ : Type} (U : Ultrafilter κ) (f g : κ → P.P) : Prop :=
  U.sets (fun α => P.le (f α) (g α))

/-- The ultrapower forcing poset `Ult(P, U)` (`j_U(P)`). -/
def ultPoset (P : ForcingPoset) {κ : Type} (U : Ultrafilter κ) : ForcingPoset where
  P := Quot (UltEq P U)
  le := Quot.lift
    (fun f => Quot.lift (fun g => UltLeRel P U f g)
      (fun g1 g2 h => propext ⟨
        fun hfg1 => U.upward (U.inter_mem hfg1 h) (fun _ ⟨h1, h2⟩ => h2 ▸ h1),
        fun hfg2 => U.upward (U.inter_mem hfg2 h) (fun _ ⟨h1, h2⟩ => h2.symm ▸ h1)⟩))
    (fun f1 f2 h => funext (fun y => by
      induction y using Quot.ind with
      | _ g =>
        exact propext ⟨
          fun hf1g => U.upward (U.inter_mem hf1g h) (fun _ ⟨h1, h2⟩ => h2 ▸ h1),
          fun hf2g => U.upward (U.inter_mem hf2g h) (fun _ ⟨h1, h2⟩ => h2.symm ▸ h1)⟩))
  le_refl x := by
    induction x using Quot.ind with
    | _ f => exact U.upward U.univ_mem (fun α _ => P.le_refl (f α))
  le_trans {x y z} := by
    induction x using Quot.ind with
    | _ f =>
      induction y using Quot.ind with
      | _ g =>
        induction z using Quot.ind with
        | _ h =>
          intro hfg hgh
          exact U.upward (U.inter_mem hfg hgh) (fun _ ⟨h1, h2⟩ => P.le_trans h1 h2)

/-- The diagonal embedding `j_U : P → Ult(P, U)` sending `p` to the class of the constant function. -/
def diagEmbed (P : ForcingPoset) {κ : Type} (U : Ultrafilter κ) (p : P.P) : (ultPoset P U).P :=
  Quot.mk (UltEq P U) (fun _ => p)

/-- Concrete countable forcing poset `cantorAtomPoset`: top condition `none` above pairwise
    incompatible atoms `some ⟨n, i⟩` (`i : Fin (2 ^ n)`). -/
def cantorAtomPoset : ForcingPoset where
  P := Option (Sigma (fun n : Nat => Fin (2 ^ n)))
  le p q := q = none ∨ p = q
  le_refl _ := Or.inr rfl
  le_trans hpq hqr := by
    rcases hqr with rfl | rfl
    · exact Or.inl rfl
    · exact hpq

/-- A non-principal ultrafilter on `Nat` contains all tail sets `{ m | n ≤ m }`. -/
def IsCofiniteFilter (U : Ultrafilter Nat) : Prop :=
  ∀ n : Nat, U.sets (fun m => n ≤ m)

/-- Main theorem (MO-163258):
    1. Łoś transfer for the diagonal embedding `j_U : P → Ult(P, U)`: preserves and reflects
       order and compatibility.
    2. Chain-condition transfer under completeness: if `U` is `(I × I)`-complete and `P` has
       `HasCC P I`, then `Ult(P, U)` has `HasCC (ultPoset P U) I`.
    3. Uncountability preservation:
       - (3a) No nonempty c.c.c. forcing poset `P` can force a surjection `ω ↠ β` onto an
         uncountable type `β`.
       - (3b) If `P` is a nonempty c.c.c. forcing poset, `β` is uncountable, and `U` is
         `(β × β)`-complete, then `Ult(P, U)` STILL cannot force a surjection `ω ↠ β`.
    4. Sharpness / necessity of completeness: `cantorAtomPoset` is c.c.c. and satisfies
       `HasCC cantorAtomPoset (Nat → Bool)`, yet for every non-principal ultrafilter `U` on
       `Nat`, `ultPoset cantorAtomPoset U` fails `HasCC _ (Nat → Bool)`. -/
theorem main :
    (∀ (P : ForcingPoset) (κ : Type) (U : Ultrafilter κ) (p q : P.P),
      ((ultPoset P U).le (diagEmbed P U p) (diagEmbed P U q) ↔ P.le p q) ∧
      (Compat (ultPoset P U) (diagEmbed P U p) (diagEmbed P U q) ↔ Compat P p q)) ∧
    (∀ (P : ForcingPoset) (κ I : Type) (U : Ultrafilter κ),
      CompleteFor U (I × I) → HasCC P I → HasCC (ultPoset P U) I) ∧
    ((∀ (P : ForcingPoset) (β : Type),
        Nonempty P.P → HasCCC P → IsUncountable β →
        ∀ N : ForcingFunName P β, ¬ ForcesSurj N) ∧
     (∀ (P : ForcingPoset) (κ β : Type) (U : Ultrafilter κ),
        Nonempty P.P → HasCCC P → IsUncountable β → CompleteFor U (β × β) →
        ∀ N : ForcingFunName (ultPoset P U) β, ¬ ForcesSurj N)) ∧
    ((HasCCC cantorAtomPoset ∧ HasCC cantorAtomPoset (Nat → Bool)) ∧
     (∀ U : Ultrafilter Nat, IsCofiniteFilter U →
       ¬ HasCC (ultPoset cantorAtomPoset U) (Nat → Bool))) := by
  sorry

end OMA.S_mo_163258
