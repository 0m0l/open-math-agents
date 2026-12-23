import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Points of the Sheaf Topos over Blass' Category (mo-467747)

Blass' category of filters `Blass` (localized at inclusions of large subsets) has
objects `(I, F)` where `F : Filter I`, and morphisms `BlassHom F G` given by
filter-continuous maps `f : I → J` (`Filter.Tendsto f F G`) modulo equality
`F`-almost everywhere (`f =ᶠ[F] g`). Equipped with Moerdijk's coherent /
pre-canonical topology `IsBlassCover`, it generates the Grothendieck topos
`Sh(Blass)` used for intuitionistic non-standard analysis.

We establish four structural theorems characterizing points of `Sh(Blass)`:
1. **No representable point exists**: No Hom-functor `BlassHom F₀` preserves all
   Moerdijk covers (via a Cantor-diagonal proper filter on `Set (ℕ × U)`).
2. **Representable subset-cover points = ultrafilters**: `BlassHom F₀` preserves
   empty and binary subset covers if and only if `F₀` is an ultrafilter.
3. **Atomic covering topology on ultrafilters (Awodey–Eliasson)**: Every morphism
   from a proper filter to an ultrafilter `u` is a covering arrow, and every finite
   Moerdijk cover of `u` contains a single covering arrow.
4. **Canonical ultrafilter extraction for arbitrary points**: Every element `x` in
   the value of an arbitrary point of `Sh(Blass)` at `(I, F)` induces an ultrafilter
   on `I` extending `F` via the subset-inclusion monad.
-/

namespace OMA.S_mo_467747

/-- Equivalence relation of `F`-almost-everywhere equality on filter-continuous maps. -/
def BlassSetoid {I J : Type} (F : Filter I) (G : Filter J) :
    Setoid { f : I → J // Filter.Tendsto f F G } where
  r f g := f.1 =ᶠ[F] g.1
  iseqv :=
    ⟨fun _ => Filter.EventuallyEq.rfl,
     fun h => h.symm,
     fun h₁ h₂ => h₁.trans h₂⟩

/-- Morphisms in Blass' category of filters: continuous maps modulo `F`-a.e. equality. -/
def BlassHom {I J : Type} (F : Filter I) (G : Filter J) : Type :=
  Quotient (BlassSetoid F G)

/-- Identity morphism in Blass' category. -/
def blassId {I : Type} (F : Filter I) : BlassHom F F :=
  Quotient.mk (BlassSetoid F F) ⟨id, Filter.tendsto_id⟩

/-- Composition of morphisms in Blass' category. -/
def blassComp {I J K : Type} {F : Filter I} {G : Filter J} {H : Filter K}
    (g : BlassHom G H) (f : BlassHom F G) : BlassHom F H :=
  Quotient.liftOn₂ g f
    (fun g' f' => Quotient.mk (BlassSetoid F H) ⟨g'.1 ∘ f'.1, g'.2.comp f'.2⟩)
    (fun g₁ f₁ g₂ f₂ hg hf => Quotient.sound <| by
      have h1 : (fun x => g₁.1 (f₁.1 x)) =ᶠ[F] (fun x => g₁.1 (f₂.1 x)) :=
        hf.mono fun _ hx => congrArg g₁.1 hx
      have h2 : (fun x => g₁.1 (f₂.1 x)) =ᶠ[F] (fun x => g₂.1 (f₂.1 x)) :=
        f₂.2.eventually hg
      exact h1.trans h2)

/-- Subset inclusion morphism `(A, F|_A) ↪ (I, F)` in Blass' category. -/
def blassIncl {I : Type} (F : Filter I) (A : Set I) :
    BlassHom (F.comap (Subtype.val : A → I)) F :=
  Quotient.mk (BlassSetoid (F.comap Subtype.val) F) ⟨Subtype.val, Filter.tendsto_comap⟩

/-- Pushforward filter of a Blass morphism (well-defined on `F`-a.e. equivalence classes). -/
def blassMapFilter {I J : Type} {F : Filter I} {G : Filter J} (f : BlassHom F G) : Filter J :=
  Quotient.liftOn f (fun f' => Filter.map f'.1 F) (fun _ _ h => Filter.map_congr h)

/-- Moerdijk's coherent / pre-canonical covering families in Blass' category:
a finite family `{f_k : (I_k, F_k) → (J, G)}_{k < m}` covers `(J, G)` iff
`G ≤ ⨆ k, (f_k)_*(F_k)`. -/
def IsBlassCover {J : Type} (G : Filter J) {m : ℕ}
    {I : Fin m → Type} {F : ∀ k : Fin m, Filter (I k)}
    (fs : ∀ k : Fin m, BlassHom (F k) G) : Prop :=
  G ≤ ⨆ k : Fin m, blassMapFilter (fs k)

/-- A point of the sheaf topos `Sh(Blass)` (by Diaconescu's theorem, a functor
`Blass → Type` preserving identity, composition, pullbacks of subset inclusions,
and all Moerdijk covering families). -/
def IsBlassPoint
    (obj : ∀ {I : Type}, Filter I → Type)
    (map : ∀ {I J : Type} {F : Filter I} {G : Filter J}, BlassHom F G → obj F → obj G) : Prop :=
  (∀ {I : Type} {F : Filter I} (x : obj F), map (blassId F) x = x) ∧
  (∀ {I J K : Type} {F : Filter I} {G : Filter J} {H : Filter K}
      (g : BlassHom G H) (f : BlassHom F G) (x : obj F),
      map (blassComp g f) x = map g (map f x)) ∧
  (∀ {I : Type} {F : Filter I} (A B : Set I) (x : obj F),
      (∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x) →
      (∃ z : obj (F.comap (Subtype.val : B → I)), map (blassIncl F B) z = x) →
      ∃ w : obj (F.comap (Subtype.val : (A ∩ B : Set I) → I)),
        map (blassIncl F (A ∩ B)) w = x) ∧
  (∀ {J : Type} {G : Filter J} {m : ℕ}
      {I : Fin m → Type} {F : ∀ k : Fin m, Filter (I k)}
      (fs : ∀ k : Fin m, BlassHom (F k) G),
      IsBlassCover G fs →
      ∀ y : obj G, ∃ k : Fin m, ∃ x : obj (F k), map (fs k) x = y)

theorem main :
    (∀ (U : Type) (F₀ : Filter U),
      ¬ IsBlassPoint (fun F => BlassHom F₀ F) (fun g h => blassComp g h)) ∧
    (∀ (U : Type) (F₀ : Filter U),
      ((IsEmpty (BlassHom F₀ (⊥ : Filter PUnit))) ∧
        (∀ (I : Type) (F : Filter I) (A : Set I) (h : BlassHom F₀ F),
          (∃ h₁ : BlassHom F₀ (F.comap (Subtype.val : A → I)),
            blassComp (blassIncl F A) h₁ = h) ∨
          (∃ h₂ : BlassHom F₀ (F.comap (Subtype.val : (Aᶜ : Set I) → I)),
            blassComp (blassIncl F Aᶜ) h₂ = h))) ↔
      ∃ u : Ultrafilter U, (u : Filter U) = F₀) ∧
    (∀ (J : Type) (u : Ultrafilter J),
      (∀ (I : Type) (F : Filter I), F.NeBot →
        ∀ g : BlassHom F (u : Filter J),
          IsBlassCover (u : Filter J) (fun _ : Fin 1 => g)) ∧
      (∀ (m : ℕ) (I : Fin m → Type) (F : ∀ k : Fin m, Filter (I k))
        (fs : ∀ k : Fin m, BlassHom (F k) (u : Filter J)),
        IsBlassCover (u : Filter J) fs →
        ∃ k : Fin m, (F k).NeBot ∧ IsBlassCover (u : Filter J) (fun _ : Fin 1 => fs k))) ∧
    (∀ (obj : ∀ {I : Type}, Filter I → Type)
      (map : ∀ {I J : Type} {F : Filter I} {G : Filter J}, BlassHom F G → obj F → obj G),
      IsBlassPoint obj map →
      ∀ {I : Type} (F : Filter I) (x : obj F),
        ∃ u : Ultrafilter I, (u : Filter I) ≤ F ∧
          ∀ A : Set I, A ∈ u ↔
            ∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x) := by
  sorry

end OMA.S_mo_467747
