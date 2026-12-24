import Mathlib

/-!
# Gaunt and Non-Gaunt Colimit Diagrams in `Cat₁`

Source: https://arxiv.org/abs/1801.08973
David Ayala and John Francis, *Flagged higher categories* (`main.tex`), Section 3.3,
Definition `def.gaunt.diag` and the first two examples following it.

What is stated:
For a small category `C`, its maximal subgroupoid (core) is `CategoryTheory.Core C`, and for
a poset `Fin n` (with its standard linear order category structure) every isomorphism is an
identity, so `Core (Fin n)` is discrete.
1. (First example: Segal spine pushout is a gaunt colimit diagram in `Cat₁`.)
   For all `i p : ℕ` with `0 < i` and `i < p`:
   - (Pushout universal property in `Cat₁`.) For any category `D : Type` (`[CategoryTheory.Category.{0} D]`),
     functors `F : Fin (p + 1) ⥤ D` are in canonical bijection (induced by restriction along
     `j ↦ ⟨j, _⟩ : Fin (i + 1) ↪o Fin (p + 1)` and `j ↦ ⟨i + j, _⟩ : Fin (p - i + 1) ↪o Fin (p + 1)`)
     with pairs `(F₁ : Fin (i + 1) ⥤ D, F₂ : Fin (p - i + 1) ⥤ D)` satisfying
     `F₁.obj ⟨i, _⟩ = F₂.obj ⟨0, _⟩` (strict pushout `[0..i] ⊔_{[i]} [i..p] ≃ [0..p]`).
   - (Pushout universal property on cores `(-)_≤0`.) Every isomorphism in `Fin n` is an
     equality (so `Core (Fin n)` is discrete with object set `Fin n`), and for every type `Z`,
     maps `g : Fin (p + 1) → Z` are in canonical bijection with pairs
     `(g₁ : Fin (i + 1) → Z, g₂ : Fin (p - i + 1) → Z)` satisfying
     `g₁ ⟨i, _⟩ = g₂ ⟨0, _⟩`.
2. (Second example: `{0 < 2} ⨿ {1 < 3} → {0 < 1 < 2 < 3}` pushed out along `* ⨿ *` is a
   colimit diagram in `Cat₁` whose pushout is the walking isomorphism `𝔼(c₁) ≃ *`, yet is NOT
   a gaunt colimit diagram.)
   Define `WalkingIso` as the indiscrete groupoid on `Bool` (a unique morphism between any two
   objects `a b : Bool`).
   - (`WalkingIso ≃ *`.) `WalkingIso` is categorically equivalent to `Discrete PUnit`
     (nonempty `CategoryTheory.Equivalence WalkingIso (CategoryTheory.Discrete PUnit)`).
   - (Strict pushout in `Cat₁` is `WalkingIso`.) For any category `D : Type`
     (`[CategoryTheory.Category.{0} D]`), a cocone `(F : Fin 4 ⥤ D, X₀ X₁ : D)` with
     `F.obj 0 = X₀`, `F.obj 2 = X₀`, `F.obj 1 = X₁`, `F.obj 3 = X₁`,
     `F.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) = 𝟙 X₀`, and
     `F.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) = 𝟙 X₁`
     yields a unique functor `G : WalkingIso ⥤ D` with `G.obj false = X₀`, `G.obj true = X₁`,
     and `G.obj ⟨j⟩ = F.obj j` (and in fact `F.map (homOfLE (0 ≤ 1))` is an isomorphism
     `X₀ ≅ X₁` with inverse `F.map (homOfLE (1 ≤ 2))` and equals `F.map (homOfLE (2 ≤ 3))`).
   - (Failure of gauntness / `0`-connective map on cores.) For the object-level pushout of
     `Fin 4 ← Fin 2 ⊕ Fin 2 → Bool` (sending `inl 0 ↦ 0, inl 1 ↦ 2, inr 0 ↦ 1, inr 1 ↦ 3`
     and `inl _ ↦ false, inr _ ↦ true`), the induced map from the set-level pushout
     `Quot (fun a b => ∃ x, f x = a ∧ g x = b)` to `PUnit` is surjective (`0`-connective),
     and the pushout is in bijection with `Bool` (so has cardinality `2 ≠ 1 = |PUnit|`,
     hence is not a bijection / not a gaunt colimit diagram).

Not stated:
- Higher `∞`-categories `Cat_n`, `bTheta_n`, Segal sheaves, univalent completion, the main
  theorem `main.result.1`, the higher `sE(c_i)` example, and Conjecture `main.result.2`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1801_08973

open CategoryTheory

def embLeft (i p : ℕ) (hi : i < p) : Fin (i + 1) ⥤ Fin (p + 1) :=
  (show Monotone (fun a : Fin (i + 1) => (⟨a.1, by omega⟩ : Fin (p + 1))) from
    fun _ _ h => h).functor

def embRight (i p : ℕ) (hi : i < p) : Fin (p - i + 1) ⥤ Fin (p + 1) :=
  (show Monotone (fun b : Fin (p - i + 1) => (⟨i + b.1, by omega⟩ : Fin (p + 1))) from
    fun _ _ h => Nat.add_le_add_left h i).functor

structure WalkingIso : Type where
  val : Bool

instance : Category.{0} WalkingIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def fin4ToIso : Fin 4 ⥤ WalkingIso where
  obj j := ⟨j.1 % 2 == 1⟩
  map _ := PUnit.unit

def legLeft : Fin 2 ⊕ Fin 2 → Fin 4
  | Sum.inl ⟨0, _⟩ => 0
  | Sum.inl ⟨1, _⟩ => 2
  | Sum.inr ⟨0, _⟩ => 1
  | Sum.inr ⟨1, _⟩ => 3

def legRight : Fin 2 ⊕ Fin 2 → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

inductive PushoutRel : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool → Prop
  | glue (x : Fin 2 ⊕ Fin 2) : PushoutRel (Sum.inl (legLeft x)) (Sum.inr (legRight x))

def MainClaim : Prop :=
  (∀ (i p : ℕ) (h0 : 0 < i) (hi : i < p),
    (∀ (n : ℕ) (a b : Fin n), Nonempty (a ≅ b) → a = b) ∧
    (∀ (D : Type) [Category.{0} D]
      (F₁ : Fin (i + 1) ⥤ D) (F₂ : Fin (p - i + 1) ⥤ D),
      F₁.obj ⟨i, Nat.lt_succ_self i⟩ = F₂.obj ⟨0, Nat.zero_lt_succ _⟩ →
      ∃! F : Fin (p + 1) ⥤ D,
        (embLeft i p hi ⋙ F = F₁) ∧ (embRight i p hi ⋙ F = F₂)) ∧
    (∀ (Z : Type) (g₁ : Fin (i + 1) → Z) (g₂ : Fin (p - i + 1) → Z),
      g₁ ⟨i, Nat.lt_succ_self i⟩ = g₂ ⟨0, Nat.zero_lt_succ _⟩ →
      ∃! g : Fin (p + 1) → Z,
        (∀ a : Fin (i + 1), g ⟨a.1, by omega⟩ = g₁ a) ∧
        (∀ b : Fin (p - i + 1), g ⟨i + b.1, by omega⟩ = g₂ b))) ∧
  (Nonempty (WalkingIso ≌ Discrete PUnit.{1}) ∧
   (∀ (D : Type) [Category.{0} D] (F : Fin 4 ⥤ D) (X₀ X₁ : D)
      (h0 : F.obj 0 = X₀) (h2 : F.obj 2 = X₀) (h1 : F.obj 1 = X₁) (h3 : F.obj 3 = X₁),
      F.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) = eqToHom (h0.trans h2.symm) →
      F.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) = eqToHom (h1.trans h3.symm) →
      ∃ (iso : X₀ ≅ X₁),
        iso.hom = eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) ≫ eqToHom h1 ∧
        iso.inv = eqToHom h1.symm ≫ F.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫ eqToHom h2 ∧
        iso.hom = eqToHom h2.symm ≫ F.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) ≫ eqToHom h3 ∧
        ∃! G : WalkingIso ⥤ D,
          (fin4ToIso ⋙ G = F) ∧ G.obj ⟨false⟩ = X₀ ∧ G.obj ⟨true⟩ = X₁) ∧
   (Function.Surjective (fun _ : Quot PushoutRel => PUnit.unit.{1}) ∧
    Nonempty (Quot PushoutRel ≃ Bool)))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1801_08973
