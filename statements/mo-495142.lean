import Mathlib

/-!
# Dimensionality of the rational numbers locale

Source: https://mathoverflow.net/questions/495142

In the category of topological spaces, `ℚ^n` is homeomorphic to `ℚ` for every positive integer `n`.
In contrast, in the category of locales (`Locale`), the `n`-fold categorical product `ℚ^n` of the
rational numbers locale `topToLocale.obj (TopCat.of ℚ)` distinguishes the dimension `n`:

1. For every `n : ℕ`, the `n`-fold categorical product `ℚ^n` exists in `Locale`.
2. Two categorical powers `ℚ^m` and `ℚ^n` are isomorphic in `Locale` if and only if `m = n`.
3. (Localic invariance of domain) If nonempty open sublocales `u ≠ ⊥` of `ℚ^m` and `v ≠ ⊥` of
   `ℚ^n` are isomorphic in `Locale`, then `m = n`.
-/

namespace OMA.S_mo_495142

open CategoryTheory CategoryTheory.Limits Order

/-- The locale of rational numbers `ℚ` with its standard topology. -/
def ratLocale : Locale.{0} :=
  topToLocale.obj (TopCat.of ℚ)

/-- `IsRatPower n P` asserts that `P` is an `n`-fold categorical product of `ratLocale` in
`Locale.{0}`. -/
def IsRatPower (n : ℕ) (P : Locale.{0}) : Prop :=
  ∃ π : Fin n → (P ⟶ ratLocale),
    Nonempty (IsLimit (Fan.mk (f := fun _ : Fin n => ratLocale) P π))

/-- The open sublocale `o(u)` associated to an element `u` of a frame `X`, consisting of all
elements `x : X` fixed by `u ⇨ ·`. -/
def openSublocale {X : Type*} [Order.Frame X] (u : X) : Sublocale X where
  carrier := {x : X | u ⇨ x = x}
  sInf_mem' s hs := by
    refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
    refine le_sInf fun x hx => ?_
    calc
      u ⇨ sInf s ≤ u ⇨ x := himp_le_himp_left (sInf_le hx)
      _ = x := hs hx
  himp_mem' a b hb := by
    refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
    rw [le_himp_iff]
    calc
      (u ⇨ (a ⇨ b)) ⊓ a ≤ u ⇨ b := by
        rw [le_himp_iff, inf_right_comm]
        exact le_trans (inf_le_inf_right a (le_himp_iff.mp le_rfl)) (le_himp_iff.mp le_rfl)
      _ = b := hb

theorem main :
    (∀ n : ℕ, ∃ P : Locale.{0}, IsRatPower n P) ∧
    (∀ m n : ℕ, ∀ P Q : Locale.{0},
      IsRatPower m P → IsRatPower n Q →
      (Nonempty (P ≅ Q) ↔ m = n)) ∧
    (∀ m n : ℕ, ∀ P Q : Locale.{0},
      IsRatPower m P → IsRatPower n Q →
      ∀ (u : P) (v : Q), u ≠ ⊥ → v ≠ ⊥ →
      Nonempty (Locale.of (openSublocale u) ≅ Locale.of (openSublocale v)) → m = n) := by
  sorry

end OMA.S_mo_495142
