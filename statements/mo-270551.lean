import Mathlib

/-! # q-characters of quantum affine algebras
https://mathoverflow.net/questions/270551

Coefficient form of the deduction from general q-character theory: `c a` is the
Laurent polynomial character of L(a), and `factors` records the highest l-weights
in a composition series of the tensor product, including repetitions. Exponent
vectors add under multiplication. The character identity is multiplicativity on
tensor products and additivity on composition series.
-/
namespace OMA.S_mo_270551
abbrev Mon (V : Type*) := V →₀ ℤ
def Dominant {V : Type*} (a : Mon V) : Prop := ∀ v, 0 ≤ a v
theorem main : ∀ {V : Type*} (x y : Mon V) (c : Mon V → AddMonoidAlgebra ℕ (Mon V))
    (factors : List (Mon V)), Dominant x → Dominant y →
    (∀ a, Dominant a → (c a).coeff a = 1) →
    (∀ a ∈ factors, Dominant a) →
    (∀ b, (c x * c y).coeff b = (factors.map (fun a => (c a).coeff b)).sum) →
    ∀ i, Dominant i → 0 < (c x * c y).coeff i →
    ((∀ j, Dominant j → 0 < (c x * c y).coeff j → j ≠ i → (c j).coeff i = 0) → i ∈ factors) ∧
    (∀ j, Dominant j → j ≠ i → i ∈ factors → 0 < (c x * c y).coeff j →
      (c x * c y).coeff j = (c i).coeff j → j ∉ factors) := by sorry
end OMA.S_mo_270551
