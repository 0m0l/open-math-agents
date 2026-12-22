import Mathlib

/-!
# Tensoring with a stable t-structure is not injective

Source: https://mathoverflow.net/questions/231781 (t-structures on the tensor product of stable
∞-categories, II), the third comment under the question (the reply that thanks for the Bousfield
localization example): tensoring with a stable t-structure `s` fails to be injective, since `(t[1]) ⊗ s = t ⊗ (s[1]) = t ⊗ s`, and any
non-stable t-structure forms an ascending or descending chain of its suspensions.

Credit: @yhay81

Conventions. The comment uses only formal properties of the tensor operation of t-structures,
so the claim is stated abstractly:

* `T` stands for the t-structures on `𝒞`, `U` for those on the second factor and `V` for those
  on the tensor product; the shifts `t ↦ t[1]` are bijections `shT : T ≃ T`, `shU : U ≃ U`;
* `tensor t s` is `t ⊗ s`, and the only property used is the one in the comment,
  `(t[1]) ⊗ s = t ⊗ (s[1])`;
* `s` is stable when `s[1] = s`.

Part 1: if `s` is stable and some `t` is not (`t[1] ≠ t`), then `t ↦ t ⊗ s` is not injective.

Part 2 (the chain remark): t-structures are ordered by inclusion of aisles and the shift is an
order automorphism. If `t < t[1]` in a partial order with shift an order automorphism `sh`,
then `n ↦ t[n] = sh^n t` is strictly increasing on `ℤ`.

Not stated: the question's own questions Q1 and following (which t-structures exist on spectra,
twisting endomorphisms), and the definition of the tensor product of t-structures itself.
-/

namespace OMA.S_mo_231781

theorem main :
    (∀ (T U V : Type) (shT : T ≃ T) (shU : U ≃ U) (tensor : T → U → V),
      (∀ t s, tensor (shT t) s = tensor t (shU s)) →
      ∀ s, shU s = s → (∃ t, shT t ≠ t) → ¬ Function.Injective (fun t => tensor t s)) ∧
    (∀ (T : Type) [PartialOrder T] (sh : T ≃o T) (t : T),
      t < sh t → StrictMono (fun n : ℤ => (sh ^ n) t)) := by
  sorry

end OMA.S_mo_231781
