import Mathlib

/-!
# Average Ranks, `2`-Selmer Upper Bounds, Kummer Injection, and Modular `A_f` Rank Divisibility

Source: https://mathoverflow.net/questions/120916 (question body on the
`50%-50%` minimalist conjecture and Bhargava-Shankar's average `2`-Selmer
bound; comment `[3]` observing that for modular abelian varieties `A_f` of
dimension `d`, `A_f(ℚ)` is a module over an order in a degree-`d` number field).

This statement formalizes four exact algebraic/statistical pillars directly
from the question and comment `[3]`:

1. **Exact inequality `2 * r ≤ 2 ^ r` and its equality locus `{1, 2}`:**
   for all `r : ℕ`, `2 * r ≤ 2 ^ r`, with equality iff `r = 1 ∨ r = 2`.
2. **Bhargava-Shankar linear-average transfer (`avg #Sel_2 ≤ B → avg r ≤ B / 2`):**
   for any finite family of `n ≥ 1` curves with `2 ^ (r i) ≤ s i`, if the average
   `2`-Selmer size is `≤ B`, then the average rank is `≤ B / 2` (in particular,
   `B = 3` implies average rank `≤ 3 / 2`!).
3. **Kummer injection lower bound on `|E / 2 E|` for `E ≅ ℤ^r ⊕ T`:**
   for any `r : ℕ` and any abelian group `T`, the map
   `x : Fin r → ZMod 2 ↦ [(fun i ↦ (x i).val, 0)]` into
   `((Fin r → ℤ) × T) ⧸ (AddMonoidHom.range (nsmulAddMonoidHom 2))` is
   **injective** — hence any finite `2`-Selmer group `S` receiving an injection
   from `E / 2 E` satisfies **`2 ^ r ≤ Fintype.card S`**!
4. **Hecke-order rank divisibility for modular abelian varieties `A_f` (comment `[3]`):**
   for any finite-degree number field `K / ℚ` of degree `d = Module.finrank ℚ K`
   and any finite-dimensional `K`-vector space `V` (modeling `A_f(ℚ) ⊗ ℚ`),
   `Module.finrank ℚ V = d * Module.finrank K V`, so **`d ∣ Module.finrank ℚ V`**
   (and `avg = 1/2` for the `50%-50%` minimalist distribution).

What is not formalized: Bhargava-Shankar's geometry-of-numbers `2`-Selmer
count or Bhargava-Gross / Poonen-Stoll theorems on odd hyperelliptic curves.

Credit: @yhay81
-/

namespace OMA.S_mo_120916

theorem main :
    (∀ r : ℕ, 2 * r ≤ 2 ^ r ∧ (2 * r = 2 ^ r ↔ r = 1 ∨ r = 2)) ∧
    (∀ (n : ℕ) (r s : Fin n → ℕ) (B : ℝ),
      0 < n → (∀ i : Fin n, 2 ^ r i ≤ s i) →
      (∑ i : Fin n, (s i : ℝ)) / (n : ℝ) ≤ B →
      (∑ i : Fin n, (r i : ℝ)) / (n : ℝ) ≤ B / 2) ∧
    (∀ (r : ℕ) (T : Type) [AddCommGroup T] (S : Type) [Fintype S],
      (∃ ι : ((Fin r → ℤ) × T) ⧸ (nsmulAddMonoidHom (α := (Fin r → ℤ) × T) 2).range → S,
        Function.Injective ι) →
      2 ^ r ≤ Fintype.card S) ∧
    ((∀ (K V : Type) [Field K] [CharZero K] [Module.Finite ℚ K]
        [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V] [Module.Finite K V],
        Module.finrank ℚ K ∣ Module.finrank ℚ V) ∧
      ((1 / 2 : ℚ) + 1 / 2 = 1 ∧ 0 * (1 / 2 : ℚ) + 1 * (1 / 2 : ℚ) = 1 / 2)) := by
  sorry

end OMA.S_mo_120916
