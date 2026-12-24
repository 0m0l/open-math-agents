import OMAReductions.R_arxiv_2504_16678_R1
import Mathlib

/-!
# Higher-dimensional case of Conjecture 1.8 (Wannerer, arXiv:2504.16678)

Credit: @bigdegenenergy

The step asks, for `3 ≤ n`, for hard Lefschetz and for the Hodge-Riemann relations in every
degree `k ≤ n / 2`. This file removes the hard Lefschetz half completely, removes degree `k = 0`
up to one positivity statement, and removes the easy half of the equality case.

* `H1` (positivity): the Euler evaluation of a product of `n` cone representatives is positive.
* `H2` (ideal property): a class that vanishes also vanishes after one more degree-one factor,
  and a class `x` with `x * tail = 0` has Hodge value zero. This is formal: it uses Fubini,
  polynomiality of the relative translation volume, and homogeneity.
* `H3`: the definite Hodge-Riemann inequality in degree one.
* `H4`: the definite Hodge-Riemann inequality in degrees `2 ≤ k ≤ n / 2` (so `4 ≤ n`).

Hard Lefschetz for `C 0, ..., C (n-2k-1)` follows from Hodge-Riemann with any `C₀` in the cone:
if `x * C = 0`, then `x * C₀ * C = 0`, so `x` is primitive, and its Hodge value is zero.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1

open OMA.S_arxiv_2504_16678

/-- Positivity of the top product of `n` cone representatives. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ (C : Fin n → Polytope n), (∀ i, coneRepresentative E (C i)) →
      0 < scalarProduct (generatorFactors (List.ofFn C))

/-- Vanishing is stable under multiplication by a degree-one generator, and a class killed by
`tail` pairs to zero with its own reflection after multiplication by `tail`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (k : ℕ) (x : Combination n k) (tail : List (Polytope n)),
    vanishesAfter x tail →
      (∀ P : Polytope n, vanishesAfter x (P :: tail)) ∧
      (2 * k + tail.length = n → hodgeValue x tail = 0)

/-- Hodge-Riemann relations in degree one. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * 1) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    ∀ x : Combination n 1, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 → vanishesAfter x [])

/-- Hodge-Riemann relations in degrees `2 ≤ k ≤ n / 2`. -/
def H4 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → 2 * k ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    ∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 → vanishesAfter x [])

lemma sum_mul_const {ι : Type*} (l : List ι) (c : ι → ℝ) (r : ℝ) :
    (l.map (fun a => c a * r)).sum = (l.map c).sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Vanishing of a class passes to every further product. -/
lemma vanish_all (h2 : H2) {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (x : Combination n k)
    (h : vanishesAfter x []) : ∀ tail : List (Polytope n), vanishesAfter x tail
  | [] => h
  | P :: tail => (h2 n hn k x tail (vanish_all h2 hn x h tail)).1 P

/-- In degree zero the Hodge value is a square times the top product. -/
lemma hodge_zero {n : ℕ} (x : Combination n 0) (tail : List (Polytope n)) :
    hodgeValue x tail = (x.map (fun a => a.1)).sum * (x.map (fun a => a.1)).sum *
      scalarProduct (generatorFactors tail) := by
  unfold hodgeValue
  have h : ∀ a b : ℝ × (Fin 0 → Polytope n), (-1 : ℝ) ^ 0 * a.1 * b.1 *
      scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail))
      = b.1 * (a.1 * scalarProduct (generatorFactors tail)) := fun a b => by
    have : scalarProduct (reflectedFactors (List.ofFn a.2) ++
        generatorFactors (List.ofFn b.2 ++ tail)) = scalarProduct (generatorFactors tail) := by
      simp [reflectedFactors]
    rw [this]; ring
  simp only [h, sum_mul_const]
  have h' : ∀ a : ℝ × (Fin 0 → Polytope n), (x.map (fun a => a.1)).sum *
      (a.1 * scalarProduct (generatorFactors tail)) =
      a.1 * ((x.map (fun a => a.1)).sum * scalarProduct (generatorFactors tail)) :=
    fun a => by ring
  simp only [h', sum_mul_const]
  ring

/-- In degree zero a combination with coefficient sum zero is the zero class. -/
lemma vanish_zero {n : ℕ} (x : Combination n 0) (h : (x.map (fun a => a.1)).sum = 0) :
    vanishesAfter x [] := by
  unfold vanishesAfter
  rw [if_pos (by simp)]
  intro Q
  have h' : ∀ a : ℝ × (Fin 0 → Polytope n), a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ []) ++ [(0 + ([] : List (Polytope n)).length, Q.val)])
      = a.1 * scalarProduct (n := n) [(0, Q.val)] := fun a => by simp [generatorFactors]
  simp only [h', sum_mul_const, h, zero_mul]

/-- Definite Hodge-Riemann relations in all degrees. -/
lemma hodge_all (h1 : H1) (h3 : H3) (h4 : H4) (n : ℕ) (hn : 3 ≤ n) (E : Lines n)
    (hE : spanningLines E) (k : ℕ) (hk : k ≤ n / 2) (C₀ : Polytope n)
    (hC₀ : coneRepresentative E C₀) (C : Fin (n - 2 * k) → Polytope n)
    (hC : ∀ i, coneRepresentative E (C i)) (x : Combination n k) (hx : allowedCombination E x)
    (hv : vanishesAfter x (C₀ :: List.ofFn C)) :
    0 ≤ hodgeValue x (List.ofFn C) ∧
      (hodgeValue x (List.ofFn C) = 0 → vanishesAfter x []) := by
  obtain rfl | rfl | hk2 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · have hpos : 0 < scalarProduct (generatorFactors (List.ofFn C)) := h1 n hn E hE C hC
    rw [hodge_zero]
    refine ⟨mul_nonneg (mul_self_nonneg _) hpos.le, fun h => vanish_zero x ?_⟩
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpos.ne')
  · exact h3 n hn E hE C₀ hC₀ C hC x hx hv
  · exact h4 n k hk2 (by omega) E hE C₀ hC₀ C hC x hx hv

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_16678_R1.H3 := by
  intro h1 h2 h3 h4 n hn E hE k hk C₀ hC₀ C hC
  have hlen : 2 * k + (List.ofFn C).length = n := by rw [List.length_ofFn]; omega
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_⟩
  · obtain ⟨hv0, hz⟩ := h2 n hn k x _ hv
    exact (hodge_all h1 h3 h4 n hn E hE k hk C₀ hC₀ C hC x hx (hv0 C₀)).2 (hz hlen)
  · obtain ⟨hp, hq⟩ := hodge_all h1 h3 h4 n hn E hE k hk C₀ hC₀ C hC x hx hv
    exact ⟨hp, hq, fun h => (h2 n hn k x _ (vanish_all h2 hn x h _)).2 hlen⟩

end OMA.R_arxiv_2504_16678_R1_H3_R1
