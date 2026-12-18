import Mathlib
/-! # Confusion with proof of Pieri's Formula
https://mathoverflow.net/questions/234294

The complementary partition, horizontal strip, and corrected coordinate
intervals for the opposite flag intersections (rows indexed from zero).
-/
namespace OMA.S_mo_234294
open Finset
 theorem main : ∀ (m n k : ℕ) (l μ : Fin m → ℕ), Antitone l → Antitone μ →
    (∀ i, l i ≤ n) → (∀ i, μ i ≤ n) → (1 ≤ k ∧ k ≤ n) →
    (∑ i, l i) + (∑ i, μ i) + k = m*n →
    let u := fun i : Fin m => n - μ i.rev
    let C := fun i : Fin m => Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i)
    let chain := (∀ i, μ i.rev + l i ≤ n) ∧
      (∀ i j : Fin m, j.val = i.val + 1 → n ≤ l i + μ j.rev)
    (chain ↔ ((∀ i, l i ≤ u i) ∧
       (∀ i j : Fin m, i < j → ∀ c, l i < c → c ≤ u i → l j < c → c ≤ u j → False) ∧
       (∑ i, (u i - l i)) = k)) ∧
    (chain ↔ ((∀ i, (C i).Nonempty) ∧ (∀ i j : Fin m, i < j → Disjoint (C i) (C j)))) := by sorry
end OMA.S_mo_234294
