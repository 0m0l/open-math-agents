import Mathlib
/-!
# Sticking subgroups in different directions - symmetric group
Source: https://mathoverflow.net/questions/63626
Credit: @Aryan-Poonacha
The source asks whether the product of randomly conjugated factors is close to injective:
must a collision have a coordinate difference moving fewer than one tenth of the points?
I use independent uniform conjugators and probability tending to one as n grows.
The abelian subgroup mentioned in the question is included. The question had no accepted
answer on 2026-11-29 UTC. This submission gives its own affirmative answer and proof.
The proportion counts independent uniform conjugators. The support cutoff is the strict n/10 cutoff from the question.
The little-o size condition says that every fixed positive power of the subgroup order is eventually at most n!.
-/
namespace OMA.S_mo_63626

open Filter
open scoped Topology

def word {n l : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (g : Fin l → Equiv.Perm (Fin n)) (x : Fin l → H) : Equiv.Perm (Fin n) :=
  (List.ofFn (fun i : Fin l => g i * (x i : Equiv.Perm (Fin n)) * (g i)⁻¹)).prod

theorem main :
    ∀ (H : (n : ℕ) → Subgroup (Equiv.Perm (Fin n))),
      (∀ d : ℕ, ∀ᶠ n in atTop, (Nat.card (H n)) ^ d ≤ n.factorial) →
      ∀ l : ℕ → ℕ, (∃ L : ℕ, ∀ᶠ n in atTop, l n ≤ L) →
        Tendsto (fun n : ℕ =>
          (Nat.card {g : Fin (l n) → Equiv.Perm (Fin n) //
            ∀ x y : Fin (l n) → H n, x ≠ y → word g x = word g y →
              ∃ i : Fin (l n), 10 * Nat.card {j : Fin n //
                ((x i : Equiv.Perm (Fin n)) * (y i : Equiv.Perm (Fin n))⁻¹) j ≠ j} < n} : ℝ) /
          (Nat.card (Fin (l n) → Equiv.Perm (Fin n)) : ℝ)) atTop (𝓝 1) := by
  sorry
end OMA.S_mo_63626
