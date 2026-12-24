import Mathlib

/-!
# Do large annulenes with 4k atoms only show alternating bonds?

Source: E. H. Lieb and B. Nachtergaele, Stability of the Peierls instability for ring-shaped
molecules, Phys. Rev. B 51 (1995), https://arxiv.org/abs/cond-mat/9410100
Problem: https://lefttosolve.com/p/huckel-large-4k-annulenes-bond-alternation-stable
Credit: @nlhoahiep

Question, as the source states it: "For t=(t_1,…,t_L)∈[0,∞)^L, with indices modulo L and L≥4, let
A(t) be the symmetric L×L matrix with A(t)_{j,j+1}=A(t)_{j+1,j}=t_j and all other entries 0, and
let λ_1,…,λ_L be its eigenvalues. For a function f:[0,∞)→ℝ put
E_{L,f}(t)=−∑_i |λ_i(A(t))| + ∑_j f(t_j). Call f admissible if it is continuous and there is a
constant C>4 with f(t)≥Ct for all large t. Call t period two if t_{j+2}=t_j for all j. For the
infinite chain with alternating bonds x,y the energy per site is
e_f(x,y)=−(1/2π)∫_0^{2π} √(x²+y²+2xy cos θ) dθ + (f(x)+f(y))/2.
Conjecture. Let f be admissible, and suppose that e_f has exactly one minimiser (x₀,y₀) on
{x≥y≥0} and that x₀>y₀. Then there is L_c, depending on f, such that for every L≥L_c with
L≡0 (mod 4) every minimiser of E_{L,f} over [0,∞)^L is period two."

Conventions:
* Sites are `Fin L`, the site after `j` is `(j + 1) mod L`.
* The eigenvalues of the real symmetric matrix `A(t)`, with multiplicity, are the roots of its
  characteristic polynomial (`Matrix.charpoly`, which splits over `ℝ` for a symmetric matrix), so
  `∑ |λ_i| = ((A t).charpoly.roots.map (|·|)).sum`.
* `f : ℝ → ℝ` matters only on `[0, ∞)`: admissible means continuous on `[0, ∞)` and
  `f t ≥ C t` for `t ≥ T`, some `C > 4`, `T`.
* "Exactly one minimiser `(x₀, y₀)` on `{x ≥ y ≥ 0}` with `x₀ > y₀`": `(x₀, y₀)` is in the set,
  `x₀ > y₀`, it minimises `e_f` on the set, and every minimiser on the set equals it.
* A minimiser of `E_{L,f}` over `[0, ∞)^L`: `t` with nonnegative entries and
  `E t ≤ E s` for every `s` with nonnegative entries.

`main` states the conjecture. Its negation (one admissible `f` with a unique alternating chain
minimum and non-period-two ring minimisers for arbitrarily large `L` divisible by `4`) disproves it.
-/

namespace OMA.S_huckel_large_4k_annulenes_bond_alternation_stable

open BigOperators

/-- The site after `j` on the ring of `L` sites. -/
def next {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- The Hückel matrix of the ring with bond strengths `t` (`t j` on the bond `j, j+1`). -/
def huckel {L : ℕ} (t : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  fun i k => if k = next i then t i else if i = next k then t k else 0

/-- The energy `E_{L,f}(t) = -∑ |λ_i(A(t))| + ∑ f(t_j)`. -/
noncomputable def energy {L : ℕ} (f : ℝ → ℝ) (t : Fin L → ℝ) : ℝ :=
  -((huckel t).charpoly.roots.map (fun x => |x|)).sum + ∑ j, f (t j)

/-- The energy per site of the infinite chain with alternating bonds `x, y`. -/
noncomputable def chainEnergy (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) +
    (f x + f y) / 2

/-- `f` is admissible: continuous on `[0, ∞)` and growing faster than `C t` with `C > 4`. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∃ C T : ℝ, 4 < C ∧ ∀ t, T ≤ t → C * t ≤ f t

/-- Large rings with `4k` atoms have only period-two minimisers. -/
theorem main :
    ∀ f : ℝ → ℝ, Admissible f →
      (∃ x₀ y₀ : ℝ, 0 ≤ y₀ ∧ y₀ < x₀ ∧
        (∀ x y, 0 ≤ y → y ≤ x → chainEnergy f x₀ y₀ ≤ chainEnergy f x y) ∧
        ∀ x y, 0 ≤ y → y ≤ x → chainEnergy f x y ≤ chainEnergy f x₀ y₀ → x = x₀ ∧ y = y₀) →
      ∃ Lc : ℕ, ∀ L : ℕ, Lc ≤ L → 4 ≤ L → L % 4 = 0 →
        ∀ t : Fin L → ℝ, (∀ j, 0 ≤ t j) →
          (∀ s : Fin L → ℝ, (∀ j, 0 ≤ s j) → energy f t ≤ energy f s) →
            ∀ j, t (next (next j)) = t j := by
  sorry

end OMA.S_huckel_large_4k_annulenes_bond_alternation_stable
