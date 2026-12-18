import Mathlib

/-! # Thurston's and Morgan-Shalen's compactifications of Teichmuller space
https://mathoverflow.net/questions/297274

Net criterion at infinity for equivalence of the compactifications. `L` is the
length spectrum along the net, `T` the trace spectrum. Escape is expressed
using properness of the length sum of a finite filling family `F`. Convergence
to a ray is coordinatewise convergence after positive rescaling to a nonzero
representative; a factor of two does not change the trace ray. The interiors
already carry the same Teichmuller topology via the two embeddings. -/
namespace OMA.S_mo_297274
open Filter Topology Real

theorem main : ∀ {A I : Type*} (p : Filter A) (L T : A → I → ℝ) (F : Finset I),
    (∀ s i, 0 ≤ L s i) →
    (∀ s i, |T s i| = 2 * cosh (L s i / 2)) →
    Tendsto (fun s => ∑ i ∈ F, L s i) p atTop →
    ∀ (r : A → ℝ), (∀ s, 0 < r s) → ∀ (v : I → ℝ), v ≠ 0 →
    ((∀ i, Tendsto (fun s => L s i / r s) p (𝓝 (v i))) ↔
    (∀ i, Tendsto (fun s => 2 * log (|T s i| + 2) / r s) p (𝓝 (v i)))) := by sorry
end OMA.S_mo_297274
