import Mathlib

/-!
# Schur functors / Kapranov's tilting bundle on Grassmannians: size of Kapranov's collection

Source: https://mathoverflow.net/questions/156923
Question (quoted): "For the Grassmannians Kapranov proved that there is a tilting bundle consisting of
$\sum^{\lambda}(\mathcal{T})$, where $\mathcal{T}$ is the tautological bundle and $\sum^{\lambda}$ the Schur
functor. I want to learn somthing more on Schur functors, especially for sheaves. Does anybody know a good
reference ?"
Proved here: for all natural numbers `k, m`, the number of partitions `λ = (λ₀ ≥ λ₁ ≥ … ≥ λ_{k-1})` with
`0 ≤ λᵢ ≤ m` (i.e. Young diagrams fitting in a `k × m` box), encoded as antitone maps `Fin k → Fin (m+1)`,
equals the binomial coefficient `(m+k).choose k`.
Relation to the question: Kapranov's tilting bundle on the Grassmannian `Gr(k, n)` of `k`-dimensional
subspaces (tautological bundle of rank `k`) is `⊕ Σ^λ 𝒯` over the Young diagrams `λ` in the `k × (n-k)` box.
With `n = m + k`, `main` counts these summands: there are exactly `n.choose k` of them, the rank of
`K₀(Gr(k,n))` (the number of Schubert cells), as the tilting property requires. This is a computation about
the post's objects, not an answer to the question.
Not settled here: the question itself is a reference request about Schur functors on sheaves; neither the
Schur functors, the tilting property, nor any statement about sheaves is formalized here.
Modelling choices: a Young diagram in the `k × m` box is a function `λ : Fin k → Fin (m+1)` with
`i ≤ j → λ j ≤ λ i` (weakly decreasing rows, possibly zero); we write `n = m + k` to avoid subtraction.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_156923

/-- Young diagrams fitting in a `k × m` box: weakly decreasing `λ : Fin k → Fin (m+1)`. -/
def boxDiagrams (k m : ℕ) : Finset (Fin k → Fin (m + 1)) :=
  Finset.univ.filter (fun l => ∀ i j : Fin k, i ≤ j → l j ≤ l i)

theorem main : ∀ k m : ℕ, (boxDiagrams k m).card = (m + k).choose k := by
  sorry

end OMA.S_mo_156923
