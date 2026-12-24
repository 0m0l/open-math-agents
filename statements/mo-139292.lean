import Mathlib

/-!
# Deligne's degeneration via hard Lefschetz: a Lefschetz operator kills every differential of a page

Source: https://mathoverflow.net/questions/139292
Question (quoted): "Just what is this "simple reflection on 'weights' of cohomology groups" that he's referring
to?? The proof in Deligne's paper doesn't use weights at all, but the relative version of the hard Lefschetz
theorem."
Proved here: Let `E p q` (`p q : ℤ`) be submodules of a vector space `M` (the terms `E_r^{p,q}` of one page of
the Leray spectral sequence, `q` the fibre degree), zero for `q < 0`. Let `L` (cup product with a relatively
ample class) map `E p q` into `E p (q+2)`, and let `d` map `E p q` into `E (p+r) (q+1-r)` for some `r ≥ 2`
(the page's differential), with `d ∘ L = L ∘ d`. Assume hard Lefschetz about the middle degree `n`:
for every `p` and `i : ℕ`, `L^i` is injective on `E p (n-i)` and maps it onto `E p (n+i)`.
Then `d` vanishes on every `E p q`.
Relation to the question: this is the linear-algebra core of Deligne's 1968 criterion ("Théorème de Lefschetz
et critères de dégénérescence de suites spectrales"), i.e. the hard-Lefschetz proof the asker contrasts with
the weight heuristic; the symmetry `q ↦ 2n - q` it uses is the symmetry of the weights `q` of `R^q f_*`.
It is the one-page step of the degeneration argument.
Not settled here: the historical question of what Grothendieck's "reflection on weights" was; the passage from
one page to all pages (the hypotheses are inherited by `E_{r+1} = E_r` once `d_r = 0`, not formalized), the
geometric input (relative hard Lefschetz) and the splitting of `Rf_*ℚ`.
Modelling choices: the bigraded page is modelled as a family of submodules of one vector space `M`, so that
`L`, `L^i` and `d` are single linear maps on `M` and bidegrees are recorded by membership; no direct-sum
hypothesis is needed for the conclusion as stated (vanishing on each `E p q`).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_139292

theorem main : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (E : ℤ → ℤ → Submodule K M) (L d : M →ₗ[K] M) (n r : ℕ), 2 ≤ r →
    (∀ p q, q < 0 → E p q = ⊥) →
    (∀ p q, ∀ x ∈ E p q, L x ∈ E p (q + 2)) →
    (∀ p q, ∀ x ∈ E p q, d x ∈ E (p + r) (q + 1 - r)) →
    d ∘ₗ L = L ∘ₗ d →
    (∀ p (i : ℕ), ∀ x ∈ E p (n - i), (L ^ i) x = 0 → x = 0) →
    (∀ p (i : ℕ), ∀ y ∈ E p (n + i), ∃ x ∈ E p (n - i), (L ^ i) x = y) →
    ∀ p q, ∀ x ∈ E p q, d x = 0 := by
  sorry

end OMA.S_mo_139292
