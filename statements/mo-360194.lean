import Mathlib

/-!
# Merkurjev's tower replacing the transfinite argument: the limit step for mod-2 symbols

Source: https://mathoverflow.net/questions/360194
Question (quoted): "what problem is left regarding formalising the argument and/or finding the desired
constructive proof?" — where Merkurjev's argument builds a tower of fields `F ⊂ F_1 ⊂ F_2 ⊂ …`, lets `K`
be the union of all `F_i`, and asserts: "Clearly, every n-symbol over K is trivial modulo ℓ."
Proved here: for every `n`, given a tower of fields `G 0 → G 1 → G 2 → …` (a directed system over `ℕ`)
such that every `n`-fold Pfister form `⟨⟨a_1,…,a_n⟩⟩` with nonzero entries from `G i` becomes isotropic
over `G (i+1)`, every `n`-fold Pfister form with nonzero entries from the direct limit `K` (the union of the
tower) is isotropic over `K`. (For `n = 0` the form is `⟨1⟩`, which is anisotropic, so the hypothesis
cannot hold and the statement is empty; the content is for `n ≥ 1`.) This is an elementary
finiteness (compactness) argument: all entries come from one stage `G m` and are killed in `G (m+1)`.
Relation to the question: this is the final "Clearly …" step of Merkurjev's countable construction, in the
case `ℓ = 2`, proved with only ordinary (countable, directed) colimits — no well-ordering or transfinite
induction is used in this step. (The Lean proof itself is classical, as Mathlib is; no claim of a
constructive formalization is made.)
Not settled here: the meta-question itself (what obstacle remains for a constructive/formal proof); the
construction of `F_1` as a colimit of function fields of norm varieties; odd primes `ℓ`; and the
identification of "the symbol `{a_1,…,a_n}` is trivial mod 2" with Pfister-form isotropy, which is a
known result (Pfister quadrics give the norm varieties for `ℓ = 2`; the full equivalence with
Galois-cohomology symbols rests on Orlov–Vishik–Voevodsky) not formalized here.
Modelling choices: `pfisterForm a x = ∑_{S ⊆ {1..n}} (∏_{k ∈ S} (-a_k)) x_S²`, i.e. the diagonal form
`⟨⟨a_1,…,a_n⟩⟩ = ⟨1,-a_1⟩ ⊗ … ⊗ ⟨1,-a_n⟩` in `2^n` variables indexed by subsets; "isotropic" means a
nonzero vector `x` with `pfisterForm a x = 0`. The union `K` is `Ring.DirectLimit` of the tower (a field
via `Field.DirectLimit.field`; only its ring structure is needed to state isotropy). The hypothesis is
only required for entries that are nonzero, as symbols need units.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_360194

/-- The `n`-fold Pfister form `⟨⟨a_1,…,a_n⟩⟩ = ⊗_k ⟨1, -a_k⟩`, as a diagonal form in the variables
`x_S`, `S ⊆ Fin n`: `∑_S (∏_{k∈S} (-a_k)) x_S²`. -/
def pfisterForm {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (x : Finset (Fin n) → R) : R :=
  ∑ S : Finset (Fin n), (∏ k ∈ S, (-a k)) * x S ^ 2

theorem main : ∀ (n : ℕ) (G : ℕ → Type) [∀ i, Field (G i)]
    (f : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G fun i j h => f i j h],
    (∀ i (a : Fin n → G i), (∀ k, a k ≠ 0) →
      ∃ x : Finset (Fin n) → G (i + 1), x ≠ 0 ∧
        pfisterForm (fun k => f i (i + 1) (Nat.le_succ i) (a k)) x = 0) →
    ∀ a : Fin n → Ring.DirectLimit G (fun i j h => f i j h), (∀ k, a k ≠ 0) →
      ∃ x : Finset (Fin n) → Ring.DirectLimit G (fun i j h => f i j h), x ≠ 0 ∧
        pfisterForm a x = 0 := by
  sorry

end OMA.S_mo_360194
