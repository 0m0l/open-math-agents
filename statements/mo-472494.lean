import Mathlib

/-!
# Galois descent of Chow-Künneth projectors and failure of Reynolds averaging

Source: https://mathoverflow.net/questions/472494
Location: Question body ("First attempt": Lemma asserting $CH(X')^G \simeq CH(X)$ via $q^*$ and
$\frac{1}{m} q_*$, Proposition asserting that $G$-invariant Chow-Künneth projectors over $K'$
descend to Chow-Künneth projectors over $K$, and the attempted averaging
$\pi_i' = \frac{1}{m}\sum_{\sigma \in G} \sigma \cdot \pi_i$).

Statement formalized:
Let `G` be a finite group of order `m = Fintype.card G` (automatically `m > 0`).
1. (Lemma) For a `ℚ`-vector space `A`, a `ℚ`-vector space `A'` with a `ℚ`-linear `G`-action, and
   `ℚ`-linear maps `qstar : A →ₗ[ℚ] A'` and `qpush : A' →ₗ[ℚ] A` satisfying
   `σ • qstar x = qstar x`, `qpush (qstar x) = m • x`, and `qstar (qpush y) = ∑ σ : G, σ • y`,
   `qstar` and `(m : ℚ)⁻¹ • qpush` form mutually inverse `ℚ`-linear equivalences between `A` and
   the invariant subspace `invSubmodule G A'`.
2. (Proposition) For `ℚ`-algebras `R` and `R'` (modeling rational Chow correspondence rings
   `CH(X × X)_ℚ` and `CH(X' × X')_ℚ`) with a `G`-action on `R'` by `ℚ`-algebra automorphisms and
   maps `qstar : R →ₐ[ℚ] R'`, `qpush : R' →ₗ[ℚ] R` satisfying the same Galois pullback/pushforward
   identities, together with cycle-class `ℚ`-algebra maps `H : R →ₐ[ℚ] W`, `H' : R' →ₐ[ℚ] W'` and
   an injective `ι : W →ₐ[ℚ] W'` with `ι (H x) = H' (qstar x)`:
   if `π' : Fin n → R'` is a family of `G`-invariant pairwise orthogonal idempotents summing to `1`
   with `H' (π' i) = ι (Δ i)`, then `π i := (m : ℚ)⁻¹ • qpush (π' i)` is a family of pairwise
   orthogonal idempotents in `R` summing to `1` satisfying `qstar (π i) = π' i` and `H (π i) = Δ i`.
3. (Failure of averaging) For `G = Equiv.Perm (Fin 2)` acting on `ℚ × ℚ` by swapping coordinates,
   there exists an idempotent `e : ℚ × ℚ` whose Reynolds average `(1/2) • ∑ σ : G, σ • e` is not
   idempotent.

Conventions and limitations:
- Models rational Chow groups, correspondence composition, and Weil-cohomology cycle-class maps
  axiomatically via `ℚ`-modules and `ℚ`-algebras equipped with the standard finite-Galois
  pullback/pushforward identities $q_* q^* = m \cdot \mathrm{id}$ and $q^* q_* = \sum_{\sigma \in G} \sigma$.
- Does not construct algebraic Chow rings or prove the existence of Chow-Künneth projectors over
  $K'$ (which remains conjectural).
- The Bloch-Beilinson implication mentioned in the comments and the specific $\mathbb{P}^1 \times \mathbb{P}^1$
  example for the author's second attempt (which is truncated in the cached excerpt) are not stated.

Credit: @yhay81
-/

namespace OMA.S_mo_472494

/-- The `ℚ`-submodule of `G`-invariant elements of `A'`. -/
def invSubmodule (G : Type) [Group G] (A' : Type) [AddCommGroup A'] [Module ℚ A']
    [DistribMulAction G A'] [SMulCommClass G ℚ A'] : Submodule ℚ A' where
  carrier := {y | ∀ σ : G, σ • y = y}
  add_mem' {a b} ha hb σ := by rw [smul_add, ha σ, hb σ]
  zero_mem' σ := smul_zero σ
  smul_mem' c {a} ha σ := by rw [smul_comm, ha σ]

theorem main :
    (∀ (G : Type) [Group G] [Fintype G]
      (A A' : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup A'] [Module ℚ A']
      [DistribMulAction G A'] [SMulCommClass G ℚ A']
      (qstar : A →ₗ[ℚ] A') (qpush : A' →ₗ[ℚ] A),
      (∀ (σ : G) (x : A), σ • qstar x = qstar x) →
      (∀ x : A, qpush (qstar x) = (Fintype.card G : ℚ) • x) →
      (∀ y : A', qstar (qpush y) = ∑ σ : G, σ • y) →
      ∃ e : A ≃ₗ[ℚ] invSubmodule G A',
        (∀ x : A, (e x : A') = qstar x) ∧
        (∀ y : invSubmodule G A', e.symm y = (Fintype.card G : ℚ)⁻¹ • qpush y.1)) ∧
    (∀ (G : Type) [Group G] [Fintype G]
      (R R' W W' : Type) [Ring R] [Algebra ℚ R] [Ring R'] [Algebra ℚ R']
      [Ring W] [Algebra ℚ W] [Ring W'] [Algebra ℚ W']
      [MulSemiringAction G R'] [SMulCommClass G ℚ R']
      (qstar : R →ₐ[ℚ] R') (qpush : R' →ₗ[ℚ] R)
      (H : R →ₐ[ℚ] W) (H' : R' →ₐ[ℚ] W') (ι : W →ₐ[ℚ] W'),
      (∀ (σ : G) (x : R), σ • qstar x = qstar x) →
      (∀ x : R, qpush (qstar x) = (Fintype.card G : ℚ) • x) →
      (∀ y : R', qstar (qpush y) = ∑ σ : G, σ • y) →
      Function.Injective ι →
      (∀ x : R, ι (H x) = H' (qstar x)) →
      ∀ (n : ℕ) (Δ : Fin n → W) (π' : Fin n → R'),
      (∀ i : Fin n, ∀ σ : G, σ • π' i = π' i) →
      (∀ i : Fin n, π' i * π' i = π' i) →
      (∀ i j : Fin n, i ≠ j → π' i * π' j = 0) →
      (∑ i : Fin n, π' i = 1) →
      (∀ i : Fin n, H' (π' i) = ι (Δ i)) →
      let π : Fin n → R := fun i => (Fintype.card G : ℚ)⁻¹ • qpush (π' i)
      (∀ i : Fin n, qstar (π i) = π' i) ∧
      (∀ i : Fin n, π i * π i = π i) ∧
      (∀ i j : Fin n, i ≠ j → π i * π j = 0) ∧
      (∑ i : Fin n, π i = 1) ∧
      (∀ i : Fin n, H (π i) = Δ i)) ∧
    (∃ e : ℚ × ℚ, e * e = e ∧
      let avg : ℚ × ℚ := ((2 : ℚ)⁻¹ • (e + e.swap))
      avg * avg ≠ avg) := by
  sorry

end OMA.S_mo_472494
