import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Fundamental Group and Prime Spectrum of Adele Rings (MathOverflow 427555)

Formalization of MathOverflow 427555:
https://mathoverflow.net/questions/427555/fundamental-group-of-adeles

Let $k$ be a global field and $\mathbb{A}_k$ its adele ring (or finite adele ring
$\mathbb{A}_k^{\mathrm{fin}} = \prod'_v (k_v, \mathcal{O}_v)$).
Because $\mathbb{A}_k$ is a restricted product of local fields $k_v$ over all places $v$ of $k$,
$\operatorname{Spec}(\mathbb{A}_k)$ is highly disconnected and admits no single basepoint-free
étale fundamental group; moreover, finite étale covers of $\operatorname{Spec}(\mathbb{A}_k)$
need not have constant rank across places and therefore need not arise from $\operatorname{Spec}(\mathbb{A}_L)$
for a global Galois extension $L/k$.

We establish these results both for a general restricted product of fields
$A = \prod'_{i \in \iota} (F_i, O_i)_{\mathcal{F}}$ and explicitly for the finite adele ring
$\mathbb{A}_K^{\mathrm{fin}} = \mathrm{FiniteAdeleRing}\ R\ K$ of any Dedekind domain $R$ with
fraction field $K$:
1. **Clopen Classification & Disconnectedness**:
   The Boolean algebra of clopen subsets of $\operatorname{Spec}(A)$ is order-isomorphic to
   $\mathcal{P}(\iota)$; whenever $\iota$ is nontrivial (at least two places),
   $\operatorname{Spec}(A)$ is not connected (`¬ PreconnectedSpace (PrimeSpectrum A)`).
2. **Isolated Local-Field Components**:
   For every place $v \in \iota$, the projection $\mathrm{ev}_v : A \to F_v$ is surjective with
   maximal kernel $\mathfrak{p}_v$, quotient $A / \mathfrak{p}_v \simeq+* F_v$, and isolated clopen
   point $\{\mathfrak{p}_v\} \subseteq \operatorname{Spec}(A)$ (whose étale fundamental group is
   the local absolute Galois group $\operatorname{Gal}(F_v^{\mathrm{sep}}/F_v)$).
3. **Obstruction to Coming from a Global Galois Extension**:
   Whenever $\iota$ is nontrivial, there exists a nontrivial idempotent $e \in A$ such that the
   clopen-split finite étale $A$-algebra
   $(A / (1 - e)A) \times (A / eA) \times (A / eA)$ (rank $1$ at one place and rank $2$ at all
   other places) is not isomorphic as an $A$-module to $A^n$ for any $n \in \mathbb{N}$, and hence
   cannot be isomorphic to $\mathbb{A}_k \otimes_k L \cong \mathbb{A}_L$ for any finite Galois
   extension $L/k$.
-/

namespace OMA.S_mo_427555

open scoped RestrictedProduct

/-- The clopen-split $A$-algebra $(A / (1 - e)A) \times ((A / eA) \times (A / eA))$ associated to
an element $e \in A$; when $e$ is a nontrivial idempotent, it has local rank $1$ on $D(e)$ and
local rank $2$ on $V(e)$. -/
abbrev SplitCover {A : Type*} [CommRing A] (e : A) : Type _ :=
  (A ⧸ Ideal.span ({1 - e} : Set A)) ×
    ((A ⧸ Ideal.span ({e} : Set A)) × (A ⧸ Ideal.span ({e} : Set A)))

/-- Main theorem for MathOverflow 427555:
1. For any restricted product $A = \prod'_{i \in \iota} (F_i, O_i)_{\mathcal{F}}$ of fields $F_i$
   with subrings $O_i$:
   - `Clopens (PrimeSpectrum A)` is order-isomorphic to `Set ι`.
   - If `Nontrivial ι`, then `¬ PreconnectedSpace (PrimeSpectrum A)`.
   - For every `v : ι`, the evaluation homomorphism `A →+* F v` is surjective with maximal kernel
     `p`, quotient `A ⧸ p ≃+* F v`, and clopen singleton `{⟨p, _⟩}` in `PrimeSpectrum A`.
   - If `Nontrivial ι`, there exists an idempotent `e : A` whose clopen-split algebra
     `SplitCover e` is not isomorphic as an `A`-module to `Fin n → A` for any `n : ℕ`.
2. Explicit specialization of all four conclusions to `IsDedekindDomain.FiniteAdeleRing R K` for
   any Dedekind domain `R` with fraction field `K`. -/
theorem main :
    (∀ {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
        (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
        (O : ∀ i, S i),
        let A := Πʳ i, [F i, O i]
        Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
        (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
        (∀ v : ι,
          let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
          Function.Surjective ev ∧
          (RingHom.ker ev).IsMaximal ∧
          Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
          ∃ hp : (RingHom.ker ev).IsPrime,
            IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
        (Nontrivial ι →
          ∃ e : A, IsIdempotentElem e ∧
            ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)))) ∧
    (∀ (R : Type*) [CommRing R] [IsDedekindDomain R]
        (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K],
        let A := IsDedekindDomain.FiniteAdeleRing R K
        Nonempty
          (Set (IsDedekindDomain.HeightOneSpectrum R) ≃o
            TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
        (Nontrivial (IsDedekindDomain.HeightOneSpectrum R) →
          ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
        (∀ v : IsDedekindDomain.HeightOneSpectrum R,
          let ev : A →+* v.adicCompletion K :=
            RestrictedProduct.evalRingHom (fun w : IsDedekindDomain.HeightOneSpectrum R => w.adicCompletion K) (𝓕 := Filter.cofinite)
              (B := fun w : IsDedekindDomain.HeightOneSpectrum R => w.adicCompletionIntegers K) v
          Function.Surjective ev ∧
          (RingHom.ker ev).IsMaximal ∧
          Nonempty (A ⧸ RingHom.ker ev ≃+* v.adicCompletion K) ∧
          ∃ hp : (RingHom.ker ev).IsPrime,
            IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
        (Nontrivial (IsDedekindDomain.HeightOneSpectrum R) →
          ∃ e : A, IsIdempotentElem e ∧
            ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)))) := by
  sorry

end OMA.S_mo_427555
