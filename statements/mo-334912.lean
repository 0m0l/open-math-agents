import Mathlib

/-!
# Representing $Rj_*\mathcal{O}_U$ as a Filtered Colimit of Perfect Complexes (Affine Case, MO 334912)

Source: https://mathoverflow.net/q/334912
Claim location: Question body (representing $Rj_*\mathcal{O}_U$ for a quasi-compact open subscheme
$U \subseteq X$ as a filtered colimit of uniformly bounded above complexes of finite free modules,
i.e. perfect complexes; the question notes the Koszul-complex construction when $X$ is affine /
admits an ample family of line bundles).

Let $R$ be a commutative ring and let $f_0, \dots, f_{r-1} \in R$ define a quasi-compact open
subscheme $U = \bigcup_{i=0}^{r-1} D(f_i) \subseteq \operatorname{Spec} R$. Set
$I_q = \{S \subseteq \operatorname{Fin} r : |S| = q + 1\}$ and $f_S = \prod_{i \in S} f_i$.
For each $n \in \mathbb{N}$, let $P_n^\bullet$ be the truncated dualized Koszul cochain complex
with $P_n^q = (I_q \to R)$ (a finite free $R$-module, zero for $q \ge r$, hence uniformly bounded
in cohomological degrees $[0, r - 1]$), differential
$(d_n^q x)_T = \sum_{j \in T} (-1)^{|\{i \in T : i < j\}|} f_j^n x_{T \setminus \{j\}}$,
and sequential transition maps $\tau_n^q : P_n^q \to P_{n+1}^q$ multiplying the $S$-coordinate by
$f_S$. Let $\check{C}^\bullet(f; R)$ be the alternating Čech complex with
$\check{C}^q(f; R) = \prod_{S \in I_q} R[f_S^{-1}]$ and canonical restriction differential.

This formalizes:
1. $P_n^\bullet$ and $\check{C}^\bullet(f; R)$ are cochain complexes ($d^{q+1} \circ d^q = 0$) with
   each $P_n^q$ finite free and vanishing for $q \ge r$ (uniformly bounded perfect complexes).
2. $\tau_n : P_n^\bullet \to P_{n+1}^\bullet$ and $\Phi_n : P_n^\bullet \to \check{C}^\bullet(f; R)$
   ($x_S \mapsto x_S / f_S^n$) are cochain maps with $\Phi_{n+1} \circ \tau_n = \Phi_n$.
3. Degreewise filtered colimit universal property: for every $q$, every $R$-module $M$, and every
   compatible family $g_n : P_n^q \toₗ[R] M$ ($g_{n+1} \circ \tau_n^q = g_n$), there exists a unique
   $h : \check{C}^q(f; R) \toₗ[R] M$ with $h \circ \Phi_n^q = g_n$ for all $n$.
4. Exactness on cohomology ($H^q(\check{C}^\bullet(f; R)) \cong \operatorname{colim}_n H^q(P_n^\bullet)$):
   every Čech $q$-cocycle lifts to some $P_n^q$-cocycle, and every $P_n^q$-cocycle that becomes a
   Čech coboundary (or zero when $q = 0$) becomes a coboundary (or zero when $q = 0$) at some
   finite stage $m \ge n$ along the iterated transition map $\tau_{n \to m}$.
5. Zariski-cover / $U = \operatorname{Spec} R$ check: when $\operatorname{Ideal.span}(\operatorname{range} f) = \top$,
   the augmentation $\eta : R \toₗ[R] \check{C}^0(f; R)$ gives an $R$-linear equivalence
   $R \simeqₗ[R] \ker d_{\check{C}}^0$ and exactness $\ker d_{\check{C}}^{q+1} = \operatorname{range} d_{\check{C}}^q$
   for all $q$ (recovering $Rj_* \mathcal{O}_X \simeq \mathcal{O}_X$).

Note: This formalizes the affine case $X = \operatorname{Spec} R$, $U = \bigcup D(f_i)$ (and the
algebraic Čech/Koszul complex model of $R\Gamma(U, \mathcal{O}_U)$); it does not treat arbitrary
non-affine quasi-compact quasi-separated schemes without an ample family of line bundles.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_334912

theorem main : ∀ (R : Type u) [CommRing R] (r : ℕ) (f : Fin r → R), let Iq : ℕ → Type := fun q => {S : Finset (Fin r) // S.card = q + 1}; let fS : Finset (Fin r) → R := fun S => ∏ i ∈ S, f i; let P : ℕ → Type u := fun q => Iq q → R; let C : ℕ → Type u := fun q => ∀ S : Iq q, Localization.Away (fS S.1); ∃ (dP : ∀ n q, P q →ₗ[R] P (q + 1)) (τ : ∀ n q, P q →ₗ[R] P q) (res : ∀ (q : ℕ) (T : Iq (q + 1)) (j : T.1), Localization.Away (fS (T.1.erase j.1)) →ₐ[R] Localization.Away (fS T.1)) (dC : ∀ q, C q →ₗ[R] C (q + 1)) (Φ : ∀ n q, P q →ₗ[R] C q) (η : R →ₗ[R] C 0), (∀ (n q : ℕ) (x : P q) (T : Iq (q + 1)), dP n q x T = ∑ j ∈ T.1.attach, (((-1 : ℤ) ^ (T.1.filter (· < j.1)).card) • (f j.1 ^ n * x ⟨T.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, T.2]; omega⟩))) ∧ (∀ (n q : ℕ) (x : P q) (S : Iq q), τ n q x S = fS S.1 * x S) ∧ (∀ (n q : ℕ) (x : P q) (S : Iq q), Φ n q x S = Localization.mk (x S) (⟨fS S.1 ^ n, n, rfl⟩ : Submonoid.powers (fS S.1))) ∧ (∀ (a : R) (S : Iq 0), η a S = algebraMap R (Localization.Away (fS S.1)) a) ∧ (∀ (q : ℕ) (y : C q) (T : Iq (q + 1)), dC q y T = ∑ j ∈ T.1.attach, (((-1 : ℤ) ^ (T.1.filter (· < j.1)).card) • res q T j (y ⟨T.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, T.2]; omega⟩))) ∧ (∀ n q, dP n (q + 1) ∘ₗ dP n q = 0) ∧ (∀ q, dC (q + 1) ∘ₗ dC q = 0) ∧ (∀ n q, τ n (q + 1) ∘ₗ dP n q = dP (n + 1) q ∘ₗ τ n q) ∧ (∀ n q, Φ (n + 1) q ∘ₗ τ n q = Φ n q) ∧ (∀ n q, Φ n (q + 1) ∘ₗ dP n q = dC q ∘ₗ Φ n q) ∧ (∀ q, Module.Free R (P q) ∧ Module.Finite R (P q) ∧ (r ≤ q → Subsingleton (P q))) ∧ (∀ (q : ℕ) (M : Type v) [AddCommGroup M] [Module R M] (g : ∀ n : ℕ, P q →ₗ[R] M), (∀ n, g (n + 1) ∘ₗ τ n q = g n) → ∃! h : C q →ₗ[R] M, ∀ n, h ∘ₗ Φ n q = g n) ∧ (∀ (q : ℕ) (y : C q), dC q y = 0 → ∃ (n : ℕ) (x : P q), dP n q x = 0 ∧ Φ n q x = y) ∧ (∀ (n : ℕ) (x : P 0), dP n 0 x = 0 → Φ n 0 x = 0 → ∃ (m : ℕ), (fun S : Iq 0 => fS S.1 ^ m * x S) = 0) ∧ (∀ (n k : ℕ) (x : P (k + 1)), dP n (k + 1) x = 0 → (∃ z : C k, dC k z = Φ n (k + 1) x) → ∃ (m : ℕ) (w : P k), dP (n + m) k w = fun S : Iq (k + 1) => fS S.1 ^ m * x S) ∧ (Ideal.span (Set.range f) = ⊤ → Function.Injective η ∧ LinearMap.range η = LinearMap.ker (dC 0) ∧ ∀ q : ℕ, LinearMap.range (dC q) = LinearMap.ker (dC (q + 1))) := by sorry

end OMA.S_mo_334912
