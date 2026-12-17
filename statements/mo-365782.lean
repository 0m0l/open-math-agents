import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.AdjoinRoot

/-!
# Kummer Theory in Characteristic $p$ (Flat Kummer Sequence & Bloch–Kato–Gabber $d\log$ Symbol)

In characteristic $p$, the Kummer sequence
$$0 \to \mu_p \to \mathbb{G}_m \xrightarrow{(\cdot)^p} \mathbb{G}_m \to 0$$
fails in the étale topology (since $\mu_p(R) = \{1\}$ on every reduced $\mathbb{F}_p$-algebra $R$
and $x \mapsto x^p$ is not surjective on imperfect fields), but holds in the fppf topology and
yields flat Kummer theory together with the characteristic-$p$ analogue of the Bloch–Kato norm
residue map via logarithmic Kähler differentials (the Bloch–Kato–Gabber $d\log$ symbol).

We formalize the four interlocking pillars of Kummer theory at $\ell = p$ over any field $k$ of
prime characteristic $p$:
1. **Étale collapse vs. fppf non-triviality of $\mu_p$**: on every reduced ring $R$ of
   characteristic $p$, every $p$-th root of unity in $R^\times$ is $1$; in contrast, over the
   dual-number $k$-algebra $k[\varepsilon]/(\varepsilon^2)$, the additive group $(k, +)$ embeds
   into $\mu_p(k[\varepsilon]/(\varepsilon^2))$ via $c \mapsto 1 + c\varepsilon$.
2. **Faithfully flat Kummer covers and $\mu_p$-torsor classification**: for each $a \in k^\times$,
   the Kummer $k$-algebra $R_a = k[X]/(X^p - a)$ is free of rank $p$ over $k$ (hence faithfully
   flat), extracts a $p$-th root of $a$, is a field if and only if $a \notin (k^\times)^p$, and
   admits a $\mu_p$-equivariant $k$-algebra isomorphism $R_a \simeq_a R_b$ sending
   $\alpha_a \mapsto c \alpha_b$ ($c \in k^\times$) if and only if $a b^{-1} \in (k^\times)^p$.
   Moreover, $k^\times / (k^\times)^p$ is $p$-torsion and vanishes if and only if $k$ is perfect.
3. **Cartier / Bloch–Kato–Gabber $d\log$ injection ($n = 1$)**: the logarithmic differential
   $d\log : k^\times \to \Omega^1_{k/\mathbb{Z}}$, $u \mapsto u^{-1} \, du$, is a homomorphism
   killing $(k^\times)^p$ whose exact kernel is $(k^\times)^p$, inducing an injective map
   $\overline{d\log} : k^\times / (k^\times)^p \hookrightarrow \Omega^1_{k/\mathbb{Z}}$.
4. **Higher Milnor $K$-theory / Bloch–Kato–Gabber symbol**: inside the exterior algebra
   $\bigwedge^\bullet_k \Omega^1_{k/\mathbb{Z}}$, the $d\log$ symbol is alternating, kills $p$-th
   powers, and satisfies the Steinberg relation $d\log(u) \wedge d\log(v) = 0$ whenever
   $u + v = 1$.
-/

namespace OMA.S_mo_365782

universe u

/-- The $p$-th power endomorphism $u \mapsto u^p$ on the multiplicative group $k^\times$. -/
def powPGroupHom (k : Type u) [Field k] (p : ℕ) : kˣ →* kˣ where
  toFun u := u ^ p
  map_one' := one_pow p
  map_mul' u v := mul_pow u v p

/-- The Kummer polynomial $X^p - a \in k[X]$ associated to $a \in k^\times$. -/
noncomputable def kummerPoly (k : Type u) [Field k] (p : ℕ) (a : kˣ) : Polynomial k :=
  Polynomial.X ^ p - Polynomial.C (a : k)

/-- The logarithmic Kähler differential $d\log(u) = u^{-1} \, du \in \Omega^1_{k/\mathbb{Z}}$. -/
noncomputable def dlog (k : Type u) [Field k] (u : kˣ) : KaehlerDifferential ℤ k :=
  (u : k)⁻¹ • KaehlerDifferential.D ℤ k (u : k)

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k] [CharP k p],
    /- Part 1: Étale collapse of μ_p on reduced rings vs. fppf non-triviality on k[ε]/(ε²) -/
    (∀ (R : Type u) [CommRing R] [IsReduced R] [CharP R p] (u : Rˣ), u ^ p = 1 → u = 1) ∧
    Function.Injective (powPGroupHom k p) ∧
    (∃ f : Multiplicative k →* (DualNumber k)ˣ,
      Function.Injective f ∧ ∀ c : Multiplicative k, f c ^ p = 1) ∧
    /- Part 2: Faithfully flat Kummer covers, irreducibility, torsor classification & perfection -/
    (∀ a : kˣ,
      Module.finrank k (AdjoinRoot (kummerPoly k p a)) = p ∧
      (AdjoinRoot.root (kummerPoly k p a)) ^ p =
        algebraMap k (AdjoinRoot (kummerPoly k p a)) (a : k)) ∧
    (∀ a : kˣ, Irreducible (kummerPoly k p a) ↔ a ∉ (powPGroupHom k p).range) ∧
    (∀ a b : kˣ,
      (∃ (e : AdjoinRoot (kummerPoly k p a) ≃ₐ[k] AdjoinRoot (kummerPoly k p b)) (c : kˣ),
        e (AdjoinRoot.root (kummerPoly k p a)) =
          (c : k) • AdjoinRoot.root (kummerPoly k p b)) ↔
      a * b⁻¹ ∈ (powPGroupHom k p).range) ∧
    (∀ q : kˣ ⧸ (powPGroupHom k p).range, q ^ p = 1) ∧
    ((powPGroupHom k p).range = ⊤ ↔ Function.Surjective (frobenius k p)) ∧
    /- Part 3: Flat Kummer dlog homomorphism and exact kernel (kˣ)^p -/
    (dlog k 1 = 0 ∧
      (∀ u v : kˣ, dlog k (u * v) = dlog k u + dlog k v) ∧
      (∀ u : kˣ, dlog k (u ^ p) = 0) ∧
      (∀ u : kˣ, dlog k u = 0 ↔ u ∈ (powPGroupHom k p).range)) ∧
    /- Part 4: Bloch–Kato–Gabber symbol in ExteriorAlgebra k Ω[k⁄ℤ] & Steinberg relation -/
    (∀ u v : kˣ,
      ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k u) = 0 ∧
      ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k v) =
        -(ExteriorAlgebra.ι k (dlog k v) * ExteriorAlgebra.ι k (dlog k u)) ∧
      ExteriorAlgebra.ι k (dlog k (u ^ p)) = 0 ∧
      ((u : k) + (v : k) = 1 →
        ExteriorAlgebra.ι k (dlog k u) * ExteriorAlgebra.ι k (dlog k v) = 0)) := by
  sorry

end OMA.S_mo_365782
