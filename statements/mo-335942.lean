import Mathlib

/-!
# Non-conservativity of connective base changes for $C = k[x, x^{-1}]$

Source: https://mathoverflow.net/q/335942 (question body and the fifth comment
proposing $C = k[x, x^{-1}]$ with $|x| = 2$).

We represent a cohomologically $\mathbb{Z}$-graded commutative differential
graded $k$-algebra (cdga) as a $k$-algebra $R$ equipped with a $\mathbb{Z}$-grading
by $k$-submodules $\mathrm{gr}_p \subseteq R$ giving an internal direct sum
decomposition, graded-commutativity, and a $k$-linear differential $d : R \to R$
of degree $+1$ satisfying $d^2 = 0$ and the graded Leibniz rule. A cdga is
*connective* (in cohomological grading) if $\mathrm{gr}_p = 0$ for all $p > 0$.

For any nontrivial commutative ring $k$, we exhibit a cdga $C$ (the Laurent
polynomial ring $k[x, x^{-1}]$ concentrated in even degrees with $|x| = 2$ and
$d = 0$) such that:
1. $H^0(C) = \ker(d|_{\mathrm{gr}_0}) / \operatorname{im}(d|_{\mathrm{gr}_{-1}}) \simeq_k k$,
   so $H^0(C)$ is nontrivial and the zero dg $C$-module is not quasi-isomorphic
   to $C$.
2. There is no morphism of cdgas $C \to A$ into any nontrivial connective cdga
   $A$ (every such target satisfies $\mathrm{Subsingleton}(A)$).
3. Consequently, for every connective cdga $A$, every cdga morphism $f : C \to A$,
   and every cochain complex $N$ of $A$-modules (in particular $P \otimes_C A$ for
   any dg $C$-module $P$ such as a $K$-flat resolution), every degree $N^n$ is a
   subsingleton and every cohomology group of $N$ vanishes, so $0 \to N$ is a
   quasi-isomorphism. Thus the family $\{ - \otimes_C^{\mathbb{L}} A \mid A \text{ connective},\; C \to A \}$
   is not conservative.

What is not formalized: the general characterization of cdgas for which the
family of connective base-change functors is conservative (the open-ended
question itself), nor the homotopy-limit/derived-stack interpretation discussed
in later comments.

Credit: @yhay81
-/

namespace OMA.S_mo_335942

universe u

theorem main : ∀ (k : Type u) [CommRing k] [Nontrivial k],
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R)
      (gr : ℤ → Submodule k R) (d : R →ₗ[k] R),
      -- C is a cohomologically ℤ-graded commutative dg k-algebra
      (1 : R) ∈ gr 0 ∧
      (∀ (p q : ℤ) {a b : R}, a ∈ gr p → b ∈ gr q → a * b ∈ gr (p + q)) ∧
      (∀ r : R, ∃! c : ℤ →₀ R, (∀ p, c p ∈ gr p) ∧ c.sum (fun _ x => x) = r) ∧
      (∀ (p q : ℤ) {a b : R}, a ∈ gr p → b ∈ gr q →
        a * b = if Even p ∨ Even q then b * a else -(b * a)) ∧
      (∀ (p : ℤ) {a : R}, a ∈ gr p → d a ∈ gr (p + 1)) ∧
      d.comp d = 0 ∧
      (∀ (p : ℤ) {a b : R}, a ∈ gr p →
        d (a * b) = d a * b + if Even p then a * d b else -(a * d b)) ∧
      -- C is a nontrivial Laurent polynomial algebra with generator in degree 2
      (∃ x y : R, x ∈ gr 2 ∧ y ∈ gr (-2) ∧ x * y = 1 ∧ y * x = 1) ∧
      -- H^0(C) ≃ₗ[k] k is nontrivial, so C is nonzero in the derived category
      (let Z0 : Submodule k R := gr 0 ⊓ LinearMap.ker d
       let B0 : Submodule k Z0 :=
         Submodule.comap Z0.subtype (Submodule.map d (gr (-1)))
       Nonempty ((Z0 ⧸ B0) ≃ₗ[k] k) ∧ Nontrivial (Z0 ⧸ B0)) ∧
      -- Every connective cdga A admitting a cdga morphism f : C → A is zero,
      -- and every cochain complex of A-modules is identically zero and acyclic
      (∀ (A : Type u) [Ring A] [Algebra k A]
        (grA : ℤ → Submodule k A) (dA : A →ₗ[k] A),
        (1 : A) ∈ grA 0 →
        (∀ (p q : ℤ) {a b : A}, a ∈ grA p → b ∈ grA q → a * b ∈ grA (p + q)) →
        (∀ a : A, ∃! c : ℤ →₀ A, (∀ p, c p ∈ grA p) ∧ c.sum (fun _ x => x) = a) →
        (∀ (p q : ℤ) {a b : A}, a ∈ grA p → b ∈ grA q →
          a * b = if Even p ∨ Even q then b * a else -(b * a)) →
        (∀ (p : ℤ) {a : A}, a ∈ grA p → dA a ∈ grA (p + 1)) →
        dA.comp dA = 0 →
        (∀ (p : ℤ) {a b : A}, a ∈ grA p →
          dA (a * b) = dA a * b + if Even p then a * dA b else -(a * dA b)) →
        -- Connectivity: A^p = 0 for all p > 0
        (∀ p : ℤ, 0 < p → grA p = ⊥) →
        ∀ (f : R →ₐ[k] A),
          (∀ (p : ℤ) {a : R}, a ∈ gr p → f a ∈ grA p) →
          (∀ a : R, f (d a) = dA (f a)) →
          Subsingleton A ∧
          (∀ (N : ℤ → Type u) [∀ n, AddCommGroup (N n)] [∀ n, Module A (N n)]
            (dN : ∀ n, N n →ₗ[A] N (n + 1)),
            (∀ n, Subsingleton (N n)) ∧
            (∀ n, Subsingleton
              ((LinearMap.ker (dN (n + 1))) ⧸
                Submodule.comap (LinearMap.ker (dN (n + 1))).subtype
                  (LinearMap.range (dN n)))))) := by sorry

end OMA.S_mo_335942
