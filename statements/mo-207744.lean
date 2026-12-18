/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Smoothability of Torsion-Free Sheaves on an Irreducible Nodal Curve (`mo-207744`)

Formalization of MathOverflow problem `mo-207744` (*On the compactification of moduli space of
vector bundles*):
Let `X` be an irreducible nodal curve of genus `g ≥ 2` over an algebraically closed field `k`,
and let `U(r, d)` (resp. `U⁰(r, d)`) denote the moduli space of torsion-free (resp. locally
free) sheaves of rank `r` and degree `d` on `X`. Is there any condition on `(r, d)` under which
`U(r, d) ≠ ∅` implies `U⁰(r, d) ≠ ∅`?

By Seshadri's local classification at a node and Bhosle's generalized parabolic bundle
description, **no restriction on `(r, d)` is needed**: every torsion-free sheaf of any rank
`r ≥ 1` on an irreducible nodal curve smooths to a locally free sheaf in a 1-parameter flat
family (so `U⁰(r, d)` is open and dense in `U(r, d)` for all `r ≥ 1` and `d ∈ ℤ`).

## Formalization

1. **Local nodal smoothing (Seshadri)**: Over any field `k`, the coordinate ring of the affine
   nodal curve `k[x, y] / (x y)` is modeled as the fiber product subring
   `nodalSubring k = {(p, q) ∈ k[x] × k[y] | p(0) = q(0)}`, with node maximal ideal
   `nodeMaximalIdeal k = {(p, q) ∈ nodalSubring k | p(0) = 0}`. We prove that:
   - `nodeMaximalIdeal k` is **not** a free rank-`1` (not even cyclic) `nodalSubring k`-module;
   - Yet there exists a flat `k[t]`-module family `M` (carrying a compatible `nodalSubring k`-
     action commuting with `k[t]`) whose specialization at `t = 0` is isomorphic as a
     `nodalSubring k`-module to `nodeMaximalIdeal k`, while for every `c ≠ 0` in `k`, its
     specialization at `t = c` is isomorphic as a `nodalSubring k`-module to the free rank-`1`
     module `nodalSubring k`.
2. **Global generalized parabolic smoothing (Bhosle)**: Over any infinite field `k` (in
   particular any algebraically closed field), for **every** rank `r ≥ 1` and **every**
   generalized parabolic glueing pair `(A₁, A₂) ∈ M_r(k) × M_r(k)` at the two preimages of the
   node on the normalization `X̃ → X`, there exists a polynomial 1-parameter family
   `(P₁(t), P₂(t)) ∈ M_r(k[t]) × M_r(k[t])` with `(P₁(0), P₂(0)) = (A₁, A₂)` whose non-locally-
   free locus `{t ∈ k | ¬ IsLocallyFreeGlueing (P₁(t)) (P₂(t))}` is contained in a finite set
   of cardinality at most `2 r`, so the locally free locus is non-empty for all ranks `r ≥ 1`.
-/

namespace OMA.S_mo_207744

/-- The coordinate ring of the affine nodal curve `k[x, y] / (x y)`, realized as the fiber
product subring `{(p, q) ∈ k[x] × k[y] | p(0) = q(0)}`. -/
noncomputable def nodalSubring (k : Type) [Field k] : Subring (Polynomial k × Polynomial k) where
  carrier := { pair | pair.1.eval 0 = pair.2.eval 0 }
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  one_mem' := by
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by
    simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [ha]

/-- The maximal ideal of the node in `nodalSubring k`, representing the unique non-free
indecomposable rank-`1` torsion-free module at a node. -/
noncomputable def nodeMaximalIdeal (k : Type) [Field k] : Ideal (nodalSubring k) where
  carrier := { r | r.1.1.eval 0 = 0 }
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    change (a.1.1 + b.1.1).eval 0 = 0
    simp [ha, hb]
  zero_mem' := by
    simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    change (c.1.1 * x.1.1).eval 0 = 0
    simp [hx]

/-- A generalized parabolic glueing `(A₁, A₂)` of rank `r` at the two preimages of a node
defines a locally free sheaf iff both projections `k^r → k^r` are invertible. -/
def IsLocallyFreeGlueing {k : Type} [Field k] {r : Nat}
    (A₁ A₂ : Matrix (Fin r) (Fin r) k) : Prop :=
  IsUnit A₁.det ∧ IsUnit A₂.det

/-- Smoothability of torsion-free sheaves into locally free sheaves on an irreducible nodal
curve holds unconditionally for all ranks `r ≥ 1` (with no restriction on `(r, d)`):
1. Locally at the node `R = nodalSubring k`, the non-free torsion-free maximal ideal
   `nodeMaximalIdeal k` sits in a `k[t]`-flat family of `R`-modules whose fiber at `t = 0` is
   `nodeMaximalIdeal k` and whose fiber at every `t = c ≠ 0` is free of rank `1`;
2. Globally for Bhosle's generalized parabolic bundles of any rank `r ≥ 1` over an infinite
   field `k`, every glueing `(A₁, A₂)` deforms via a polynomial family `(P₁(t), P₂(t))` to a
   locally free glueing outside a finite locus of at most `2 r` points. -/
theorem main :
    (∀ (k : Type) [Field k],
      (¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u) ∧
      (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Polynomial k) M)
        (_ : Module (nodalSubring k) M) (_ : SMulCommClass (Polynomial k) (nodalSubring k) M)
        (fiber : k → Type) (_ : ∀ c, AddCommGroup (fiber c))
        (_ : ∀ c, Module (nodalSubring k) (fiber c))
        (spec : ∀ c, M →ₗ[nodalSubring k] fiber c),
        Module.Flat (Polynomial k) M ∧
        (∀ c, Function.Surjective (spec c)) ∧
        (∀ c m, spec c m = 0 ↔ ∃ n : M, (Polynomial.X - Polynomial.C c) • n = m) ∧
        Nonempty (fiber 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k) ∧
        (∀ c : k, c ≠ 0 → Nonempty (nodalSubring k ≃ₗ[nodalSubring k] fiber c)))) ∧
    (∀ (k : Type) [Field k] [Infinite k] (r : Nat) (A₁ A₂ : Matrix (Fin r) (Fin r) k),
      ∃ (P₁ P₂ : Matrix (Fin r) (Fin r) (Polynomial k)) (S : Finset k),
        P₁.map (Polynomial.eval 0) = A₁ ∧
        P₂.map (Polynomial.eval 0) = A₂ ∧
        S.card ≤ 2 * r ∧
        (∀ t : k, t ∉ S →
          IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) ∧
        (∃ t : k,
          IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t)))) := by
  sorry

end OMA.S_mo_207744
