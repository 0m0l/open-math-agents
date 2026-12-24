import Mathlib

/-!
# Rational normal curves and H^1 vanishing of globally generated bundles on P^1 (MO 211075)

Source: https://mathoverflow.net/questions/211075
Specifically, Jason Starr's comments [2] on the question:
- For a genus 0 curve C (here C = P^1), every globally generated locally free sheaf E
  satisfies h^1(C, E(d)) = 0 for every d >= -1.
- For m linearly general points in P^n, projecting away from one point sends the remaining
  m - 1 points to linearly general points in P^{n-1}, and the extremal degree-(m-1) genus-0
  model is the rational normal curve nu_{m-1} : P^1 -> P^{m-1} (base case m = 2: a line).

Formalized here (all self-contained over any field k):
1. Cech cohomology on the standard two-chart affine cover of P^1: for e : Int, let
   U0 = span_k {t^i | i >= 0} and U1(e) = span_k {t^i | i <= e} inside k[t, t^{-1}] (modeled as
   Finsupp Int k). Then:
   - Nontrivial (U0 ⊓ U1 e) <-> 0 <= e (characterizing global generation of O(e));
   - Subsingleton ((Int ->0 k) / (U0 ⊔ U1 e)) <-> -1 <= e (H^1(P^1, O(e)) = 0 iff e >= -1);
   - Consequently, for any finite splitting O(a_1) ⊕ ... ⊕ O(a_r) with all a_j >= 0 and any
     d >= -1, H^1(P^1, O(a_j + d)) = 0 for every j (whereas for d <= -2 and a_j = 0 it is
     nontrivial).
2. Projection away from a point preserves linear generality: if v : Fin (m + 1) -> (Fin (n + 1) -> k)
   is linearly independent, then the images of v 1, ..., v m in (Fin (n + 1) -> k) / span{v 0}
   are linearly independent.
3. For m >= 2, the Veronese / rational normal curve nu(s, t) = (i => s^i * t^{m-1-i}) into
   k^m is homogeneous of degree m - 1, injective on projective points (nonvanishing pairs up to
   k^*), maps any m distinct affine points t_0, ..., t_{m-1} in k to linearly independent vectors
   in k^m (via Vandermonde), and any nonzero hyperplane meets the affine chart {(t, 1)} in at
   most m - 1 points.

Note: The full scheme-theoretic arithmetic-genus induction for arbitrary irreducible projective
curves and the normal bundle N_{C/X} of a curve on a general smooth projective variety X are not
formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_211075

def cechU0 (k : Type) [Field k] : Submodule k (ℤ →₀ k) where
  carrier := {f | ∀ i ∈ f.support, 0 ≤ i}
  add_mem' := fun {f g} hf hg i hi => by
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
    · exact hf i h1
    · exact hg i h2
  zero_mem' := fun i hi => by simp at hi
  smul_mem' := fun c {f} hf i hi => hf i (Finsupp.support_smul hi)

def cechU1 (k : Type) [Field k] (e : ℤ) : Submodule k (ℤ →₀ k) where
  carrier := {f | ∀ i ∈ f.support, i ≤ e}
  add_mem' := fun {f g} hf hg i hi => by
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
    · exact hf i h1
    · exact hg i h2
  zero_mem' := fun i hi => by simp at hi
  smul_mem' := fun c {f} hf i hi => hf i (Finsupp.support_smul hi)

theorem main : (∀ (k : Type) [Field k] (e : ℤ), (Nontrivial ↥(cechU0 k ⊓ cechU1 k e) ↔ 0 ≤ e) ∧ (Subsingleton ((ℤ →₀ k) ⧸ (cechU0 k ⊔ cechU1 k e)) ↔ -1 ≤ e)) ∧ (∀ (k : Type) [Field k] (r : ℕ) (a : Fin r → ℤ) (d : ℤ), (∀ j : Fin r, 0 ≤ a j) → -1 ≤ d → ∀ j : Fin r, Subsingleton ((ℤ →₀ k) ⧸ (cechU0 k ⊔ cechU1 k (a j + d)))) ∧ (∀ (k : Type) [Field k] (m n : ℕ) (v : Fin (m + 1) → (Fin (n + 1) → k)), LinearIndependent k v → LinearIndependent k (fun j : Fin m => Submodule.Quotient.mk (p := Submodule.span k {v 0}) (v j.succ))) ∧ (∀ (k : Type) [Field k] (m : ℕ), 2 ≤ m → let ν : k × k → (Fin m → k) := fun p i => p.1 ^ i.val * p.2 ^ (m - 1 - i.val); (∀ (c s t : k), ν (c * s, c * t) = c ^ (m - 1) • ν (s, t)) ∧ (∀ (s₁ t₁ s₂ t₂ μ : k), (s₁ ≠ 0 ∨ t₁ ≠ 0) → (s₂ ≠ 0 ∨ t₂ ≠ 0) → μ ≠ 0 → ν (s₁, t₁) = μ • ν (s₂, t₂) → ∃ c : k, c ≠ 0 ∧ s₁ = c * s₂ ∧ t₁ = c * t₂) ∧ (∀ (t : Fin m → k), Function.Injective t → LinearIndependent k (fun j : Fin m => ν (t j, 1))) ∧ (∀ (ℓ : Fin m → k), ℓ ≠ 0 → ∀ (S : Finset k), (∀ t ∈ S, ∑ i : Fin m, ℓ i * t ^ i.val = 0) → S.card ≤ m - 1)) := by sorry

end OMA.S_mo_211075
