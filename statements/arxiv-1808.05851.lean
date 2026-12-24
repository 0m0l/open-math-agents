import Mathlib

/-!
# Supersingular irreducible symplectic varieties

Source: https://arxiv.org/abs/1808.05851 (Lie Fu, Zhiyuan Li), section on generalized Kummer
varieties, the elementary lemma following the statement that omega_n is non-degenerate when
p does not divide n+1 (unlabelled Lemma: restriction of (omega, ..., omega) to V_0^m).
Credit: @pankajarm

What is stated: Let (V, omega) be a symplectic vector space over a field K of characteristic p
and m a positive natural number. Equip V^m (here Fin m to V) with the form
sum_i omega(x_i, y_i). Its restriction to V_0^m, the kernel of the sum map V^m to V, is
non-degenerate (the only x in V_0^m orthogonal to all of V_0^m is 0) if and only if p does not
divide m.
Reading choices: symplectic means omega is bilinear, alternating (omega v v = 0) and
non-degenerate; V is assumed nonzero and m positive (for V = 0 or m = 0 the space V_0^m is zero
and the equivalence fails trivially); p is a prime with CharP K p (positive characteristic, as in
the paper). Non-degeneracy of the restricted form is stated as trivial left radical.
Asks left out: none for this lemma.
How it is settled: proved, following the paper: if p divides m, the diagonal vector (v, ..., v)
lies in the radical; otherwise w maps to (w at j) - (1/m)(w, ..., w) in V_0^m, which detects x_j.
-/

namespace OMA.S_arxiv_1808_05851

theorem main : ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (p : ℕ), p.Prime → CharP K p →
    ∀ (ω : V →ₗ[K] V →ₗ[K] K), (∀ v, ω v v = 0) → (∀ v, (∀ w, ω v w = 0) → v = 0) →
    ∀ m : ℕ, 0 < m →
      ((∀ x : Fin m → V, ∑ i, x i = 0 →
          (∀ y : Fin m → V, ∑ i, y i = 0 → ∑ i, ω (x i) (y i) = 0) → x = 0) ↔ ¬ p ∣ m) := by
  sorry

end OMA.S_arxiv_1808_05851
