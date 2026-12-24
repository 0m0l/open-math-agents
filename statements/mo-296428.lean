import Mathlib

/-!
# Relative Poincare 2-Complexes, Surface Doubling, Abelianization, and Poincare-Lefschetz Duality

Source: https://mathoverflow.net/questions/296428
(Question body and comment [1]: Eckmann-Muller and Eckmann-Linnell characterization of Poincare
2-complexes as closed surfaces, relative Poincare 2-complexes and compact surfaces with boundary,
and comment [1]'s doubling argument turning a relative `PD_2` group into an absolute `PD_2` group.)

What is formalized here (exact Euler-characteristic, group-theoretic, and duality identities):
1. Surface Euler characteristics and exact doubling formulas:
   - Orientable surface `orientEuler g b = 2 - 2 * g - b` and nonorientable surface
     `nonOrientEuler k b = 2 - k - b`.
   - Doubling `Sigma_{g, b}` (`b >= 1`) along its `b` boundary circles (each with `chi = 0`)
     satisfies `2 * orientEuler g b = orientEuler (2 * g + b - 1) 0` (closed orientable surface
     of genus `2 * g + b - 1`).
   - Doubling `N_{k, b}` (`b >= 1`) gives `2 * nonOrientEuler k b = nonOrientEuler (2 * k + 2 * b - 2) 0`,
     and the orientable double cover of closed `N_k` (`k >= 1`) satisfies
     `2 * nonOrientEuler k 0 = orientEuler (k - 1) 0`.
   - Hyperbolic regime: for `b >= 1`, `orientEuler g b < 0 <-> 2 * g + b >= 3`, and then the
     doubled closed surface has genus `2 * g + b - 1 >= 2`.
2. Closed orientable surface group `pi_1(Sigma_g) = <a_0, b_0, ..., a_{g-1}, b_{g-1} | prod [a_i, b_i]>`:
   - Presentation Euler characteristic `1 - 2 * g + 1 = orientEuler g 0`, and for `b >= 1` the
     free group of rank `r = 2 * g + b - 1` satisfies `1 - r = orientEuler g b`.
   - The surface relator `surfaceRel g` lies in the kernel of every homomorphism into any abelian
     group `A`, yielding the exact universal property of the abelianization
     `(pi_1(Sigma_g) ->* A) ≃ (Fin (2 * g) -> A)` (free abelian of rank `2 * g`!).
3. Finite-dimensional algebraic Poincare duality and Poincare-Lefschetz duality:
   - Any Betti sequence `b : N -> Z` satisfying `b k = b (n - k)` for all `k <= n` has vanishing
     Euler characteristic `sum_{k=0}^n (-1)^k * b k = 0` whenever `n` is odd.
   - For `n = 2`, `b 0 - b 1 + b 2 = 2 * b 0 - b 1` (yielding `2 - 2 * g` when `b 0 = 1`, `b 1 = 2 * g`).
   - Relative Poincare-Lefschetz duality: if `bM k = bRel (n - k)` for all `k <= n` and
     `chiM - chiBdry = chiRel`, then `chiRel = (-1)^n * chiM`; hence `chiBdry = 0` for even `n`
     (in particular `n = 2`, matching `chi(d Sigma_{g,b}) = 0`) and `chiBdry = 2 * chiM` for odd `n`
     (so `chi(d M)` is always even for compact odd-dimensional manifolds!).

What is NOT formalized:
- The Eckmann-Muller / Eckmann-Linnell theorem itself or the Tukia-Casson-Jungreis-Gabai
  convergence group theorem mentioned in comment [1].

Credit: @yhay81
-/

namespace OMA.S_mo_296428

def orientEuler (g b : ℕ) : ℤ :=
  2 - 2 * (g : ℤ) - (b : ℤ)

def nonOrientEuler (k b : ℕ) : ℤ :=
  2 - (k : ℤ) - (b : ℤ)

def surfaceRel (g : ℕ) : FreeGroup (Fin (2 * g)) :=
  (List.finRange g).foldl
    (fun acc i =>
      acc * FreeGroup.of ⟨2 * i.val, by omega⟩ * FreeGroup.of ⟨2 * i.val + 1, by omega⟩ *
        (FreeGroup.of ⟨2 * i.val, by omega⟩)⁻¹ * (FreeGroup.of ⟨2 * i.val + 1, by omega⟩)⁻¹)
    1

abbrev surfaceGroup (g : ℕ) : Type :=
  FreeGroup (Fin (2 * g)) ⧸ Subgroup.normalClosure ({surfaceRel g} : Set (FreeGroup (Fin (2 * g))))

def eulerSum (n : ℕ) (b : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * b k

theorem main : (∀ (g k b : ℕ), (1 ≤ b → 2 * orientEuler g b = orientEuler (2 * g + b - 1) 0 ∧ 2 * nonOrientEuler k b = nonOrientEuler (2 * k + 2 * b - 2) 0 ∧ (orientEuler g b < 0 ↔ 3 ≤ 2 * g + b) ∧ (3 ≤ 2 * g + b → 2 ≤ 2 * g + b - 1)) ∧ (1 ≤ k → 2 * nonOrientEuler k 0 = orientEuler (k - 1) 0) ∧ (1 - 2 * (g : ℤ) + 1 = orientEuler g 0) ∧ (1 ≤ b → 1 - ((2 * g + b - 1 : ℕ) : ℤ) = orientEuler g b)) ∧ (∀ (g : ℕ) (A : Type) [CommGroup A], (∀ φ : FreeGroup (Fin (2 * g)) →* A, φ (surfaceRel g) = 1) ∧ Nonempty ((surfaceGroup g →* A) ≃ (Fin (2 * g) → A))) ∧ (∀ (n : ℕ) (b : ℕ → ℤ), Odd n → (∀ k ≤ n, b k = b (n - k)) → eulerSum n b = 0) ∧ (∀ (n : ℕ) (bM bRel : ℕ → ℤ) (chiBdry : ℤ), (∀ k ≤ n, bM k = bRel (n - k)) → eulerSum n bM - chiBdry = eulerSum n bRel → eulerSum n bRel = (-1 : ℤ) ^ n * eulerSum n bM ∧ (Even n → chiBdry = 0) ∧ (Odd n → chiBdry = 2 * eulerSum n bM)) := by sorry

end OMA.S_mo_296428
