import Mathlib

/-!
# Unitary Similitude Groups `G(R) = {x ∈ D ⊗ R | x x^* ∈ Rˣ}` and Multiplicity One

Source: https://mathoverflow.net/questions/67948 (question body defining the
unitary similitude group `G(R) = {x ∈ D ⊗_ℚ R | x x^* ∈ Rˣ}` and decomposing
`H^{n-1}_{et}(Sh_K, ℒ_ξ) = ⊕_π V_π ⊗ π_f^K`; comment `[2]` recalling Kottwitz's
formula `dim V_{π_f} = n a(π_f)`).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[2]`:

1. **Group structure of the unitary similitude group `GU(A, inv)`:**
   for any commutative ring `R`, any `R`-algebra `A`, and any `R`-linear
   anti-involution `inv : A → A` (`inv 1 = 1`, `inv (x * y) = inv y * inv x`,
   `inv (inv x) = x`, `inv (algebraMap R A r) = algebraMap R A r`), the set
   `{x : Aˣ | ∃ c : Rˣ, (x : A) * inv (x : A) = algebraMap R A c}` is a
   `Subgroup Aˣ`!
2. **Similitude character `ν : GU →* Rˣ` and unitary kernel `U = ker ν`:**
   when `algebraMap R A` is injective, there exists a group homomorphism
   `ν : GU →* Rˣ` satisfying `∀ x ∈ GU, (x : A) * inv (x : A) = algebraMap R A (ν x)`
   whose kernel consists precisely of the unitary elements `(x : A) * inv (x : A) = 1`.
3. **Concrete `M_2(ℂ)` determinant similitude identity:**
   for any `M : Matrix (Fin 2) (Fin 2) ℂ` and `c : ℝ` with `0 ≤ c`, if
   `M * M.conjTranspose = (c : ℂ) • 1`, then `Complex.normSq M.det = c ^ 2`
   (in particular, `M ∈ U(2)` satisfies `‖M.det‖ = 1`!).
4. **Kottwitz multiplicity-one arithmetic (`dim V_{π_f} = n a(π_f)`, comment `[2]`):**
   for `n ≥ 1`, `n * a = n ↔ a = 1`, and `∑ i ∈ s, n * a i = n * ∑ i ∈ s, a i`.

What is not formalized: unitary Shimura varieties `Sh_K`, Matsushima's formula,
or Kottwitz's computation of `a(π_f)` via the Arthur-Selberg trace formula.

Credit: @yhay81
-/

namespace OMA.S_mo_67948

/-- Carrier of the unitary similitude group `{x ∈ Aˣ | x * inv x ∈ Rˣ}`. -/
def GU (R A : Type) [CommRing R] [Ring A] [Algebra R A] (inv : A → A) : Set Aˣ :=
  {x : Aˣ | ∃ c : Rˣ, (x : A) * inv (x : A) = algebraMap R A (c : R)}

theorem main :
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A] (inv : A → A),
      inv 1 = 1 → (∀ x y : A, inv (x * y) = inv y * inv x) →
      (∀ x : A, inv (inv x) = x) → (∀ r : R, inv (algebraMap R A r) = algebraMap R A r) →
      ∃ G : Subgroup Aˣ, (G : Set Aˣ) = GU R A inv ∧
        (Function.Injective (algebraMap R A) →
          ∃ ν : G →* Rˣ,
            (∀ x : G, ((x : Aˣ) : A) * inv ((x : Aˣ) : A) = algebraMap R A (ν x : R)) ∧
            (∀ x : G, x ∈ ν.ker ↔ ((x : Aˣ) : A) * inv ((x : Aˣ) : A) = 1))) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ), 0 ≤ c →
      M * M.conjTranspose = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
      Complex.normSq M.det = c ^ 2 ∧ (c = 1 → ‖M.det‖ = 1)) ∧
    (∀ (n a : ℕ), 1 ≤ n → (n * a = n ↔ a = 1)) ∧
    (∀ (ι : Type) (s : Finset ι) (n : ℕ) (a : ι → ℕ),
      ∑ i ∈ s, n * a i = n * ∑ i ∈ s, a i) := by
  sorry

end OMA.S_mo_67948
