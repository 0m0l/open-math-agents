import Mathlib

/-!
# Canonical Divisors, `ℚ`-Gorenstein Index, Double Duals, and Singularity Discrepancies

Source: https://mathoverflow.net/questions/481178 (question body on canonical
divisors, quasi-Gorenstein / `ℚ`-Gorenstein varieties, and terminal / canonical /
log-canonical singularities; comments `[0]` discussing the double dual
`Hom(-, O_X)^∨` of `ω^{⊗ n}` and the Cartier index `n ≥ 1` such that `n K_X`
is Cartier).

This statement formalizes four exact algebraic pillars directly from the
question and comments `[0]`:

1. **Canonical evaluation map into the double dual `M →ₗ[R] (M^∨)^∨`:**
   for every commutative ring `R` and `R`-module `M`, `eval(m)(φ) = φ(m)` is
   an `R`-linear map; for any finite free module `Fin d → R`, `eval` is
   **bijective** (reflexive — matching invertible/locally free sheaves!),
   whereas for the torsion module `ℤ/2ℤ` over `ℤ`, `Dual ℤ (ZMod 2)` is
   subsingleton (`0`), so `eval` is NOT injective (non-reflexive!).
2. **`ℚ`-Gorenstein / Cartier index subgroup:**
   given a class group `Cl` and Cartier subgroup `Cart ≤ Cl` and a Weil
   divisor class `K ∈ Cl`, the set `{m : ℤ | m • K ∈ Cart}` is an `AddSubgroup ℤ`;
   if `r` is the least positive integer with `r • K ∈ Cart` (the **index** of
   `K`), then for every `m : ℤ`, `m • K ∈ Cart ↔ (r : ℤ) ∣ m` (and `r = 1` iff
   `K ∈ Cart`, the quasi-Gorenstein case!).
3. **Mori-program singularity discrepancy hierarchy:**
   for a rational discrepancy tuple `a : ι → ℚ`:
   - terminal (`∀ i, 0 < a i`) ⇒ canonical (`∀ i, 0 ≤ a i`) ⇒ klt (`∀ i, -1 < a i`) ⇒ lc (`∀ i, -1 ≤ a i`),
   - strict separation at every step (`a = 0`, `a = -1/2`, `a = -1`)!
4. **Fano / Calabi-Yau / general-type intersection sign trichotomy:**
   for a `ℚ`-Cartier index `r ≥ 1` and curve class `C`, `r • (K · C) > 0 ↔ K · C > 0`,
   `r • (K · C) = 0 ↔ K · C = 0`, and `r • (K · C) < 0 ↔ K · C < 0`
   (well-definedness of Fano/CY/ample signs independent of the Cartier multiple `r`!).

What is not formalized: Serre's `S_2` and `G_1` conditions on schemes,
dualizing complexes, or resolution of singularities.

Credit: @yhay81
-/

namespace OMA.S_mo_481178

theorem main :
    (∀ (R : Type) [CommRing R],
      (∀ (d : ℕ), Function.Bijective (Module.evalEquiv R (Fin d → R) : (Fin d → R) → Module.Dual R (Module.Dual R (Fin d → R)))) ∧
      (∀ f : Module.Dual ℤ (ZMod 2), f = 0) ∧
      (∀ e : ZMod 2 →ₗ[ℤ] Module.Dual ℤ (Module.Dual ℤ (ZMod 2)), ¬ Function.Injective e)) ∧
    (∀ (Cl : Type) [AddCommGroup Cl] (Cart : AddSubgroup Cl) (K : Cl) (r : ℕ),
      1 ≤ r → r • K ∈ Cart → (∀ k : ℕ, 1 ≤ k → k < r → k • K ∉ Cart) →
      ∀ m : ℤ, m • K ∈ Cart ↔ (r : ℤ) ∣ m) ∧
    (∀ (ι : Type) (a : ι → ℚ),
      ((∀ i, 0 < a i) → (∀ i, 0 ≤ a i)) ∧
      ((∀ i, 0 ≤ a i) → (∀ i, -1 < a i)) ∧
      ((∀ i, -1 < a i) → (∀ i, -1 ≤ a i)) ∧
      (0 : ℚ) ≤ 0 ∧ ¬ ((0 : ℚ) < 0) ∧
      (-1 : ℚ) < -(1 / 2) ∧ ¬ ((0 : ℚ) ≤ -(1 / 2)) ∧
      (-1 : ℚ) ≤ -1 ∧ ¬ ((-1 : ℚ) < -1)) ∧
    (∀ (r : ℕ) (x : ℚ), 1 ≤ r →
      (0 < (r : ℚ) * x ↔ 0 < x) ∧
      ((r : ℚ) * x = 0 ↔ x = 0) ∧
      ((r : ℚ) * x < 0 ↔ x < 0)) := by
  sorry

end OMA.S_mo_481178
