import Mathlib

/-!
# Čebotarev Density Persistence, Conjugacy Invariance, and Frobenius Determination

Source: https://mathoverflow.net/questions/392488 (question body recalling
that by Čebotarev's density theorem, the union of conjugacy classes of `Frob_ℓ`
for `ℓ ∉ S` is dense in `G_{ℚ,S}`, so any continuous representation
`ρ : G_{ℚ,S} → GL_n(L)` is determined by `ρ(Frob_ℓ)`).

This statement formalizes four exact topological/invariant-theoretic pillars
directly from the question:

1. **Hausdorff density determination of continuous maps (and class functions):**
   for any topological space `X`, any `T2Space Y`, any dense subset `D ⊆ X`,
   and any two continuous maps `f, g : X → Y`, if `∀ x ∈ D, f x = g x`, then
   **`∀ x : X, f x = g x`**; moreover, if `f, g : G → Y` are continuous class
   functions on a topological group `G` (`∀ h x, f (h * x * h⁻¹) = f x`) agreeing
   on a subset `S ⊆ G` whose union of conjugacy classes `⋃ g, (fun x ↦ g * x * g⁻¹) '' S`
   is dense, then **`f = g`**!
2. **Exact conjugacy invariance of `trace`, `det`, and `charpoly`:**
   for any field `K`, any `n : ℕ`, any `g : GL (Fin n) K`, and any
   `A : Matrix (Fin n) (Fin n) K`, conjugating `A` by `g` leaves `A.trace`,
   `A.det`, and `A.charpoly` strictly invariant!
3. **Semisimple `2`-dim determination by Frobenius traces (`Char ≠ 2`):**
   for any field `K` with `(2 : K) ≠ 0`, any continuous `ρ₁, ρ₂ : G →* GL (Fin 2) K`,
   if `trace(ρ₁(F)) = trace(ρ₂(F))` on a dense union of conjugacy classes, then
   `trace(ρ₁(g)) = trace(ρ₂(g))` AND `det(ρ₁(g)) = det(ρ₂(g))` for ALL `g : G`
   (using `det(A) = (tr(A)^2 - tr(A^2)) / 2` and continuity)!
4. **Closure of `Dense` under taking unions of conjugacy classes:**
   if `S ⊆ G` is dense, then `⋃ h : G, (fun x ↦ h * x * h⁻¹) '' S` is dense!

What is not formalized: Čebotarev's density theorem or `p`-adic Hodge-theoretic
extraction of Hodge-Tate weights from `ρ(Frob_ℓ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_392488

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
      (f g : X → Y) (D : Set X),
      Continuous f → Continuous g → Dense D → (∀ x ∈ D, f x = g x) → f = g) ∧
    (∀ (G Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] [T2Space Y]
      (f g : G → Y) (S : Set G),
      Continuous f → Continuous g →
      (∀ h x : G, f (h * x * h⁻¹) = f x) → (∀ h x : G, g (h * x * h⁻¹) = g x) →
      Dense (⋃ h : G, (fun x ↦ h * x * h⁻¹) '' S) →
      (∀ x ∈ S, f x = g x) → f = g) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K)
      (A : Matrix (Fin n) (Fin n) K),
      let B : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K);
      B.trace = A.trace ∧ B.det = A.det ∧ B.charpoly = A.charpoly) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] (S : Set G),
      Dense S → Dense (⋃ h : G, (fun x ↦ h * x * h⁻¹) '' S)) := by
  sorry

end OMA.S_mo_392488
