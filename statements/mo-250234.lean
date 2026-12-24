import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs

/-!
# Equality of Hecke L-functions via Induced Artin Characters (MathOverflow 250234)

Formalization of MathOverflow 250234:
https://mathoverflow.net/questions/250234/equality-of-hecke-l-functions

By global class field theory and Artin reciprocity, a finite-order Hecke Grossencharacter $\chi$
on a number field $K_i = L^{H_i}$ inside a finite Galois extension $L/\mathbb{Q}$ with Galois
group $G = \operatorname{Gal}(L/\mathbb{Q})$ has the same $L$-function as the induced Artin
representation $\operatorname{Ind}_{H_i}^G(\chi)$ over $\mathbb{Q}$. Two such Hecke $L$-functions
agree precisely when their induced characters $\operatorname{Ind}_{H_1}^G(\chi_1)$ and
$\operatorname{Ind}_{H_2}^G(\chi_2)$ coincide on $G$.

1. **General Induced Character Theory & Generalized Gassmann Criterion**:
   For any finite group $G$, subgroups $H, H_1, H_2 \le G$, and $1$-dimensional characters over a
   characteristic-$0$ field $K$:
   - $\operatorname{Ind}_H^G(\chi)$ is a class function with degree $\operatorname{Ind}_H^G(\chi)(1) = [G : H]$;
   - Frobenius reciprocity $\langle \operatorname{Ind}_H^G(\chi), \psi \rangle_G = \langle \chi, \psi|_H \rangle_H$ holds for every class function $\psi : G \to K$;
   - $\operatorname{Ind}_{H_1}^G(\chi_1) = \operatorname{Ind}_{H_2}^G(\chi_2)$ if and only if
     $\langle \chi_1, \psi|_{H_1} \rangle_{H_1} = \langle \chi_2, \psi|_{H_2} \rangle_{H_2}$
     for every class function $\psi$ (equivalently, weighted conjugacy-class sums agree), which
     entails $[G : H_1] = [G : H_2]$ and identical Frobenius power-sums $\operatorname{Ind}_{H_1}^G(\chi_1)(g^k) = \operatorname{Ind}_{H_2}^G(\chi_2)(g^k)$ for all $g \in G, k \in \mathbb{N}$.
2. **Infinite Dihedral Family $D_{4(m+1)}$ (including Henri Cohen's $D_4$ Conductor-$55$ Triple at $m = 0$)**:
   For every $m \in \mathbb{N}$ and every characteristic-$0$ field $K$ containing $\iota$ with
   $\iota^2 = -1$, there exist three pairwise distinct index-$2$ subgroups
   $H_1, H_2, H_3 \le D_{4m+4}$ with a character $\chi_1$ of order $4$ on $H_1$ and quadratic
   characters $\chi_2, \chi_3$ on $H_2, H_3$ having the same irreducible induced character
   ($\langle \rho, \rho \rangle = 1$).
3. **Abelian Rigidity**:
   If $G$ is a finite abelian group, then $\operatorname{Ind}_{H_1}^G(\chi_1) = \operatorname{Ind}_{H_2}^G(\chi_2)$
   forces $H_1 = H_2$ and $\chi_1 = \chi_2$, showing that non-trivial equalities of Hecke
   $L$-functions require a non-abelian Galois closure.
-/

namespace OMA.S_mo_250234

/-- The induced character $\operatorname{Ind}_H^G(\chi)$ of a $1$-dimensional character
$\chi : H \to K^\times$ on a finite group $G$. -/
noncomputable def indChar {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] (H : Subgroup G) (χ : H →* Kˣ) (g : G) : K := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  exact ((Nat.card H : K)⁻¹) *
    ∑ x : G, if h : x * g * x⁻¹ ∈ H then ((χ ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0

/-- A function $\psi : G \to K$ is a class function if it is invariant under conjugation. -/
def IsClassFunction {G : Type*} [Group G] {K : Type*} (ψ : G → K) : Prop :=
  ∀ t g : G, ψ (t * g * t⁻¹) = ψ g

/-- The normalized bilinear pairing $\langle \varphi, \psi \rangle_G = \frac{1}{|G|} \sum_{g \in G} \varphi(g)\psi(g^{-1})$. -/
noncomputable def charInner {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] (φ ψ : G → K) : K := by
  letI : Fintype G := Fintype.ofFinite G
  exact ((Nat.card G : K)⁻¹) * ∑ g : G, φ g * ψ g⁻¹

/-- Main theorem for MathOverflow 250234:
1. General induced character properties (class-function invariance, degree formula, Frobenius
   reciprocity) and the generalized Gassmann criterion for equality of induced characters over any
   finite group $G$ and characteristic-$0$ field $K$.
2. For every $m \in \mathbb{N}$ and characteristic-$0$ field $K$ with $\iota^2 = -1$, existence of
   three pairwise distinct index-$2$ subgroups of $D_{4m+4}$ with one order-$4$ character and two
   quadratic characters sharing the same irreducible induced character (realizing Henri Cohen's
   conductor-$55$ three-way equality at $m = 0$).
3. Abelian rigidity: in any finite abelian group, equal induced characters force equal subgroups
   and equal characters. -/
theorem main :
    (∀ {G : Type*} [Group G] [Finite G] {K : Type*} [Field K] [CharZero K],
      (∀ (H : Subgroup G) (χ : H →* Kˣ),
        IsClassFunction (indChar H χ) ∧
        indChar H χ 1 = (H.index : K) ∧
        ∀ ψ : G → K, IsClassFunction ψ →
          charInner (indChar H χ) ψ =
            charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h)) ∧
      (∀ (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ),
        (indChar H₁ χ₁ = indChar H₂ χ₂ ↔
          ∀ ψ : G → K, IsClassFunction ψ →
            charInner (fun h : H₁ => ((χ₁ h : Kˣ) : K)) (fun h : H₁ => ψ h) =
              charInner (fun h : H₂ => ((χ₂ h : Kˣ) : K)) (fun h : H₂ => ψ h)) ∧
        (indChar H₁ χ₁ = indChar H₂ χ₂ →
          H₁.index = H₂.index ∧
          ∀ (g : G) (k : ℕ), indChar H₁ χ₁ (g ^ k) = indChar H₂ χ₂ (g ^ k)))) ∧
    (∀ (m : ℕ) {K : Type*} [Field K] [CharZero K] (ι : K), ι ^ 2 = -1 →
        ∃ (H₁ H₂ H₃ : Subgroup (DihedralGroup (4 * m + 4)))
          (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) (χ₃ : H₃ →* Kˣ),
          H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ ∧
          H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 ∧
          (∃ h : H₁, ((χ₁ h : Kˣ) : K) ^ 2 = -1) ∧
          ((∀ h : H₂, χ₂ h ^ 2 = 1) ∧ ∃ h : H₂, χ₂ h ≠ 1) ∧
          ((∀ h : H₃, χ₃ h ^ 2 = 1) ∧ ∃ h : H₃, χ₃ h ≠ 1) ∧
          indChar H₁ χ₁ = indChar H₂ χ₂ ∧
          indChar H₂ χ₂ = indChar H₃ χ₃ ∧
          charInner (indChar H₁ χ₁) (indChar H₁ χ₁) = 1) ∧
    (∀ {G : Type*} [CommGroup G] [Finite G] {K : Type*} [Field K] [CharZero K]
        (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ),
      indChar H₁ χ₁ = indChar H₂ χ₂ →
        H₁ = H₂ ∧ ∀ (g : G) (h₁ : g ∈ H₁) (h₂ : g ∈ H₂), χ₁ ⟨g, h₁⟩ = χ₂ ⟨g, h₂⟩) := by
  sorry

end OMA.S_mo_250234
