import Mathlib

/-!
# Faa di Bruno formula and genus-one open Gelfand-Dickey dispersion expansion (arXiv:2211.16302)

Source: https://arxiv.org/abs/2211.16302
Main reference: Section 4, Lemma at `prediction_for_higher_genus.tex:656-696`
(equations `eq:open GD in genus 1`, `eq:open GD,genus 1,tmp1`, `eq:open GD,genus 1,tmp2`,
and the Faa di Bruno identity and `epsilon`-expansion inside its proof).

Conventions mapped to Mathlib:
- `A` is any commutative `Q`-algebra equipped with a `Q`-linear derivation
  `D : Derivation Q A A` (modeling `d_x` on `C[[T_*]]`).
- `expDerivSeq D phi : N -> A` defines the logarithmic-derivative sequence
  `B_0 = 1`, `B_{i+1} = D (B_i) + D phi * B_i`, modeling `d_x^i(e^phi) / e^phi`
  (and proved to satisfy `D^[i] u = B_i * u` whenever `D u = D phi * u`, e.g.,
  `u = PowerSeries.exp Q` with `phi = PowerSeries.X`).
- Formal Laurent series in `epsilon` are modeled by `HahnSeries Z A`, where
  `HahnSeries.single k a` represents `a * epsilon^k`, `coeff` reads coefficients,
  and `extDeriv D` extends `D` coefficientwise to `HahnSeries Z A`.
- A partition of `i` into positive parts is represented as `m : Fin i -> N` with
  `sum_{j : Fin i} (j.1 + 1) * m j = i`, matching `m_1, m_2, ... >= 0` with
  `sum j * m_j = i` (since any `m_j > 0` forces `j <= i`).
- `R_i(epsilon) = sum_{j >= 0} R_{i,j} epsilon^{i - a + j}` is modeled as any
  `R : Fin (a + 1) -> HahnSeries Z A` satisfying `forall k < i - a, (R i).coeff k = 0`.
  Setting `P0 = sum_{i=0}^a (R i).coeff (i - a) * X^i` and
  `P1 = sum_{i=0}^a (R i).coeff (i - a + 1) * X^i` in `Polynomial A`, the `epsilon^0`
  coefficient equals `D phi1 * P0'(D phi0) + (D^2 phi0 / 2) * P0''(D phi0) + P1(D phi0)`.
- For `i = 0` and `i = 1`, the paper's shorthand `i(i-1)/2 * z^{i-2}` evaluates to `0`
  (matching `(X^i)'' = 0` for `i < 2`), and `i * z^{i-1}` evaluates to `0` for `i = 0`
  (matching `(X^0)' = 0`).

What is formalized:
1. Differential characterization: if `u : A` satisfies `D u = D phi * u`, then
   `D^[i] u = expDerivSeq D phi i * u` for all `i : N`.
2. Faa di Bruno formula for `expDerivSeq D phi i` for all `i : N` over any
   commutative `Q`-algebra `A` with derivation `D`.
3. `epsilon`-expansion of `expDerivSeq (extDeriv D) phi i` for any
   `phi : HahnSeries Z A` with `forall k < -1, phi.coeff k = 0` (giving exact
   vanishing for `k < -i`, and exact formulas for `k = -i` and `k = -i + 1`).
4. The genus-one open Gelfand-Dickey coefficient formula (`eq:open GD,genus 1,tmp2`
   and `eq:open GD in genus 1`): for all `a >= 1` and `R_i` with `ord_eps(R_i) >= i - a`,
   the `epsilon^0` coefficient of `epsilon^{a-1} * sum_{i=0}^a R_i * expDerivSeq (extDeriv D) phi i`
   equals `(D phi1) * P0'(D phi0) + (1/2) * (D^2 phi0) * P0''(D phi0) + P1(D phi0)`.
5. Concrete instantiation on `PowerSeries Q` with `D = PowerSeries.derivative Q` and
   `u = PowerSeries.exp Q`, `phi = PowerSeries.X`.

Not formalized here: the identification of `P1(z)` with
`(L_0^{a/r})_{+,1} + (a/r) (L_0^{a/r - 1} L_1)_+` from the fractional-power calculus of
the specific Gelfand-Dickey operator `L` (stated in the final two lines of the proof).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2211_16302

open scoped Classical

/-- Recursive definition of `B_i(φ) = ∂_x^i(e^φ) / e^φ` in any differential algebra `(A, D)`. -/
def expDerivSeq {A : Type} [CommRing A] (D : A → A) (φ : A) : ℕ → A
  | 0 => 1
  | i + 1 => D (expDerivSeq D φ i) + D φ * expDerivSeq D φ i

/-- Coefficientwise application of a `ℚ`-derivation to a `HahnSeries ℤ A`. -/
noncomputable def extDerivFun {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (f : HahnSeries ℤ A) : HahnSeries ℤ A where
  coeff k := D (f.coeff k)
  isPWO_support' := by
    refine f.isPWO_support.mono fun k hk => ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro h0
    rw [h0, map_zero] at hk
    exact hk rfl

/-- Coefficientwise extension of a `ℚ`-derivation `D : Derivation ℚ A A` to `HahnSeries ℤ A`. -/
noncomputable def extDeriv {A : Type} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) :
    Derivation ℚ (HahnSeries ℤ A) (HahnSeries ℤ A) where
  toFun := extDerivFun D
  map_add' f g := by
    ext k
    exact map_add D (f.coeff k) (g.coeff k)
  map_smul' q f := by
    ext k
    have hc : algebraMap ℚ (HahnSeries ℤ A) q = HahnSeries.single (0 : ℤ) (algebraMap ℚ A q) := by
      rw [HahnSeries.algebraMap_apply', IsScalarTower.algebraMap_apply ℚ A (PowerSeries A) q]
      exact HahnSeries.ofPowerSeries_C (algebraMap ℚ A q)
    simp only [extDerivFun, RingHom.id_apply]
    rw [Algebra.smul_def, hc, HahnSeries.coeff_single_mul, sub_zero,
      HahnSeries.coeff_smul, ← Algebra.smul_def]
    exact D.map_smul q (f.coeff k)
  map_one_eq_zero' := by
    ext k
    change D ((1 : HahnSeries ℤ A).coeff k) = 0
    by_cases hk : k = 0
    · subst hk; simp [HahnSeries.coeff_one]
    · simp [HahnSeries.coeff_one, hk]
  leibniz' f g := by
    ext k
    change D ((f * g).coeff k) = (f * extDerivFun D g).coeff k + (g * extDerivFun D f).coeff k
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
    calc ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
            D (f.coeff ij.1 * g.coeff ij.2)
        = (∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
            f.coeff ij.1 * D (g.coeff ij.2)) +
          (∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
            g.coeff ij.2 * D (f.coeff ij.1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      _ = (∑ ij ∈ Finset.antidiagonal f.isPWO_support (extDerivFun D g).isPWO_support k,
            f.coeff ij.1 * (extDerivFun D g).coeff ij.2) +
          (∑ ij ∈ Finset.antidiagonal g.isPWO_support (extDerivFun D f).isPWO_support k,
            g.coeff ij.1 * (extDerivFun D f).coeff ij.2) := by
          congr 1
          · refine (Finset.sum_subset ?_ ?_).symm
            · intro ij hij
              rw [Finset.mem_antidiagonal] at hij ⊢
              refine ⟨hij.1, ?_, hij.2.2⟩
              intro h0
              exact hij.2.1 (by
                change D (g.coeff ij.2) = 0
                rw [show g.coeff ij.2 = 0 from h0, map_zero])
            · intro ij hij hnot
              rw [Finset.mem_antidiagonal] at hij hnot
              have h0 : D (g.coeff ij.2) = 0 := by
                by_contra hne
                exact hnot ⟨hij.1, hne, hij.2.2⟩
              rw [h0, mul_zero]
          · have hswap :
                ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support k,
                  g.coeff ij.2 * D (f.coeff ij.1) =
                ∑ ij ∈ Finset.antidiagonal g.isPWO_support f.isPWO_support k,
                  g.coeff ij.1 * D (f.coeff ij.2) := by
              refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro ij hij
                rw [Finset.mem_antidiagonal] at hij ⊢
                exact ⟨hij.2.1, hij.1, by rw [add_comm]; exact hij.2.2⟩
              · intro a _ b _ h
                cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
              · intro ij hij
                rw [Finset.mem_antidiagonal] at hij
                exact ⟨(ij.2, ij.1), Finset.mem_antidiagonal.mpr
                  ⟨hij.2.1, hij.1, by rw [add_comm]; exact hij.2.2⟩, rfl⟩
            rw [hswap]
            refine (Finset.sum_subset ?_ ?_).symm
            · intro ij hij
              rw [Finset.mem_antidiagonal] at hij ⊢
              refine ⟨hij.1, ?_, hij.2.2⟩
              intro h0
              exact hij.2.1 (by
                change D (f.coeff ij.2) = 0
                rw [show f.coeff ij.2 = 0 from h0, map_zero])
            · intro ij hij hnot
              rw [Finset.mem_antidiagonal] at hij hnot
              have h0 : D (f.coeff ij.2) = 0 := by
                by_contra hne
                exact hnot ⟨hij.1, hne, hij.2.2⟩
              rw [h0, mul_zero]

/-- The finite set of multiplicity vectors `m : Fin i → ℕ` with `∑ j, (j + 1) * m j = i`. -/
noncomputable def partitionsOf (i : ℕ) : Finset (Fin i → ℕ) :=
  (Fintype.piFinset fun _ : Fin i => Finset.range (i + 1)).filter
    (fun m => ∑ j : Fin i, (j.1 + 1) * m j = i)

/-- The Faa di Bruno sum `i! * ∑_{∑ (j+1) m_j = i} ∏_{j} (D^{j+1} φ)^{m_j} / ((j+1)!^{m_j} m_j!)`. -/
noncomputable def faaDiBruno {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (φ : A) (i : ℕ) : A :=
  ((i.factorial : ℚ) •
    ∑ m ∈ partitionsOf i,
      ∏ j : Fin i,
        (((Nat.factorial (j.1 + 1)) ^ (m j) * Nat.factorial (m j) : ℕ) : ℚ)⁻¹ •
          (D^[j.1 + 1] φ) ^ (m j))

/-- Main statement capturing the Faa di Bruno formula, its `ε`-expansion, and the
genus-one open Gelfand-Dickey dispersion formula from arXiv:2211.16302. -/
theorem main :
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) (φ u : A),
      D u = D φ * u →
      ∀ i : ℕ, D^[i] u = expDerivSeq D φ i * u) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) (φ : A) (i : ℕ),
      expDerivSeq D φ i = faaDiBruno D φ i) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
      (φ : HahnSeries ℤ A),
      (∀ k : ℤ, k < -1 → φ.coeff k = 0) →
      ∀ i : ℕ,
        (∀ k : ℤ, k < -(i : ℤ) → (expDerivSeq (extDerivFun D) φ i).coeff k = 0) ∧
        (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ)) = (D (φ.coeff (-1))) ^ i ∧
        (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ) + 1) =
          (i : ℚ) • ((D (φ.coeff (-1))) ^ (i - 1) * D (φ.coeff 0)) +
          (((i * (i - 1) : ℕ) : ℚ) / 2) •
            ((D (φ.coeff (-1))) ^ (i - 2) * (D (D (φ.coeff (-1)))))) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
      (φ : HahnSeries ℤ A) (a : ℕ), 1 ≤ a →
      (∀ k : ℤ, k < -1 → φ.coeff k = 0) →
      ∀ (R : Fin (a + 1) → HahnSeries ℤ A),
      (∀ i : Fin (a + 1), ∀ k : ℤ, k < (i.1 : ℤ) - (a : ℤ) → (R i).coeff k = 0) →
      let P0 : Polynomial A :=
        ∑ i : Fin (a + 1), Polynomial.C ((R i).coeff ((i.1 : ℤ) - (a : ℤ))) * Polynomial.X ^ i.1
      let P1 : Polynomial A :=
        ∑ i : Fin (a + 1), Polynomial.C ((R i).coeff ((i.1 : ℤ) - (a : ℤ) + 1)) * Polynomial.X ^ i.1
      let z : A := D (φ.coeff (-1))
      (HahnSeries.single ((a : ℤ) - 1) (1 : A) *
        ∑ i : Fin (a + 1), R i * expDerivSeq (extDerivFun D) φ i.1).coeff 0 =
        D (φ.coeff 0) * (Polynomial.derivative P0).eval z +
        ((1 / 2 : ℚ) • D (D (φ.coeff (-1)))) *
          (Polynomial.derivative (Polynomial.derivative P0)).eval z +
        P1.eval z) ∧
    (∀ i : ℕ,
      (PowerSeries.derivative ℚ)^[i] (PowerSeries.exp ℚ) =
        expDerivSeq (PowerSeries.derivative ℚ) PowerSeries.X i * PowerSeries.exp ℚ) := by
  sorry

end OMA.S_arxiv_2211_16302
