import Mathlib

/-!
# Characteristic Cycles and Non-Acyclicity Classes: Chern-Segre Inversion and Elementary Additivity

Source: https://arxiv.org/abs/2610.25732
(Kaicheng Bao, "Characteristic cycles and non-acyclicity classes for constructible etale
sheaves": Proposition `prop:geoNA-elementary` (vanishing and additivity on distinguished
triangles), equations `eq:auto-009` and `eq:auto-010` (Chern polynomial and inverse total
Segre series), and equation `eq:projective-characteristic-polynomial` (coefficient
extraction for `b_j`).)

Conventions mapped to Mathlib:
- Over any commutative ring `R`, the reversed Chern polynomial
  `c_tilde(u) = ∑_{i=0}^d c_i u^i` with `c_0 = 1` lives in `PowerSeries R`; the Segre
  inversion identity `1 / c_t(V) = t^{-d} ∑_{a ≥ 0} s_a(V) t^{-a}` (`eq:auto-010`) is
  formalized as the unique inverse `s ∈ PowerSeries R` satisfying `c_tilde * s = 1`,
  together with the exact convolution recurrence `s_0 = 1` and
  `∑_{i=0}^{min k d} c_i s_{k-i} = 0` for `k ≥ 1`, as well as the monic degree-`d`
  polynomial form `c_t(V) = ∑_{i=0}^d c_i t^{d-i}`.
- Equation `eq:projective-characteristic-polynomial` is formalized in `Polynomial R` as
  the unique coefficient identities `b_n = Γ` and `b_j = c_{n-j} + β_j` for `j < n`.
- Proposition `prop:geoNA-elementary`(3) is formalized for any additive invariant on an
  abelian group satisfying `cc(F) = cc(F') + cc(F'')` on triangles and `cc(0) = 0`.

Not stated:
- Etale sheaves, singular supports `SS(F)`, Saito's characteristic cycles `CC(F)`, Chow
  groups, bivariant intersection theory, projective bundle pushforwards, Milnor formulas
  (Theorem `thm:SMF` / `thmqafmil`), and specialization compatibility (Theorem `spcycommthm`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2610_25732

noncomputable def chernPoly {R : Type} [CommRing R] (d : ℕ) (c : ℕ → R) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ (d - i)

noncomputable def chernRev {R : Type} [CommRing R] (d : ℕ) (c : ℕ → R) : PowerSeries R :=
  ∑ i ∈ Finset.range (d + 1), PowerSeries.C (c i) * PowerSeries.X ^ i

def MainClaim : Prop :=
  (∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R),
    c 0 = 1 →
    (chernPoly d c).Monic ∧
    (chernPoly d c).natDegree = d ∧
    (∃! s : PowerSeries R, chernRev d c * s = 1) ∧
    (∀ s : PowerSeries R, chernRev d c * s = 1 →
      PowerSeries.coeff 0 s = 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ i ∈ Finset.range (min k d + 1), c i * PowerSeries.coeff (k - i) s = 0)) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ) (b c β : ℕ → R) (Γ : R),
    c 0 = Γ →
    (∑ j ∈ Finset.range (n + 1), Polynomial.C (b j) * Polynomial.X ^ j =
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i)) +
      ∑ j ∈ Finset.range n, Polynomial.C (β j) * Polynomial.X ^ j) →
    b n = Γ ∧ ∀ j : ℕ, j < n → b j = c (n - j) + β j) ∧
  (∀ (Obj A : Type) [AddCommGroup A] (cc : Obj → A) (zero : Obj)
    (tri : Obj → Obj → Obj → Prop),
    cc zero = 0 →
    (∀ x y z : Obj, tri x y z → cc y = cc x + cc z) →
    (∀ x y z : Obj, tri x y z → cc x = 0 → cc y = cc z) ∧
    (∀ x y z : Obj, tri x y z → cc z = 0 → cc y = cc x) ∧
    (∀ (k : ℕ) (F : ℕ → Obj) (G : ℕ → Obj),
      F 0 = zero →
      (∀ i : ℕ, i < k → tri (F i) (F (i + 1)) (G i)) →
      cc (F k) = ∑ i ∈ Finset.range k, cc (G i)))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2610_25732
