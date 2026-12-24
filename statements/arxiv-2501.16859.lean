import Mathlib

/-!
# Simply connected truncation criterion for shifted quantum affine algebras

Source: https://arxiv.org/abs/2501.16859
(David Hernandez and Huafeng Zhang,
*Jordan-Hölder property for shifted quantum affine algebras*).
Formalization of Lemma `lem: simply connected truncation` (Section 3.2,
`Simply connected truncations and intermediate truncations`), including the
deformed-Cartan-matrix uniqueness step (`GKLO Lemma 2.1`) used in its proof.

Statement summary:
Let `I` be a finite Dynkin node set, `S` a nontrivial commutative ring, `c` a
generalized Cartan matrix (`c i i = 2`, `c j i ≤ 0` for `j ≠ i`) invertible over
`ℚ`, and `q : I → Sˣ` quantum parameters whose deformed Cartan matrices
`deformedCartan c q k` and `deformedCartan c q⁻¹ k` are invertible over `S` for
every `k ≥ 1` (i.e., have unit determinant). Let `m n : I → ℤ` (`n i ≥ 0`), let
`P i ∈ S[z]` be polynomials of degree `n i` with invertible constant term and
leading coefficient, and let `A i ∈ S[z]` be polynomials with constant term `1`
and invertible leading coefficient (write `t i := (A i).natDegree`). Let
`phiPlus i, Aplus i ∈ S⟦z⟧` and `phiMinus i, Aminus i ∈ S⟦w⟧` (`w = z⁻¹`) be the
images under `f : U_μ^0 → S` of the Cartan and modified A-series (with
`constantCoeff (Aplus i) = constantCoeff (Aminus i) = 1`,
`constantCoeff (phiPlus i) = phiPlus0 i ∈ Sˣ`,
`constantCoeff (phiMinus i) = phiMinus0 i ∈ Sˣ`), satisfying the positive and
negative GKLO factorizations `hGKLO_plus`, `hGKLO_minus`.

Assume hypothesis `(*)`: around `z = 0` and around `z = ∞` (in `w = z⁻¹`,
cleared of negative powers), `phiPlus i` and `z^{m_i} phiMinus i` agree with the
same rational function built from `P i` and `A i`. Then:
1. `(μ, P)` is truncatable: `t i = (A i).natDegree ∈ ℕ` is the unique rational
   solution to `∑ j, c j i * t j = n i - m i`;
2. `f(A_{i,k}^+) = (A i).coeff k` for all `k` (hence `0` for `k > t i`), and
   `f(A_{i,k}^-) = f(A_{i,-t_i}^-) * f(A_{i,k+t_i}^+)` for all `k : ℤ` (with
   `f(A_{i,-t_i}^-) = ((A i).coeff (t i))⁻¹`), establishing both polynomiality
   and Eq. `(truncation: poly)`;
3. Eq. `(truncation: simply connected)`:
   `P_{i,n_i} phi_{i,0}^+ ∏_{c_{ji}<0} (A_{j,t_j}^+ q_j^{t_j})^{-c_{ji}} =
    P_{i,0} phi_{i,m_i}^- (A_{i,t_i}^+ q_i^{t_i})^2`.

Conventions mapped to Mathlib:
- Formal series in `z` and in `w = z⁻¹` are both modeled via `PowerSeries S`.
- `revPoly P d` computes `w^d P(w⁻¹) = ∑_{r ≤ d} P.coeff (d - r) w^r`.
- `coeffZpos F k` reads the `z^k` coefficient of `F ∈ S⟦z⟧` (`0` for `k < 0`),
  and `coeffZneg F k` reads the `z^k` coefficient of `F ∈ S⟦z⁻¹⟧` (`0` for `k > 0`).
- Not formalized here: the generators-and-relations presentation of the shifted
  quantum affine algebra `U_μ(ĝ)` or its quotient map `π₁` (those belong to the
  subsequent corollary `cor: truncation criterion`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2501_16859

noncomputable def revPoly {S : Type} [CommRing S] (P : Polynomial S) (d : ℕ) : Polynomial S :=
  ∑ r ∈ Finset.range (d + 1), Polynomial.C (P.coeff (d - r)) * Polynomial.X ^ r

noncomputable def deformedCartan {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    (c : I → I → ℤ) (q : I → Sˣ) (k : ℕ) : Matrix I I S :=
  Matrix.of fun i j =>
    if j = i then (1 : S) + ((q i ^ (2 * k) : Sˣ) : S)
    else if c j i < 0 then
      -∑ t ∈ Finset.Icc 1 (c j i).natAbs, ((q j ^ ((c j i + 2 * (t : ℤ)) * (k : ℤ)) : Sˣ) : S)
    else 0

noncomputable def gkloRhs {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    (c : I → I → ℤ) (q : I → Sˣ) (B : I → PowerSeries S) (i : I) : PowerSeries S :=
  ∏ j ∈ Finset.univ.filter (fun j => c j i < 0),
    ∏ t ∈ Finset.Icc 1 (c j i).natAbs,
      PowerSeries.rescale ((q j ^ (c j i + 2 * (t : ℤ)) : Sˣ) : S) (B j)

noncomputable def leadFactor {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    (c : I → I → ℤ) (q : I → Sˣ) (aLead : I → Sˣ) (deg : I → ℕ) (i : I) : Sˣ :=
  (∏ j ∈ Finset.univ.filter (fun j => c j i < 0),
    (aLead j * q j ^ deg j) ^ (c j i).natAbs) *
  ((aLead i * q i ^ deg i) ^ 2)⁻¹

noncomputable def coeffZpos {S : Type} [CommRing S] (F : PowerSeries S) (k : ℤ) : S :=
  if 0 ≤ k then PowerSeries.coeff k.toNat F else 0

noncomputable def coeffZneg {S : Type} [CommRing S] (F : PowerSeries S) (k : ℤ) : S :=
  if k ≤ 0 then PowerSeries.coeff (-k).toNat F else 0

theorem main :
    ∀ (I : Type) [Fintype I] [DecidableEq I]
      (S : Type) [CommRing S] [Nontrivial S]
      (c : I → I → ℤ)
      (_hcdiag : ∀ i : I, c i i = 2)
      (_hcoff : ∀ i j : I, i ≠ j → c j i ≤ 0)
      (_hcdet : (Matrix.of fun i j : I => (c j i : ℚ)).det ≠ 0)
      (q : I → Sˣ)
      (_hdet : ∀ k : ℕ, 0 < k → IsUnit (deformedCartan c q k).det)
      (_hdet_inv : ∀ k : ℕ, 0 < k → IsUnit (deformedCartan c (fun i => (q i)⁻¹) k).det)
      (m n : I → ℤ)
      (_hn : ∀ i : I, 0 ≤ n i)
      (P : I → Polynomial S)
      (P0 Pl : I → Sˣ)
      (_hP0 : ∀ i : I, (P i).coeff 0 = (P0 i : S))
      (_hPdeg : ∀ i : I, (P i).natDegree = (n i).toNat)
      (_hPl : ∀ i : I, (P i).coeff (n i).toNat = (Pl i : S))
      (A : I → Polynomial S)
      (ALead : I → Sˣ)
      (_hA0 : ∀ i : I, (A i).coeff 0 = 1)
      (_hALead : ∀ i : I, (A i).coeff (A i).natDegree = (ALead i : S))
      (phiPlus0 phiMinus0 : I → Sˣ)
      (phiPlus phiMinus Aplus Aminus : I → PowerSeries S)
      (_hpp0 : ∀ i : I, PowerSeries.constantCoeff (phiPlus i) = (phiPlus0 i : S))
      (_hpm0 : ∀ i : I, PowerSeries.constantCoeff (phiMinus i) = (phiMinus0 i : S))
      (_hAp0 : ∀ i : I, PowerSeries.constantCoeff (Aplus i) = 1)
      (_hAm0 : ∀ i : I, PowerSeries.constantCoeff (Aminus i) = 1)
      (_hGKLO_plus : ∀ i : I,
        phiPlus i * (Aplus i * PowerSeries.rescale (((q i) ^ 2 : Sˣ) : S) (Aplus i)) =
          PowerSeries.C ((phiPlus0 i * (P0 i)⁻¹ : Sˣ) : S) * (P i).toPowerSeries *
            gkloRhs c q Aplus i)
      (_hGKLO_minus : ∀ i : I,
        phiMinus i * (Aminus i * PowerSeries.rescale (((q i)⁻¹ ^ 2 : Sˣ) : S) (Aminus i)) =
          PowerSeries.C ((phiMinus0 i * (Pl i)⁻¹ : Sˣ) : S) *
            (revPoly (P i) (n i).toNat).toPowerSeries *
            gkloRhs c (fun j => (q j)⁻¹) Aminus i)
      (_hstar_plus : ∀ i : I,
        phiPlus i * ((A i).toPowerSeries *
            PowerSeries.rescale (((q i) ^ 2 : Sˣ) : S) (A i).toPowerSeries) =
          PowerSeries.C ((phiPlus0 i * (P0 i)⁻¹ : Sˣ) : S) * (P i).toPowerSeries *
            gkloRhs c q (fun j => (A j).toPowerSeries) i)
      (_hstar_minus : ∀ i : I,
        let tDeg : I → ℕ := fun j => (A j).natDegree
        let revUnitA : I → PowerSeries S := fun j =>
          PowerSeries.C (((ALead j)⁻¹ : Sˣ) : S) * (revPoly (A j) (tDeg j)).toPowerSeries
        let rhsExp : ℤ := n i - ∑ j : I, c j i * (tDeg j : ℤ)
        ∀ K : ℕ, 0 ≤ (K : ℤ) - m i → 0 ≤ (K : ℤ) - rhsExp →
          PowerSeries.X ^ ((K : ℤ) - m i).toNat *
              (phiMinus i * (revUnitA i *
                PowerSeries.rescale (((q i)⁻¹ ^ 2 : Sˣ) : S) (revUnitA i))) =
            PowerSeries.X ^ ((K : ℤ) - rhsExp).toNat *
              (PowerSeries.C ((phiPlus0 i * (P0 i)⁻¹ * Pl i *
                    leadFactor c q ALead tDeg i * (Pl i)⁻¹ : Sˣ) : S) *
                (revPoly (P i) (n i).toNat).toPowerSeries *
                gkloRhs c (fun j => (q j)⁻¹) revUnitA i)),
    -- (1) Truncatability: t_i = deg A_i is the unique rational solution to ∑ c_{ji} t_j = n_i - m_i.
    (∀ i : I, ∑ j : I, c j i * ((A j).natDegree : ℤ) = n i - m i) ∧
    (∀ t' : I → ℚ, (∀ i : I, ∑ j : I, (c j i : ℚ) * t' j = (n i - m i : ℤ)) →
      ∀ i : I, t' i = ((A i).natDegree : ℚ)) ∧
    -- (2) Identification of A_i^+ with A_i, polynomiality, and Eq. (truncation: poly).
    (∀ (i : I) (k : ℕ), PowerSeries.coeff k (Aplus i) = (A i).coeff k) ∧
    (∀ (i : I) (k : ℕ), (A i).natDegree < k → PowerSeries.coeff k (Aplus i) = 0) ∧
    (∀ i : I, coeffZneg (Aminus i) (-((A i).natDegree : ℤ)) = (((ALead i)⁻¹ : Sˣ) : S)) ∧
    (∀ (i : I) (k : ℤ),
      coeffZneg (Aminus i) k =
        coeffZneg (Aminus i) (-((A i).natDegree : ℤ)) *
          coeffZpos (Aplus i) (k + ((A i).natDegree : ℤ))) ∧
    -- (3) Eq. (truncation: simply connected).
    (∀ i : I,
      (P i).coeff (n i).toNat * (phiPlus0 i : S) *
        ∏ j ∈ Finset.univ.filter (fun j => c j i < 0),
          (PowerSeries.coeff (A j).natDegree (Aplus j) *
            ((q j ^ (A j).natDegree : Sˣ) : S)) ^ (c j i).natAbs =
      (P i).coeff 0 * (phiMinus0 i : S) *
        (PowerSeries.coeff (A i).natDegree (Aplus i) *
          ((q i ^ (A i).natDegree : Sˣ) : S)) ^ 2) := by
  sorry

end OMA.S_arxiv_2501_16859
