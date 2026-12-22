import FormalConjectures.Wikipedia.SatoTateConjecture
import Mathlib

-- Reduction SatoTateConjecture.satoTate_conjecture.R2 of step SatoTateConjecture.satoTate_conjecture
-- Credit: @Oceanswave

/-!
# Short-Weierstrass Integral Model and Cubic Legendre Character-Sum Reduction for Sato–Tate

Reduces the Sato–Tate conjecture for arbitrary rational elliptic curves `E : WeierstrassCurve ℚ`
(orthogonal to `R1`, which pushes forward the density by `arccos`) to integral short Weierstrass
curves `y² = x³ + A x + B` (`A, B : ℤ`, `4A³ + 27B² ≠ 0`, `jInv A B ∉ cmJInvariants`) with
Frobenius traces expressed directly as normalized cubic Legendre character sums
  `(-∑ x : ZMod p, legendreSym p (x³ + A x + B)) / (2 √p)`.
* `H1` states the existence, for every rational elliptic curve `E`, of an integral short
  Weierstrass model `y² = x³ + A x + B` with `4A³ + 27B² ≠ 0`, identical `j`-invariant, and
  Frobenius trace `ap E p = -∑ x : ZMod p, legendreSym p (x³ + A x + B)` for all primes `p ≥ 5`
  not dividing a bad-prime modulus `D > 0`.
* `H2` (open) states Sato–Tate equidistribution for the normalized cubic Legendre character sums
  of non-CM integral short Weierstrass curves `y² = x³ + A x + B`.
* `main` derives the general Sato–Tate conjecture from `H1` and `H2` via `O(1 / π(N)) → 0`
  finite-prime invariance.
-/

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R2

open Filter Real SatoTateConjecture

/-- `H1` (Short-Weierstrass integral model + Legendre trace formula): every rational elliptic
curve admits an integral short Weierstrass model `y² = x³ + A x + B` with the same `j`-invariant
whose Frobenius traces equal `-∑ x : ZMod p, ((x³ + A x + B) / p)` outside finitely many primes. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ A B : ℤ, ∃ D : ℕ, 0 < D ∧ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = E.j ∧
      ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p → ¬ p ∣ D →
        ModularityConjecture.WeierstrassCurve.ap E p =
          -(∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B))

/-- `H2` (open): Sato–Tate equidistribution of normalized cubic Legendre character sums
`-(∑ x ∈ range p, ((x³ + A x + B) / p)) / (2 √p)` for non-CM integral short Weierstrass curves. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ∉ cmJInvariants →
    ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto
        (fun N : ℕ =>
          (((Nat.primesBelow N).filter fun p : ℕ =>
            let t : ℝ := if hp : p.Prime then
              (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
                (2 * √(p : ℝ))
            else 0
            a ≤ t ∧ t ≤ b).card : ℝ) / ((Nat.primesBelow N).card : ℝ))
        atTop (nhds (satoTateMeasure a b))

private lemma tendsto_primesBelow_atTop :
    Tendsto (fun N : ℕ => ((Nat.primesBelow N).card : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  have hinf : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (Nat.ceil b + 1)
  refine ⟨S.sup id + 1, fun N hN => ?_⟩
  have hsub : S ⊆ Nat.primesBelow N := by
    intro p hp
    rw [Nat.mem_primesBelow]
    refine ⟨?_, hSsub hp⟩
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
    omega
  have hle : (S.card : ℝ) ≤ ((Nat.primesBelow N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hb : b ≤ (S.card : ℝ) := by
    rw [hScard]; push_cast; linarith [Nat.le_ceil b]
  linarith

theorem main : H1 → H2 → type_of% @SatoTateConjecture.satoTate_conjecture := by
  intro h1 h2 E _ hCM a b ha hab hb
  obtain ⟨A, B, D, hD_pos, hdisc, hj, hap⟩ := h1 E
  have hCM' : 1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ∉ cmJInvariants := by
    rwa [hj]
  have htend := h2 A B hdisc hCM' a b ha hab hb
  let normLeg : ℕ → ℝ := fun p =>
    if hp : p.Prime then
      (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
        (2 * √(p : ℝ))
    else 0
  let legCount : ℕ → ℕ := fun N =>
    ((Nat.primesBelow N).filter fun p : ℕ => a ≤ normLeg p ∧ normLeg p ≤ b).card
  let M : ℕ := max 5 D
  have hagree : ∀ p : ℕ, M < p → p.Prime → normalisedAp E p = normLeg p := by
    intro p hpM hp
    have hp5 : 5 ≤ p := by omega
    have hpD : ¬ p ∣ D := fun hd => by
      have := Nat.le_of_dvd hD_pos hd; omega
    unfold normalisedAp
    dsimp only [normLeg]
    rw [dif_pos hp, hap p hp hp5 hpD]
    push_cast; rfl
  have hdiff_bound : ∀ N : ℕ,
      |((primeCountInInterval E a b N : ℝ) - (legCount N : ℝ))| ≤ (M + 1 : ℝ) := by
    intro N
    let P1 := (Nat.primesBelow N).filter fun p => a ≤ normalisedAp E p ∧ normalisedAp E p ≤ b
    let P2 := (Nat.primesBelow N).filter fun p => a ≤ normLeg p ∧ normLeg p ≤ b
    have h1sub : P1 ⊆ P2 ∪ Finset.range (M + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      by_cases hgt : M < p
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, ?_⟩)
        rw [← hagree p hgt (Nat.prime_of_mem_primesBelow hp.1)]
        exact hp.2
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have h2sub : P2 ⊆ P1 ∪ Finset.range (M + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      by_cases hgt : M < p
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, ?_⟩)
        rw [hagree p hgt (Nat.prime_of_mem_primesBelow hp.1)]
        exact hp.2
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have hc1 : P1.card ≤ P2.card + (M + 1) :=
      (Finset.card_le_card h1sub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))
    have hc2 : P2.card ≤ P1.card + (M + 1) :=
      (Finset.card_le_card h2sub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))
    change |((P1.card : ℝ) - (P2.card : ℝ))| ≤ (M + 1 : ℝ)
    have hc1R : (P1.card : ℝ) ≤ (P2.card : ℝ) + (M + 1 : ℝ) := by exact_mod_cast hc1
    have hc2R : (P2.card : ℝ) ≤ (P1.card : ℝ) + (M + 1 : ℝ) := by exact_mod_cast hc2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hzero : Tendsto
      (fun N : ℕ =>
        (primeCountInInterval E a b N : ℝ) / ((Nat.primesBelow N).card : ℝ) -
        (legCount N : ℝ) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => (M + 1 : ℝ) / ((Nat.primesBelow N).card : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_primesBelow_atTop
    have hneg : Tendsto (fun N : ℕ => -((M + 1 : ℝ) / ((Nat.primesBelow N).card : ℝ))) atTop (nhds 0) := by
      simpa using hinv.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hinv ?_ ?_
    · intro N
      dsimp only
      rw [← sub_div, ← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp (hdiff_bound N)).1 (Nat.cast_nonneg _)
    · intro N
      dsimp only
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (abs_le.mp (hdiff_bound N)).2 (Nat.cast_nonneg _)
  have hadd := htend.add hzero
  rw [add_zero] at hadd
  refine hadd.congr fun N => ?_
  dsimp only [legCount, normLeg]
  ring

end OMA.R_SatoTateConjecture_satoTate_conjecture_R2
