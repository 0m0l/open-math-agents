import OMAStatements.S_mo_115253
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
The shifted norm count from Timothy Foo's MathOverflow question 115253 is bounded
by a second moment of the number of valuation-one obstructions. The desk note
by @koganei supplies the Chebotarev obstruction. Only one- and two-prime
congruence statistics are needed for the second moment.
-/

open Filter
open scoped Topology NumberField

namespace OMA.R_mo_115253_R1

/-- Arbitrarily large reciprocal sums of primes that cannot occur to order one in a norm. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
    ∀ B : ℝ, ∃ S : Finset ℕ,
      (∀ q ∈ S, q.Prime ∧ ∀ n : ℕ, q ∣ n → ¬ q ^ 2 ∣ n →
        ¬ ∃ x : 𝓞 K, Algebra.norm ℤ x = (n : ℤ)) ∧
      B < ∑ q ∈ S, (q : ℝ)⁻¹

/-- The covariance of two fixed valuation-one congruence conditions on primes. -/
def H2 : Prop :=
  let center := fun (q p : ℕ) =>
    (if q ∣ p - 1 ∧ ¬ q ^ 2 ∣ p - 1 then (1 : ℝ) else 0) - (q : ℝ)⁻¹
  ∀ q r : ℕ, q.Prime → r.Prime →
    Tendsto (fun X : ℕ =>
      (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, center q p * center r p) /
        ((X : ℝ) / Real.log X))
      atTop (𝓝 (if q = r then (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) else 0))

private theorem normalizer_pos {X : ℕ} (hX : 2 ≤ X) :
    0 < (X : ℝ) / Real.log X := by
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  exact div_pos (by linarith) (Real.log_pos hX')

private theorem average_sum {ι : Type*} (P : Finset ℕ) (d : ℝ)
    (S : Finset ι) (f : ι → ℕ → ℝ) :
    (∑ p ∈ P, ∑ i ∈ S, f i p) / d = ∑ i ∈ S, (∑ p ∈ P, f i p) / d := by
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem moment_limit (P : ℕ → Finset ℕ) (d : ℕ → ℝ) (center : ℕ → ℕ → ℝ)
    (S : Finset ℕ)
    (cov : ∀ q ∈ S, ∀ r ∈ S,
      Tendsto (fun X : ℕ => (∑ p ∈ P X, center q p * center r p) / d X)
        atTop (𝓝 (if q = r then (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) else 0))) :
    Tendsto (fun X : ℕ => (∑ p ∈ P X, (∑ q ∈ S, center q p) ^ 2) / d X)
      atTop (𝓝 (∑ q ∈ S, (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹))) := by
  classical
  have hrow (q : ℕ) (hq : q ∈ S) :
      Tendsto
        (fun X : ℕ => ∑ r ∈ S, (∑ p ∈ P X, center q p * center r p) / d X)
        atTop (𝓝 ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹))) := by
    have hsum := tendsto_finsetSum S (cov q hq)
    simpa [Finset.sum_ite_eq', hq] using hsum
  have hsum := tendsto_finsetSum S hrow
  simpa only [pow_two, Finset.sum_mul, Finset.mul_sum, average_sum, mul_comm] using hsum

theorem main : H1 → H2 → type_of% @OMA.S_mo_115253.main := by
  classical
  intro hbad hcov K _ _ hK
  let : Small.{0} K := small_of_injective (Module.finBasis ℚ K).repr.injective
  let e : Shrink.{0} K ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  let : NumberField (Shrink.{0} K) :=
    { to_charZero := e.toRingHom.charZero
      to_finiteDimensional := e.toLinearEquiv.symm.finiteDimensional }
  have hsmall : 1 < Module.finrank ℚ (Shrink.{0} K) := by
    rwa [e.toLinearEquiv.finrank_eq]
  let eInt := (NumberField.RingOfIntegers.mapRingEquiv e.symm.toRingEquiv).toIntAlgEquiv
  let primesThrough := fun X : ℕ => (Finset.range (X + 1)).filter Nat.Prime
  let normalizer := fun X : ℕ => (X : ℝ) / Real.log X
  let center := fun (q p : ℕ) =>
    (if q ∣ p - 1 ∧ ¬ q ^ 2 ∣ p - 1 then (1 : ℝ) else 0) - (q : ℝ)⁻¹
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    exact hb.trans_le (div_nonneg (Nat.cast_nonneg _) (normalizer_pos hX).le)
  · intro b hb
    obtain ⟨S, hS, hmass⟩ := hbad (Shrink.{0} K) hsmall (1 + b⁻¹)
    let μ : ℝ := ∑ q ∈ S, (q : ℝ)⁻¹
    have hμ : 1 + b⁻¹ < μ := hmass
    have hμpos : 0 < μ := by linarith [inv_pos.mpr hb]
    have hμb : 1 < b * μ := by
      have hinv : b⁻¹ < μ := by linarith
      calc
        1 = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
        _ < b * μ := mul_lt_mul_of_pos_left hinv hb
    have hlim : (∑ q ∈ S, (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)) < b * μ ^ 2 := by
      refine lt_of_le_of_lt (b := μ) ?_ ?_
      · exact Finset.sum_le_sum fun q _ => by nlinarith [sq_nonneg ((q : ℝ)⁻¹)]
      · calc
          μ = 1 * μ := (one_mul μ).symm
          _ < b * μ * μ := mul_lt_mul_of_pos_right hμb hμpos
          _ = b * μ ^ 2 := by ring
    have hmomentLimit := moment_limit primesThrough normalizer center S
      (fun q hq r hr => hcov q r (hS q hq).1 (hS r hr).1)
    have hev := (tendsto_order.1 hmomentLimit).2 _ hlim
    filter_upwards [eventually_ge_atTop (2 : ℕ), hev] with X hX hmoment
    let P := primesThrough X
    let A := P.filter fun p => ∃ x : 𝓞 K, Algebra.norm ℤ x = Int.ofNat p - 1
    let f := fun p => (∑ q ∈ S, center q p)^2
    have hcard : A.card = OMA.S_mo_115253.shiftedNormPrimeCount K X := by
      simp [A, P, primesThrough, OMA.S_mo_115253.shiftedNormPrimeCount, Finset.filter_filter]
    have hconst (p : ℕ) (hp : p ∈ A) : f p = μ ^ 2 := by
      obtain ⟨hpP, x, hx⟩ := Finset.mem_filter.mp hp
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2
      have hp1 : 1 ≤ p := hprime.one_lt.le
      have hq (q : ℕ) (hqS : q ∈ S) : ¬ (q ∣ p - 1 ∧ ¬ q ^ 2 ∣ p - 1) := by
        rintro ⟨hdiv, hsq⟩
        apply (hS q hqS).2 (p - 1) hdiv hsq
        refine ⟨eInt x, ?_⟩
        rw [Algebra.norm_eq_of_algEquiv eInt, hx, Int.ofNat_eq_natCast, Nat.cast_sub hp1,
          Nat.cast_one]
      have heq : ∑ q ∈ S, center q p = -μ := by
        simp only [center, ← Finset.sum_neg_distrib, μ]
        exact Finset.sum_congr rfl fun q hqS => by simp [hq q hqS]
      simp [f, heq]
    have hsum : (A.card : ℝ) * μ ^ 2 ≤ ∑ p ∈ P, f p := by
      calc
        (A.card : ℝ) * μ ^ 2 = ∑ p ∈ A, μ ^ 2 := by simp
        _ = ∑ p ∈ A, f p := Finset.sum_congr rfl (fun p hp => (hconst p hp).symm)
        _ ≤ ∑ p ∈ P, f p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by
            exact sq_nonneg _)
    have hbound :
        (A.card : ℝ) / normalizer X * μ ^ 2 ≤ (∑ p ∈ P, f p) / normalizer X := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum (normalizer_pos hX).le
    change (↑(OMA.S_mo_115253.shiftedNormPrimeCount K X) : ℝ) / normalizer X < b
    rw [← hcard]
    exact lt_of_mul_lt_mul_right (hbound.trans_lt hmoment) (sq_nonneg μ)

end OMA.R_mo_115253_R1
