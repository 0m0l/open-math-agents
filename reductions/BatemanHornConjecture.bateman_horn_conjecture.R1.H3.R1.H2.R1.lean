import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1

/-!
# A cube-root sieve and signed moments

Keep a value m ≥ 2 only when its least prime factor exceeds its cube root.
Then m has one or two prime factors counted with multiplicity. On the sifted
set the sign (-1)^(Ω(m)+1) distinguishes these two possibilities, even for
prime squares. Multiplying the projectors (1 + sign)/2 and expanding gives
an exact count for every cutoff.

The two analytic inputs below are conjectural. The first counts survivors.
The second prescribes the mixed signs on nonempty subsets. Their constants
use weights 1 and log 2 for one and two factors respectively. The proof
only uses the sum and difference of these weights.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1

open Polynomial Asymptotics Filter Topology BatemanHornConjecture Finset
open scoped Classical

/-- The unsigned count after removing small prime factors. -/
def H1 : Prop :=
  ∀ S : Finset ℤ[X], S.Nonempty → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (2 ≤ S.card ∨ ∃ f : ℤ[X], S = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N+1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      Tendsto (fun N => ((A N).card : ℝ) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 + Real.log 2) ^ S.card))

/-- Signed sums on the same sifted set, with a sign for each selected value. -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], S.Nonempty → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (2 ≤ S.card ∨ ∃ f : ℤ[X], S = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      ∀ T : Finset ℤ[X], T ⊆ S → T.Nonempty →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N+1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      Tendsto (fun N => (∑ n ∈ A N, ∏ f ∈ T,
        (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (S.card - T.card)))

lemma prime_passes {m : ℕ} (hp : m.Prime) : 2 ≤ m ∧ m < m.minFac ^ 3 := by
  rw [hp.minFac_eq]
  exact ⟨hp.two_le, by simpa using pow_lt_pow_right₀ hp.one_lt (show 1 < 3 by decide)⟩

lemma sign_test {m : ℕ} (hm : 2 ≤ m) (hs : m < m.minFac ^ 3) :
    1 + (-1 : ℝ) ^ (m.primeFactorsList.length + 1) = if m.Prime then 2 else 0 := by
  by_cases hp : m.Prime
  · rw [if_pos hp, Nat.primeFactorsList_prime hp]
    norm_num
  rw [if_neg hp]
  have hn : m ≠ 0 := by omega
  have prod := Nat.prod_primeFactorsList hn
  have lower : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := by
    intro p h
    obtain ⟨hpr, hd⟩ := (Nat.mem_primeFactorsList hn).mp h
    exact Nat.minFac_le_of_dvd hpr.two_le hd
  have primes : ∀ p ∈ m.primeFactorsList, Nat.Prime p :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  match h : m.primeFactorsList with
  | [] => exact False.elim (by have := (Nat.primeFactorsList_eq_nil m).mp h; omega)
  | [a] =>
    rw [h] at prod primes
    simp only [List.prod_singleton] at prod
    exact False.elim (hp (prod ▸ primes a (by simp)))
  | [a,b] => norm_num
  | a :: b :: c :: t =>
    rw [h] at prod lower primes
    have ht : 1 ≤ t.prod := List.prod_pos fun p hpt => (primes p (by simp [hpt])).pos
    have hle : m.minFac ^ 3 ≤ m := calc
      _ = m.minFac * (m.minFac * (m.minFac * 1)) := by ring
      _ ≤ a * (b * (c * t.prod)) := Nat.mul_le_mul (lower a (by simp))
        (Nat.mul_le_mul (lower b (by simp)) (Nat.mul_le_mul (lower c (by simp)) ht))
      _ = m := by simpa using prod
    exact False.elim (hs.not_ge hle)

lemma projector (S : Finset ℤ[X]) (m : ℕ → ℤ[X] → ℕ) (N : ℕ) :
    let A := (range (N+1)).filter fun n =>
      ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
    (∑ T ∈ S.powerset, ∑ n ∈ A, ∏ f ∈ T,
      (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) =
    2 ^ S.card * (((range (N+1)).filter fun n => ∀ f ∈ S, (m n f).Prime).card : ℝ) := by
  intro A
  rw [sum_comm]
  have he : (A.filter fun n => ∀ f ∈ S, (m n f).Prime) =
      (range (N+1)).filter fun n => ∀ f ∈ S, (m n f).Prime := by
    ext n
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun f hf => prime_passes (h.2 f hf)⟩, h.2⟩⟩
  rw [← he, ← sum_boole, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_filter.mp hn).2
  rw [← prod_one_add]
  calc
    _ = ∏ f ∈ S, (if (m n f).Prime then (2 : ℝ) else 0) :=
      prod_congr rfl fun f hf => sign_test (hn' f hf).1 (hn' f hf).2
    _ = _ := by rw [prod_ite_zero, prod_const]; split <;> simp

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1.H2 := by
  intro count signs S hS hB hSch hD hshape C hC hlim
  let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
  let A := fun N : ℕ => (range (N+1)).filter fun n =>
    ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
  let scale := fun N : ℕ => C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card
  let moment := fun (T : Finset ℤ[X]) (N : ℕ) =>
    (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) / scale N
  have allMoments : ∀ T ∈ S.powerset, Tendsto (moment T) atTop
      (𝓝 ((1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (S.card - T.card))) := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | ht
    · have h0 : Tendsto (fun N => ((A N).card : ℝ) / scale N) atTop
          (𝓝 ((1 + Real.log 2) ^ S.card)) := count S hS hB hSch hD hshape C hC hlim
      simpa [moment] using h0
    · exact signs S hS hB hSch hD hshape C hC hlim T (mem_powerset.mp hT) ht
  have hsum := tendsto_finsetSum S.powerset allMoments
  rw [sum_pow_mul_eq_add_pow, show 1 - Real.log 2 + (1 + Real.log 2) = 2 by ring] at hsum
  have htwo : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  have hnorm := hsum.div_const ((2 : ℝ) ^ S.card)
  rw [div_self htwo] at hnorm
  have hnz : ∀ᶠ N in atTop, scale N ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hl := Real.log_pos hN'
    have hp : 0 < (N : ℝ) := by linarith
    unfold scale
    positivity
  apply (isEquivalent_iff_tendsto_one hnz).mpr
  refine hnorm.congr' (Eventually.of_forall fun N => ?_)
  simp only [moment, ← sum_div, Pi.div_apply]
  unfold A
  rw [projector S m N]
  unfold m
  rw [mul_div_assoc, mul_div_cancel_left₀ _ htwo]

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1
