import OMAReductions.R_oeis_a214016_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

-- Reduction oeis-a214016.R1.H1.R1.H1.R1.H1.R1 of step oeis-a214016.R1.H1.R1.H1.R1.H1
-- Credit: @Pampasgras

open Finset
open scoped BigOperators

namespace OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1

/-- Mertens-type lower bound for the sifting density product
`V(z) = ∏_{3 ≤ p < z} (1 - 1/(p-1))` at `z = 2^(4k+1)`: `8k·V(z) ≥ 1` for all large `k`.
Classically `V(z)·log z → 2 e^(-γ) ∏_{p ≥ 3} (1 - 1/(p-1)^2) ≈ 0.7413`, so `8k·V(z) → 2.14`. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  1 ≤ 8 * (k : ℝ) * ∏ p ∈ (range (2 ^ (4*k+1))).filter (fun p => p.Prime ∧ 3 ≤ p),
    (1 - 1 / ((p : ℝ) - 1))

/-- Main term of the Rosser–Iwaniec lower linear sieve (beta = 2) for the density `1/φ(d)` on
odd moduli, level `D = 2^(9k)`, sifting limit `z = 2^(4k+1)`: it is at least `V(z)/10` for all
large `k`. The support is the set of odd squarefree `d = p_1 ⋯ p_r < D` with
`z > p_1 > ⋯ > p_r` and `p_1 ⋯ p_(m-1) · p_m^3 < D` for every even `m ≤ r`. In Lean, with the
ascending list `L` of prime factors of `d`, the condition at `m` reads
`(L.drop j).prod * L[j]^2 < D` for `j = r - m`. The beta-sieve gives the lower bound
`V(z)·(f(s) - o(1))` with `s = log D / log z → 9/4` and `f(9/4) = 2 e^γ log(5/4) / (9/4) ≈ 0.353`. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  (∏ p ∈ (range (2 ^ (4*k+1))).filter (fun p => p.Prime ∧ 3 ≤ p), (1 - 1 / ((p : ℝ) - 1))) ≤
    10 * ∑ d ∈ (range (2 ^ (9*k))).filter (fun d => Odd d ∧ Squarefree d ∧
        (∀ q ∈ d.primeFactorsList, q < 2 ^ (4*k+1)) ∧
        ∀ j (hj : j < d.primeFactorsList.length), Even (d.primeFactorsList.length - j) →
          (d.primeFactorsList.drop j).prod * d.primeFactorsList[j] ^ 2 < 2 ^ (9*k)),
      (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ)

/-- Prime factor list of `p * d` when the prime `p` is at most every prime factor of `d`. -/
lemma pfl_mul (p d : ℕ) (hp : p.Prime) (hd : d ≠ 0)
    (hpd : ∀ q ∈ d.primeFactorsList, p ≤ q) :
    (p * d).primeFactorsList = p :: d.primeFactorsList := by
  have hN : 2 ≤ p * d := le_trans hp.two_le (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hd))
  have hmin : (p * d).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p d))
    have hm := Nat.minFac_prime (show p * d ≠ 1 by omega)
    rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd (p * d)) with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hm hp).1 h).symm
    · exact hpd _ ((Nat.mem_primeFactorsList hd).2 ⟨hm, h⟩)
  obtain ⟨m, hm⟩ : ∃ m, p * d = m + 2 := ⟨p * d - 2, by omega⟩
  rw [hm, Nat.primeFactorsList_add_two, ← hm, hmin, Nat.mul_div_cancel_left d hp.pos]

/-- The Rosser condition for a list with a new smallest prime in front. -/
lemma rosser_cons (p D : ℕ) (L : List ℕ) :
    (∀ j (hj : j < (p :: L).length), Even ((p :: L).length - j) →
        ((p :: L).drop j).prod * (p :: L)[j] ^ 2 < D) ↔
      ((Even (L.length + 1) → p * L.prod * p ^ 2 < D) ∧
        ∀ j (hj : j < L.length), Even (L.length - j) → (L.drop j).prod * L[j] ^ 2 < D) := by
  constructor
  · intro h
    refine ⟨fun he => ?_, fun j hj he => ?_⟩
    · have := h 0 (by simp) (by simpa using he)
      simpa [List.prod_cons] using this
    · have := h (j + 1) (by simp; omega) (by simpa using he)
      simpa using this
  · rintro ⟨h0, h⟩ j hj he
    cases j with
    | zero => simpa [List.prod_cons] using h0 (by simpa using he)
    | succ j =>
      have := h j (by simp at hj; omega) (by simpa using he)
      simpa using this

/-- One-step pairing `d ↔ p·d` on the least prime factor `p` of `n`: a support that is closed
under removing its least prime, and under adding a new least prime at an odd index, gives a
lower-bound sieve minorant with the weights `μ(d)`. -/
lemma minorant_abstract (D z n : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hn : 1 < n) (hodd : Odd n)
    (hsq : ∀ d, Q d → Squarefree d)
    (hlt : ∀ d, Q d → ∀ q ∈ d.primeFactorsList, q < z)
    (hdown : ∀ p d, p.Prime → p ∣ d → (∀ q ∈ d.primeFactorsList, p ≤ q) → Q d → Q (d / p))
    (hup : ∀ p d, p.Prime → ¬ p ∣ d → (∀ q ∈ d.primeFactorsList, p < q) → p < z → Q d →
      Even d.primeFactorsList.length → Q (p * d) ∧ p * d < D) :
    (∑ d ∈ (range D).filter Odd, if d ∣ n then (if Q d then (ArithmeticFunction.moebius d : ℝ)
      else 0) else 0) ≤ if z ≤ n.minFac then 1 else 0 := by
  classical
  set A := ((range D).filter Odd).filter (fun d => d ∣ n ∧ Q d) with hA
  have hsum : (∑ d ∈ (range D).filter Odd, if d ∣ n then (if Q d then
      (ArithmeticFunction.moebius d : ℝ) else 0) else 0) =
      ∑ d ∈ A, (ArithmeticFunction.moebius d : ℝ) := by
    rw [hA]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : d ∣ n <;> by_cases h2 : Q d <;> simp [h1, h2]
  rw [hsum]
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have memA : ∀ d, d ∈ A ↔ (d < D ∧ Odd d) ∧ d ∣ n ∧ Q d := by
    intro d; simp [hA]
  have hge : ∀ d, d ∣ n → ∀ q ∈ d.primeFactorsList, p ≤ q := by
    intro d hd q hq
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      ((Nat.dvd_of_mem_primeFactorsList hq).trans hd)
  by_cases hz : z ≤ p
  · have hsub : A ⊆ {1} := by
      intro d hd
      obtain ⟨_, hdn, hQd⟩ := (memA d).1 hd
      by_contra hne
      have hne' : d ≠ 1 := by simpa using hne
      have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd hdn)
      have hmem : d.minFac ∈ d.primeFactorsList :=
        (Nat.mem_primeFactorsList hd0).2 ⟨Nat.minFac_prime hne', Nat.minFac_dvd d⟩
      have h1 := hlt d hQd _ hmem
      have h2 := hge d hdn _ hmem
      omega
    rw [if_pos hz]
    rcases Finset.subset_singleton_iff.1 hsub with h | h
    · simp [h]
    · simp [h]
  · rw [if_neg hz]
    have hpz : p < z := by omega
    set B := A.filter (fun d => ¬ p ∣ d) with hB
    set C := A.filter (fun d => p ∣ d) with hC
    have hsplit := Finset.sum_filter_add_sum_filter_not A (fun d => p ∣ d)
      (fun d => (ArithmeticFunction.moebius d : ℝ))
    have hCB : (∑ d ∈ C, (ArithmeticFunction.moebius d : ℝ)) =
        ∑ d ∈ B.filter (fun d => p * d ∈ A), (ArithmeticFunction.moebius (p * d) : ℝ) := by
      refine Finset.sum_nbij' (fun d => d / p) (fun d => p * d) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        have hd' := Finset.mem_filter.1 hd
        obtain ⟨⟨hdD, hdo⟩, hdn, hQd⟩ := (memA d).1 hd'.1
        have hpd : p ∣ d := hd'.2
        have hsqd := hsq d hQd
        have hdiv : d / p ∣ d := Nat.div_dvd_of_dvd hpd
        have hnot : ¬ p ∣ d / p := by
          intro h
          have : p * p ∣ d := by
            have := Nat.mul_dvd_mul_left p h
            rwa [Nat.mul_div_cancel' hpd] at this
          exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsqd p this))
        have hmemA : d / p ∈ A := by
          refine (memA _).2 ⟨⟨lt_of_le_of_lt (Nat.div_le_self d p) hdD, ?_⟩, hdiv.trans hdn,
            hdown p d hp hpd (hge d hdn) hQd⟩
          exact Odd.of_dvd_nat hdo hdiv
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hmemA, hnot⟩, ?_⟩
        rw [Nat.mul_div_cancel' hpd]
        exact hd'.1
      · intro d hd
        have hd' := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨hd'.2, dvd_mul_right p d⟩
      · intro d hd
        exact Nat.mul_div_cancel' (Finset.mem_filter.1 hd).2
      · intro d _
        exact Nat.mul_div_cancel_left d hp.pos
      · intro d hd
        rw [Nat.mul_div_cancel' (Finset.mem_filter.1 hd).2]
    have hneg : ∀ d ∈ B.filter (fun d => p * d ∈ A),
        (ArithmeticFunction.moebius (p * d) : ℝ) = - (ArithmeticFunction.moebius d : ℝ) := by
      intro d hd
      have hnd : ¬ p ∣ d := (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).2
      have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    have hsplitB := Finset.sum_filter_add_sum_filter_not B (fun d => p * d ∈ A)
      (fun d => (ArithmeticFunction.moebius d : ℝ))
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hCB
    have hrest : (∑ d ∈ B.filter (fun d => ¬ p * d ∈ A),
        (ArithmeticFunction.moebius d : ℝ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro d hd
      have hd' := Finset.mem_filter.1 hd
      have hdB := Finset.mem_filter.1 hd'.1
      obtain ⟨⟨hdD, hdo⟩, hdn, hQd⟩ := (memA d).1 hdB.1
      have hsqd := hsq d hQd
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsqd,
        ArithmeticFunction.cardFactors_apply]
      rcases Nat.even_or_odd d.primeFactorsList.length with hev | hodd'
      · exfalso
        apply hd'.2
        have hpq : ∀ q ∈ d.primeFactorsList, p < q := by
          intro q hq
          refine lt_of_le_of_ne (hge d hdn q hq) ?_
          rintro rfl
          exact hdB.2 (Nat.dvd_of_mem_primeFactorsList hq)
        obtain ⟨hQpd, hpdD⟩ := hup p d hp hdB.2 hpq hpz hQd hev
        have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hdB.2
        have hpdn : p * d ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (Nat.minFac_dvd n) hdn
        exact (memA _).2 ⟨⟨hpdD, Odd.of_dvd_nat hodd hpdn⟩, hpdn, hQpd⟩
      · rw [hodd'.neg_one_pow]
        norm_num
    linarith [hsplit, hsplitB, hCB, hrest]

/-- Removing the least prime keeps the Rosser lower support. -/
lemma rosser_down (D z p d : ℕ) (hp : p.Prime) (hpd : p ∣ d)
    (hmin : ∀ q ∈ d.primeFactorsList, p ≤ q)
    (hQ : Squarefree d ∧ (∀ q ∈ d.primeFactorsList, q < z) ∧
      ∀ j (hj : j < d.primeFactorsList.length), Even (d.primeFactorsList.length - j) →
        (d.primeFactorsList.drop j).prod * d.primeFactorsList[j] ^ 2 < D) :
    Squarefree (d / p) ∧ (∀ q ∈ (d / p).primeFactorsList, q < z) ∧
      ∀ j (hj : j < (d / p).primeFactorsList.length),
        Even ((d / p).primeFactorsList.length - j) →
        ((d / p).primeFactorsList.drop j).prod * (d / p).primeFactorsList[j] ^ 2 < D := by
  obtain ⟨hsq, hlt, hR⟩ := hQ
  have hd0 : d ≠ 0 := hsq.ne_zero
  obtain ⟨e, rfl⟩ := hpd
  have he0 : e ≠ 0 := by rintro rfl; simp at hd0
  rw [Nat.mul_div_cancel_left e hp.pos]
  have hL : (p * e).primeFactorsList = p :: e.primeFactorsList :=
    pfl_mul p e hp he0 fun q hq => hmin q (Nat.mem_primeFactorsList_mul_right hq hp.ne_zero)
  rw [hL] at hlt hR
  exact ⟨Squarefree.squarefree_of_dvd (dvd_mul_left e p) hsq,
    fun q hq => hlt q (List.mem_cons_of_mem p hq), ((rosser_cons p D _).1 hR).2⟩

/-- Adding a new least prime at an odd index keeps the Rosser lower support and the level. -/
lemma rosser_up (D z p d : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ d)
    (hlt' : ∀ q ∈ d.primeFactorsList, p < q) (hpz : p < z) (hzD : z ≤ D)
    (hQ : Squarefree d ∧ (∀ q ∈ d.primeFactorsList, q < z) ∧
      ∀ j (hj : j < d.primeFactorsList.length), Even (d.primeFactorsList.length - j) →
        (d.primeFactorsList.drop j).prod * d.primeFactorsList[j] ^ 2 < D)
    (hev : Even d.primeFactorsList.length) :
    (Squarefree (p * d) ∧ (∀ q ∈ (p * d).primeFactorsList, q < z) ∧
      ∀ j (hj : j < (p * d).primeFactorsList.length),
        Even ((p * d).primeFactorsList.length - j) →
        ((p * d).primeFactorsList.drop j).prod * (p * d).primeFactorsList[j] ^ 2 < D) ∧
      p * d < D := by
  obtain ⟨hsq, hlt, hR⟩ := hQ
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hL : (p * d).primeFactorsList = p :: d.primeFactorsList :=
    pfl_mul p d hp hd0 fun q hq => (hlt' q hq).le
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  refine ⟨⟨Nat.squarefree_mul_iff.2 ⟨hcop, (Nat.prime_iff.mp hp).squarefree, hsq⟩, ?_, ?_⟩, ?_⟩
  · rw [hL]
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hpz
    · exact hlt q hq
  · rw [hL]
    refine (rosser_cons p D _).2 ⟨fun h => ?_, hR⟩
    exfalso
    rw [Nat.even_iff] at h hev
    omega
  · rcases Nat.eq_zero_or_pos d.primeFactorsList.length with h0 | hpos
    · have h1 : d = 1 := by
        rcases (Nat.primeFactorsList_eq_nil d).1 (List.length_eq_zero_iff.1 h0) with h | h
        · exact absurd h hd0
        · exact h
      subst h1
      simpa using lt_of_lt_of_le hpz hzD
    · have h0 := hR 0 hpos (by simpa using hev)
      simp only [List.drop_zero] at h0
      rw [Nat.prod_primeFactorsList hd0] at h0
      have hq0 : p < d.primeFactorsList[0] := hlt' _ (List.getElem_mem hpos)
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have h1 : p * d < d.primeFactorsList[0] * d := Nat.mul_lt_mul_of_pos_right hq0 hdpos
      have h2 : d.primeFactorsList[0] * d ≤ d * d.primeFactorsList[0] ^ 2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left d (Nat.le_self_pow two_ne_zero _)
      omega

/-- The closing arithmetic. -/
lemma final_arith (k : ℕ) (hk : 80 ≤ k) (V S : ℝ) (hV : 1 ≤ 8 * (k : ℝ) * V)
    (hS : V ≤ 10 * S) : 1 ≤ (k : ℝ) ^ 2 * S := by
  have hkR : (80 : ℝ) ≤ k := by exact_mod_cast hk
  have h8 : 8 * (k : ℝ) * V ≤ 8 * (k : ℝ) * (10 * S) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hkS : 1 ≤ 80 * ((k : ℝ) * S) := by nlinarith
  have hkS0 : 0 ≤ (k : ℝ) * S := by linarith
  have h80 : 80 * ((k : ℝ) * S) ≤ (k : ℝ) * ((k : ℝ) * S) := mul_le_mul_of_nonneg_right hkR hkS0
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a214016_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max (max K1 K2) 80, fun k hk => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk80 : 80 ≤ k := le_trans (le_max_right _ _) hk
  have hzD : 2 ^ (4*k+1) ≤ 2 ^ (9*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  dsimp only
  refine ⟨fun d => if (Squarefree d ∧ (∀ q ∈ d.primeFactorsList, q < 2 ^ (4*k+1)) ∧
      ∀ j (hj : j < d.primeFactorsList.length), Even (d.primeFactorsList.length - j) →
        (d.primeFactorsList.drop j).prod * d.primeFactorsList[j] ^ 2 < 2 ^ (9*k))
      then (ArithmeticFunction.moebius d : ℝ) else 0, ?_, ?_, ?_⟩
  · intro d _
    dsimp only
    split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  · intro n hn hodd
    exact minorant_abstract (2 ^ (9*k)) (2 ^ (4*k+1)) n _ hn hodd (fun d h => h.1)
      (fun d h => h.2.1) (fun p d hp hpd hmin h => rosser_down _ _ p d hp hpd hmin h)
      (fun p d hp hnd hlt hpz h hev => rosser_up _ _ p d hp hnd hlt hpz hzD h hev)
  · have hV := h1 k hk1
    have hS := h2 k hk2
    simp only [ite_div, zero_div]
    rw [Finset.sum_filter] at hS ⊢
    simp only [ite_and] at hS ⊢
    exact final_arith k hk80 _ _ hV hS

end OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1
