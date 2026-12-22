import OMAStatements.S_oeis_a256224
import Mathlib

-- Reduction oeis-a256224.R1 of A256224: a(n) = n if n <= 3, otherwise a(n) is the smallest number not occurring earlier such that gcd(a(n-2), a(n)) is a prime or a power
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves injectivity and reduces surjectivity:
* the greedy step is always defined (`adm_nonempty`). The two newest terms `x` (newest) and `y`
  are coprime and `y ≥ 2`. For a prime `q ∣ y`, the power `q ^ (sum + 1)` is unused, coprime to
  `x`, and `gcd(y, q ^ (sum + 1))` is a power of `q`. Hence `sInf` lies in its set. The new term
  is `≥ 2`, and it is coprime to `x`, which keeps the invariant `inv`;
* the terms never repeat. Since `a n` is stable under extension of the list (`a_eq`),
  `a` is injective on `n ≥ 1` (`a_inj`).
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; numerically all of them occur among
the first 203 terms. `H2`: every `m > 100` occurs, which is the open Yellowstone-type core.
-/

namespace OMA.R_oeis_a256224_R1

open OMA.S_oeis_a256224

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The candidate set of the greedy step is nonempty when the two newest terms are coprime and
the older one is at least `2`. -/
theorem adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
    (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
    {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
      Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
  set x := L.getD 0 0
  set y := L.getD 1 0
  obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hqx : ¬ q ∣ x := by
    intro hqx
    have := Nat.dvd_gcd hqx hqy
    rw [hxy] at this
    exact hq.not_dvd_one this
  set E := L.sum + 1 with hE
  refine ⟨q ^ E, ?_, ?_, ?_⟩
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
    omega
  · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exfalso
        rw [h, pow_zero] at hjd
        have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
        rw [hjd] at this
        exact hq.not_dvd_one this
      · exact h
    rw [hjd]
    exact ⟨q, j, hq.prime, hj0, rfl⟩
  · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

/-- The invariant of the construction. -/
theorem inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
    2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
  induction k with
  | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
    have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
    rw [f_succ]
    set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} with hm
    obtain ⟨hmL, _, hmx⟩ := hs
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exfalso
        interval_cases m
        · rw [Nat.gcd_zero_right] at hmx
          omega
        · exact hmL h1
      · exact h
    refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hpos z hz
    · rw [List.length_cons, hlen]
    · simpa using hm2
    · simpa using hx
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [Nat.gcd_comm]
      exact hmx

theorem rev_getD_succ (k i : ℕ) (h : i < k + 3) :
    (f (k + 1)).reverse.getD i 0 = (f k).reverse.getD i 0 := by
  rw [f_succ, List.reverse_cons, List.getD_append _ _ _ _
    (by rw [List.length_reverse, (inv k).2.2.2.1]; exact h)]

theorem rev_getD_le (k K i : ℕ) (hk : k ≤ K) (h : i < k + 3) :
    (f K).reverse.getD i 0 = (f k).reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · rw [rev_getD_succ K i (by omega), ih hK]

theorem a_eq (n K : ℕ) (hK : n ≤ K) : a n = (f K).reverse.getD (n - 1) 0 := by
  unfold a
  rw [rev_getD_le n K (n - 1) hK (by omega)]

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  set K := max i j
  rw [a_eq i K (by omega), a_eq j K (by omega)] at h
  have hlen : (f K).reverse.length = K + 3 := by
    rw [List.length_reverse, (inv K).2.2.2.1]
  have hiK : i - 1 < (f K).reverse.length := by rw [hlen]; omega
  have hjK : j - 1 < (f K).reverse.length := by rw [hlen]; omega
  rw [List.getD_eq_getElem _ _ hiK, List.getD_eq_getElem _ _ hjK] at h
  have hnd : (f K).reverse.Nodup := List.nodup_reverse.mpr (inv K).1
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256224.main := by
  intro h1 h2
  refine ⟨?_, fun n m hn hm h => a_inj hn hm h⟩
  intro m hm
  rcases Nat.lt_or_ge 100 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a256224_R1
