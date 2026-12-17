import OMAReductions.R_oeis_a247225_R2_H1_R1
import Mathlib

-- Step oeis-a247225.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a247225.R2.H1.R1
-- Credit: @MBimrose
-- Builds on the merged R1 argument of reductions/oeis-a247225.R1.lean (lefttosolve main),
-- re-derived here on the R2 import because that file's `unbounded_prime_factors` and
-- `prime_divides_late` are private and the R2 reduction does not import R1.

/-!
# Every prime divides arbitrarily late terms (step oeis-a247225.R2.H1.R1.H1)

The statement `OMA.R_oeis_a247225_R2_H1_R1.H1` says that for every prime `p` and every bound
`B` there is an index `i ≥ B` with `p ∣ a i` for the A247225 greedy sequence.

The argument is the one used inside `reductions/oeis-a247225.R1.lean`: the R2 reduction proves
publicly that the greedy rule always admits a legal candidate (`legal_exists`), that the chosen
integer satisfies the admissibility clauses (`next_spec`), and that `a` takes distinct values
(`injective_positive`) and tends to infinity (`eventually_above`).  With those in hand:

* `unbounded_prime_factors` produces, for any bound, a prime larger than the bound that divides
  some term: if every large prime missed every term, a large prime `q` times a small prime `p`
  dividing the anchor would be a legal candidate strictly smaller than the greedy choice.
* `prime_divides_late` then multiplies a given prime to a large power `w = p^(B+1)`; a prime
  `q > w` dividing some term yields, after shrinking to the first such index, a legal candidate
  `w * t` below the greedy choice.
-/

namespace OMA.PrimeLate247225

open OMA.S_oeis_a247225
open OMA.R_oeis_a247225_R2

/-- A term of a prefix knows its index, and the index is bounded by the prefix length. -/
lemma exists_index_of_mem {k x : ℕ} (hx : x ∈ terms k) :
    ∃ i, 1 ≤ i ∧ i ≤ k + 4 ∧ a i = x := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hx)
  have hj' : j < k + 4 := by simpa [prefix_length] using hj
  refine ⟨j + 1, by omega, by omega, ?_⟩
  rw [← read_a k (j + 1) (by omega) (by omega), Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hj]
  exact he

/-- Conversely every index inside the prefix length labels a term of the prefix. -/
lemma mem_terms_of_le {k n : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 4) : a n ∈ terms k := by
  rw [← read_a k n hn hk,
    List.getD_eq_getElem _ 0 (by rw [List.length_reverse, prefix_length]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

/-- All terms are positive. -/
lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n :=
  (prefix_invariant (n - 1)).1 _ (mem_terms_of_le hn (by omega))

/-- A common prime divisor of `m` and `c` makes their gcd exceed one. -/
lemma gcd_large_of_prime {p m c : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hpc : p ∣ c) : 1 < Nat.gcd m c :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hpc))

/-- For every bound there is a prime above it that divides some term. -/
lemma unbounded_prime_factors (B : ℕ) :
    ∃ q i : ℕ, q.Prime ∧ B < q ∧ 1 ≤ i ∧ q ∣ a i := by
  by_contra! hb
  obtain ⟨q, hqB, hqP⟩ := Nat.exists_infinite_primes (B + 1)
  have noQ (i : ℕ) (hi : 1 ≤ i) : ¬ q ∣ a i := hb q i hqP (by omega) hi
  obtain ⟨N, hN⟩ := eventually_above (q * B)
  obtain ⟨_, _, hg0, hg1, hg2, hcop, _⟩ := prefix_invariant N
  have he0 : (terms N).getD 0 0 = a (N + 4) := by
    rw [recent_eq N 0 (by decide)]
    simp
  have he1 : (terms N).getD 1 0 = a (N + 3) := by
    rw [recent_eq N 1 (by decide), show N + 4 - 1 = N + 3 by omega]
  have he2 : (terms N).getD 2 0 = a (N + 2) := by
    rw [recent_eq N 2 (by decide), show N + 4 - 2 = N + 2 by omega]
  obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (show (terms N).getD 2 0 ≠ 1 by omega)
  have hpB : p ≤ B := by
    by_contra! h
    exact hb p (N + 2) hp h (by omega) (he2 ▸ hpD)
  have hco : Nat.Coprime p ((terms N).getD 0 0 * (terms N).getD 1 0) :=
    hcop.coprime_dvd_left hpD
  have hqco : Nat.Coprime q ((terms N).getD 0 0 * (terms N).getD 1 0) :=
    (hqP.coprime_iff_not_dvd.mpr (by rw [he0]; exact noQ (N + 4) (by omega))).mul_right
      (hqP.coprime_iff_not_dvd.mpr (by rw [he1]; exact noQ (N + 3) (by omega)))
  have hpq : 0 < q * p := Nat.mul_pos hqP.pos hp.pos
  have hnew : q * p ∉ terms N := by
    intro hm
    obtain ⟨i, hi, _, hei⟩ := exists_index_of_mem hm
    exact noQ i hi ⟨p, hei⟩
  have hchoice : 0 < q * p ∧ q * p ∉ terms N ∧
      1 < Nat.gcd (q * p) ((terms N).getD 2 0) ∧
      Nat.Coprime (q * p) ((terms N).getD 0 0 * (terms N).getD 1 0) :=
    ⟨hpq, hnew, gcd_large_of_prime hp hpq (dvd_mul_left p q) hpD, hqco.mul_left hco⟩
  have he : next (terms N) ≤ q * p := Nat.sInf_le hchoice
  rw [next_eq] at he
  exact (not_le_of_gt (hN (N + 5) (by omega))) (he.trans (Nat.mul_le_mul_left q hpB))

/-- Every prime divides arbitrarily late terms. -/
lemma prime_divides_late {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i ≥ N, 1 ≤ i ∧ p ∣ a i := by
  by_contra! hn
  let B := (terms N).sum
  let w := p ^ (B + 1)
  have hBw : B < w := by
    dsimp [w]
    exact (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
  have hwp : p ∣ w := dvd_pow_self p (by omega)
  obtain ⟨q, j, hq, hqw, hj, hja⟩ := unbounded_prime_factors w
  let first : Set ℕ := {i | 1 ≤ i ∧ q ∣ a i}
  let m := sInf first
  have hm : m ∈ first := Nat.sInf_mem ⟨j, hj, hja⟩
  have hm1 : 1 ≤ m := hm.1
  have hm2 : q ∣ a m := hm.2
  have hmge : N + 5 ≤ m := by
    by_contra! h
    have hz : a m ∈ terms N := mem_terms_of_le hm1 (by omega)
    have hlt := (Nat.le_of_dvd (a_pos hm1) hm2).trans (List.le_sum_of_mem hz)
    change q ≤ B at hlt
    omega
  let k := m - 5
  have hkm : k + 5 = m := by dsimp [k]; omega
  have hkN : N ≤ k := by omega
  have noQ : ∀ x ∈ terms k, ¬ q ∣ x := by
    intro x hx hd
    obtain ⟨i, hi, hik, he⟩ := exists_index_of_mem hx
    have hmle : m ≤ i := Nat.sInf_le (show i ∈ first from ⟨hi, he.symm ▸ hd⟩)
    omega
  obtain ⟨t, ht⟩ := hm2
  have hnt : next (terms k) = q * t := by rw [next_eq, hkm, ht]
  have htpos : 0 < t := by
    have hpos := a_pos hm1
    rw [ht] at hpos
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  obtain ⟨_, _, hg, hc⟩ := next_spec k
  obtain ⟨r, hr, hgd⟩ := Nat.exists_prime_and_dvd (show
    Nat.gcd (next (terms k)) ((terms k).getD 2 0) ≠ 1 by omega)
  have hrn := hgd.trans (Nat.gcd_dvd_left _ _)
  have hrc := hgd.trans (Nat.gcd_dvd_right _ _)
  have hrcmem : (terms k).getD 2 0 ∈ terms k := by
    rw [List.getD_eq_getElem _ _ (by rw [prefix_length]; omega)]
    exact List.getElem_mem _
  rw [hnt, hr.dvd_mul] at hrn
  have hrt : r ∣ t := by
    apply hrn.resolve_left
    intro h
    have he : r = q := (Nat.dvd_prime hq).mp h |>.resolve_left hr.ne_one
    exact noQ _ hrcmem (he ▸ hrc)
  have htco : Nat.Coprime t ((terms k).getD 0 0 * (terms k).getD 1 0) :=
    hc.of_dvd_left (by rw [hnt]; exact dvd_mul_left t q)
  have he0 : (terms k).getD 0 0 = a (k + 4) := by
    rw [recent_eq k 0 (by decide)]
    simp
  have he1 : (terms k).getD 1 0 = a (k + 3) := by
    rw [recent_eq k 1 (by decide), show k + 4 - 1 = k + 3 by omega]
  have hpco : Nat.Coprime p ((terms k).getD 0 0 * (terms k).getD 1 0) := by
    rw [he0, he1]
    exact (hp.coprime_iff_not_dvd.mpr (hn _ (by omega) (by omega))).mul_right
      (hp.coprime_iff_not_dvd.mpr (hn _ (by omega) (by omega)))
  have hnew : w * t ∉ terms k := by
    intro hz
    obtain ⟨i, hi, hik, hei⟩ := exists_index_of_mem hz
    by_cases hNi : N ≤ i
    · exact hn i hNi hi (hei.symm ▸ hwp.trans (dvd_mul_right w t))
    · have hmem : a i ∈ terms N := mem_terms_of_le hi (by omega)
      have hle := List.le_sum_of_mem hmem
      change a i ≤ B at hle
      have hwlt : w ≤ w * t := Nat.le_mul_of_pos_right w (by omega)
      omega
  have hwpos : 0 < w := by omega
  have hprod := Nat.mul_pos hwpos htpos
  have had : 0 < w * t ∧ w * t ∉ terms k ∧
      1 < Nat.gcd (w * t) ((terms k).getD 2 0) ∧
      Nat.Coprime (w * t) ((terms k).getD 0 0 * (terms k).getD 1 0) :=
    ⟨hprod, hnew, gcd_large_of_prime hr hprod (hrt.trans (dvd_mul_left t w)) hrc,
      (hpco.pow_left (B + 1)).mul_left htco⟩
  have hl : next (terms k) ≤ w * t := Nat.sInf_le had
  rw [hnt] at hl
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hqw htpos)) hl

end OMA.PrimeLate247225

theorem OMA.solution : OMA.R_oeis_a247225_R2_H1_R1.H1 := by
  intro p hp B
  obtain ⟨i, hi, _, hidvd⟩ := OMA.PrimeLate247225.prime_divides_late hp B
  exact ⟨i, hi, hidvd⟩
