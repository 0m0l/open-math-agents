-- Adapted from the merged A356751 finite certificate by @MBimrose.
import OMAReductions.R_oeis_a356751_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a356751

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma smallPrimes_spec :
    ∀ p : Fin 378, p.val ∈ smallPrimes ↔ p.val.Prime := by
  decide +kernel

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (p ∣ n → n < p * p))

private lemma primeTest_spec (n : ℕ) (hn : n < 378 * 378) :
    primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn2, h⟩
    by_contra hnp
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hbound : n.minFac < 378 := by
      by_contra! hlarge
      exact (not_le_of_gt hn) ((Nat.mul_le_mul hlarge hlarge).trans hsq)
    have hmem : n.minFac ∈ smallPrimes := (smallPrimes_spec ⟨n.minFac, hbound⟩).mpr hp
    exact (not_lt_of_ge hsq) (h _ hmem (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hmem hd
    rcases (Nat.dvd_prime hp).mp hd with h | rfl
    · subst p
      exact False.elim ((by decide : 1 ∉ smallPrimes) hmem)
    · simpa only [one_mul] using mul_lt_mul_of_pos_right hp.one_lt hp.pos

-- OEIS A356751 gives the count by direct enumeration. This version enumerates it
-- using only the possible least prime factors of a value in the finite range.
private def testTerm (m : ℕ) : Prop :=
  0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter (fun x => primeTest (x ^ 2 - x + m) = true)).card

private instance (m : ℕ) : Decidable (testTerm m) := by
  unfold testTerm
  infer_instance

private lemma term_iff (m : ℕ) (hm : m ≤ 377) : T m ↔ testTerm m := by
  have hfilter : ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)) =
      (Finset.Icc 1 m).filter (fun x => primeTest (x ^ 2 - x + m) = true) := by
    apply Finset.filter_congr
    intro x hx
    have hsq : x ^ 2 ≤ 377 ^ 2 := Nat.pow_le_pow_left ((Finset.mem_Icc.mp hx).2.trans hm) 2
    exact (primeTest_spec _ (by omega)).symm
  unfold T testTerm
  rw [hfilter]

private def terms : Finset ℕ :=
  {3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma terms_test : ∀ i : ↥terms, testTerm i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a356751_R1.H2 := by
  intro m hm
  have ht : m ∈ terms := by
    simpa [terms] using hm
  have hle : m ≤ 377 := by
    simp only [terms, Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  exact (term_iff m hle).mpr (terms_test ⟨m, ht⟩)

