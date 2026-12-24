import OMAReductions.R_oeis_a372368_R1
import Mathlib

namespace A372368H1Proof

open OMA.S_oeis_a372368

lemma len (k : ℕ) : (seqList k).length = k + 1 := by
  induction k with
  | zero => simp [seqList]
  | succ k ih => simp [seqList, ih]

lemma getD_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma le_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem h

lemma primorial_two' : primorial 2 = 2 := by decide

lemma primorial_zero' : primorial 0 = 1 := by decide

lemma gpf_ge_three {x : ℕ} (hx : 1 ≤ x) (h : ¬ IsPrimorial (rad x)) : 3 ≤ gpf x := by
  have hx2 : 2 ≤ x := by
    by_contra hc
    have : x = 1 := by omega
    subst this
    exact h ⟨0, by rw [primorial_zero']; simp [rad]⟩
  have hex : ∃ p ∈ x.primeFactors, 3 ≤ p := by
    by_contra hc
    push_neg at hc
    have hne : x.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have heq : x.primeFactors = {2} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      have hall : ∀ p ∈ x.primeFactors, p = 2 := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have := hpp.two_le
        have := hc p hp
        omega
      obtain ⟨q, hq⟩ := hne
      refine ⟨?_, hall⟩
      have := hall q hq
      rw [this] at hq
      exact hq
    apply h
    refine ⟨2, ?_⟩
    rw [primorial_two']
    simp [rad, heq]
  obtain ⟨p, hp, hp3⟩ := hex
  have : p ≤ gpf x := by
    unfold gpf
    apply le_csSup (Finset.bddAbove _)
    exact_mod_cast hp
  omega

lemma primeBelow_ge_two {g : ℕ} (hg : 3 ≤ g) : 2 ≤ primeBelow g := by
  unfold primeBelow
  apply le_csSup
  · exact ⟨g, fun p hp => hp.2.le⟩
  · exact ⟨Nat.prime_two, by omega⟩

lemma pos : ∀ k : ℕ, ∀ x ∈ seqList k, 1 ≤ x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp [seqList] at hx
    omega
  | succ k ih =>
    intro x hx
    rw [seqList, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · have hlast : 1 ≤ (seqList k).getD ((seqList k).length - 1) 0 :=
        ih _ (getD_mem (by rw [len]; omega))
      rw [hx]
      split_ifs with h
      · obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((seqList k).sum + 1)
        have hne : ({p : ℕ | Nat.Prime p ∧ p ∉ seqList k} : Set ℕ).Nonempty := by
          refine ⟨p, hp2, fun hm => ?_⟩
          have := le_sum hm
          omega
        have hm := Nat.sInf_mem hne
        exact hm.1.one_lt.le
      · have hg := gpf_ge_three hlast h
        have hq := primeBelow_ge_two hg
        set q := primeBelow (gpf ((seqList k).getD ((seqList k).length - 1) 0)) with hqdef
        have hne : ({m : ℕ | 0 < m ∧ q ∣ m ∧ m ∉ seqList k} : Set ℕ).Nonempty := by
          refine ⟨q * ((seqList k).sum + 1), by positivity, dvd_mul_right _ _, fun hm => ?_⟩
          have h1 := le_sum hm
          have h2 : (seqList k).sum + 1 ≤ q * ((seqList k).sum + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hm := Nat.sInf_mem hne
        exact hm.1

end A372368H1Proof

theorem OMA.solution : OMA.R_oeis_a372368_R1.H1 := by
  unfold OMA.R_oeis_a372368_R1.H1
  intro n hn
  unfold OMA.S_oeis_a372368.a
  apply A372368H1Proof.pos n
  apply A372368H1Proof.getD_mem
  rw [A372368H1Proof.len]
  omega
