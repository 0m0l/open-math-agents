import OMAReductions.R_oeis_a335315_R1

-- Step oeis-a335315.R1.H1: hypothesis H1 of reduction oeis-a335315.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a335315_R1_H1

open OMA.S_oeis_a335315

private def dsumB (n : ℕ) : ℕ := n % 10 + (n / 10) % 10 + n / 100

private def pow10LenB (m : ℕ) : ℕ :=
  if m < 10 then 10 else if m < 100 then 100 else 1000

private def catB (x m : ℕ) : ℕ := x * pow10LenB m + m

private lemma dsumB_eq : ∀ n < 200, dsumB n = digitSum n := by decide +kernel

private lemma pow10LenB_eq : ∀ m < 200, 0 < m → pow10LenB m = 10 ^ (Nat.digits 10 m).length := by
  decide +kernel

private lemma catB_eq {x m : ℕ} (hm0 : 0 < m) (hm200 : m < 200) : catB x m = cat x m := by
  unfold catB cat
  rw [pow10LenB_eq m hm200 hm0]

private def checkStep (acc : List ℕ) (v : ℕ) : Bool :=
  let prev := acc.getLastD 0
  0 < v && v < 200 && prev < 200 && !(v ∈ acc) &&
    (catB prev v % (dsumB prev + dsumB v) == 0) &&
    (List.range v).all (fun m =>
      m == 0 || (m ∈ acc) || (catB prev m % (dsumB prev + dsumB m) != 0))

private lemma checkStep_sound (acc : List ℕ) (v : ℕ) (h : checkStep acc v = true) :
    next acc = v := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hvpos, hv200⟩, hp200⟩, hvnot⟩, hdvdB⟩, hmin⟩ := h
  set prev := acc.getLastD 0
  set S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ acc ∧ (digitSum prev + digitSum m) ∣ cat prev m}
  have hvmem : v ∈ S := by
    refine ⟨hvpos, hvnot, ?_⟩
    rw [← dsumB_eq prev hp200, ← dsumB_eq v hv200, ← catB_eq hvpos hv200]
    exact Nat.dvd_of_mod_eq_zero hdvdB
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hvmem
  · apply le_csInf ⟨v, hvmem⟩
    intro m hm
    by_contra hltm
    push Not at hltm
    rcases hmin m (List.mem_range.mpr hltm) with (hz | hmem) | hndvd
    · exact absurd hz (by have := hm.1; omega)
    · exact hm.2.1 hmem
    · have hm200 : m < 200 := by omega
      have hdiv := hm.2.2
      rw [← dsumB_eq prev hp200, ← dsumB_eq m hm200, ← catB_eq hm.1 hm200] at hdiv
      exact hndvd (Nat.mod_eq_zero_of_dvd hdiv)

private def checkChain (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => checkStep acc v && checkChain (acc ++ [v]) vs

private lemma terms_chain_eq :
    ∀ (vs : List ℕ) (k : ℕ) (acc : List ℕ), terms k = acc → checkChain acc vs = true →
      terms (k + vs.length) = acc ++ vs
  | [], k, acc, ht, _ => by simp [ht]
  | v :: vs, k, acc, ht, hck => by
    simp only [checkChain, Bool.and_eq_true] at hck
    have hnext : terms (k + 1) = acc ++ [v] := by
      simp only [terms, ht, checkStep_sound acc v hck.1]
    have hih := terms_chain_eq vs (k + 1) (acc ++ [v]) hnext hck.2
    rw [show k + (v :: vs).length = k + 1 + vs.length by simp; omega, hih]
    simp [List.append_assoc]

private def seqTail : List ℕ := [2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93, 69, 51, 87, 102, 78, 57, 114, 111, 104, 94, 77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73, 134, 136, 89, 91]
private def fullSeq : List ℕ := 1 :: seqTail
private def witnessN : List ℕ := [0, 1, 2, 13, 3, 4, 12, 8, 6, 44, 5, 9, 14, 23, 22, 15, 10, 50, 19, 17, 7, 16, 25, 24, 30, 34, 18, 47, 37, 51, 11, 27, 26, 53, 35, 36, 20, 85, 40, 46, 21, 28, 41, 59, 33, 31, 56, 55, 29, 86, 32, 93, 39, 72, 45, 48, 38, 97, 61, 62, 42, 84, 43, 78, 58, 49, 54, 63, 60, 92, 52, 82, 66, 113, 69, 64, 73, 102, 96, 70, 57, 65, 68, 88, 77, 75, 76, 94, 87, 116, 67, 117, 71, 91, 101, 74, 90, 89, 104, 79, 81]

private lemma chain_ok : checkChain [1] seqTail = true := by decide +kernel

private lemma witness_ok :
    (List.range 100).all (fun i =>
      let m := i + 1
      let n := witnessN.getD m 0
      1 ≤ n && n ≤ seqTail.length + 1 && fullSeq.getD (n - 1) 0 == m) = true := by
  decide +kernel

theorem h1 : OMA.R_oeis_a335315_R1.H1 := by
  intro m hm1 hm100
  have hck := List.all_eq_true.mp witness_ok (m - 1) (List.mem_range.mpr (by omega))
  rw [show m - 1 + 1 = m by omega] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨hn1, hnle⟩, hval⟩ := hck
  refine ⟨witnessN.getD m 0, hn1, ?_⟩
  rw [OMA.R_oeis_a335315_R1.a_eq (witnessN.getD m 0) seqTail.length hn1 (by omega)]
  have hterms : terms seqTail.length = fullSeq := by
    have := terms_chain_eq seqTail 0 [1] rfl chain_ok
    simpa [fullSeq] using this
  rw [hterms]
  exact hval

end OMA.P_oeis_a335315_R1_H1

theorem OMA.solution : OMA.R_oeis_a335315_R1.H1 :=
  OMA.P_oeis_a335315_R1_H1.h1
