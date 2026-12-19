import OMAReductions.R_oeis_a253897_R1

/-!
A finite prefix certificate for the greedy sequence starting at 3.
Source: https://oeis.org/A127644 (initial values, Robert Israel's table).
See also https://oeis.org/A253897 and reductions/oeis-a253897.R1.lean.
The list is only a witness. Each proposed extension is checked both for
admissibility and for the failure of every smaller candidate.
-/

open OMA.S_oeis_a253897

namespace PrefixCertificate

private def accepts (xs : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ xs ∧ xs.sum + m ∣ xs.prod * m)

private def valid (xs : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => accepts xs m && (List.range m).all (fun k => !accepts xs k) &&
      valid (xs ++ [m]) ms

private theorem extend (ms : List ℕ) (i : ℕ) (xs : List ℕ)
    (hi : initialTerms i = xs) (hv : valid xs ms = true) :
    initialTerms (i + ms.length) = xs ++ ms := by
  induction ms generalizing i xs with
  | nil => simpa using hi
  | cons m ms ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hv
    obtain ⟨⟨hm, hmin⟩, htail⟩ := hv
    let S := {k : ℕ | 0 < k ∧ k ∉ xs ∧ xs.sum + k ∣ xs.prod * k}
    have hmem : m ∈ S := of_decide_eq_true hm
    have he : OMA.S_oeis_a253897.next xs = m := by
      change sInf S = m
      refine le_antisymm (Nat.sInf_le hmem) (le_of_not_gt ?_)
      intro hlt
      have hb := hmin (sInf S) (List.mem_range.mpr hlt)
      have ha : accepts xs (sInf S) = true :=
        decide_eq_true (Nat.sInf_mem (s := S) ⟨m, hmem⟩)
      simp [ha] at hb
    have hi' : initialTerms (i + 1) = xs ++ [m] := by
      rw [initialTerms, hi, he]
    rw [List.length_cons, show i + (ms.length + 1) = i + 1 + ms.length by omega,
      ih _ _ hi' htail, List.append_assoc]
    rfl

private def tailValues : List ℕ :=
  [6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50, 36, 43, 47, 45]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : valid [3] tailValues = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem sorted : ([3] ++ tailValues).Perm (List.range' 1 50) := by decide +kernel

theorem certificate : (initialTerms 49).Perm (List.range' 1 50) := by
  have he : initialTerms 49 = [3] ++ tailValues := extend tailValues 0 [3] rfl checked
  rw [he]
  exact sorted

end PrefixCertificate

theorem OMA.solution : OMA.R_oeis_a253897_R1.H1 := by
  exact PrefixCertificate.certificate
