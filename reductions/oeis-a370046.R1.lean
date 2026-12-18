import OMAStatements.S_oeis_a370046
import Mathlib

-- Reduction oeis-a370046.R1 of A370046: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused positive number whose binary value is a substring of the binary value o
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined: the sum of the earlier terms is an admissible candidate. It is
  positive, its binary value is trivially a substring of itself, and it is larger than every
  earlier term because there are at least two of them, all positive (`adm_nonempty`). So `next`
  picks a positive number not used before (`step`, `inv`);
* `terms j` is a suffix of every later `terms (j + d)` (`suffix`), so the newest term of a later
  list is new with respect to every earlier term. Together with `a 1 = 1 ∈ terms 0` this makes `a`
  injective on `n ≥ 1`, and every term is positive (`a_pos`, `a_inj`).
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; numerically all of them occur among
the first 148 terms, the largest of which is 259. `H2`: every `m > 100` occurs, the open part.
-/

namespace OMA.R_oeis_a370046_R1

open OMA.S_oeis_a370046

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, a n = m

/-- In a list of positive numbers with at least two entries, every entry is below the sum. -/
theorem lt_sum_of_mem {l : List ℕ} (hpos : ∀ z ∈ l, 0 < z) (hlen : 2 ≤ l.length) {z : ℕ}
    (hz : z ∈ l) : z < l.sum := by
  have hsum := List.sum_erase hz
  have hne : l.erase z ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_erase_of_mem hz] at this
    simp at this
    omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  have hw' : w ∈ l := List.mem_of_mem_erase hw
  have h1 := List.le_sum_of_mem hw
  have h2 := hpos w hw'
  omega

/-- For a list of positive numbers with at least two entries, the candidate set is nonempty. -/
theorem adm_nonempty (l : List ℕ) (hpos : ∀ z ∈ l, 0 < z) (hlen : 2 ≤ l.length) :
    {k : ℕ | 0 < k ∧ k ∉ l ∧ List.IsInfix (bin k) (bin l.sum)}.Nonempty := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ l := by
    rcases l with _ | ⟨x, l⟩
    · simp at hlen
    · exact ⟨x, List.mem_cons_self⟩
  refine ⟨l.sum, ?_, ?_, List.infix_refl _⟩
  · have := lt_sum_of_mem hpos hlen hx
    omega
  · intro hmem
    have := lt_sum_of_mem hpos hlen hmem
    omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

/-- The invariant: no repetitions, positive entries, `k + 2` entries. -/
theorem inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 0 < z) ∧ (terms k).length = k + 2 := by
  induction k with
  | zero => exact ⟨by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨hnd, hpos, hlen⟩ := ih
    have hs := Nat.sInf_mem (adm_nonempty (terms k) hpos (by omega))
    have hs' : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
        List.IsInfix (bin (next (terms k))) (bin (terms k).sum) := hs
    obtain ⟨h1, h2, -⟩ := hs'
    rw [terms_succ]
    refine ⟨List.nodup_cons.mpr ⟨h2, hnd⟩, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact hpos z hz
    · rw [List.length_cons, hlen]

theorem next_not_mem (k : ℕ) : next (terms k) ∉ terms k := by
  have hs := Nat.sInf_mem (adm_nonempty (terms k) (inv k).2.1 (by rw [(inv k).2.2]; omega))
  have hs' : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      List.IsInfix (bin (next (terms k))) (bin (terms k).sum) := hs
  exact hs'.2.1

theorem suffix (j d : ℕ) : ∃ s, terms (j + d) = s ++ terms j := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨next (terms (j + d)) :: s, by rw [← Nat.add_assoc, terms_succ, hs, List.cons_append]⟩

theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  rcases k with _ | k
  · decide
  · rw [terms_succ]
    exact List.mem_cons_self

theorem one_mem (k : ℕ) : 1 ∈ terms k := by
  obtain ⟨s, hs⟩ := suffix 0 k
  rw [Nat.zero_add] at hs
  rw [hs]
  exact List.mem_append_right _ (by decide)

/-- The term `a n` for `n ≥ 2` is the head of `terms (n - 2)`. -/
theorem a_eq {n : ℕ} (h : 2 ≤ n) : a n = (terms (n - 2)).headD 0 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega)]

theorem a_one : a 1 = 1 := rfl

theorem a_pos {n : ℕ} (h1 : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    rw [a_one]
    exact Nat.one_pos
  · rw [a_eq h]
    exact (inv _).2.1 _ (head_mem _)

/-- The head of `terms k` is not `1` and differs from every entry of `terms j`, `j < k`. -/
theorem head_new {j k : ℕ} (h : j < k) : (terms k).headD 0 ∉ terms j := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk : (terms (k' + 1)).headD 0 = next (terms k') := by rw [terms_succ]; rfl
  rw [hk]
  intro hmem
  obtain ⟨s, hs⟩ := suffix j (k' - j)
  rw [show j + (k' - j) = k' by omega] at hs
  have hsub : terms j ⊆ terms k' := by
    rw [hs]
    exact List.subset_append_right _ _
  exact next_not_mem k' (hsub hmem)

theorem a_ne_of_lt {n n' : ℕ} (h1 : 1 ≤ n) (hlt : n < n') : a n ≠ a n' := by
  intro he
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- n = 1, n' ≥ 2
    have hn1 : n = 1 := by omega
    subst hn1
    rw [a_one, a_eq (by omega : 2 ≤ n')] at he
    rcases Nat.eq_zero_or_pos (n' - 2) with h0 | h0
    · rw [h0] at he
      exact absurd he (by decide)
    · apply head_new h0
      rw [← he]
      exact one_mem 0
  · rw [a_eq hn, a_eq (by omega : 2 ≤ n')] at he
    apply head_new (show n - 2 < n' - 2 by omega)
    rw [← he]
    exact head_mem _

theorem a_inj {n n' : ℕ} (h1 : 1 ≤ n) (h1' : 1 ≤ n') (he : a n = a n') : n = n' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact a_ne_of_lt h1 hlt he
  · exact a_ne_of_lt h1' hlt he.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370046.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos hn, fun n hn n' hn' he => a_inj hn hn' he, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  obtain ⟨n, hn⟩ : ∃ n, a n = m := by
    rcases Nat.lt_or_ge 100 m with h | h
    · exact h2 m h
    · exact h1 m hm' h
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [a] at hn
      omega
    · exact h
  exact ⟨n, hn1, hn⟩

end OMA.R_oeis_a370046_R1
