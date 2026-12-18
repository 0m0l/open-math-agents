import OMAStatements.S_oeis_a357449
import Mathlib

-- Reduction oeis-a357449.R1 of A357449: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that the binary string of a(n) plus the large
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

/-!
`main` proves positivity and injectivity of `n ↦ a (n + 1)`:
* the greedy step is always defined: if `L` is the length of the concatenation of the earlier
  binary strings, then `2^L` is admissible (`adm_nonempty`). It exceeds every earlier term
  (each `x` is below `2^(len (bin x))` and `len (bin x) ≤ L`), and `bin (2^L + max)` has more than
  `L` bits, so it cannot be a substring of the concatenation. Hence for the nonempty list
  `pre (n + 1)` the next term is positive and new (`next_mem`);
* the lists `pre n` only grow by appending (`pre_subset`), so `a (n + 1)` lies in every later
  `pre (n' + 1)`, while `a (n' + 1)` does not: the terms are pairwise distinct (`a_ne_of_lt`).
Surjectivity is split at 20. `H1`: every `m ≤ 20` occurs; numerically all of them occur among
`a(1), ..., a(41)`, the largest of which is 66. `H2`: every `m > 20` occurs, the open part
(normality-type behaviour of the greedy concatenation; all `m ≤ 500` occur by index 1777).
-/

namespace OMA.R_oeis_a357449_R1

open OMA.S_oeis_a357449

/-- The finite range of the permutation claim: every `m` in `[1, 20]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 20 → ∃ n : ℕ, a (n + 1) = m

/-- The open tail of the permutation claim: every `m > 20` occurs. -/
def H2 : Prop := ∀ m : ℕ, 20 < m → ∃ n : ℕ, a (n + 1) = m

/-- Every number is below 2 to the length of its binary string. -/
theorem lt_pow_bin (x : ℕ) : x < 2 ^ (bin x).length := by
  unfold bin
  split_ifs with h
  · subst h
    simp
  · rw [List.length_reverse]
    exact Nat.lt_base_pow_length_digits (by norm_num)

/-- A number at least `2^L` has a binary string longer than `L`. -/
theorem len_bin_gt (y L : ℕ) (hy : 2 ^ L ≤ y) : L < (bin y).length := by
  by_contra hcon
  push_neg at hcon
  have h2 : 2 ^ (bin y).length ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hcon
  have := lt_pow_bin y
  omega

/-- Each entry's binary string is at most as long as the whole concatenation. -/
theorem len_bin_le (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    (bin x).length ≤ (l.flatMap bin).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The candidate set is nonempty: `2^L` is admissible. -/
theorem adm_nonempty (l : List ℕ) :
    {m | 0 < m ∧ m ∉ l ∧ ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)}.Nonempty := by
  set L := (l.flatMap bin).length with hL
  refine ⟨2 ^ L, by positivity, ?_, ?_⟩
  · intro hmem
    have h1 := lt_pow_bin (2 ^ L)
    have h2 := len_bin_le l _ hmem
    have h3 : 2 ^ (bin (2 ^ L)).length ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h2
    omega
  · intro hinf
    have h1 := hinf.length_le
    have h2 := len_bin_gt (2 ^ L + l.foldr max 0) L (by omega)
    omega

/-- After a nonempty list, the next term is positive and new. -/
theorem next_mem (l : List ℕ) (hl : l ≠ []) : 0 < next l ∧ next l ∉ l := by
  have h := Nat.sInf_mem (adm_nonempty l)
  have he : next l = sInf {m | 0 < m ∧ m ∉ l ∧
      ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)} := by
    unfold next
    rw [if_neg hl]
  rw [he]
  exact ⟨h.1, h.2.1⟩

theorem pre_ne_nil (n : ℕ) : pre (n + 1) ≠ [] := by
  show pre n ++ [next (pre n)] ≠ []
  simp

/-- The lists of first terms only grow. -/
theorem pre_subset (k d : ℕ) : pre k ⊆ pre (k + d) := by
  induction d with
  | zero => exact List.Subset.refl _
  | succ d ih =>
    intro x hx
    have hpre : pre (k + (d + 1)) = pre (k + d) ++ [next (pre (k + d))] := rfl
    rw [hpre]
    exact List.mem_append_left _ (ih hx)

theorem a_mem_pre (n : ℕ) : a n ∈ pre (n + 1) := by
  show next (pre n) ∈ pre n ++ [next (pre n)]
  simp

theorem a_pos (n : ℕ) : 0 < a (n + 1) := (next_mem _ (pre_ne_nil n)).1

theorem a_not_mem (n : ℕ) : a (n + 1) ∉ pre (n + 1) := (next_mem _ (pre_ne_nil n)).2

theorem a_ne_of_lt {n n' : ℕ} (h : n < n') : a (n + 1) ≠ a (n' + 1) := by
  intro he
  have hmem : a (n + 1) ∈ pre (n' + 1) := by
    have h1 := a_mem_pre (n + 1)
    obtain ⟨d, hd⟩ : ∃ d, n' + 1 = n + 1 + 1 + d := ⟨n' - n - 1, by omega⟩
    rw [hd]
    exact pre_subset _ d h1
  rw [he] at hmem
  exact a_not_mem n' hmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357449.main := by
  intro h1 h2
  refine ⟨a_pos, ?_, ?_⟩
  · intro n n' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact a_ne_of_lt hlt he
    · exact a_ne_of_lt hlt he.symm
  · intro m hm
    rcases Nat.lt_or_ge 20 m with h | h
    · exact h2 m h
    · exact h1 m hm h

end OMA.R_oeis_a357449_R1
