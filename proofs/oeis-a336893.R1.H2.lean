import OMAReductions.R_oeis_a336893_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a336893

/-- A long string of ones makes the new digit sum a power of two
and the new concatenation odd. -/
private theorem fresh (l : List ℕ) : 0 < OMA.S_oeis_a336893.next l ∧
    OMA.S_oeis_a336893.next l ∉ l := by
  have rep (s : ℕ) : ∃ m : ℕ, s ≤ m ∧ (Nat.digits 10 m).sum = s := by
    induction s with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ s ih =>
      obtain ⟨m, hm, hs⟩ := ih
      refine ⟨1 + 10 * m, by omega, ?_⟩
      rw [Nat.digits_add 10 (by decide) 1 m (by decide) (by simp), List.sum_cons, hs]
      omega
  let j := digSum l + l.sum + 1
  have hbig : digSum l + l.sum + 1 < 2 ^ j := Nat.lt_two_pow_self
  obtain ⟨m, hm, hs⟩ := rep (2 ^ j - (digSum l + 1))
  let u := 1 + 10 * m
  have hset : u ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧
      Nat.Coprime (digSum (l ++ [k])) (cat (l ++ [k]))} := by
    refine ⟨by unfold u; omega, fun hu => ?_, ?_⟩
    · have := List.le_sum_of_mem hu
      unfold u at this
      omega
    have hd : Nat.digits 10 u = 1 :: Nat.digits 10 m :=
      Nat.digits_add 10 (by decide) 1 m (by decide) (by simp)
    have hsum : digSum (l ++ [u]) = 2 ^ j := by
      rw [digSum, List.map_append, List.sum_append]
      change digSum l + [(Nat.digits 10 u).sum].sum = _
      simp only [hd, List.sum_nil, List.sum_cons, hs, Nat.add_zero]
      omega
    rw [hsum]
    apply Nat.Coprime.pow_left
    apply Nat.coprime_two_left.mpr
    rw [cat, List.foldl_append]
    change Odd (cat l * 10 ^ (Nat.digits 10 u).length + u)
    rw [hd, List.length_cons, pow_succ]
    refine ⟨5 * (cat l * 10 ^ (Nat.digits 10 m).length + m), ?_⟩
    unfold u
    ring
  have hspec := Nat.sInf_mem (Set.nonempty_of_mem hset)
  exact ⟨hspec.1, hspec.2.1⟩

theorem OMA.solution : OMA.R_oeis_a336893_R1.H2 := by
  have seen {n t : ℕ} (hn : 1 ≤ n) (ht : n ≤ t) : a n ∈ L t := by
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [L, a]
    | succ t _ ih =>
      rw [L]
      exact List.mem_append_left _ ih
  have sep {n t : ℕ} (hn : 1 ≤ n) (ht : n < t) : a n ≠ a t := by
    intro h
    exact (fresh (L (t - 1))).2 (show a t ∈ L (t - 1) by rw [← h]; exact seen hn (by omega))
  intro n hn t ht he
  exact le_antisymm (le_of_not_gt fun h => sep ht h he.symm)
    (le_of_not_gt fun h => sep hn h he)
