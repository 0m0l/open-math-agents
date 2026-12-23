import OMAStatements.S_oeis_a053695

-- Reduction oeis-a053695.R1 of A053695: Differences between record prime gaps.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduce the enumeration to consecutive record values

`H1` is the actual prime-gap assertion for two record values with no record value strictly
between them.  `H2` says that there are infinitely many record values.  The proof below supplies
all the `Nat.nth` bookkeeping: its members are record values, its order is strict, and its
successor is the least record value above the preceding one.
-/

namespace OMA.R_oeis_a053695_R1

open OMA.S_oeis_a053695

/-- Consecutive record gaps at most double. -/
def H1 : Prop :=
  ∀ a b : ℕ, (∃ k, IsRecord k ∧ gap k = a) → (∃ k, IsRecord k ∧ gap k = b) → a < b →
    (∀ c : ℕ, (∃ k, IsRecord k ∧ gap k = c) → a < c → c < b → False) → b ≤ 2 * a

/-- There are infinitely many record gaps. -/
def H2 : Prop := Set.Infinite {g : ℕ | ∃ k, IsRecord k ∧ gap k = g}

lemma recordGap_mem (hinf : H2) (n : ℕ) : ∃ k, IsRecord k ∧ gap k = recordGap n := by
  exact Nat.nth_mem_of_infinite hinf n

lemma recordGap_strictMono (hinf : H2) : StrictMono recordGap := by
  exact Nat.nth_strictMono hinf

/-- The next enumerated record value is the least record value above the current one. -/
lemma recordGap_succ_le (hinf : H2) {n c : ℕ}
    (hc : ∃ k, IsRecord k ∧ gap k = c) (hnc : recordGap n < c) : recordGap (n + 1) ≤ c := by
  classical
  have hc_nth : Nat.nth (fun g : ℕ => ∃ k, IsRecord k ∧ gap k = g)
      (Nat.count (fun g : ℕ => ∃ k, IsRecord k ∧ gap k = g) c) = c := Nat.nth_count hc
  have hn : n < Nat.count (fun g : ℕ => ∃ k, IsRecord k ∧ gap k = g) c := by
    by_contra h
    have hle := (recordGap_strictMono hinf).monotone (Nat.le_of_not_gt h)
    unfold recordGap at hle
    rw [hc_nth] at hle
    exact (not_le_of_gt hnc) hle
  have hle := (recordGap_strictMono hinf).monotone (Nat.succ_le_of_lt hn)
  unfold recordGap at hle
  rw [hc_nth] at hle
  exact hle

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053695.main := by
  intro h1 hinf n
  apply h1 (recordGap n) (recordGap (n + 1))
  · exact recordGap_mem hinf n
  · exact recordGap_mem hinf (n + 1)
  · exact recordGap_strictMono hinf (Nat.lt_succ_self n)
  · intro c hc hnc hcn
    have hle := recordGap_succ_le hinf hc hnc
    exact (not_le_of_gt hcn) hle

end OMA.R_oeis_a053695_R1
