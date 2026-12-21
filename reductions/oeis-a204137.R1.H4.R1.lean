import OMAReductions.R_oeis_a204137_R1

/-!
# Reduction oeis-a204137.R1.H4.R1: Admissibility vs. greedy selection on the left edge

For OEIS A204137, `rowList (n + 1) = rowList n ++ [sInf {q | q.Prime ∧ Valid (rowList n ++ [q])}]`.
By locality of the difference triangle (`tab_congr_prefix`), the left-edge entry `T n 0` depends
only on `row 0, ..., row n`. Thus if `p` is the least prime making `rowList n ++ [p]` valid and
producing `tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m`, then `T n 0 = m`.

Mirroring `oeis-a204137.R1.H2` (which guards with `∀ c, row c ≠ p` because `Valid` enforces global
pairwise distinctness), this reduction separates `oeis-a204137.R1.H4` into two orthogonal,
mutually independent sub-problems:
- `H1`: any positive odd nonprime `m` that never appears on the left edge (`∀ r > 0, T r 0 ≠ m`)
  remains admissible on the left edge arbitrarily late.
- `H2`: any positive odd nonprime `m` that is admissible on the left edge arbitrarily late is
  selected greedily (as the minimal valid prime) at some step `n ≥ 1`.
-/

namespace OMA.R_oeis_a204137_R1_H4_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

private theorem tab_congr_prefix {R₁ R₂ : ℕ → ℕ} :
    ∀ r c : ℕ, (∀ i : ℕ, c ≤ i → i ≤ c + r → R₁ i = R₂ i) →
      tab R₁ r c = tab R₂ r c
  | 0, c, h => h c le_rfl le_rfl
  | r + 1, c, h => by
    simp only [tab]
    rw [tab_congr_prefix r c (fun i h1 h2 => h i h1 (by omega)),
        tab_congr_prefix r (c + 1) (fun i h1 h2 => h i (by omega) (by omega))]

private theorem T_eq_of_sInf_eq {n p : ℕ}
    (hsInf : sInf {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} = p) :
    T n 0 = tab (fun i => (rowList n ++ [p]).getD i 0) n 0 := by
  apply tab_congr_prefix n 0
  intro i _ hi
  have hlt : i < n + 1 := by omega
  have hrl : rowList (n + 1) = rowList n ++ [p] := by
    rw [rowList, hsInf]
  rw [← hrl, OMA.R_oeis_a204137_R1.rowList_getD hlt]

/-- Hypothesis 1 (left-edge admissibility): any positive odd nonprime `m` that never appears on
the left edge can be realized at the left edge of a valid prime extension arbitrarily late. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

/-- Hypothesis 2 (greedy selection): any positive odd nonprime `m` that is admissible arbitrarily
late is realized by the minimal valid prime at some step `n ≥ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ m.Prime → Odd m →
    (∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m) →
    ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m ∧
      ∀ q : ℕ, q < p → ¬ (q.Prime ∧ Valid (rowList n ++ [q]))

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1.H4 := by
  intro h1 h2 m hm hnp hodd
  by_contra hmiss
  push_neg at hmiss
  obtain ⟨n, p, hn, hp, hval, htab, hmin⟩ := h2 m hm hnp hodd (h1 m hm hnp hodd hmiss)
  have hsInf : sInf {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} = p := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hp, hval⟩
    · have hnonempty : Set.Nonempty {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} :=
        ⟨p, hp, hval⟩
      apply le_csInf hnonempty
      intro q hq
      by_contra hlt
      exact hmin q (Nat.lt_of_not_ge hlt) hq
  have hT : T n 0 = m := by
    rw [T_eq_of_sInf_eq hsInf, htab]
  exact hmiss n hn hT

end OMA.R_oeis_a204137_R1_H4_R1
