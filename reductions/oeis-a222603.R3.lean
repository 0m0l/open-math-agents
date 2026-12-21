import OMAStatements.S_oeis_a222603

/-!
# Reduction of OEIS A222603 via Step-Bound Regularity, Finite Base, and Consecutive Coalescence

Unlike `R1` (singleton funnels) and `R2` (`[k^2, 3k^2)` jump-sum/cut partitions), this reduction
decomposes `OMA.S_oeis_a222603.main` into three distinct mathematical components:

1. `H1`: Step-bound regularity of `h` (`p < h p ≤ 2 * p` and `IsPractical (h p)` for all practical `p`).
2. `H2`: Explicit finite-base connectivity up to `30` (all practical `p ≤ 30` reach `1` in `H`).
3. `H3`: Directed forward-orbit coalescence strictly between consecutive practical numbers above `30`.
-/

namespace OMA.R_oeis_a222603_R3

open OMA.S_oeis_a222603

/-- Step-bound regularity of the successor map `h`: for every practical number `p`,
`h p` is strictly greater than `p`, practical, and bounded above by `2 * p`. -/
def H1 : Prop :=
  ∀ p : ℕ, IsPractical p → p < h p ∧ IsPractical (h p) ∧ h p ≤ 2 * p

/-- Finite-base connectivity: `30` is practical and every practical number `p ≤ 30`
is reachable from `1` in `H`. -/
def H2 : Prop :=
  IsPractical 30 ∧ ∀ p : ℕ, IsPractical p → p ≤ 30 → H.Reachable 1 p

/-- Consecutive-practical orbit coalescence: for any two consecutive practical numbers
`p < q` with `30 ≤ p`, their directed forward `h`-orbits eventually intersect. -/
def H3 : Prop :=
  ∀ p q : ℕ, 30 ≤ p → IsPractical p → IsPractical q → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ IsPractical m) →
    ∃ i j : ℕ, h^[i] p = h^[j] q

section

private lemma adj_h (h1 : H1) {p : ℕ} (hp : IsPractical p) : H.Adj p (h p) := by
  obtain ⟨hlt, hqp, _⟩ := h1 p hp
  rw [H, SimpleGraph.fromRel_adj]
  exact ⟨Nat.ne_of_lt hlt, Or.inl ⟨hp, hqp, hlt, rfl⟩⟩

private lemma iterate_isPractical_and_reachable (h1 : H1) {p : ℕ} (hp : IsPractical p) :
    ∀ k : ℕ, IsPractical (h^[k] p) ∧ H.Reachable p (h^[k] p)
  | 0 => ⟨hp, SimpleGraph.Reachable.refl p⟩
  | k + 1 => by
    obtain ⟨hk_prac, hk_reach⟩ := iterate_isPractical_and_reachable h1 hp k
    rw [Function.iterate_succ_apply']
    exact ⟨(h1 (h^[k] p) hk_prac).2.1, hk_reach.trans (adj_h h1 hk_prac).reachable⟩

private lemma reachable_of_orbit_meet (h1 : H1) {p q i j : ℕ}
    (hp : IsPractical p) (hq : IsPractical q) (heq : h^[i] p = h^[j] q) :
    H.Reachable p q := by
  have hp_r : H.Reachable p (h^[i] p) := (iterate_isPractical_and_reachable h1 hp i).2
  have hq_r : H.Reachable q (h^[j] q) := (iterate_isPractical_and_reachable h1 hq j).2
  rw [heq] at hp_r
  exact hp_r.trans hq_r.symm

private lemma reachable_one_of_ge_thirty (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ q : ℕ, 30 ≤ q → IsPractical q → H.Reachable 1 q := by
  classical
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq_ge hq_prac
    rcases eq_or_lt_of_le hq_ge with rfl | hgt
    · exact h2.2 30 h2.1 le_rfl
    · let S : Finset ℕ := (Finset.Ico 30 q).filter IsPractical
      have hS_ne : S.Nonempty :=
        ⟨30, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hgt⟩, h2.1⟩⟩
      let p : ℕ := S.max' hS_ne
      have hp_mem : p ∈ S := Finset.max'_mem S hS_ne
      obtain ⟨hp_Ico, hp_prac⟩ := Finset.mem_filter.mp hp_mem
      obtain ⟨hp_ge, hp_lt⟩ := Finset.mem_Ico.mp hp_Ico
      have hno_between : ∀ m : ℕ, p < m → m < q → ¬ IsPractical m := by
        intro m hpm hmq hm_prac
        have hm_mem : m ∈ S :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨le_trans hp_ge (Nat.le_of_lt hpm), hmq⟩, hm_prac⟩
        exact absurd (Finset.le_max' S m hm_mem) (Nat.not_le_of_gt hpm)
      obtain ⟨i, j, heq⟩ := h3 p q hp_ge hp_prac hq_prac hp_lt hno_between
      have hp_reach : H.Reachable 1 p := ih p hp_lt hp_ge hp_prac
      exact hp_reach.trans (reachable_of_orbit_meet h1 hp_prac hq_prac heq)

private lemma reachable_one (h1 : H1) (h2 : H2) (h3 : H3)
    {p : ℕ} (hp : IsPractical p) : H.Reachable 1 p := by
  by_cases hle : p ≤ 30
  · exact h2.2 p hp hle
  · exact reachable_one_of_ge_thirty h1 h2 h3 p (Nat.le_of_not_le hle) hp

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a222603.main := by
  intro h1 h2 h3 p q hp hq
  exact (reachable_one h1 h2 h3 hp).symm.trans (reachable_one h1 h2 h3 hq)

end OMA.R_oeis_a222603_R3
