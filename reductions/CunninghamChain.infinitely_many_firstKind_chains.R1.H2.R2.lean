import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2 of step CunninghamChain.infinitely_many_firstKind_chains.R1.H2
-- Credit: @Alewawa

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2

open CunninghamChain

/-- Prime prefixes of arbitrary length with a starting value greater than two. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

/-- Two has finite multiplicative order modulo every odd prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∃ j : ℕ, 0 < j ∧ (2 : ℕ) ^ j ≡ 1 [MOD p]

private theorem term_add_one (p i : ℕ) :
    firstKindTerm p i + 1 = 2 ^ i * (p + 1) := by
  induction i with
  | zero => simp [firstKindTerm]
  | succ i ih =>
    calc
      firstKindTerm p (i + 1) + 1 = 2 * (firstKindTerm p i + 1) := by
        simp only [firstKindTerm]
        omega
      _ = 2 ^ (i + 1) * (p + 1) := by
        rw [ih, pow_succ]
        ac_rfl

private theorem start_add_index_le (p i : ℕ) :
    p + i ≤ firstKindTerm p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change p + (i + 1) ≤ 2 * firstKindTerm p i + 1
    omega

private theorem term_shift (p d i : ℕ) :
    firstKindTerm (firstKindTerm p d) i = firstKindTerm p (d + i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun n => 2 * n + 1) ih

private theorem nonprime_of_period {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hperiod : (2 : ℕ) ^ j ≡ 1 [MOD p]) : ¬ (firstKindTerm p j).Prime := by
  have hbase : p + 1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
  have hmod : firstKindTerm p j + 1 ≡ 0 + 1 [MOD p] := by
    rw [term_add_one]
    simpa using hperiod.mul hbase
  have hdiv : p ∣ firstKindTerm p j :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hmod)
  have hlt : p < firstKindTerm p j :=
    lt_of_lt_of_le (by omega) (start_add_index_le p j)
  intro ht
  exact (ht.eq_one_or_self_of_dvd p hdiv).elim hp.ne_one (ne_of_lt hlt)

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1.H2 := by
  classical
  intro prefixes periods k hk
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p, hp_gt, hp_prefix⟩ := prefixes (B + k + 1)
  have hp : p.Prime := hp_prefix 0 (by omega)
  obtain ⟨j, hj, hperiod⟩ := periods p hp hp_gt
  have hex : ∃ i : ℕ, ¬ (firstKindTerm p i).Prime :=
    ⟨j, nonprime_of_period hp hj hperiod⟩
  let t := Nat.find hex
  have ht : ¬ (firstKindTerm p t).Prime := Nat.find_spec hex
  have hprefix (i : ℕ) (hi : i < t) : (firstKindTerm p i).Prime := by
    by_contra hn
    exact Nat.find_min hex hi hn
  have ht_ge : B + k + 1 ≤ t := by
    by_contra hn
    exact ht (hp_prefix t (by omega))
  refine ⟨firstKindTerm p (t - k), ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [term_shift]
    exact hprefix _ (by omega)
  · rw [term_shift, Nat.sub_add_cancel (show k ≤ t by omega)]
    exact ht
  · have h := start_add_index_le p (t - k)
    omega

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2
