import FormalConjectures.ErdosProblems.«138»

/-!
At a fixed threshold M, mark the indices with W(k+1) ≤ M W(k).
A backward link to any earlier mark suffices, even across an arbitrarily
long gap, provided the cost per intervening step is uniformly bounded.
The links telescope to an exponential envelope on the marked set alone.
No restriction is placed on the quotients between successive marks.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2

open Erdos138 Filter

/-- Global growth beyond each fixed exponential envelope. -/
def H1 : Prop :=
  ∀ B C : ℕ, 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

/-- A bounded geometric mean back to some earlier mark at the same threshold. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ B N : ℕ, 0 < B ∧ ∀ k ≥ N, W (k + 1) ≤ M * W k →
    ∃ j < k, W (j + 1) ≤ M * W j ∧ W k ≤ W j * B ^ (k - j)

private theorem envelope (w : ℕ → ℕ) (P : ℕ → Prop) (B N : ℕ) (hb : 0 < B)
    (link : ∀ k ≥ N, P k → ∃ j < k, P j ∧ w k ≤ w j * B ^ (k - j)) :
    ∃ C : ℕ, ∀ k, P k → w k ≤ C * B ^ k := by
  let C := (Finset.range N).sup w
  refine ⟨C, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hn : k < N
    · have hw : w k ≤ C := Finset.le_sup (f := w) (Finset.mem_range.mpr hn)
      exact hw.trans (Nat.le_mul_of_pos_right _ (pow_pos hb k))
    obtain ⟨j, hj, hp, hw⟩ := link k (le_of_not_gt hn) hk
    calc
      w k ≤ w j * B ^ (k - j) := hw
      _ ≤ C * B ^ j * B ^ (k - j) := Nat.mul_le_mul_right _ (ih j hj hp)
      _ = C * B ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le]

theorem main : H1 → H2 → type_of% @Erdos138.erdos_138.variants.quotient := by
  intro growth links
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt b
  obtain ⟨B, N, hb, hlink⟩ := links M
  obtain ⟨C, hC⟩ := envelope W (fun i => W (i + 1) ≤ M * W i) B N hb hlink
  filter_upwards [growth B C hb] with k hk
  have hpos : (0 : ℚ) < W k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hk)
  have hstep : M * W k < W (k + 1) := lt_of_not_ge fun h => hk.not_ge (hC k h)
  exact hM.le.trans ((le_div_iff₀ hpos).2 (by exact_mod_cast hstep.le))

end OMA.R_Erdos138_erdos_138_variants_quotient_R2
