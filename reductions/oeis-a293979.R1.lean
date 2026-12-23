import OMAStatements.S_oeis_a293979

-- Reduction oeis-a293979.R1 of A293979: PrimeLatz map, trajectories become periodic
-- Credit: @vmancier
namespace OMA.R_oeis_a293979_R1

def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a293979.primeLatz^[k] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a293979.primeLatz^[k] n ≤ B

section Helpers

open OMA.S_oeis_a293979

private theorem bounded_imp_periodic {n B : ℕ} (h : ∀ k : ℕ, primeLatz^[k] n ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ primeLatz^[i + p] n = primeLatz^[i] n := by
  let g : ℕ → Fin (B + 1) := fun k => ⟨primeLatz^[k] n, Nat.lt_succ_of_le (h k)⟩
  obtain ⟨x, y, hxy, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hv : primeLatz^[x] n = primeLatz^[y] n := congrArg Fin.val hg
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y - x, by omega, by rw [show x + (y - x) = y by omega]; exact hv.symm⟩
  · exact ⟨y, x - y, by omega, by rw [show y + (x - y) = x by omega]; exact hv⟩

private theorem primeLatz_even {n : ℕ} (h : n % 2 = 0) : primeLatz n = n / 2 := by
  unfold primeLatz
  rw [if_pos h]

private theorem bounded_all (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, primeLatz^[k] n ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hev : n % 2 = 0
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · refine ⟨0, fun k => ?_⟩
        have : primeLatz 0 = 0 := by rw [primeLatz_even (by norm_num)]
        exact (Function.iterate_fixed this k).le
      · obtain ⟨B, hB⟩ := ih (n / 2) (by omega)
        refine ⟨max B n, fun k => ?_⟩
        cases k with
        | zero => simp
        | succ k =>
          rw [Function.iterate_succ_apply, primeLatz_even hev]
          exact le_trans (hB k) (le_max_left _ _)
    · by_cases h4 : n % 4 = 1
      · exact h1 n h4
      · exact h2 n (by omega)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293979.main := by
  intro h1 h2 n
  obtain ⟨B, hB⟩ := bounded_all h1 h2 n
  exact bounded_imp_periodic hB

end OMA.R_oeis_a293979_R1
