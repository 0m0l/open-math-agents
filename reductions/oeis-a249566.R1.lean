import OMAStatements.S_oeis_a249566

-- Reduction oeis-a249566.R1
-- Credit: @bravehon8690
namespace OMA.R_oeis_a249566_R1
open OMA.S_oeis_a249566

-- Eventual monotonicity of the absolute endpoint, not the window width.
def H1 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) ≤
      (pr (n+1) : ℝ) ^ (1 + 1 / ((n+1 : ℕ) : ℝ))

-- The fifth successor fits arbitrarily late.
def H2 : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    (pr (n+5) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

-- A one-sided large span across five consecutive gaps.
def H3 : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) ≤ (pr (n+5) : ℝ)

lemma four {n : ℕ} (hn : 0 < n)
    (lo : (pr (n+4) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ)))
    (hi : (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) ≤ (pr (n+5) : ℝ)) : T n := by
  refine ⟨hn, ?_⟩
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have eq : {p : ℕ | p.Prime ∧ pr n < p ∧ (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))} =
      Nat.nth Nat.Prime '' Set.Icc n (n+3) := by
    ext p
    constructor
    · rintro ⟨hp, h1, h2⟩
      have h3 : p < pr (n+5) := by exact_mod_cast h2.trans_le hi
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
      unfold pr at h1 h3
      rw [← Nat.nth_count hp] at h1 h3
      have := sm.lt_iff_lt.mp h1
      have := sm.lt_iff_lt.mp h3
      rw [Set.mem_Icc]
      omega
    · rintro ⟨j, hj, rfl⟩
      rw [Set.mem_Icc] at hj
      refine ⟨Nat.prime_nth_prime j, sm (by omega : n-1 < j), ?_⟩
      have h : Nat.nth Nat.Prime j ≤ pr (n+4) := sm.monotone (by omega : j ≤ n+4-1)
      exact lt_of_le_of_lt (by exact_mod_cast h) lo
  rw [eq, Set.ncard_image_of_injective _ sm.injective, Set.ncard_eq_toFinset_card' _]
  simp [Nat.card_Icc]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249566.main := by
  classical
  rintro ⟨N, mon⟩ dense sparse fin
  obtain ⟨B, hb⟩ := fin.bddAbove
  obtain ⟨i, hi, fit⟩ := dense (max B N)
  let P := fun j : ℕ => i < j ∧ (pr j : ℝ) ^ (1 + 1 / (j : ℝ)) ≤ (pr (j+5) : ℝ)
  have ex : ∃ j, P j := sparse i
  generalize ek : Nat.find ex = k
  have hk : P k := ek ▸ Nat.find_spec ex
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hk.1))
  have ij : i ≤ j := Nat.le_of_lt_succ hk.1
  have prev : (pr (j+5) : ℝ) < (pr j : ℝ) ^ (1 + 1 / (j : ℝ)) := by
    rcases ij.eq_or_lt with e | e
    · exact e ▸ fit
    · by_contra! h
      exact Nat.find_min ex (show j < Nat.find ex by omega) ⟨e,h⟩
  have h := four (n := j+1) (by omega) (prev.trans_le (mon j (by omega))) hk.2
  have := hb (show j+1 ∈ {n : ℕ | T n} from h)
  omega
end OMA.R_oeis_a249566_R1
