import OMAStatements.S_mo_457091
import Mathlib

namespace OMA.W236

def vList : List ℕ := [1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2]

def v (k : ℕ) : ℕ := vList.getD (k - 1) 0

def Sv (n : ℕ) : ℚ := ∑ k ∈ Finset.Ico 1 n, (-1) ^ (k - 1) * (v k : ℚ) / k

theorem check : ∀ n ∈ Finset.Icc 2 200, 0 < v n ∧
    0 ≤ (-1 : ℚ) ^ (n - 1) * Sv n + (v n : ℚ) / n ∧
    (v n = 1 ∨ ¬ (0 ≤ (-1 : ℚ) ^ (n - 1) * Sv n + ((v n - 1 : ℕ) : ℚ) / n)) := by
  decide +kernel

theorem agree (u : ℕ → ℕ) (h1 : u 1 = 1)
    (hu : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧
      0 ≤ (-1 : ℚ) ^ (n - 1) * (∑ k ∈ Finset.Ico 1 n, (-1) ^ (k - 1) * (u k : ℚ) / k)
        + (m : ℚ) / n} (u n)) :
    ∀ n, n ≤ 201 → ∀ k, 1 ≤ k → k < n → u k = v k := by
  intro n
  induction n with
  | zero => intro _ k hk1 hk2; omega
  | succ n ih =>
    intro hn k hk1 hk2
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk2 with hlt | rfl
    · exact ih' k hk1 hlt
    · by_cases hk : k = 1
      · subst hk; rw [h1]; decide
      · have hk2' : 2 ≤ k := by omega
        have hS : (∑ j ∈ Finset.Ico 1 k, (-1 : ℚ) ^ (j - 1) * (u j : ℚ) / j) = Sv k := by
          unfold Sv
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Ico] at hj
          rw [ih' j hj.1 hj.2]
        have hl := hu k hk2'
        rw [hS] at hl
        obtain ⟨c1, c2, c3⟩ := check k (Finset.mem_Icc.2 ⟨hk2', by omega⟩)
        have hle : u k ≤ v k := hl.2 ⟨c1, c2⟩
        obtain ⟨hpos, hcond⟩ := hl.1
        by_contra hne
        have hlt : u k < v k := lt_of_le_of_ne hle hne
        rcases c3 with c3 | c3
        · omega
        · apply c3
          have hkpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
          have hcast : (u k : ℚ) ≤ ((v k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : u k ≤ v k - 1)
          have : (u k : ℚ) / k ≤ ((v k - 1 : ℕ) : ℚ) / k := div_le_div_of_nonneg_right hcast hkpos.le
          linarith

def LL : List (Fin 3) := [0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1]

theorem fin1 : LL.IsChain (fun x y : Fin 3 => (x = 0 → y ≠ 0) ∧ (x = 1 → y ≠ 0) ∧ (x = 2 → y = 0)) := by
  decide +kernel

end OMA.W236

open OMA.W236 in
theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 hu
  have hag := agree u h1 hu 201 le_rfl
  refine ⟨LL, fin1, ?_⟩
  have h2 : (List.range' 51 150).map u = (List.range' 51 150).map v := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range'_1] at hk
    exact hag k (by omega) (by omega)
  rw [h2]
  decide +kernel
