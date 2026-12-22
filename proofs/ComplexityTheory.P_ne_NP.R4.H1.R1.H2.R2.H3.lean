import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H3: Hits y are determined by the length n preimage guess(y), so there are at most 2^n of them among 2^(2n), and 2*n^k is at most 2^n for large n by the limit of n^k/2^n.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H3 := by
  show ∀ (f : List Bool → List Bool), (∀ x, (f x).length = 2 * x.length) → ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ guess : List Bool → List Bool, ((Finset.univ.filter fun y : Fin (2 * n) → Bool => f (guess (List.ofFn y)) = List.ofFn y).card : ℚ) / 2 ^ (2 * n) ≤ (1 / (n : ℚ) ^ k) / 2
  intro f hf k
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N0 1, fun n hn guess => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hreal : (n : ℝ) ^ k / 2 ^ n < 1 / 2 := hN0 n hn0
  have hnat : 2 * n ^ k ≤ 2 ^ n := by
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_lt_iff₀ h2] at hreal
    have h3 : (2 : ℝ) * (n : ℝ) ^ k ≤ 2 ^ n := by linarith
    exact_mod_cast h3
  have hcard : (Finset.univ.filter fun y : Fin (2 * n) → Bool => f (guess (List.ofFn y)) = List.ofFn y).card ≤ 2 ^ n := by
    have hinj : Set.InjOn (fun y : Fin (2 * n) → Bool => fun i : Fin n => ((guess (List.ofFn y))[i.val]?).getD false) ((Finset.univ.filter fun y : Fin (2 * n) → Bool => f (guess (List.ofFn y)) = List.ofFn y : Finset (Fin (2 * n) → Bool)) : Set (Fin (2 * n) → Bool)) := by
      intro y1 h1 y2 h2 h12
      have h1' : f (guess (List.ofFn y1)) = List.ofFn y1 := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
      have h2' : f (guess (List.ofFn y2)) = List.ofFn y2 := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
      have l1 : (guess (List.ofFn y1)).length = n := by
        have h := hf (guess (List.ofFn y1))
        rw [h1', List.length_ofFn] at h
        omega
      have l2 : (guess (List.ofFn y2)).length = n := by
        have h := hf (guess (List.ofFn y2))
        rw [h2', List.length_ofFn] at h
        omega
      have hx : guess (List.ofFn y1) = guess (List.ofFn y2) := by
        apply List.ext_getElem (by rw [l1, l2])
        intro i hi1 hi2
        have hin : i < n := by omega
        have h : ((guess (List.ofFn y1))[i]?).getD false = ((guess (List.ofFn y2))[i]?).getD false := congrFun h12 ⟨i, hin⟩
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some, Option.getD_some] at h
        exact h
      apply List.ofFn_injective
      rw [← h1', ← h2', hx]
    have hle := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n → Bool))) _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool] at hle
    exact hle
  have hq1 : ((Finset.univ.filter fun y : Fin (2 * n) → Bool => f (guess (List.ofFn y)) = List.ofFn y).card : ℚ) ≤ 2 ^ n := by exact_mod_cast hcard
  have hq2 : (2 : ℚ) * (n : ℚ) ^ k ≤ 2 ^ n := by exact_mod_cast hnat
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
  have hnk : (0 : ℚ) < (n : ℚ) ^ k := pow_pos hnq k
  have h22 : (2 : ℚ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  rw [div_div, div_le_div_iff₀ (pow_pos (two_pos : (0 : ℚ) < 2) (2 * n)) (mul_pos hnk two_pos), h22, one_mul]
  exact mul_le_mul hq1 (by linarith) (le_of_lt (mul_pos hnk two_pos)) (le_of_lt (pow_pos (two_pos : (0 : ℚ) < 2) n))
