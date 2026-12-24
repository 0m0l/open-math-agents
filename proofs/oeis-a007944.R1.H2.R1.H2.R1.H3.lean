import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a007944_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  suffices h : ∃ q, q.Prime ∧ (n - q).Prime ∧ q ≤ n by
    obtain ⟨q, a, b, c⟩ := h
    exact ⟨q, n - q, a, b, by omega⟩
  interval_cases n <;> norm_num [Nat.even_iff] at x0 <;> first
    | (use 3; norm_num; done)
    | (use 5; norm_num; done)
    | (use 7; norm_num; done)
    | (use 11; norm_num; done)
    | (use 13; norm_num; done)
    | (use 17; norm_num; done)
    | (use 19; norm_num; done)
    | (use 23; norm_num; done)
    | (use 29; norm_num; done)
    | (use 31; norm_num; done)
    | (use 37; norm_num; done)
    | (use 41; norm_num; done)
    | (use 43; norm_num; done)
    | (use 47; norm_num; done)
    | (use 53; norm_num; done)
    | (use 59; norm_num; done)
    | (use 61; norm_num; done)
    | (use 67; norm_num; done)
    | (use 71; norm_num; done)
    | (use 73; norm_num; done)
    | (use 79; norm_num; done)
    | (use 83; norm_num; done)
    | (use 89; norm_num; done)
    | (use 97; norm_num; done)
    | (use 101; norm_num; done)
    | (use 103; norm_num; done)
    | (use 107; norm_num; done)
    | (use 109; norm_num; done)
    | (use 113; norm_num; done)
    | (use 127; norm_num; done)
    | (use 131; norm_num; done)
    | (use 137; norm_num; done)
    | (use 139; norm_num; done)
    | (use 149; norm_num; done)
    | (use 151; norm_num; done)
    | (use 173; norm_num; done)
