import OMAReductions.R_opg_strange_series_R1

/-!
A mixed modulus sieve for the four remaining Collatz classes. The forward
modulo-256 tests are the ones already used in the R1 reduction of this step.
Three additional dyadic classes join the orbit of the previous integer.
The modulo-nine preimage test then eliminates four classes using smaller
starts and strong induction, as in Bařina's convergence sieve.
-/

-- Credit: @pRizz

namespace OMA.R_opg_strange_series_R1_H2_R2

open OMA.S_opg_strange_series
open Function

private theorem even_step {x : ℕ} (hx : x % 2 = 0) (hne : x ≠ 1) :
    f x = x / 2 := by simp [f, hx, hne]

private theorem odd_step {x : ℕ} (hx : x % 2 = 1) (hne : x ≠ 1) :
    f x = 3 * x + 1 := by simp [f, hx, hne]

private theorem outside32 (n : ℕ) (hn : 1 < n)
    (hc : ¬ (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31)) :
    ∃ k, f^[k] n < n := by
  obtain h | h | h | h | h :
      n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 := by omega
  · refine ⟨1, ?_⟩
    simp (disch := omega) [even_step]
    omega
  · refine ⟨3, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega
  · refine ⟨6, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega
  · refine ⟨8, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega
  · refine ⟨8, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega

set_option maxHeartbeats 2500000 in
private theorem descend256 {n : ℕ} (_hn : 1 < n)
    (hr : (n % 256 = 7 ∨ n % 256 = 15 ∨ n % 256 = 59 ∨ n % 256 = 135 ∨
      n % 256 = 143 ∨ n % 256 = 187) ∨
      (n % 256 = 39 ∨ n % 256 = 79 ∨ n % 256 = 95 ∨ n % 256 = 123 ∨
      n % 256 = 175 ∨ n % 256 = 199 ∨ n % 256 = 219)) :
    ∃ k, f^[k] n < n := by
  rcases hr with hr | hr
  · refine ⟨11, ?_⟩
    rcases hr with h | h | h | h | h | h <;>
      simp (disch := omega) [even_step, odd_step] <;> omega
  · refine ⟨13, ?_⟩
    rcases hr with h | h | h | h | h | h | h <;>
      simp (disch := omega) [even_step, odd_step] <;> omega

set_option maxHeartbeats 2000000 in
private theorem join_neighbor {n : ℕ}
    (hr : n % 256 = 63 ∨ n % 256 = 207 ∨ n % 256 = 223) :
    ∃ k, f^[k] n = f^[k] (n - 1) := by
  rcases hr with h | h | h
  · refine ⟨14, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega
  · refine ⟨10, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega
  · refine ⟨12, ?_⟩
    simp (disch := omega) [even_step, odd_step]
    omega

private theorem fromSmallerModThree {n : ℕ} (hn : 2 < n) (hr : n % 3 = 2) :
    ∃ m, 1 ≤ m ∧ m < n ∧ f^[2] m = n := by
  refine ⟨2 * (n / 3) + 1, by omega, by omega, ?_⟩
  simp (disch := omega) [even_step, odd_step]
  omega

private theorem fromSmallerModNine {n : ℕ} (hr : n % 9 = 4) :
    ∃ m, 1 ≤ m ∧ m < n ∧ f^[5] m = n := by
  refine ⟨8 * (n / 9) + 3, by omega, by omega, ?_⟩
  simp (disch := omega) [even_step, odd_step]
  omega

private theorem iterate_one (k : ℕ) : f^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih]; decide

private theorem converge_of_join {m n i j : ℕ}
    (hm : ∃ k, f^[k] m = 1) (hjoin : f^[i] n = f^[j] m) :
    ∃ k, f^[k] n = 1 := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨k + i, ?_⟩
  rw [iterate_add_apply, hjoin, ← iterate_add_apply, Nat.add_comm k j,
    iterate_add_apply, hk, iterate_one]

/-- Surviving inputs divisible by three. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 3 = 0 →
  n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
  ∃ k, f^[k] n < n

/-- Surviving inputs congruent to one modulo nine. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 9 = 1 →
  n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
  ∃ k, f^[k] n < n

/-- Surviving inputs congruent to seven modulo nine. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 9 = 7 →
  n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
  ∃ k, f^[k] n < n

theorem main : H1 → H2 → H3 → OMA.R_opg_strange_series_R1.H2 := by
  intro hmul hunit1 hunit7 n hn _
  have converge : ∀ m : ℕ, 1 ≤ m → ∃ k, f^[k] m = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · exact ⟨0, hm1⟩
      have hm2 : 1 < m := by omega
      have descend : (∃ k, f^[k] m < m) → ∃ k, f^[k] m = 1 := by
        rintro ⟨j, hj⟩
        have hpos := OMA.R_opg_strange_series_R1.iterate_pos hm j
        obtain ⟨k, hk⟩ := ih _ hj hpos
        exact ⟨k + j, by rw [iterate_add_apply, hk]⟩
      by_cases hc : m % 32 = 7 ∨ m % 32 = 15 ∨ m % 32 = 27 ∨ m % 32 = 31
      · have hm3 : 2 < m := by omega
        by_cases h3 : m % 3 = 2
        · obtain ⟨a, ha, hl, hf⟩ := fromSmallerModThree hm3 h3
          exact converge_of_join (ih a hl ha) (i := 0) (j := 2) hf.symm
        by_cases h9 : m % 9 = 4
        · obtain ⟨a, ha, hl, hf⟩ := fromSmallerModNine h9
          exact converge_of_join (ih a hl ha) (i := 0) (j := 5) hf.symm
        by_cases hjoin : m % 256 = 63 ∨ m % 256 = 207 ∨ m % 256 = 223
        · obtain ⟨k, hk⟩ := join_neighbor hjoin
          exact converge_of_join (ih (m - 1) (by omega) (by omega)) hk
        by_cases hleft : m % 256 ∈
            ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ)
        · have hall : m % 3 = 0 ∨ m % 9 = 1 ∨ m % 9 = 7 := by omega
          rcases hall with h | h | h
          · exact descend (hmul m hm2 h hleft)
          · exact descend (hunit1 m hm2 h hleft)
          · exact descend (hunit7 m hm2 h hleft)
        · apply descend (descend256 hm2 ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
          omega
      · exact descend (outside32 m hm2 hc)
  obtain ⟨k, hk⟩ := converge n (by omega)
  exact ⟨k, by rw [hk]; exact hn⟩

end OMA.R_opg_strange_series_R1_H2_R2
