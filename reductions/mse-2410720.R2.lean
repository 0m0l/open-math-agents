import OMAStatements.S_mse_2410720

-- Credit: @bigdegenenergy
namespace OMA.R_mse_2410720_R2

-- Each block supplies ten trial witnesses, one for each even input in the block.
private theorem block (q : ℕ) (w : Fin 10 → ℕ)
    (hw : ∀ r : Fin 10,
      let n := 2 * (10 * q + r.val + 2)
      let a := w r
      0 < a ∧ a < n ∧ 2 ∣ a ^ 2 + (n - a) ^ 2 ∧
        ((a ^ 2 + (n - a) ^ 2) / 2).Prime) :
    ∀ r : Fin 10, ∃ a : ℕ,
      let n := 2 * (10 * q + r.val + 2)
      0 < a ∧ a < n ∧ 2 ∣ a ^ 2 + (n - a) ^ 2 ∧
        ((a ^ 2 + (n - a) ^ 2) / 2).Prime :=
  fun r => ⟨w r, hw r⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bounded_search : ∀ q : ℕ, q < 50 → ∀ r : Fin 10, ∃ a : ℕ,
    let n := 2 * (10 * q + r.val + 2)
    0 < a ∧ a < n ∧ 2 ∣ a ^ 2 + (n - a) ^ 2 ∧
      ((a ^ 2 + (n - a) ^ 2) / 2).Prime := by
  intro q hq
  let w : Fin 50 → Fin 10 → ℕ := ![
    ![1, 1, 3, 1, 1, 5, 1, 5, 1, 5],
    ![5, 1, 3, 1, 7, 5, 1, 3, 1, 11],
    ![5, 1, 5, 1, 1, 5, 3, 13, 1, 1],
    ![5, 1, 5, 1, 1, 5, 13, 5, 1, 7],
    ![17, 1, 3, 7, 5, 17, 1, 3, 7, 1],
    ![7, 3, 13, 13, 5, 5, 3, 5, 17, 1],
    ![7, 5, 3, 3, 1, 7, 3, 29, 1, 1],
    ![17, 1, 19, 11, 15, 5, 23, 5, 1, 7],
    ![5, 1, 5, 1, 1, 5, 1, 9, 11, 1],
    ![5, 11, 3, 3, 5, 7, 1, 5, 1, 1],
    ![5, 1, 3, 1, 11, 15, 5, 3, 1, 1],
    ![5, 11, 5, 7, 1, 17, 5, 3, 13, 5],
    ![5, 1, 5, 3, 5, 5, 3, 13, 3, 1],
    ![7, 3, 3, 11, 1, 9, 1, 5, 1, 5],
    ![5, 15, 13, 1, 7, 19, 3, 3, 1, 25],
    ![7, 11, 9, 1, 5, 7, 1, 23, 7, 1],
    ![5, 1, 3, 1, 7, 5, 1, 5, 7, 17],
    ![7, 1, 13, 1, 5, 5, 5, 15, 11, 5],
    ![5, 5, 3, 3, 1, 7, 1, 13, 1, 11],
    ![7, 11, 9, 7, 1, 15, 23, 3, 1, 17],
    ![5, 1, 23, 1, 5, 5, 1, 3, 11, 7],
    ![5, 1, 5, 9, 11, 5, 1, 13, 9, 1],
    ![17, 1, 3, 1, 1, 7, 23, 25, 1, 1],
    ![9, 5, 5, 3, 1, 25, 3, 29, 19, 5],
    ![19, 5, 3, 3, 11, 15, 11, 19, 13, 5],
    ![5, 13, 5, 11, 25, 5, 23, 9, 1, 1],
    ![7, 3, 5, 1, 11, 7, 1, 5, 11, 7],
    ![19, 1, 3, 7, 7, 7, 3, 19, 1, 5],
    ![5, 3, 3, 1, 1, 15, 1, 3, 1, 1],
    ![5, 13, 5, 17, 5, 5, 1, 5, 37, 41],
    ![15, 13, 9, 1, 7, 17, 13, 5, 7, 5],
    ![7, 3, 9, 17, 1, 9, 13, 5, 1, 1],
    ![5, 5, 25, 1, 5, 29, 3, 3, 7, 1],
    ![15, 13, 5, 1, 11, 15, 5, 13, 9, 15],
    ![7, 1, 9, 1, 5, 5, 1, 3, 1, 7],
    ![5, 13, 13, 9, 1, 5, 1, 3, 7, 7],
    ![7, 5, 9, 3, 17, 7, 5, 13, 1, 5],
    ![5, 1, 5, 7, 1, 5, 23, 9, 11, 17],
    ![5, 3, 19, 3, 5, 5, 5, 3, 1, 1],
    ![17, 23, 3, 9, 1, 9, 15, 43, 1, 5],
    ![19, 3, 5, 7, 11, 9, 1, 3, 1, 1],
    ![7, 3, 19, 23, 7, 25, 23, 3, 13, 1],
    ![25, 5, 15, 9, 17, 15, 1, 25, 3, 1],
    ![25, 5, 3, 1, 5, 5, 1, 5, 29, 1],
    ![5, 1, 19, 11, 21, 5, 3, 9, 17, 1],
    ![5, 23, 3, 1, 5, 15, 11, 5, 11, 1],
    ![17, 1, 5, 1, 5, 5, 1, 5, 3, 7],
    ![7, 5, 5, 1, 1, 19, 1, 13, 1, 7],
    ![15, 43, 19, 3, 5, 17, 21, 5, 1, 1],
    ![17, 1, 15, 1, 1, 17, 13, 3, 7, 1]]
  refine block q (w ⟨q, hq⟩) ?_
  intro r
  interval_cases q <;> fin_cases r <;> norm_num [w]

/-- In the bounded range it suffices to find the first summand, since the
second is determined by subtraction. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 1000 → Even n →
    ∃ a : ℕ, 0 < a ∧ a < n ∧ 2 ∣ a ^ 2 + (n - a) ^ 2 ∧
      ((a ^ 2 + (n - a) ^ 2) / 2).Prime

/-- The complementary, unbounded range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a + b ∧ 2 ∣ a ^ 2 + b ^ 2 ∧
      ((a ^ 2 + b ^ 2) / 2).Prime

theorem bounded_case : H1 := by
  intro n hn hlo he
  obtain ⟨m, hm⟩ := he
  let q := (m - 2) / 10
  let r : Fin 10 := ⟨(m - 2) % 10, by omega⟩
  have hq : q < 50 := by dsimp [q]; omega
  have hr : n = 2 * (10 * q + r.val + 2) := by dsimp [q, r]; omega
  rw [hr]
  exact bounded_search q hq r

theorem main : H1 → H2 → type_of% @OMA.S_mse_2410720.main := by
  intro h1 h2 n hn he
  by_cases h : n ≤ 1000
  · have hn4 : 4 ≤ n := by
      obtain ⟨m, hm⟩ := he
      omega
    obtain ⟨a, ha, han, hd, hp⟩ := h1 n hn4 h he
    exact ⟨a, n - a, ha, Nat.sub_pos_of_lt han, by omega, hd, hp⟩
  · exact h2 n (by omega) he

end OMA.R_mse_2410720_R2
