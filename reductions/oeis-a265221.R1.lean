import OMAStatements.S_oeis_a265221
-- Reduction oeis-a265221.R1 of A265221: the orbit of every n > 0 under the double 5x+1 / 3x+1
-- round T is eventually periodic.
-- Credit: @vmancier
-- The kernel runs the orbit of every 1 <= n <= 3000 (at most 1000 rounds) until a fixed point of T,
-- using a fuelled copy of oddPart that is proved equal to the statement's one (values stay below
-- 2^240). H1 is the finite range 3000 < n <= 1000000 and H2 the tail n > 1000000.

namespace OMA.R_oeis_a265221_R1

open OMA.S_oeis_a265221

/-- oddPart with fuel: exact below 2^f. -/
private def op : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m ≠ 0 ∧ 2 ∣ m then op f (m / 2) else m

private def T' (v : ℕ) : ℕ := 3 * op 250 (5 * op 250 v + 1) + 1

/-- Follow the orbit for at most fuel rounds until a fixed point. -/
private def go : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, v => decide (v < 2 ^ 240) && (T' v == v || go fuel (T' v))

/-- Block b covers n = 100 b + i for i < 100 (1 <= n <= 3000). -/
private def covered (b : ℕ) : Bool :=
  (List.range 100).all fun i =>
    decide (100 * b + i < 1) || decide (3000 < 100 * b + i) || go 1000 (100 * b + i)

private theorem op_le : ∀ f m, op f m ≤ m := by
  intro f
  induction f with
  | zero => intro m; simp [op]
  | succ f ih =>
    intro m
    rw [op]
    split
    · exact (ih _).trans (Nat.div_le_self m 2)
    · exact le_refl m

private theorem op_eq : ∀ f m, m < 2 ^ f → op f m = oddPart m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    obtain rfl : m = 0 := by omega
    rw [op, oddPart]
    simp
  | succ f ih =>
    intro m hm
    rw [op, oddPart]
    split
    · apply ih
      rw [pow_succ] at hm
      omega
    · rfl

private theorem T'_eq {v : ℕ} (hv : v < 2 ^ 240) : T' v = T v := by
  have h4 : (2 : ℕ) ^ 250 = 2 ^ 240 * 1024 := by
    rw [show (250 : ℕ) = 240 + 10 from rfl, pow_add]; norm_num
  have h1 : 1 ≤ (2 : ℕ) ^ 240 := Nat.one_le_two_pow
  have e1 := op_eq 250 v (by omega)
  have l1 := op_le 250 v
  have e2 := op_eq 250 (5 * op 250 v + 1) (by omega)
  rw [T', T, e2, e1]

private theorem go_sound : ∀ fuel v, go fuel v = true → ∃ i j : ℕ, i < j ∧ T^[i] v = T^[j] v := by
  intro fuel
  induction fuel with
  | zero => intro v h; simp [go] at h
  | succ fuel ih =>
    intro v h
    rw [go, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hv, h | h⟩ := h
    · refine ⟨0, 1, by omega, ?_⟩
      rw [Function.iterate_zero_apply, Function.iterate_one, ← T'_eq hv, h]
    · obtain ⟨i, j, hij, he⟩ := ih _ h
      refine ⟨i + 1, j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← T'_eq hv]
      exact he

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 31) : covered b.val = true := by
  fin_cases b <;> decide +kernel

/-- The finite range 3000 < n <= 1000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 1000000 → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n

/-- The tail n > 1000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265221.main := by
  intro h1 h2 n hn
  by_cases hbig : 3000 < n
  · by_cases htail : 1000000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨n / 100, by omega⟩) (n % 100)
    (List.mem_range.mpr (by omega))
  rw [show 100 * (n / 100) + n % 100 = n by omega, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at test
  rcases test with (h | h) | h
  · omega
  · omega
  · exact go_sound 1000 n h

end OMA.R_oeis_a265221_R1
