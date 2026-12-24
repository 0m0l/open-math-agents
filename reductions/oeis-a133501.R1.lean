import OMAStatements.S_oeis_a133501
-- Reduction oeis-a133501.R1 of A133501 (Conway's powertrain): every n reaches a fixed point of
-- the powertrain map.
-- Credit: @vmancier
-- The kernel runs the orbit of every 0 <= n <= 10000 (at most 20 steps, values below 10^70) until a
-- fixed point, using a fuelled copy of Nat.digits 10 proved equal to it below 10^f.
-- H1 is the finite range 10000 < n <= 1000000 and H2 the tail n > 1000000.

namespace OMA.R_oeis_a133501_R1

open OMA.S_oeis_a133501

/-- Decimal digits with fuel: exact below 10^f. -/
private def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

private def pt (v : ℕ) : ℕ := if v = 0 then 0 else train (dg 70 v).reverse

/-- Follow the orbit for at most fuel steps until a fixed point. -/
private def go : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, v => decide (v < 10 ^ 70) && (pt v == v || go fuel (pt v))

/-- Block b covers n = 100 b + i for i < 100 (n <= 10000). -/
private def covered (b : ℕ) : Bool :=
  (List.range 100).all fun i => decide (10000 < 100 * b + i) || go 20 (100 * b + i)

private theorem dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    obtain rfl : n = 0 := by omega
    simp [dg]
  | succ f ih =>
    intro n hn
    rw [dg]
    split
    · subst_vars; simp
    · rw [Nat.digits_def' (by norm_num) (by omega), ih]
      rw [pow_succ] at hn
      omega

private theorem pt_eq {v : ℕ} (hv : v < 10 ^ 70) : pt v = powertrain v := by
  rw [pt, powertrain, dg_eq 70 v hv]

private theorem go_sound : ∀ fuel v, go fuel v = true →
    ∃ k : ℕ, powertrain (powertrain^[k] v) = powertrain^[k] v := by
  intro fuel
  induction fuel with
  | zero => intro v h; simp [go] at h
  | succ fuel ih =>
    intro v h
    rw [go, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hv, h | h⟩ := h
    · exact ⟨0, by rw [Function.iterate_zero_apply, ← pt_eq hv, h]⟩
    · obtain ⟨k, hk⟩ := ih _ h
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← pt_eq hv]
      exact hk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 101) : covered b.val = true := by
  fin_cases b <;> decide +kernel

/-- The finite range 10000 < n <= 1000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 1000000 → ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n

/-- The tail n > 1000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133501.main := by
  intro h1 h2 n
  by_cases hbig : 10000 < n
  · by_cases htail : 1000000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨n / 100, by omega⟩) (n % 100)
    (List.mem_range.mpr (by omega))
  rw [show 100 * (n / 100) + n % 100 = n by omega, Bool.or_eq_true, decide_eq_true_eq] at test
  rcases test with h | h
  · omega
  · exact go_sound 20 n h

end OMA.R_oeis_a133501_R1
