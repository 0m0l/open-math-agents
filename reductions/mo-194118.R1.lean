import OMAStatements.S_mo_194118

/-!
# Two finite moment estimates for the fractional parts of square roots of factorials

Source: https://mathoverflow.net/questions/194118
Credit: @StarSelena

At scale N, let D be twice the remainder of the integer square root of N² n!
modulo N, minus N. Thus D/N rounds the centered fractional part down on a mesh
of width 2/N. Both hypotheses below use only integers.

For uniform distribution the normalized even moment of order 2k tends to
1/(2k+1) and the odd moment tends to zero. We ask for half that even moment
along arbitrarily long prefixes and a one-sided bound on the signed moment.
Neither a limiting distribution nor a rate uniform in k is required.

The separator is u^(2k) (1+2u). It is nonpositive near the left endpoint,
while it decays exponentially away from both endpoints. The hypotheses
force its average to be at least 1/(8k+4) on some prefix for every k.
-/

namespace OMA.R_mo_194118_R1

open Finset Filter OMA.S_mo_194118

/-- A lower bound on even moments, with no preference between the two endpoints. -/
def H1 : Prop := ∀ k L : ℕ, ∃ N : ℕ, L < N ∧
    let D := fun n : ℕ => 2 * ((Nat.sqrt (N^2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
    (N : ℤ) ^ (2*k+1) ≤ (4*(k : ℤ)+2) * ∑ n ∈ range N, D n ^ (2*k)

/-- The signed odd moment is eventually at least minus one quarter of the even moment. -/
def H2 : Prop := ∀ k : ℕ, ∃ L : ℕ, ∀ N : ℕ, L < N →
    let D := fun n : ℕ => 2 * ((Nat.sqrt (N^2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
    0 - (N : ℤ) * (∑ n ∈ range N, D n ^ (2*k)) ≤
      4 * ∑ n ∈ range N, D n ^ (2*k+1)

/-- Rounding the root down before taking the remainder cannot overshoot. -/
theorem mesh_le (N n : ℕ) (h : 0 < N) :
    (2 * ((Nat.sqrt (N^2 * n.factorial) % N : ℕ) : ℝ) - N) / N ≤
      2 * fracSqrtFact n - 1 := by
  let m := N^2 * n.factorial
  let x := Real.sqrt (n.factorial : ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hN : 0 < (N : ℝ) := by exact_mod_cast h
  have hs : Real.sqrt (m : ℝ) = (N : ℝ) * x := by
    unfold m x
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have ht : (m.sqrt : ℝ) ≤ (N : ℝ) * x := by
    rw [← hs, Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le m
  have hlo : N * ⌊x⌋₊ ≤ m.sqrt := by
    by_contra! bad
    have hb : (m : ℝ) < ((N : ℝ) * ⌊x⌋₊) * ((N : ℝ) * ⌊x⌋₊) := by
      exact_mod_cast Nat.sqrt_lt.mp bad
    have ha := mul_le_mul_of_nonneg_left (Nat.floor_le hx) hN.le
    have hc := mul_self_le_mul_self (by positivity) ha
    rw [← hs, ← sq (Real.sqrt _), Real.sq_sqrt (by positivity)] at hc
    exact (not_lt_of_ge hc) hb
  have hd := Nat.le_div_iff_mul_le h |>.mpr (show ⌊x⌋₊ * N ≤ m.sqrt by rwa [mul_comm])
  have hr : (↑(m.sqrt % N) : ℝ) + (N : ℝ) * ⌊x⌋₊ ≤ m.sqrt := by
    exact_mod_cast (calc
      m.sqrt % N + N * ⌊x⌋₊ ≤ m.sqrt % N + N * (m.sqrt / N) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left N hd) _
      _ = m.sqrt := Nat.mod_add_div _ _)
  change (2 * (↑(m.sqrt % N) : ℝ) - N) / N ≤ 2 * (x - ↑⌊x⌋) - 1
  rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast, div_le_iff₀ hN]
  linarith

theorem separator (u r : ℝ) (k : ℕ) (hr : 1/2 ≤ r) (hr' : r < 1) (hu : u ≤ r) :
    u ^ (2*k) + 2 * u ^ (2*k+1) ≤ 3 * (r^2)^k := by
  rw [pow_succ, pow_mul, ← mul_assoc, mul_right_comm, ← one_add_mul]
  by_cases h : 1 + 2*u ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)
  · have hsq : u^2 ≤ r^2 := by nlinarith
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (sq_nonneg u) hsq k)
      (by positivity) (by norm_num)

theorem choose_order (r : ℝ) (hr : 1/2 ≤ r) (hr' : r < 1) :
    ∃ k : ℕ, (8*(k : ℝ)+4) * (3 * (r^2)^k) < 1 := by
  have hs : r^2 < 1 := by nlinarith
  have a := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg r) hs
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hs
  obtain ⟨k, hk⟩ := (((a.const_mul 24).add (b.const_mul 12)).eventually
    (gt_mem_nhds (show 24*(0:ℝ)+12*0 < 1 by norm_num))).exists
  change 24 * ((k : ℝ) * (r^2)^k) + 12 * (r^2)^k < 1 at hk
  exact ⟨k, by linarith⟩

/-- Normalize the two integer estimates on the same prefix. -/
theorem combined (k N : ℕ) (hN : 0 < N) (D : ℕ → ℤ)
    (he : (N : ℤ) ^ (2*k+1) ≤ (4*(k : ℤ)+2) * ∑ n ∈ range N, D n ^ (2*k))
    (ho : 0 - (N : ℤ) * (∑ n ∈ range N, D n ^ (2*k)) ≤
      4 * ∑ n ∈ range N, D n ^ (2*k+1)) :
    (N : ℝ) ≤ (8*(k : ℝ)+4) * ∑ n ∈ range N,
      (((D n : ℝ) / N)^(2*k) + 2 * ((D n : ℝ) / N)^(2*k+1)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have a : (N : ℝ) ^ (2*k+1) ≤ (4*(k : ℝ)+2) * ∑ n ∈ range N, (D n : ℝ) ^ (2*k) := by
    exact_mod_cast he
  have b : 0 - (N : ℝ) * (∑ n ∈ range N, (D n : ℝ) ^ (2*k)) ≤
      4 * ∑ n ∈ range N, (D n : ℝ) ^ (2*k+1) := by
    exact_mod_cast ho
  simp only [div_pow, sum_add_distrib, ← mul_sum, ← sum_div]
  rw [pow_succ]
  rw [pow_succ] at a
  field_simp
  linarith only [mul_le_mul_of_nonneg_left a hn.le,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 4*(k : ℝ)+2 by positivity)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_194118.main := by
  intro h1 h2
  have upper : ∀ y ∈ Set.range fracSqrtFact, y ≤ 1 := by
    rintro _ ⟨n, rfl⟩
    unfold fracSqrtFact
    linarith [Int.lt_floor_add_one (Real.sqrt (n.factorial : ℝ))]
  refine le_antisymm (csSup_le (Set.range_nonempty _) upper) ?_
  by_contra! small
  let r := max (1/2 : ℝ) (2 * sSup (Set.range fracSqrtFact) - 1)
  have hr : 1/2 ≤ r := le_max_left _ _
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨k, hk⟩ := choose_order r hr hr'
  obtain ⟨L, hL⟩ := h2 k
  obtain ⟨N, hN, he⟩ := h1 k L
  have hpos : 0 < N := by omega
  let D := fun n : ℕ => 2 * ((Nat.sqrt (N^2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
  have lo := combined k N hpos D he (hL N hN)
  have bound (n : ℕ) : (D n : ℝ) / N ≤ r := by
    unfold D
    push_cast
    refine (mesh_le N n hpos).trans (le_max_of_le_right ?_)
    have le := le_csSup (show BddAbove (Set.range fracSqrtFact) from ⟨1, upper⟩)
      (Set.mem_range_self n)
    linarith
  have hi := sum_le_sum (s := range N) (fun n _ => separator _ r k hr hr' (bound n))
  rw [sum_const, card_range, nsmul_eq_mul] at hi
  have bad := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hreal : 0 < (N : ℝ) := by exact_mod_cast hpos
  linarith only [bad, mul_lt_mul_of_pos_left hk hreal]

end OMA.R_mo_194118_R1
