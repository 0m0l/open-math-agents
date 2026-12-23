import OMAReductions.R_oeis_a265733_R1_H2_R1

-- Credit: @damred
namespace RepunitBlocks
open Finset
open private surviving ok rep raw modulus period from OMAReductions.R_oeis_a265733_R1

-- One position has nine possible replacements. For a zero digit the
-- formal expression may be negative when i ≥ r, so take both differences.
private def passes (x : ℕ) : ℕ := if x.gcd modulus = 1 then 1 else 0

private def row (x p : ℕ) : ℕ :=
  passes (x - p + (p - x)) + passes (x + p) + passes (x + 2*p) +
    passes (x + 3*p) + passes (x + 4*p) + passes (x + 5*p) +
    passes (x + 6*p) + passes (x + 7*p) + passes (x + 8*p)

private lemma zero_digit (r i : ℕ) :
    (raw r i 0).natAbs = rep r - 10^i + (10^i - rep r) := by
  have he : raw r i 0 = (rep r : ℤ) - ↑(10^i : ℕ) := by
    simp [raw, sub_eq_add_neg]
  rw [he]
  omega

private lemma other_digit (r i d : ℕ) :
    (raw r i (d+1)).natAbs = rep r + d * 10^i := by
  have he : raw r i (d+1) = ↑(rep r + d * 10^i : ℕ) := by simp [raw]
  rw [he, Int.natAbs_natCast]

private lemma row_eq (r i : ℕ) :
    ((range 10).filter (fun d => d ≠ 1 ∧ ok r i d)).card = row (rep r) (10^i) := by
  rw [card_filter]
  simp only [sum_range_succ, sum_range_zero, ok, Int.gcd, Int.natAbs_natCast,
    beq_iff_eq, zero_digit, other_digit, row, passes]
  norm_num

private def count (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => count x i + row x (10^i)

private lemma count_eq (r m : ℕ) (hm : m ≤ 720) :
    surviving r m = count (rep r) m := by
  unfold surviving
  induction m with
  | zero => simp [count]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega), Nat.mod_eq_of_lt (show i < period from hm),
      row_eq, count]

private abbrev fits (r : ℕ) : Prop :=
  count (rep r) 720 ≤ 4 * 720 ∧
  count (rep r) 720 + count (rep r) r + 1 ≤ 4 * (720 + r)

-- The parent reduction deals with the three exceptions separately.
private def check (r : ℕ) : Bool :=
  if 6 ∣ r ∨ r = 320 ∨ r = 464 ∨ r = 608 then true else decide (fits r)

private def block (k : ℕ) : Bool :=
  (List.range 10).all (fun i => check (10*k+i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem blocks (k : ℕ) (hk : k < 72) : block k := by
  interval_cases k <;> decide +kernel

private theorem certificate (r : ℕ) (hr : r < 720) (h6 : ¬ 6 ∣ r)
    (ha : r ≠ 320) (hb : r ≠ 464) (hc : r ≠ 608) :
    surviving r 720 ≤ 4 * 720 ∧
      surviving r 720 + surviving r r + 1 ≤ 4 * (720 + r) := by
  have h := List.all_eq_true.mp (blocks (r/10) (by omega)) (r%10)
    (List.mem_range.mpr (by omega))
  change check (10 * (r/10) + r%10) = true at h
  rw [Nat.div_add_mod, check, if_neg (by tauto)] at h
  rw [count_eq r 720 le_rfl, count_eq r r (by omega)]
  exact of_decide_eq_true h

end RepunitBlocks

theorem OMA.solution : OMA.R_oeis_a265733_R1_H2_R1.H1 := by
  exact RepunitBlocks.certificate
