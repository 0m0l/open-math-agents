import OMAReductions.R_oeis_a361831_R1

/-!
This split separates prime inputs, three times a prime, and multiples of nine.
For the last class, the decimal digit sum of nine times an integer is nine
times the number of borrows in ten times the integer minus the integer.
The borrow-count approach comes from desk note 1277675.
-/

namespace OMA.R_oeis_a361831_R1_H1_R2
open OMA.S_oeis_a361831
open scoped BigOperators
open Finset

private theorem add_div_eq_with_borrow (u x d : ℕ) (hd : 0 < d) :
    u / d + x / d + (if (u + x) % d < x % d then 1 else 0) = (u + x) / d := by
  by_cases hcarry : d ≤ u % d + x % d
  · have hmod := Nat.add_mod_add_of_le_add_mod hcarry
    have hu := Nat.mod_lt u hd
    have hborrow : (u + x) % d < x % d := by omega
    rw [if_pos hborrow, Nat.add_div_eq_of_le_mod_add_mod hcarry hd]
  · have hlt : u % d + x % d < d := Nat.lt_of_not_ge hcarry
    have hmod := Nat.add_mod_of_add_mod_lt hlt
    have hborrow : ¬ (u + x) % d < x % d := by omega
    rw [if_neg hborrow, add_zero, Nat.add_div_eq_of_add_mod_lt hlt]

private theorem quotient_recurrence (b x i : ℕ) (hb : 1 < b) :
    ((b - 1) * x) / b ^ (i + 1) + x / b ^ (i + 1) +
      (if (b * x) % b ^ (i + 1) < x % b ^ (i + 1) then 1 else 0) = x / b ^ i := by
  have heq : (b - 1) * x + x = b * x := by
    calc
      (b - 1) * x + x = (b - 1) * x + 1 * x := by rw [Nat.one_mul]
      _ = (b - 1 + 1) * x := (Nat.add_mul _ _ _).symm
      _ = b * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have h := add_div_eq_with_borrow ((b - 1) * x) x (b ^ (i + 1)) (Nat.pow_pos (by omega))
  rw [heq] at h
  rw [h, pow_succ, Nat.mul_comm (b ^ i) b, Nat.mul_div_mul_left _ _ (by omega : 0 < b)]

private theorem sum_quotients_borrows (b x l : ℕ) (hb : 1 < b) :
    (∑ i ∈ range l, ((b - 1) * x) / b ^ (i + 1)) +
      (∑ i ∈ range l, if (b * x) % b ^ (i + 1) < x % b ^ (i + 1) then 1 else 0) + x / b ^ l = x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := quotient_recurrence b x l hb
    omega

private theorem digit_sum_quotients_of_lt (b y l : ℕ) (hb : 1 < b)
    (hy : y < b ^ (l + 1)) :
    (b - 1) * (∑ i ∈ range l, y / b ^ (i + 1)) = y - (Nat.digits b y).sum := by
  rcases eq_or_ne y 0 with rfl | hne
  · simp
  have hlog : Nat.log b y < l + 1 := (Nat.log_lt_iff_lt_pow hb hne).mpr hy
  have hsum :
      (∑ i ∈ range (Nat.log b y).succ, y / b ^ (i + 1)) =
        ∑ i ∈ range (l + 1), y / b ^ (i + 1) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hout
    have hle : (Nat.log b y).succ ≤ i := by
      simpa only [Finset.mem_range, not_lt] using hout
    apply Nat.div_eq_of_lt
    exact (Nat.log_lt_iff_lt_pow hb hne).mp (by omega)
  rw [Finset.sum_range_succ _ l, Nat.div_eq_of_lt hy, add_zero] at hsum
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := b) y
  rw [hsum] at h
  exact h

private theorem digit_sum_base_sub_one_mul (b x : ℕ) (hb : 1 < b) :
    (Nat.digits b ((b - 1) * x)).sum = (b - 1) * ((range (Nat.digits b x).length).filter
      (fun i => (b * x) % b ^ (i + 1) < x % b ^ (i + 1))).card := by
  let y := (b - 1) * x
  let l := (Nat.digits b x).length
  have hx : x < b ^ l := Nat.lt_base_pow_length_digits hb
  have hy : y < b ^ (l + 1) := by
    unfold y
    rw [pow_succ, Nat.mul_comm (b ^ l) b]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_left hx (by omega))
  have hquo := digit_sum_quotients_of_lt b y l hb hy
  have hcount := sum_quotients_borrows b x l hb
  rw [Nat.div_eq_of_lt hx, add_zero] at hcount
  have hsLe : (Nat.digits b y).sum ≤ y := by
    simpa only [Nat.ofDigits_digits] using
      (Nat.sum_le_ofDigits (Nat.digits b y) (by omega : 1 ≤ b))
  have hdef : ((range (Nat.digits b x).length).filter
      (fun i => (b * x) % b ^ (i + 1) < x % b ^ (i + 1))).card = ∑ i ∈ range l, if (b * x) % b ^ (i + 1) < x % b ^ (i + 1) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hm := congrArg ((b - 1) * ·) hcount
  rw [Nat.mul_add, ← hdef, hquo] at hm
  change y - (Nat.digits b y).sum + (b - 1) * ((range (Nat.digits b x).length).filter
      (fun i => (b * x) % b ^ (i + 1) < x % b ^ (i + 1))).card = y at hm
  change (Nat.digits b y).sum = (b - 1) * ((range (Nat.digits b x).length).filter
      (fun i => (b * x) % b ^ (i + 1) < x % b ^ (i + 1))).card
  omega


private theorem nine_mul_mem {x : ℕ} (hx : InA106843 x) : InA106843 (9 * x) := by
  obtain ⟨i, p, hp, rfl⟩ := hx
  refine ⟨i + 2, p, hp, ?_⟩
  rw [pow_add]
  change 9 * (3 ^ i * p) = (3 ^ i * 9) * p
  ac_rfl

/-- Replace a prime with a smaller prime of the same digit sum ending in nine. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 25 < (Nat.digits 10 p).sum → p % 10 ≠ 9 →
  ∃ q < p, q.Prime ∧ q % 10 = 9 ∧ (Nat.digits 10 q).sum = (Nat.digits 10 p).sum

/-- Replace a prime p with a smaller prime ending in three while preserving
the digit sum after multiplication by three. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 25 < (Nat.digits 10 (3 * p)).sum → p % 10 ≠ 3 →
  ∃ q < p, q.Prime ∧ q % 10 = 3 ∧
    (Nat.digits 10 (3 * q)).sum = (Nat.digits 10 (3 * p)).sum

/-- Replace an eligible integer with a smaller one ending in one and having
the same decimal borrow count. -/
def H3 : Prop :=
  let count := fun x : ℕ => ((Finset.range (Nat.digits 10 x).length).filter
    (fun i => (10 * x) % 10 ^ (i + 1) < x % 10 ^ (i + 1))).card
  ∀ x : ℕ, InA106843 x → 2 < count x → x % 10 ≠ 1 →
    ∃ y < x, InA106843 y ∧ y % 10 = 1 ∧ count y = count x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a361831_R1.H1 := by
  intro h1 h2 h3 n m hn hm
  by_contra hbad
  obtain ⟨i, p, hp, he⟩ := hm.1
  rcases i with _ | i
  · simp only [pow_zero, one_mul] at he
    subst m
    obtain ⟨q, hqp, hq, _, hs⟩ := h1 p hp (by rw [hm.2.1]; exact hn) hbad
    exact hm.2.2 q hqp ⟨0, q, hq, by simp⟩ (hs.trans hm.2.1)
  rcases i with _ | i
  · change m = 3 * p at he
    subst m
    have hp3 : p % 10 ≠ 3 := by omega
    obtain ⟨q, hqp, hq, _, hs⟩ := h2 p hp (by rw [hm.2.1]; exact hn) hp3
    exact hm.2.2 (3 * q) (by omega) ⟨1, q, hq, by simp⟩ (hs.trans hm.2.1)
  · let x := 3 ^ i * p
    have hw : m = 9 * x := by
      change m = 3 ^ (i + 2) * p at he
      rw [he, pow_add]
      change (3 ^ i * 9) * p = 9 * (3 ^ i * p)
      ac_rfl
    rw [hw] at hm hbad
    let count := fun z : ℕ => ((Finset.range (Nat.digits 10 z).length).filter
      (fun j => (10 * z) % 10 ^ (j + 1) < z % 10 ^ (j + 1))).card
    have hs (z : ℕ) : (Nat.digits 10 (9 * z)).sum = 9 * count z :=
      digit_sum_base_sub_one_mul 10 z (by decide)
    have hnum := (hs x).symm.trans hm.2.1
    have hxCount : 2 < count x := by omega
    have hx1 : x % 10 ≠ 1 := by omega
    obtain ⟨y, hyx, hy, _, hcount⟩ := h3 x ⟨i, p, hp, rfl⟩ hxCount hx1
    exact hm.2.2 (9 * y) (by omega) (nine_mul_mem hy)
      ((hs y).trans ((congrArg (9 * ·) hcount).trans hnum))

end OMA.R_oeis_a361831_R1_H1_R2
