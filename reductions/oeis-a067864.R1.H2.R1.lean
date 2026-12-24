import OMAReductions.R_oeis_a067864_R1

/-!
# Within-block fluctuations of the digits of powers of six

Replace each decimal digit d by z = 2d - 9. Form blocks of 96 positions
starting at the units, keeping the final short block. The first estimate
bounds the sum Q of squares of individual scores. The second bounds C,
the sum of products over ordered pairs of distinct positions in one block.
For independent uniform digits the respective expectations are 33L and
zero at length L. We require only eventual one-sided bounds 45L and 35L
along multiples of three. These hypotheses are open.

The sum of the squared block totals is Q+C. Cauchy bounds the total
bias, and elementary length bounds then give strict inequalities on
both sides of the digit sum. In fact the same two estimates would imply
the finiteness of the full divisibility sequence, as proved in all_ratios.

Source: https://oeis.org/A067864
Credit: @connoranderson
-/

open Finset OMA.S_oeis_a067864
namespace OMA.R_oeis_a067864_R1_H2_R1

/-- A one-sided bound on the mean square of a centered digit. -/
def H1 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  let z := fun i : Fin d.length => 2*(d.get i : ℤ)-9
  ∑ i, z i ^ 2 ≤ 45*(d.length : ℤ)

/-- A one-sided bound on the signed correlation of distinct positions
within the same block of 96, counting both orders. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  let z := fun i : Fin d.length => 2*(d.get i : ℤ)-9
  ∑ i : Fin d.length, ∑ j : Fin d.length with
    j.val / 96 = i.val / 96 ∧ j ≠ i, z i * z j ≤ 35*(d.length : ℤ)

/-- A Cauchy bound on arbitrary blocks of consecutive entries. -/
lemma block_bound {N : ℕ} (z : Fin N → ℤ) :
    (∑ i, z i)^2 ≤ ((N / 96 + 1 : ℕ) : ℤ) *
      ∑ b ∈ range (N / 96 + 1), (∑ i : Fin N with i.val / 96 = b, z i)^2 := by
  have hm : ∀ i ∈ (univ : Finset (Fin N)), i.val / 96 ∈ range (N / 96 + 1) := by
    intro i _
    rw [mem_range]
    omega
  have h := sum_mul_sq_le_sq_mul_sq (range (N / 96 + 1)) (fun _ => (1 : ℤ))
    (fun b => ∑ i : Fin N with i.val / 96 = b, z i)
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range,
    sum_fiberwise_of_maps_to (g := fun i : Fin N => i.val / 96) hm z] using h

/-- Sum of the signed scores of a decimal string. -/
lemma scores (d : List ℕ) :
    (∑ i : Fin d.length, (2*(d.get i : ℤ)-9)) =
      2*(d.sum : ℤ) - 9*(d.length : ℤ) := by
  have e : ∑ i : Fin d.length, d.get i = d.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, e, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The lower estimate needs only 6^9 > 10^7. -/
lemma length_bounds (k : ℕ) :
    7*k ≤ 9*(Nat.digits 10 (6^k)).length ∧ 5*(Nat.digits 10 (6^k)).length ≤ 4*k+20 := by
  constructor
  · have h : (10:ℕ)^(7*k) < 10^(9*(Nat.digits 10 (6^k)).length) := by
      calc
        _ = (10^7)^k := pow_mul _ _ _
        _ ≤ (6^9)^k := Nat.pow_le_pow_left (by norm_num) k
        _ = (6^k)^9 := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (10^(Nat.digits 10 (6^k)).length)^9 :=
          Nat.pow_lt_pow_left (Nat.lt_base_pow_length_digits (by decide)) (by decide)
        _ = _ := by rw [← pow_mul, mul_comm]
    by_contra! hn
    exact (not_le.mpr h) (Nat.pow_le_pow_right (by decide) hn.le)
  · have := OMA.R_oeis_a067864_R1.len_le k
    omega

/-- Any sequence with these bounds lies in the required open interval. -/
lemma gap {k L s : ℕ} {E : ℤ} (hk : 10000 ≤ k)
    (hl : 7*k ≤ 9*L) (hu : 5*L ≤ 4*k+20)
    (hb : (2*(s : ℤ)-9*(L : ℤ))^2 ≤ ((L/96+1 : ℕ) : ℤ)*E)
    (he : E ≤ 80*(L : ℤ)) : 3*k < s ∧ s < 4*k := by
  have ha : 100*(L : ℤ) ≤ 81*(k : ℤ) := by omega
  have ht : 10000*((L/96+1 : ℕ) : ℤ) ≤ 86*(k : ℤ) := by omega
  have hc : 16*(2*(s : ℤ)-9*(L : ℤ))^2 < 9*(k : ℤ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((L/96+1 : ℕ) : ℤ) by positivity)
    have h₂ := mul_le_mul ht ha (by positivity) (by positivity)
    have hk' : 0 < (k : ℤ)^2 := by positivity
    linarith only [hb, h₁, h₂, hk']
  constructor
  · by_contra! h
    have h' : 3*(k : ℤ) ≤ 4*(9*(L : ℤ)-2*(s : ℤ)) := by omega
    nlinarith [mul_self_le_mul_self (by positivity) h']
  · by_contra! h
    have h' : 3*(k : ℤ) ≤ 4*(2*(s : ℤ)-9*(L : ℤ)) := by omega
    nlinarith [mul_self_le_mul_self (by positivity) h']

/-- Expand each block square and separate the diagonal. -/
lemma decompose {N : ℕ} (z : Fin N → ℤ) :
    (∑ b ∈ range (N / 96 + 1), (∑ i : Fin N with i.val / 96 = b, z i)^2) =
    (∑ i, z i ^ 2) +
      ∑ i : Fin N, ∑ j : Fin N with j.val / 96 = i.val / 96 ∧ j ≠ i, z i * z j := by
  have hm : ∀ i ∈ (univ : Finset (Fin N)), i.val / 96 ∈ range (N / 96 + 1) := by
    intro i _
    rw [mem_range]
    omega
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to (g := fun i : Fin N => i.val / 96) hm]
  apply sum_congr rfl
  intro b _
  rw [sq, sum_mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := (mem_filter.mp hi).2
  rw [he, sq, add_comm, ← filter_filter, filter_ne']
  exact (sum_erase_add _ (fun j => z i * z j) hi).symm

/-- The two estimates would place every sufficiently late multiple of
three strictly between the neighboring integral ratios. -/
theorem between (h₁ : H1) (h₂ : H2) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
    3*k < digitSum (6^k) ∧ digitSum (6^k) < 4*k := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨u+v+10000, ?_⟩
  intro k hk h3
  let d := Nat.digits 10 (6^k)
  let z := fun i : Fin d.length => 2*(d.get i : ℤ)-9
  have h := block_bound z
  rw [decompose] at h
  have hz : ∑ i, z i = 2*(digitSum (6^k) : ℤ)-9*(d.length : ℤ) := scores d
  rw [hz] at h
  obtain ⟨ha,hb⟩ := length_bounds k
  apply gap (by omega : 10000 ≤ k) ha hb h
  exact (add_le_add (hu k (by omega) h3) (hv k (by omega) h3)).trans (by linarith)

/-- Outside multiples of three, the mod-nine obstruction always applies. -/
lemma must_be_multiple {k : ℕ} (hk : 64 ≤ k) (hd : k ∣ digitSum (6^k)) : 3 ∣ k := by
  have hs := OMA.R_oeis_a067864_R1.ds_le k
  have hn := OMA.R_oeis_a067864_R1.ds_pos k
  have hm := OMA.R_oeis_a067864_R1.ds_mod9 k (by omega)
  obtain ⟨j,hj⟩ := hd
  have h0 : 0 < j := by
    by_contra! he
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  have h8 : j < 8 := by
    by_contra! he
    have := Nat.mul_le_mul_left k he
    omega
  rw [hj] at hm
  interval_cases j <;> omega

/-- In fact the two bounds suffice for the entire divisibility problem. -/
theorem all_ratios (h₁ : H1) (h₂ : H2) :
    {k : ℕ | 1 ≤ k ∧ k ∣ digitSum (6^k)}.Finite := by
  obtain ⟨K,hK⟩ := between h₁ h₂
  apply (Set.finite_Iio (K+64)).subset
  intro k hx
  change k < K+64
  by_contra! hk
  obtain ⟨_,hd⟩ := hx
  have hz := hK k (by omega) (must_be_multiple (by omega) hd)
  obtain ⟨j,hj⟩ := hd
  rcases lt_or_ge j 4 with h | h
  · have := Nat.mul_le_mul_left k (show j ≤ 3 by omega)
    omega
  · have := Nat.mul_le_mul_left k h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a067864_R1.H2 := by
  intro h₁ h₂
  obtain ⟨K,hK⟩ := between h₁ h₂
  apply (Set.finite_Iio K).subset
  intro k hk
  obtain ⟨h3,he⟩ := hk
  change k < K
  by_contra! hc
  exact (ne_of_lt (hK k hc h3).1) he.symm

end OMA.R_oeis_a067864_R1_H2_R1
