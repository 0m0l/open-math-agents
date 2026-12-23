import OMAReductions.R_oeis_a362809_R1

/-!
# A dyadic width-one family for A362809

Source: https://oeis.org/A362809
Credit: @kimihiro64; uses the arithmetic target of the merged R1 reduction.

If n has exact dyadic factor d and no odd divisor strictly between 1 and 2d,
the first upward marker is at 1 and the first downward marker is at 2d.
This makes every width before the first zero equal to one, without using
the area constraint.
-/

namespace OMA.R_oeis_a362809_R1_H1_R1

open Finset OMA.S_oeis_a362809

private def Rough (n : ℕ) : Prop :=
  ∃ a m : ℕ, n = 2^a*m ∧ Odd m ∧
    ∀ p : ℕ, 1 < p → Odd p → p < 2*2^a → ¬ p ∣ n

private lemma early_even_absent {a m n q : ℕ} (hn : n = 2^a*m) (hm : Odd m)
    (hq : 1 ≤ q) (he : q % 2 = 0) (hr : q < 2*2^a) : ¬ q ∣ n-q/2 := by
  let x := q/2
  have hqx : q = 2*x := by dsimp [x]; omega
  have hxp : 0 < x := by omega
  have hxd : x < 2^a := by omega
  have hdn : (2:ℕ)^a ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_right _ (by obtain ⟨t, ht⟩ := hm; omega)
  intro h
  obtain ⟨t, ht⟩ := h
  change n-x = q*t at ht
  have hn' : n = x*(2*t+1) := by
    calc
      n = n-x+x := (Nat.sub_add_cancel (hxd.le.trans hdn)).symm
      _ = x*(2*t+1) := by rw [ht,hqx]; ring
  have hcop : Nat.Coprime (2^a) (2*t+1) :=
    (Nat.coprime_two_left.mpr ⟨t, by omega⟩).pow_left a
  have hd : (2:ℕ)^a ∣ x := hcop.dvd_of_dvd_mul_right (by rw [← hn']; exact ⟨m,hn⟩)
  exact (not_le_of_gt hxd) (Nat.le_of_dvd hxp hd)

private lemma early_marker {a m n q : ℕ} (hn : n = 2^a*m) (hm : Odd m)
    (hr : ∀ p : ℕ, 1 < p → Odd p → p < 2*2^a → ¬ p ∣ n)
    (h1 : 1 < q) (hq : q < 2*2^a) : A237048 n q = 0 := by
  unfold A237048
  by_cases h : q % 2 = 1
  · have ho : Odd q := ⟨q/2, by omega⟩
    simp [h,hr q h1 ho hq]
  · have he : q % 2 = 0 := by omega
    simp [h,early_even_absent hn hm (by omega : 1 ≤ q) he hq]

private lemma early_width {a m n k : ℕ} (hn : n = 2^a*m) (hm : Odd m)
    (hr : ∀ p : ℕ, 1 < p → Odd p → p < 2*2^a → ¬ p ∣ n)
    (hk : 1 ≤ k) (hcut : k < 2*2^a) : A249223 n k = 1 := by
  rw [A249223, sum_eq_single 1]
  · norm_num [A237048]
  · intro p hp hne
    have hh := mem_Icc.mp hp
    rw [early_marker hn hm hr (by omega : 1 < p) (hh.2.trans_lt hcut), mul_zero]
  · intro h
    exact (h (mem_Icc.mpr ⟨le_rfl,hk⟩)).elim

private lemma last_marker {a m n : ℕ} (hn : n = 2^a*m) (hm : Odd m) :
    A237048 n (2*2^a) = 1 := by
  have hh : (2*2^a)/2 = 2^a := by omega
  obtain ⟨b,hb⟩ := hm
  have hd : 2*2^a ∣ n-2^a := by
    refine ⟨b,?_⟩
    have hm' : m = 2*b+1 := by omega
    rw [hn,hm',show (2:ℕ)^a*(2*b+1) = (2*2^a)*b+2^a by ring, Nat.add_sub_cancel]
  simp [A237048,hh,hd]

private lemma separator {a m n : ℕ} (hn : n = 2^a*m) (hm : Odd m)
    (hr : ∀ p : ℕ, 1 < p → Odd p → p < 2*2^a → ¬ p ∣ n) : A249223 n (2*2^a) = 0 := by
  have hp : 0 < (2:ℕ)^a := pow_pos (by decide) _
  have hi : Icc 1 (2*2^a) = insert (2*2^a) (Icc 1 (2*2^a-1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [A249223,hi,sum_insert (by simp only [mem_Icc]; omega)]
  change (-1 : ℤ)^(2*2^a+1)*A237048 n (2*2^a) + A249223 n (2*2^a-1) = 0
  have ho : Odd (2*2^a+1) := ⟨2^a, by omega⟩
  rw [ho.neg_one_pow, last_marker hn hm, early_width hn hm hr (by omega) (by omega)]
  norm_num

/-- The rough odd part yields width one, independently of the area equation. -/
theorem thin_initial_width (n j : ℕ) (hrough : Rough n)
    (hp : ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) : ∀ p ∈ Icc 1 (j-1), A249223 n p ≤ 1 := by
  obtain ⟨a,m,hn,hm,hr⟩ := hrough
  have hpos : 0 < (2:ℕ)^a := pow_pos (by decide) _
  have hbound : j ≤ 2*2^a := by
    by_contra! h
    exact (ne_of_gt (hp (2*2^a) (mem_Icc.mpr ⟨by omega,by omega⟩))) (separator hn hm hr)
  intro p hp'
  have h := mem_Icc.mp hp'
  exact (early_width hn hm hr h.1 (by omega)).le

private def AreaCase (n j : ℕ) : Prop :=
  1 ≤ n → 2 ∣ n → 2 ≤ j → j ≤ rowLen n → A249223 n j = 0 →
  (∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) →
  3 * (∑ p ∈ Icc 1 (j-1), seg n p * (A249223 n p).toNat) =
    ArithmeticFunction.sigma 1 n → ∀ p ∈ Icc 1 (j-1), A249223 n p ≤ 1

/-- Non-rough even inputs divisible by four. -/
def H1 : Prop := ∀ n j : ℕ, ¬ Rough n → 4 ∣ n → AreaCase n j

/-- Non-rough even inputs not divisible by four. -/
def H2 : Prop := ∀ n j : ℕ, ¬ Rough n → ¬ 4 ∣ n → AreaCase n j

theorem main : H1 → H2 → OMA.R_oeis_a362809_R1.H1 := by
  classical
  intro h₁ h₂ n j hn h2 hj hrow hz hp ha
  by_cases h : Rough n
  · exact thin_initial_width n j h hp
  by_cases h4 : 4 ∣ n
  · exact h₁ n j h h4 hn h2 hj hrow hz hp ha
  · exact h₂ n j h h4 hn h2 hj hrow hz hp ha

end OMA.R_oeis_a362809_R1_H1_R1

