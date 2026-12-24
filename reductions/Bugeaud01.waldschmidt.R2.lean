import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

/-! Waldschmidt via natural number residues. Compare the Taylor tail at n to that at 2n. A uniform linear cutoff suffices. The lemma necessary proves the converse with both bounds at one common exponent. -/

-- Reduction Bugeaud01.waldschmidt.R2 of Bugeaud Collection of Conjectures and Open Questions: Fractional Parts of Powers — waldschmidt
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Bugeaud01_waldschmidt_R2

open Finset Nat

lemma exp_tail (x : ℝ) (M : ℕ) : HasSum (fun j : ℕ => x^(j+M) / (j+M)!)
    (Real.exp x - ∑ i ∈ range M, x^i / Nat.factorial i) := by
  apply (hasSum_nat_add_iff (f:=fun i => x^i / Nat.factorial i) M).mpr
  rw [sub_add_cancel,Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma tail_bound (x : ℝ) (hx : 0 ≤ x) (M : ℕ) :
    2^M * |Real.exp x - ∑ i ∈ range M, x^i / Nat.factorial i| ≤ Real.exp (2*x) := by
  have h := exp_tail x M
  have hp : 0 ≤ Real.exp x - ∑ i ∈ range M, x^i / Nat.factorial i := h.tsum_eq ▸ tsum_nonneg (fun i => by positivity)
  rw [abs_of_nonneg hp]
  refine le_trans ?_ (sub_le_self (Real.exp (2*x))
    (show 0 ≤ ∑ i ∈ range M, (2*x)^i / Nat.factorial i by positivity))
  have ha := (exp_tail x M).mul_left (2^M)
  have hb := exp_tail (2*x) M
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  refine ha.summable.tsum_le_tsum ?_ hb.summable
  intro i
  rw [mul_pow,← mul_div_assoc]
  gcongr
  · norm_num
  · omega

lemma clear_factorial (n M : ℕ) :
    ((∑ i ∈ range M, n^i * (Nat.factorial M / Nat.factorial i) : ℕ) : ℝ) / Nat.factorial M =
      ∑ i ∈ range M, (n:ℝ)^i / Nat.factorial i := by
  rw [Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_div (factorial_dvd_factorial (mem_range.mp hi).le)
    (by positivity)]
  field_simp
open Finset Nat

lemma precision {n k M : ℕ} (hn : 2 ≤ n) (hm : (k+6)*n ≤ M) :
    2 * (n:ℝ)^k *
        |Real.exp n - ((∑ i ∈ range M, n^i * (M ! / i !) : ℕ) : ℝ) / M !| ≤ 1 := by
  rw [clear_factorial]
  have h := tail_bound n (by positivity) M
  have he : Real.exp (2*n) ≤ (2:ℝ)^(4*n) := by
    rw [mul_comm (2:ℝ),Real.exp_nat_mul,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hn' : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have he' : 2 * (n:ℝ)^k * Real.exp (2*n) ≤ 2^M := by
    calc
      _ ≤ 2 * ((2:ℝ)^n)^k * 2^(4*n) := by gcongr
      _ = (2:ℝ)^(1+n*k+4*n) := by rw [pow_add,pow_add,pow_one,pow_mul _ n k]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [add_mul,mul_comm k] at hm
        omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^M by positivity)
  rw [mul_one,mul_left_comm]
  exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) he'

lemma distance_compare (x y : ℝ) :
    distToNearestInt x ≤ distToNearestInt y + |x-y| := by
  unfold distToNearestInt
  apply le_trans (round_le x (round y))
  rw [add_comm]
  exact abs_sub_le x y _

lemma transfer {n k : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (herr : 2 * (n:ℝ)^k * |x-y| ≤ 1)
    (hx : 1 < (n:ℝ)^k * distToNearestInt x) :
    1 < (n:ℝ)^(k+1) * distToNearestInt y := by
  have h := mul_le_mul_of_nonneg_left (distance_compare x y)
    (show (0:ℝ) ≤ (n:ℝ)^k by positivity)
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    1 < 2 * ((n:ℝ)^k * distToNearestInt y) := by linarith
    _ ≤ n * ((n:ℝ)^k * distToNearestInt y) :=
      mul_le_mul_of_nonneg_right h2 (by unfold distToNearestInt;positivity)
    _ = _ := by rw [pow_succ];ring
open Finset Nat

lemma mod_bound (P D n k : ℕ) (hD : 0 < D) (hn : 2 ≤ n) :
    1 < (n:ℝ)^k * distToNearestInt ((P:ℝ) / D) ↔
      D < n^k * (P%D) ∧ D < n^k * (D - P%D) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hm := Nat.mod_lt P hD
  have he : 1 - ((P%D:ℕ):ℝ) / D = ((D-P%D:ℕ):ℝ) / D := by
    rw [Nat.cast_sub hm.le,sub_div,div_self hd.ne']
  rw [distToNearestInt,abs_sub_round_eq_min,Int.fract_div_natCast_eq_div_natCast_mod,he,
    mul_min_of_nonneg _ _ (by positivity),lt_min_iff,← mul_div_assoc,← mul_div_assoc,
    lt_div_iff₀ hd,lt_div_iff₀ hd,one_mul]
  norm_cast

lemma raise (n r D k j : ℕ) (hn : 2 ≤ n) (h : D < n^k*r) (hle : k ≤ j) :
    D < n^j*r := by
  apply lt_of_lt_of_le h
  gcongr
  omega

lemma convert_bound (n k : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)^(-(k:ℝ)) < distToNearestInt (Real.exp n) ↔
      1 < (n:ℝ)^k * distToNearestInt (Real.exp n) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,inv_lt_iff_one_lt_mul₀ (by positivity),mul_comm (distToNearestInt _)]
open Finset Nat

/-- The Taylor numerator stays away from the lower endpoint modulo M factorial. -/
def H1 : Prop := ∃ k : ℕ, ∀ n M : ℕ, 2 ≤ n → (k+6)*n ≤ M →
  let D := Nat.factorial M
  let P := ∑ i ∈ range M, n^i * (D / Nat.factorial i)
  D < n^k * (P % D)

/-- The complementary residue also has a uniform polynomial lower bound. -/
def H2 : Prop := ∃ k : ℕ, ∀ n M : ℕ, 2 ≤ n → (k+6)*n ≤ M →
  let D := Nat.factorial M
  let P := ∑ i ∈ range M, n^i * (D / Nat.factorial i)
  D < n^k * (D - P % D)

lemma necessary (h : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    (n : ℝ) ^ (-c) < distToNearestInt (Real.exp n)) : H1 ∧ H2 := by
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt c
  have both (n M : ℕ) (hn : 2 ≤ n) (hm : (k+1+6)*n ≤ M) :
      let D := Nat.factorial M
      let P := ∑ i ∈ range M, n^i * (D / Nat.factorial i)
      D < n^(k+1) * (P % D) ∧ D < n^(k+1) * (D - P % D) := by
    intro D P
    have hl : (k+6)*n ≤ M := le_trans (Nat.mul_le_mul_right n (by omega)) hm
    have hb : 1 < (n:ℝ)^k * distToNearestInt (Real.exp n) := by
      apply (convert_bound n k hn).mp
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ n by omega)) (neg_le_neg hk.le)) (hc n hn)
    exact (mod_bound P D n (k+1) (factorial_pos M) hn).mp (transfer hn (precision hn hl) hb)
  exact ⟨⟨k+1,fun n M hn hm => (both n M hn hm).1⟩,
    ⟨k+1,fun n M hn hm => (both n M hn hm).2⟩⟩

theorem main : H1 → H2 → type_of% @Bugeaud01.waldschmidt := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  let k := max a b
  refine ⟨((k+1:ℕ):ℝ),by positivity,fun n hn => ?_⟩
  let M := (k+6)*n
  let D := Nat.factorial M
  let P := ∑ i ∈ range M, n^i * (D / Nat.factorial i)
  have hka : a ≤ k := le_max_left _ _
  have hkb : b ≤ k := le_max_right _ _
  have h1 := ha n M hn (Nat.mul_le_mul_right n (by omega))
  have h2 := hb n M hn (Nat.mul_le_mul_right n (by omega))
  have ht := (mod_bound P D n k (factorial_pos M) hn).mpr
    ⟨raise n _ _ _ _ hn h1 hka,raise n _ _ _ _ hn h2 hkb⟩
  apply (convert_bound n (k+1) hn).mpr
  refine transfer hn ?_ ht
  rw [abs_sub_comm]
  exact precision hn (show (k+6)*n ≤ M from le_rfl)
end OMA.R_Bugeaud01_waldschmidt_R2
