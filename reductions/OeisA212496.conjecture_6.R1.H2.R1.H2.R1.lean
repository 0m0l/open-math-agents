import OMAReductions.R_OeisA212496_conjecture_6_R1_H2_R1

-- Credit: @William7743
-- The finite estimate in H1 follows from Theorem 1.2(d) of Mossinghoff and
-- Trudgian, Oscillations in weighted arithmetic sums, arXiv:2007.14537.

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.Omega
open ArithmeticFunction (liouville)

/-- The reciprocal-weighted partial sums of the Liouville function. -/
private def T (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (liouville k : ℚ) / (k : ℚ)

private theorem sum_Icc_succ (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) =
      (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

private theorem T_succ (n : ℕ) :
    T (n + 1) = T n + (liouville (n + 1) : ℚ) / (n + 1 : ℕ) :=
  sum_Icc_succ _ n

private theorem b_succ (n : ℕ) :
    OeisA212496.b (n + 1) = OeisA212496.b n +
      ((-1 : ℚ) ^ (n + 1) * (liouville (n + 1) : ℚ)) / (n + 1 : ℕ) := by
  unfold OeisA212496.b
  rw [sum_Icc_succ, ArithmeticFunction.liouville_apply (by omega : n + 1 ≠ 0)]
  push_cast
  rw [← pow_add, neg_one_pow_eq_ite]
  simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]

private theorem liouville_two : liouville 2 = -1 := by
  rw [ArithmeticFunction.liouville_apply (by decide : (2 : ℕ) ≠ 0)]
  decide +kernel

/-- The signed sum in A212496 is the negative sum of two Liouville partial sums. -/
theorem b_eq_neg_T_sub_T (n : ℕ) :
    OeisA212496.b n = -T n - T (n / 2) := by
  induction n with
  | zero => simp [OeisA212496.b, T]
  | succ n ih =>
    rw [b_succ, T_succ, ih]
    by_cases he : (n + 1) % 2 = 0
    · have heven : Even (n + 1) := by
        rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        exact he
      have hhalf : (n + 1) / 2 = n / 2 + 1 := by omega
      have hdouble : n + 1 = 2 * (n / 2 + 1) := by omega
      have hliouville : liouville (n + 1) = -liouville (n / 2 + 1) := calc
        _ = liouville (2 * (n / 2 + 1)) := congrArg liouville hdouble
        _ = _ := by rw [ArithmeticFunction.liouville_apply_mul, liouville_two, neg_one_mul]
      have hcast : ((n + 1 : ℕ) : ℚ) = 2 * ((n / 2 + 1 : ℕ) : ℚ) := by
        exact_mod_cast hdouble
      rw [hhalf, T_succ, heven.neg_one_pow, one_mul, hliouville, Int.cast_neg, hcast]
      ring
    · have hodd : Odd (n + 1) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        exact he
      have hhalf : (n + 1) / 2 = n / 2 := by omega
      rw [hhalf, hodd.neg_one_pow]
      ring

open scoped ArithmeticFunction.Omega

private theorem variation_b_succ (n : ℕ) :
    OeisA212496.b (n + 1) = OeisA212496.b n +
      (if (n + 1 + Ω (n + 1)) % 2 = 0 then (1 : ℚ) else -1) / (n + 1 : ℕ) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  unfold OeisA212496.b
  rw [hset, Finset.sum_insert hnot, add_comm]

theorem abs_b_sub_le {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    |(OeisA212496.b v : ℝ) - (OeisA212496.b u : ℝ)| ≤
      ((v - u : ℕ) : ℝ) / (u : ℝ) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ n hun ih =>
    have hstep :
        |(OeisA212496.b (n + 1) : ℝ) - (OeisA212496.b n : ℝ)| ≤
          (1 : ℝ) / (u : ℝ) := by
      rw [variation_b_succ, Rat.cast_add, add_sub_cancel_left, Rat.cast_div, Rat.cast_natCast]
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have hunR : (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show u ≤ n + 1 by omega)
      by_cases hp : (n + 1 + Ω (n + 1)) % 2 = 0
      all_goals simpa [hp] using one_div_le_one_div_of_le huR hunR
    have hdiff : n + 1 - u = n - u + 1 := by omega
    calc
      _ = |((OeisA212496.b (n + 1) : ℝ) - (OeisA212496.b n : ℝ)) +
            ((OeisA212496.b n : ℝ) - (OeisA212496.b u : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le ..
      _ ≤ 1 / (u : ℝ) + ((n - u : ℕ) : ℝ) / (u : ℝ) := add_le_add hstep ih
      _ = _ := by push_cast [hdiff]; rw [add_div, add_comm]

private def Good (j i : ℕ) : Prop :=
  let a := 10000 * j ^ 2 + i * j;
  let m := a + j;
  -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)

lemma good_of_published_bound {j i : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hb : let a := 10000 * j ^ 2 + i * j;
          let m := a + j;
          -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)) : Good j i := by
  let a := 10000 * j ^ 2 + i * j
  let m := a + j
  change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)
  change -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ) at hb
  have hj' : (250000 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hi' : (i : ℝ) ≤ 20000 := by exact_mod_cast (show i ≤ 20000 by omega)
  have ha : (a : ℝ) = 10000 * (j : ℝ)^2 + (i : ℝ) * j := by push_cast [a] <;> rfl
  have hm : (m : ℝ) = (a : ℝ) + j := by push_cast [m] <;> rfl
  have ha_low : 10000 * (j : ℝ)^2 ≤ (a : ℝ) := by
    rw [ha]
    exact le_add_of_nonneg_right (by positivity)
  have ha_big : (10000 : ℝ) * 250000^2 ≤ (a : ℝ) := by
    apply le_trans _ ha_low
    gcongr
  have ha0 : (0 : ℝ) < a := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hexp (n : ℕ) (hn : n ≠ 0) : Real.exp (n : ℝ) < (3 : ℝ)^n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le hn
  have hlog : 27 < Real.log (a : ℝ) := by
    rw [Real.lt_log_iff_exp_lt ha0]
    exact (hexp 27 (by decide)).trans_le (le_trans (by norm_num) ha_big)
  have hloglog : 3 < Real.log (Real.log (a : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact (hexp 3 (by decide)).trans_le (le_trans (by norm_num) hlog.le)
  have hs : Real.sqrt (m : ℝ) ≤ 200 * (j : ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hi' hj0.le,
      mul_nonneg (show 0 ≤ (j : ℝ) - 1 by linarith) hj0.le]
  have hratio : (j : ℝ) * Real.sqrt (m : ℝ) / (a : ℝ) ≤ 1/50 := by
    apply (div_le_iff₀ ha0).2
    nlinarith [mul_le_mul_of_nonneg_left hs hj0.le]
  have hs0 := Real.sqrt_pos.2 hm0
  apply (lt_of_mul_lt_mul_right _ hs0.le)
  calc
    _ = -Real.log (Real.log (a : ℝ)) +
        (j : ℝ) * Real.sqrt (m : ℝ) / (a : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hs0.ne', div_mul_eq_mul_div₀]
    _ < -(5/2 : ℝ) := by linarith
    _ ≤ _ := hb

/-- The uniform finite estimate from Theorem 1.2(d) of arXiv:2007.14537,
stated as an explicit hypothesis. -/
private def PaperFinite : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 750000000000000 →
    -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)

lemma good_of_endpoint_le (h : PaperFinite) {j i : ℕ} (hj : 250000 ≤ j)
    (hi : i < 20001) (hm : 10000 * j ^ 2 + i * j + j ≤ 750000000000000) :
    Good j i := by
  apply good_of_published_bound hj hi
  exact h _ (by omega) hm

/-- One nonnegative partial sum in the last hundred mesh steps is enough to
certify this endpoint, provided the witness lies above the row's base. -/
theorem good_of_nearby_nonnegative {j i n : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hn : 10000 * j ^ 2 ≤ n) (hnm : n ≤ 10000 * j ^ 2 + i * j + j)
    (hd : 10000 * j ^ 2 + i * j + j ≤ n + 100 * j)
    (hb : 0 ≤ OeisA212496.b n) : Good j i := by
  let m := 10000 * j ^ 2 + i * j + j
  have hj' : 0 < j := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity : 0 < 10000 * j ^ 2) hn
  have hm : n ≤ m := hnm
  have hdelta : m - n ≤ 100 * j := by dsimp [m]; omega
  have hi' : i * j ≤ 20000 * j := Nat.mul_le_mul_right _ (by omega)
  have hjj : j ≤ j ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  have hm' : m ≤ (200*j)^2 := by dsimp [m]; nlinarith only [hi', hjj]
  have hroot : Real.sqrt (m : ℝ) ≤ 200 * (j : ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast hm'⟩
  have hr : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hv := (abs_le.mp (abs_b_sub_le hn' hm)).1
  have hbn : (0 : ℝ) ≤ OeisA212496.b n := by exact_mod_cast hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have hbd : ((m-n : ℕ) : ℝ) / n ≤ (100 * (j : ℝ)) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdelta) hn0.le
  have hlow : -(100 * (j : ℝ) / n) ≤ (OeisA212496.b m : ℝ) := by linarith
  have hprod : (100 * (j : ℝ) / n) * Real.sqrt (m : ℝ) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have hnr : 10000 * (j : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 100*(j:ℝ))
    nlinarith only [hmul, hnr]
  apply good_of_published_bound hj hi
  change -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)
  have hlow' := mul_le_mul_of_nonneg_right hlow hr
  linarith

theorem good_of_nonneg {j i n : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hn₁ : 10000 * j ^ 2 ≤ n) (hn₂ : n ≤ 10000 * j ^ 2 + 20001 * j)
    (hb : 0 ≤ OeisA212496.b n)
    (hlog : 300 ≤ Real.log (Real.log ((10000 * j ^ 2 : ℕ) : ℝ))) : Good j i := by
  let q := 10000 * j ^ 2
  change q ≤ n at hn₁
  change n ≤ q + 20001 * j at hn₂
  let a := q + i * j
  let m := a + j
  change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)
  have hjn : 0 < j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hjn
  have hq : 0 < q := by dsimp [q]; positivity
  have hqa : q ≤ a := Nat.le_add_right q (i * j)
  have hqm : q ≤ m := hqa.trans (Nat.le_add_right a j)
  have hm₂ : m ≤ q + 20001 * j := by
    have h := Nat.mul_le_mul_right j (show i + 1 ≤ 20001 by omega)
    dsimp [m, a]
    rw [Nat.add_mul] at h
    simp only [Nat.one_mul] at h
    omega
  have hbn : (0 : ℝ) ≤ (OeisA212496.b n : ℝ) := by exact_mod_cast hb
  have hdist {u v : ℕ} (hqu : q ≤ u) (huv : u ≤ v)
      (hv : v ≤ q + 20001 * j) :
      |(OeisA212496.b v : ℝ) - (OeisA212496.b u : ℝ)| ≤ (5 / 2 : ℝ) / j := by
    have hu := hq.trans_le hqu
    have hur : (0 : ℝ) < u := by exact_mod_cast hu
    have hdu : v - u ≤ 20001 * j := by omega
    have hdr : ((v - u : ℕ) : ℝ) ≤ 20001 * (j : ℝ) := by exact_mod_cast hdu
    have hqr : (10000 : ℝ) * (j : ℝ)^2 ≤ u := by exact_mod_cast (show 10000 * j^2 ≤ u from hqu)
    apply (abs_b_sub_le hu huv).trans
    rw [div_le_div_iff₀ hur hjr]
    nlinarith [mul_le_mul_of_nonneg_right hdr hjr.le]
  have hbm : -(5 / 2 : ℝ) / j ≤ (OeisA212496.b m : ℝ) := by
    rcases le_total n m with h | h
    · have h' := (abs_le.mp (hdist hn₁ h hm₂)).1
      rw [neg_div]
      linarith
    · have h' := (abs_le.mp (hdist hqm h hn₂)).2
      rw [neg_div]
      linarith
  have hq1 : (1 : ℝ) < q := by
    have : 1 < q := by
      dsimp [q]
      have : 0 < j ^ 2 := by positivity
      omega
    exact_mod_cast this
  have hqar : (q : ℝ) ≤ a := by exact_mod_cast hqa
  have har : (0 : ℝ) < a := by linarith
  have hlog' : 300 ≤ Real.log (Real.log (a : ℝ)) := by
    apply hlog.trans
    apply Real.log_le_log (Real.log_pos hq1)
    exact Real.log_le_log (by linarith) hqar
  have hspos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq.trans_le hqm)
  have hmmax : (m : ℝ) ≤ (101 * (j : ℝ))^2 := by
    have hr : (m : ℝ) ≤ 10000 * (j : ℝ)^2 + 20001 * (j : ℝ) := by exact_mod_cast (show m ≤ 10000 * j^2 + 20001 * j from hm₂)
    have hjr1 : (250000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [mul_nonneg hjr.le (sub_nonneg.mpr hjr1)]
  have hsmax : Real.sqrt (m : ℝ) ≤ 101 * (j : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hmmax⟩
  have hterm : (29 / 10 : ℝ) / j ≤ Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hjr hspos]
    nlinarith [mul_le_mul_of_nonneg_right hlog' hjr.le]
  have herr : (j : ℝ) / a ≤ (1 / 10 : ℝ) / j := by
    rw [div_le_div_iff₀ har hjr]
    have haq : 10000 * (j : ℝ)^2 ≤ (a : ℝ) := by exact_mod_cast (show 10000 * j^2 ≤ a from hqa)
    nlinarith
  rw [neg_div] at hbm ⊢
  have he : (1 / 10 : ℝ) / j < (4 / 10 : ℝ) / j :=
    div_lt_div_of_pos_right (by norm_num) hjr
  have hcancel : (29 / 10 : ℝ) / j - (5 / 2 : ℝ) / j = (4 / 10 : ℝ) / j := by
    rw [← sub_div]
    norm_num
  linarith only [hterm, herr, he, hcancel, hbm]

/-- A rounded consequence of the finite minimum in Mossinghoff and Trudgian,
Theorem 1.2(d), arXiv:2007.14537. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750000000000000 →
  -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)

/-- The remaining mesh test is restricted to endpoints beyond the published
range, preceded by a negative stretch. At large double logarithm the entire
row must be negative before this test is needed. -/
def H2 : Prop := ∀ j i : ℕ, 250000 ≤ j → i < 20001 →
  let q := 10000 * j^2
  let a := q + i*j
  let m := a + j
  750000000000000 < m →
  (∀ n : ℕ, q ≤ n → n ≤ m → m ≤ n + 100*j → OeisA212496.b n < 0) →
  (300 ≤ Real.log (Real.log (q : ℝ)) →
    ∀ n : ℕ, q ≤ n → n ≤ q + 20001*j → OeisA212496.b n < 0) →
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  ((T m + T (m / 2) : ℚ) : ℝ) <
    Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ)

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_6_R1_H2_R1.H2 := by
  intro finite tail j i hj hi
  let q := 10000 * j^2
  let m := q + i*j + j
  by_cases hm : m ≤ 750000000000000
  · exact good_of_endpoint_le finite hj hi hm
  by_cases hc : ∀ n : ℕ, q ≤ n → n ≤ m → m ≤ n + 100*j → OeisA212496.b n < 0
  · by_cases hr : 300 ≤ Real.log (Real.log (q : ℝ)) →
        ∀ n : ℕ, q ≤ n → n ≤ q + 20001*j → OeisA212496.b n < 0
    · have he := tail j i hj hi (by omega) hc hr
      let a := q + i*j
      change ((T m + T (m/2) : ℚ) : ℝ) <
        Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ) at he
      change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
        (OeisA212496.b m : ℝ)
      rw [b_eq_neg_T_sub_T]
      push_cast at he ⊢
      rw [neg_div]
      linarith only [he]
    · push Not at hr
      obtain ⟨hl,n,hn,hn',hb⟩ := hr
      exact good_of_nonneg hj hi hn hn' hb hl
  · push Not at hc
    obtain ⟨n,hn,hn',hd,hb⟩ := hc
    exact good_of_nearby_nonnegative hj hi hn hn' hd hb

end OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1
