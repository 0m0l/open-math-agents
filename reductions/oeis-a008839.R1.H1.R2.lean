import OMAReductions.R_oeis_a008839_R1
import Mathlib

/-!
# Leading digits of powers of five and two residual congruence tests

For OEIS A008839, step R1.H1 (the 77 classes specified by @loopstudioapp).

Unconditional result for ALL exponents. The set of k for which 5^k has
no zero in decimal has upper Banach density zero. For an arbitrarily large
record denominator q of x = log(5)/log(10), the integer determinant
bound gives distance at least 1/(2q) between the phases of two distinct
exponents in a block of q. Take s = floor(log10 q) + 1. The logarithmic
width of each (s+1)-digit prefix is smaller than this separation.
At most 9^(s+1) prefixes avoid zero. Cover an arbitrary interval by
q-blocks and absorb the short initial segment. See uniform_sparse
and sparse_zero_free. These do not use H1 or H2.

Pointwise reduction. Choose the first power N = 10^s strictly above 4k.
Let q be the first denominator with distance from q*x to its nearest
integer w at most 1/(N+1). For a zero-free prefix b of length s+1, the
integer k*w modulo q must be the floor of q*log10(b) or its successor.
The rotation error is less than 1/4 and the prefix error less than 1/2.
Each choice picks at most one index per q-block for that prefix, even
before testing the suffix (candidate_bound).

H1 and H2 ask for a zero in the final h = floor(k/2) places on the two
candidate families. Those places can be computed from 5^(k-h) modulo
2^h. These sufficient conditions are open. The sparsity theorem by
itself allows isolated exceptions.
-/

namespace OMA.R_oeis_a008839_R1_H1_R2
open Finset Filter Topology

lemma leading_count (s : ℕ) :
    ((Ico (10^s) (10^(s+1))).filter (fun b : ℕ => 0 ∉ Nat.digits 10 b)).card ≤ 9^(s+1) := by
  induction s with
  | zero =>
    exact le_trans (card_filter_le _ _) (by simp)
  | succ s ih =>
    let B := (Ico (10^s) (10^(s+1))).filter (fun b : ℕ => 0 ∉ Nat.digits 10 b)
    let A := (Ico (10^(s+1)) (10^(s+1+1))).filter (fun b : ℕ => 0 ∉ Nat.digits 10 b)
    calc A.card ≤ (B ×ˢ Ico 1 10).card := by
           apply card_le_card_of_injOn (fun n : ℕ => (n/10,n%10))
           · intro n hn
             obtain ⟨hb,hd⟩ := mem_filter.mp hn
             obtain ⟨hl,hu⟩ := mem_Ico.mp hb
             have hpos := lt_of_lt_of_le (by positivity : 0 < 10^(s+1)) hl
             rw [Nat.digits_def' (by decide) hpos, List.mem_cons, not_or] at hd
             rw [pow_succ] at hl hu
             change (n/10,n%10) ∈ (B ×ˢ Ico 1 10)
             simp only [mem_product, B, mem_filter, mem_Ico]
             exact ⟨⟨⟨by omega, by omega⟩, hd.2⟩, by omega, by omega⟩
           · intro a _ b _ hab
             simp only [Prod.mk.injEq] at hab
             omega
         _ ≤ 9^(s+1+1) := by
           rw [card_product, Nat.card_Ico, pow_succ 9 (s+1)]
           exact Nat.mul_le_mul_right 9 ih

lemma log_ratio_irrational : Irrational (Real.log 5 / Real.log 10) := by
  rintro ⟨q,hq⟩
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hqpos : 0 < q := by
    have : (0:ℝ) < q := by rw [hq]; exact div_pos h5 h10
    exact_mod_cast this
  have hn : 0 < q.num := Rat.num_pos.mpr hqpos
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff hden.ne' h10.ne'] at hq
  have hlog : Real.log ((10:ℝ)^q.num.natAbs) = Real.log ((5:ℝ)^q.den) := by
    rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast, Int.natCast_natAbs,
      abs_of_pos hn, hq, mul_comm]
  have hp : (10:ℕ)^q.num.natAbs = 5^q.den := by
    have hh : (10:ℝ)^q.num.natAbs = (5:ℝ)^q.den :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog
    exact_mod_cast hh
  have hdiv : 2 ∣ 5^q.den := hp ▸ dvd_pow (by decide : 2 ∣ 10) (by omega : q.num.natAbs ≠ 0)
  exact (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow hdiv)

lemma large_record {x : ℝ} (hx : Irrational x) (L : ℕ) :
    ∃ q : ℕ, L < q ∧ ∀ d : ℕ, 0 < d → d < q → ∀ z : ℤ,
      |(q:ℝ)*x - round ((q:ℝ)*x)| < |(d:ℝ)*x - z| := by
  classical
  let f := fun d : ℕ => |(d:ℝ)*x - round ((d:ℝ)*x)|
  obtain ⟨m,hm,hmin⟩ := exists_min_image (Icc 1 (L+1)) f ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hm' := (mem_Icc.mp hm).1
  have hpos : 0 < f m := abs_pos.mpr (sub_ne_zero.mpr ((hx.natCast_mul (by omega : m ≠ 0)).ne_int _))
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / f m)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  obtain ⟨k,hk,_,he⟩ := Real.exists_nat_abs_mul_sub_round_le x (Nat.cast_pos.mp hn')
  have hex : ∃ d : ℕ, 0 < d ∧ f d < f m := by
    refine ⟨k,hk,he.trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hpos).mp hn]
  let q := Nat.find hex
  have hq : 0 < q ∧ f q < f m := Nat.find_spec hex
  refine ⟨q,?_,?_⟩
  · by_contra! hle
    exact hq.2.not_ge (hmin q (mem_Icc.mpr ⟨hq.1,by omega⟩))
  intro d hd hdq z
  have hge : f m ≤ f d := le_of_not_gt (fun he' => Nat.find_min hex hdq ⟨hd,he'⟩)
  exact (hq.2.trans_le hge).trans_le (round_le _ z)

lemma record_separation {x : ℝ} {q d : ℕ} {w z : ℤ}
    (hd : 0 < d) (hdq : d < q)
    (h : |(q:ℝ)*x - w| < |(d:ℝ)*x - z|) :
    1 ≤ 2 * (q:ℝ) * |(d:ℝ)*x - z| := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdq' : (d:ℝ) < q := by exact_mod_cast hdq
  have hq' := hd'.trans hdq'
  have hid : (((d:ℤ)*w-(q:ℤ)*z : ℤ) : ℝ) =
      (q:ℝ) * ((d:ℝ)*x-z) - d * ((q:ℝ)*x-w) := by push_cast; ring
  have hne : (d:ℤ)*w-(q:ℤ)*z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hid
    have e := congrArg abs (sub_eq_zero.mp hid.symm)
    rw [abs_mul, abs_mul, abs_of_pos hq', abs_of_pos hd'] at e
    exact (mul_lt_mul_of_pos_left h hd').trans_le
      (mul_le_mul_of_nonneg_right hdq'.le (abs_nonneg _)) |>.ne e.symm
  have hlow : (1:ℝ) ≤ |(((d:ℤ)*w-(q:ℤ)*z : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  rw [hid] at hlow
  have hhigh := hlow.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hq', abs_of_pos hd'] at hhigh
  linarith [mul_le_mul_of_nonneg_right hdq'.le (abs_nonneg ((d:ℝ)*x-z)),
    mul_lt_mul_of_pos_left h hd']

lemma nozero_div {x : ℕ} (h : 0 ∉ Nat.digits 10 x) (t : ℕ) :
    0 ∉ Nat.digits 10 (x / 10^t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases hx : x/10^t = 0
    · simp [hx]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)] at ih
    exact fun hbad => ih (List.mem_cons_of_mem _ hbad)

lemma choose_prefix {k s : ℕ} (hk : 2*s ≤ k) (hz : 0 ∉ Nat.digits 10 (5^k)) :
    ∃ b t : ℕ, b ∈ (Ico (10^s) (10^(s+1))).filter (fun u : ℕ => 0 ∉ Nat.digits 10 u) ∧
      b * 10^t ≤ 5^k ∧ 5^k < (b+1) * 10^t := by
  have hlo : 10^s ≤ (5:ℕ)^k :=
    calc 10^s ≤ (5^2)^s := Nat.pow_le_pow_left (by decide) _
         _ = 5^(2*s) := (pow_mul _ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  let a := Nat.log 10 (5^k)
  have hsa : s ≤ a := Nat.le_log_of_pow_le (by decide) hlo
  let t := a - s
  have h₁ : 10^s * 10^t ≤ 5^k := by
    rw [← pow_add, show s+t=a by unfold t; omega]
    exact Nat.pow_log_le_self _ (by positivity)
  have h₂ : 5^k < 10^(s+1) * 10^t := by
    rw [← pow_add, show s+1+t=a+1 by unfold t; omega]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let b := 5^k / 10^t
  have hd (y : ℕ) := Nat.div_lt_iff_lt_mul (x := 5^k) (y := y) (by positivity : 0 < 10^t)
  refine ⟨b,t,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,(hd _).mpr h₂⟩,nozero_div hz t⟩,
    Nat.div_mul_le_self _ _,(hd _).mp (Nat.lt_succ_self b)⟩
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 10^t)).mpr h₁

lemma log_strip {k t b : ℕ} (hb : 0 < b)
    (hl : b*10^t ≤ 5^k) (hu : 5^k < (b+1)*10^t) :
    Real.log b ≤ (k:ℝ)*Real.log 5 - t*Real.log 10 ∧
    (k:ℝ)*Real.log 5 - t*Real.log 10 < Real.log b + 1/b := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hl' := Real.log_le_log (by positivity : (0:ℝ) < b*10^t)
      (show (b:ℝ)*10^t ≤ 5^k by exact_mod_cast hl)
  have hu' := Real.log_lt_log (by positivity : (0:ℝ) < 5^k)
      (show (5:ℝ)^k < (b+1)*10^t by exact_mod_cast hu)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hu'
  have h := Real.log_le_sub_one_of_pos (show 0 < ((b:ℝ)+1)/b by positivity)
  rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at h
  constructor <;> linarith

lemma log10_gt_two : (2:ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

lemma prefix_exclusion {q k l b t u : ℕ} (hkl : k < l) (hd : l-k < q)
    (hqb : q ≤ b)
    (hsep : ∀ d : ℕ, 0 < d → d < q → ∀ z : ℤ,
      1 ≤ 2 * (q:ℝ) * |(d:ℝ)*(Real.log 5 / Real.log 10) - z|)
    (hk : b*10^t ≤ 5^k ∧ 5^k < (b+1)*10^t)
    (hl : b*10^u ≤ 5^l ∧ 5^l < (b+1)*10^u) : False := by
  have hp : 0 < b := by omega
  obtain ⟨hk1,hk2⟩ := log_strip hp hk.1 hk.2
  obtain ⟨hl1,hl2⟩ := log_strip hp hl.1 hl.2
  let x := Real.log 5 / Real.log 10
  let y : ℝ := ((l-k : ℕ) : ℝ)*x - ((u:ℤ) - (t:ℤ) : ℤ)
  have h10 := log10_gt_two
  have h10p : 0 < Real.log 10 := by linarith
  have hy : |y| * Real.log 10 < 1 / b := by
    rw [← abs_of_pos h10p, ← abs_mul]
    have he : y * Real.log 10 =
        ((l:ℝ)*Real.log 5 - u*Real.log 10) - ((k:ℝ)*Real.log 5 - t*Real.log 10) := by
      unfold y x
      rw [Nat.cast_sub hkl.le]
      push_cast
      field_simp
      ring
    rw [he, abs_lt]
    constructor <;> linarith
  have hy' := (lt_div_iff₀ (by positivity : (0:ℝ) < b)).mp hy
  have hh : 1 ≤ 2*(q:ℝ)*|y| := hsep _ (by omega : 0 < l-k) hd (u-t : ℤ)
  have hb : (q:ℝ) ≤ b := by exact_mod_cast hqb
  have hx : 2 * (q:ℝ) ≤ Real.log 10 * b :=
    mul_le_mul h10.le hb (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg y)]

lemma short_block {q s : ℕ} (hqs : q ≤ 10^s)
    (hsep : ∀ d : ℕ, 0 < d → d < q → ∀ z : ℤ,
      1 ≤ 2 * (q:ℝ) * |(d:ℝ)*(Real.log 5 / Real.log 10) - z|)
    (A : ℕ) (ha : 2*s ≤ A) :
    ((Ico A (A+q)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card ≤ 9^(s+1) := by
  classical
  let S := (Ico A (A+q)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))
  let B := (Ico (10^s) (10^(s+1))).filter (fun u : ℕ => 0 ∉ Nat.digits 10 u)
  have exist : ∀ k ∈ S, ∃ b t : ℕ, b ∈ B ∧ b*10^t ≤ 5^k ∧ 5^k < (b+1)*10^t := by
    intro k hk
    obtain ⟨hmem,hz⟩ := mem_filter.mp hk
    exact choose_prefix (ha.trans (mem_Ico.mp hmem).1) hz
  choose! b t h using exist
  have inj : ∀ k ∈ S, ∀ l ∈ S, k < l → b k ≠ b l := by
    intro k hk l hl hlt heq
    obtain ⟨hb,hk'⟩ := h k hk
    have hl' := (h l hl).2
    rw [← heq] at hl'
    have h₁ := mem_Ico.mp (mem_filter.mp hk).1
    have h₂ := mem_Ico.mp (mem_filter.mp hl).1
    exact prefix_exclusion hlt (by omega : l-k < q)
      (hqs.trans (mem_Ico.mp (mem_filter.mp hb).1).1) hsep hk' hl'
  refine le_trans (card_le_card_of_injOn (s := S) (t := B) b (fun k hk => (h k hk).1) ?_)
    (leading_count s)
  intro k hk l hl he
  rcases lt_trichotomy k l with hlt | heq | hgt
  · exact (inj k hk l hl hlt he).elim
  · exact heq
  · exact (inj l hl k hk hgt he.symm).elim

lemma interval_cover {q C s : ℕ} (hq : 0 < q)
    (h : ∀ A : ℕ, 2*s ≤ A →
      ((Ico A (A+q)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card ≤ C)
    (A N : ℕ) :
    ((Ico A (A+N)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card ≤
      2*s + (N/q+1)*C := by
  let S := (Ico A (A+N)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))
  let B := fun j : ℕ => (Ico (A+2*s+j*q) (A+2*s+j*q+q)).filter
    (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))
  have hs : S ⊆ Ico A (A+2*s) ∪ (range (N/q+1)).biUnion B := by
    intro k hk
    obtain ⟨hm, hz⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    by_cases he : k < A+2*s
    · exact mem_union_left _ (mem_Ico.mpr ⟨hl,he⟩)
    apply mem_union_right
    let d := k-(A+2*s)
    have hd : d ≤ N := by unfold d; omega
    have hlo := Nat.div_mul_le_self d q
    have hhi := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (d/q))
    rw [Nat.succ_mul] at hhi
    refine mem_biUnion.mpr ⟨d/q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hd)), ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold d at *; omega, by unfold d at *; omega⟩,hz⟩
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc ∑ j ∈ range (N/q+1), (B j).card ≤ ∑ _j ∈ range (N/q+1), C :=
         sum_le_sum fun j _ => h _ (by omega)
       _ = _ := by simp

lemma sparse_blocks (ε : ℝ) (he : 0 < ε) :
    ∃ q C s : ℕ, 0 < q ∧ (C:ℝ) < ε*q ∧ ∀ A : ℕ, 2*s ≤ A →
      ((Ico A (A+q)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card ≤ C := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num : (9:ℝ)/10 < 1)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/81)))
  obtain ⟨q,hq,hr⟩ := large_record log_ratio_irrational (10^L)
  let j := Nat.log 10 q
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hj : L ≤ j := Nat.le_log_of_pow_le (by decide) hq.le
  have hc := hL j hj
  change ((9:ℝ)/10)^j < ε/81 at hc
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)] at hc
  refine ⟨q,9^(j+1+1),j+1,hq0,?_,?_⟩
  · have hq' : (10:ℝ)^j ≤ q := by exact_mod_cast Nat.pow_log_le_self 10 hq0.ne'
    push_cast
    rw [pow_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hq' he.le]
  exact short_block (Nat.lt_pow_succ_log_self (by decide : 1 < 10) q).le
    (fun d hd hdq z => record_separation hd hdq (hr d hd hdq z))

/-- Upper Banach density zero, uniformly in the first exponent A. -/
theorem uniform_sparse (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ,
      (((Ico A (A+N)).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card : ℝ) <
      ε * N := by
  obtain ⟨q,C,s,hq,hC,hb⟩ := sparse_blocks (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*(s:ℝ)+C)/(ε/2))
  filter_upwards [eventually_ge_atTop n] with N hN
  intro A
  have hN' : (n:ℝ) ≤ N := by exact_mod_cast hN
  have hsmall := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hn.trans_le hN')
  have hb' := interval_cover hq hb A N
  apply lt_of_le_of_lt (Nat.cast_le.mpr hb')
  push_cast
  have hdiv : ((N/q : ℕ):ℝ)*q ≤ N := by exact_mod_cast Nat.div_mul_le_self N q
  have hmain := mul_le_mul_of_nonneg_left hC.le (by positivity : 0 ≤ ((N/q : ℕ):ℝ))
  linarith [mul_le_mul_of_nonneg_left hdiv he.le]

theorem sparse_zero_free :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun k : ℕ => 0 ∉ Nat.digits 10 (5^k))).card : ℝ) / N)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [uniform_sparse ε he, eventually_gt_atTop 0] with N hN hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  have hh := hN 0
  rw [zero_add] at hh
  rw [Finset.range_eq_Ico]
  exact hh

lemma exponent_scale {k : ℕ} (hk : 58 < k) :
    ∃ s : ℕ, 2*s ≤ k ∧ 10^s ≤ 40*k ∧ 4*k < 10^s := by
  have aux : ∀ n : ℕ, 2 ≤ n → 8*n+4 < 10^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have h : 4*k < 10^(k/2) := by have := aux (k/2) (by omega); omega
  have hpos : 4*k ≠ 0 := by omega
  refine ⟨Nat.log 10 (4*k)+1,?_,?_,Nat.lt_pow_succ_log_self (by decide) _⟩
  · have := Nat.log_lt_of_lt_pow hpos h
    omega
  · rw [pow_succ]
    have := Nat.pow_log_le_self 10 hpos
    omega

lemma first_grid (x : ℝ) {N : ℕ} (hn : 0 < N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧
      |(q:ℝ)*x - round ((q:ℝ)*x)| ≤ 1/((N:ℝ)+1) ∧
      ∀ d : ℕ, 0 < d → d < q → ∀ z : ℤ,
        1/((N:ℝ)+1) < |(d:ℝ)*x - z| := by
  classical
  obtain ⟨k,hk,hkn,he⟩ := Real.exists_nat_abs_mul_sub_round_le x hn
  have hex : ∃ q : ℕ, 0 < q ∧ |(q:ℝ)*x - round ((q:ℝ)*x)| ≤ 1/((N:ℝ)+1) := ⟨k,hk,he⟩
  obtain ⟨hpos,hbound⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hpos,(Nat.find_min' hex ⟨hk,he⟩).trans hkn,hbound,?_⟩
  intro d hd hdq z
  exact lt_of_not_ge fun h => Nat.find_min hex hdq ⟨hd,(round_le _ z).trans h⟩

lemma grid_rounding {k t b q N : ℕ} {w : ℤ}
    (hk : 4*k < N) (hq : 0 < q) (hqn : q ≤ N) (hb : N ≤ b)
    (hw : |(q:ℝ)*(Real.log 5 / Real.log 10) - w| ≤ 1/((N:ℝ)+1))
    (hl : b*10^t ≤ 5^k) (hu : 5^k < (b+1)*10^t) :
    let r := ⌊(q:ℝ) * (Real.log b / Real.log 10)⌋
    (k:ℤ)*w - q*t = r ∨ (k:ℤ)*w - q*t = r+1 := by
  intro r
  have hp : 0 < b := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hb' : (q:ℝ) ≤ b := by exact_mod_cast hqn.trans hb
  have hk' : 4*(k:ℝ) < N := by exact_mod_cast hk
  have h10 := log10_gt_two
  have hlp : 0 < Real.log 10 := by linarith
  have he : (k:ℝ) * |(q:ℝ)*(Real.log 5 / Real.log 10) - w| < 1/4 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg k))
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul,abs_lt] at he
  obtain ⟨h₁,h₂⟩ := log_strip hp hl hu
  have h₃ := mul_le_mul_of_nonneg_left h₁ hq'.le
  have h₄ := mul_lt_mul_of_pos_left h₂ hq'
  have h₅ : (q:ℝ) * (1/b) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  let y : ℝ := (q:ℝ) * (Real.log b / Real.log 10)
  let z : ℤ := (k:ℤ)*w - q*t
  have ha : |(z:ℝ) - y| < 1 := by
    rw [abs_lt]
    unfold z y
    push_cast
    constructor
    · apply (mul_lt_mul_iff_of_pos_right hlp).mp
      have hx := mul_lt_mul_of_pos_right he.2 hlp
      field_simp at hx ⊢
      nlinarith
    · apply (mul_lt_mul_iff_of_pos_right hlp).mp
      have hx := mul_lt_mul_of_pos_right he.1 hlp
      field_simp at hx ⊢
      nlinarith
  have hr : (r:ℝ) ≤ y := Int.floor_le _
  have hs : y < (r:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  have hz₁ : r-1 < z := by exact_mod_cast (show (r:ℝ)-1 < z by linarith)
  have hz₂ : z < r+2 := by exact_mod_cast (show (z:ℝ) < (r:ℝ)+2 by linarith)
  change z = r ∨ z = r+1
  omega

lemma grid_unique {x : ℝ} {q N d : ℕ} {w z : ℤ}
    (hq : 0 < q) (hd : 0 < d) (hdq : d < q)
    (hw : |(q:ℝ)*x - w| ≤ 1/((N:ℝ)+1))
    (hfirst : ∀ e : ℕ, 0 < e → e < q → ∀ u : ℤ, 1/((N:ℝ)+1) < |(e:ℝ)*x - u|) :
    (d:ℤ)*w ≠ q*z := by
  intro hz
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hd' : (d:ℝ) < q := by exact_mod_cast hdq
  have he : (q:ℝ)*((d:ℝ)*x-z) = (d:ℝ)*((q:ℝ)*x-w) := by
    have hx : (d:ℝ)*w = (q:ℝ)*z := by exact_mod_cast hz
    linear_combination hx
  have he' := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at he'
  have ht := hw.trans_lt (hfirst d hd hdq z)
  nlinarith [mul_lt_mul_of_pos_left ht hq',
    mul_le_mul_of_nonneg_right hd'.le (abs_nonneg ((q:ℝ)*x-w))]

lemma binary_tail {k h : ℕ} (hh : h ≤ k) :
    5^k % 10^h = 5^h * (5^(k-h) % 2^h) := by
  rw [show 10^h = 5^h * 2^h by rw [← mul_pow]; rfl,
    ← Nat.mul_mod_mul_left, ← pow_add, Nat.add_sub_of_le hh]

lemma suffix_zero {k i : ℕ} (hi : i < k/2)
    (hz : (5^(k/2) * (5^(k-k/2) % 2^(k/2))) / 10^i % 10 = 0) :
    0 ∈ Nat.digits 10 (5^k) := by
  have hd : 10^i * 10 ∣ 10^(k/2) := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  have he : 5^k / 10^i % 10 = 5^k % 10^(k/2) / 10^i % 10 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (5^k % 10^(k/2)),
      Nat.mod_mod_of_dvd _ hd]
  rw [binary_tail (by omega : k/2 ≤ k), hz] at he
  have hlo : 10^(i+1) ≤ 5^k :=
    calc 10^(i+1) ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
         _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra hbad
  have hl := nozero_div hbad i
  have hp : 0 < 5^k / 10^i := Nat.div_pos
    ((Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ i)).trans hlo) (by positivity)
  rw [Nat.digits_def' (by decide) hp,he] at hl
  exact hl List.mem_cons_self

/-- Even before testing any suffix, each prefix and rounding choice
select at most one exponent from any q consecutive positions. -/
lemma candidate_bound {s q A : ℕ} {w : ℤ}
    (hq : 0 < q)
    (hw : |(q:ℝ)*(Real.log 5 / Real.log 10) - w| ≤ 1/((10:ℝ)^s+1))
    (hf : ∀ e : ℕ, 0 < e → e < q → ∀ u : ℤ,
      1/((10:ℝ)^s+1) < |(e:ℝ)*(Real.log 5 / Real.log 10) - u|)
    (S : Finset ℕ) (hS : S ⊆ Ico A (A+q))
    (hc : ∀ k ∈ S, ∃ (b j : ℕ) (t : ℤ),
      b ∈ (Ico (10^s) (10^(s+1))).filter (fun n : ℕ => 0 ∉ Nat.digits 10 n) ∧
      j < 2 ∧ (k:ℤ)*w - (q:ℤ)*t = ⌊(q:ℝ)*(Real.log b / Real.log 10)⌋ + j) :
    S.card ≤ 9^(s+1)*2 := by
  classical
  choose! b j t h using hc
  let B := (Ico (10^s) (10^(s+1))).filter (fun n : ℕ => 0 ∉ Nat.digits 10 n)
  let f := fun k => (b k,j k)
  have reject : ∀ k ∈ S, ∀ l ∈ S, k < l → f k ≠ f l := by
    intro k hk l hl hlt he
    have h₁ := (h k hk).2.2
    have h₂ := (h l hl).2.2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    rw [e₁,e₂] at h₁
    have h3 := mem_Ico.mp (hS hk)
    have h4 := mem_Ico.mp (hS hl)
    have h5 : ((l-k : ℕ):ℤ)*w = (q:ℤ)*(t l-t k) := by
      rw [Nat.cast_sub hlt.le]
      linear_combination h₂ - h₁
    apply grid_unique (N := 10^s) (x := Real.log 5 / Real.log 10) hq
      (by omega : 0 < l-k) (by omega) _ _ h5
    · push_cast
      exact hw
    · push_cast
      exact hf
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro k hk l hl he
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exact (reject k hk l hl hlt he).elim
    · exact heq
    · exact (reject l hl k hk hgt he.symm).elim
  have hmap : Set.MapsTo f (S : Set ℕ) (↑(B ×ˢ range 2) : Set (ℕ × ℕ)) :=
    fun k hk => mem_product.mpr ⟨(h k hk).1,mem_range.mpr (h k hk).2.1⟩
  apply (card_le_card_of_injOn f hmap hinj).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (leading_count s)

/-- Test the residue from rounding down. -/
def H1 : Prop :=
  ∀ s q : ℕ, 0 < q → q ≤ 10^s →
    let x := Real.log 5 / Real.log 10
    let w := round ((q:ℝ)*x)
    |(q:ℝ)*x - w| ≤ 1/((10:ℝ)^s+1) →
    (∀ e : ℕ, 0 < e → e < q → ∀ u : ℤ, 1/((10:ℝ)^s+1) < |(e:ℝ)*x - u|) →
    ∀ b : ℕ, 10^s ≤ b → b < 10^(s+1) → 0 ∉ Nat.digits 10 b →
    ∀ k : ℕ, 58 < k → 4*k < 10^s → 10^s ≤ 40*k →
      k % 1024 ∈
        ({2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58, 62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107, 110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153, 154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194, 195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233} : Finset ℕ) →
      (∃ t : ℤ, (k:ℤ)*w - (q:ℤ)*t = ⌊(q:ℝ)*(Real.log b / Real.log 10)⌋) →
      ∃ i : ℕ, i < k/2 ∧ (5^(k/2) * (5^(k-k/2) % 2^(k/2))) / 10^i % 10 = 0

/-- Test the adjacent upper residue. -/
def H2 : Prop :=
  ∀ s q : ℕ, 0 < q → q ≤ 10^s →
    let x := Real.log 5 / Real.log 10
    let w := round ((q:ℝ)*x)
    |(q:ℝ)*x - w| ≤ 1/((10:ℝ)^s+1) →
    (∀ e : ℕ, 0 < e → e < q → ∀ u : ℤ, 1/((10:ℝ)^s+1) < |(e:ℝ)*x - u|) →
    ∀ b : ℕ, 10^s ≤ b → b < 10^(s+1) → 0 ∉ Nat.digits 10 b →
    ∀ k : ℕ, 58 < k → 4*k < 10^s → 10^s ≤ 40*k →
      k % 1024 ∈
        ({2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58, 62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107, 110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153, 154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194, 195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233} : Finset ℕ) →
      (∃ t : ℤ, (k:ℤ)*w - (q:ℤ)*t = ⌊(q:ℝ)*(Real.log b / Real.log 10)⌋ + 1) →
      ∃ i : ℕ, i < k/2 ∧ (5^(k/2) * (5^(k-k/2) % 2^(k/2))) / 10^i % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a008839_R1.H1 := by
  intro h₀ h₁ k hk hclass
  by_contra hz
  obtain ⟨s,hsk,hupper,hlower⟩ := exponent_scale hk
  obtain ⟨b,t,hb,hlo,hhi⟩ := choose_prefix hsk hz
  obtain ⟨hbr,hbz⟩ := mem_filter.mp hb
  obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp hbr
  let x := Real.log 5 / Real.log 10
  obtain ⟨q,hq,hqn,hw,hf⟩ := first_grid x (by positivity : 0 < 10^s)
  have hr := grid_rounding hlower hq hqn hb₁ hw hlo hhi
  push_cast at hw hf
  rcases hr with hr | hr
  · obtain ⟨i,hi,hd⟩ := h₀ s q hq hqn hw hf b hb₁ hb₂ hbz k hk hlower hupper hclass ⟨t,hr⟩
    exact hz (suffix_zero hi hd)
  · obtain ⟨i,hi,hd⟩ := h₁ s q hq hqn hw hf b hb₁ hb₂ hbz k hk hlower hupper hclass ⟨t,hr⟩
    exact hz (suffix_zero hi hd)

end OMA.R_oeis_a008839_R1_H1_R2
