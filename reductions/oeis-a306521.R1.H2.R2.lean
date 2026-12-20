import OMAReductions.R_oeis_a306521_R1
import Mathlib

/-!
# A306521: phase distribution, crossing sizes, and two arithmetic conditions

Hieronymus Fischer's OEIS comment suggests the phase sqrt(n/log n).
The reduction proposed by @kumagi in open PR 203639 separates the frequency of
its quarter window from the frequency of crossing errors. Here the phase
frequency is proved for every interior interval. On each cubic block the phase
is uniformly close to an affine function with small step and many periods.

We also prove that in every base at least two the first crossing exists and
the last crossing is finite. Digit-count bounds and Chebyshev's estimates
give two-sided bounds for the logarithms of the two crossing positions.
The new obligations concern the frequency of single and repeated crossings
of the prime count by the zero-digit count. Neither is assumed in the
phase-frequency or crossing-growth theorems.
-/

namespace Phase28
open Finset

theorem affine_step (x s t : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(if Int.fract x < t then s else 0) -
      (t * ((⌊x+s⌋ : ℝ) - ⌊x⌋) + min (Int.fract (x+s)) t - min (Int.fract x) t)| ≤
    s * (((⌊x+s⌋ : ℝ) - ⌊x⌋) + ((⌊x+s-t⌋ : ℝ) - ⌊x-t⌋)) := by
  have hx := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hy := Int.fract_nonneg (x+s)
  have hy1 := Int.fract_lt_one (x+s)
  have he : Int.fract (x+s) = Int.fract x + s - ((⌊x+s⌋ : ℝ) - ⌊x⌋) := by
    simp only [Int.fract]; ring
  have hd : (⌊x-t⌋ : ℝ) ≤ ⌊x+s-t⌋ := by
    exact_mod_cast Int.floor_mono (show x-t ≤ x+s-t by linarith)
  have hf := Int.floor_mono (show x ≤ x+s by linarith)
  by_cases h : ⌊x+s⌋ = ⌊x⌋
  · rw [h, sub_self, mul_zero, zero_add, zero_add]
    rw [h, sub_self, sub_zero] at he
    have hp := mul_nonneg hs.le (sub_nonneg.mpr hd)
    by_cases ha : Int.fract x < t
    · rw [if_pos ha, min_eq_left ha.le]
      by_cases hb : Int.fract (x+s) ≤ t
      · rw [min_eq_left hb, he]; simp [hp]
      rw [min_eq_right (le_of_not_ge hb)]
      have h₁ : ⌊x-t⌋ < ⌊x⌋ := by
        apply Int.floor_lt.mpr
        unfold Int.fract at ha
        linarith
      have h₂ : ⌊x⌋ ≤ ⌊x+s-t⌋ := by
        apply Int.le_floor.mpr
        unfold Int.fract at ha he
        unfold Int.fract at hb
        rw [h] at hb
        linarith
      have h₃ : (1 : ℝ) ≤ (⌊x+s-t⌋ : ℝ) - ⌊x-t⌋ := by
        have : ⌊x-t⌋ + 1 ≤ ⌊x+s-t⌋ := by omega
        have h₄ : (⌊x-t⌋ : ℝ) + 1 ≤ ⌊x+s-t⌋ := by exact_mod_cast this
        linarith
      apply le_trans _ (show s ≤ _ from le_mul_of_one_le_right hs.le h₃)
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg ha, min_eq_right (le_of_not_gt ha), min_eq_right (show t ≤ Int.fract (x+s) by linarith)]
      simpa using hp
  · have h₁ : ⌊x+s⌋ ≤ ⌊x⌋ + 1 := by
      have : (⌊x+s⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by
        linarith [Int.floor_le (x+s), Int.lt_floor_add_one x]
      have h' : ⌊x+s⌋ < ⌊x⌋ + 2 := by exact_mod_cast this
      omega
    have h₂ : (⌊x+s⌋ : ℝ) - ⌊x⌋ = 1 := by
      rw [show ⌊x+s⌋ = ⌊x⌋ + 1 by omega]; push_cast; ring
    rw [h₂] at he ⊢
    apply le_trans _ (le_mul_of_one_le_right hs.le (show 1 ≤ 1 + ((⌊x+s-t⌋ : ℝ) - ⌊x-t⌋) by linarith))
    rw [mul_one, abs_le]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> constructor <;> linarith


theorem affine_prefix (b s : ℝ) (H : ℕ) (t : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(((range H).filter (fun j : ℕ => Int.fract (b + s * j) < t)).card : ℝ) - H * t| ≤
      3 * (H * s + 1 / s + 2) := by
  let x : ℕ → ℝ := fun j => b + s * j
  let F : ℕ → ℝ := fun j => t * ⌊x j⌋ + min (Int.fract (x j)) t
  let G : ℕ → ℝ := fun j => s * ((⌊x j⌋ : ℝ) + ⌊x j - t⌋)
  let A : ℕ → ℝ := fun j => if Int.fract (x j) < t then s else 0
  have step (j : ℕ) : |A j - (F (j+1) - F j)| ≤ G (j+1) - G j := by
    have e : x (j+1) = x j + s := by simp [x]; ring
    dsimp only [A, F, G]
    rw [e]
    convert affine_step (x j) s t hs hs1 ht ht1 using 1 <;> ring_nf
  have hsum := (Finset.abs_sum_le_sum_abs (fun j => A j - (F (j+1) - F j)) (range H)).trans
    (Finset.sum_le_sum (fun j _ => step j))
  rw [sum_sub_distrib, sum_range_sub F, sum_range_sub G] at hsum
  have ha : ∑ j ∈ range H, A j = (((range H).filter (fun j : ℕ => Int.fract (b + s * j) < t)).card : ℝ) * s := by
    simp [A, x, ← Finset.sum_filter]
  rw [ha] at hsum
  have f (j : ℕ) : |F j - t * x j| ≤ 1 := by
    have hh := Int.fract_nonneg (x j)
    have hi := Int.fract_lt_one (x j)
    have hp := mul_nonneg ht hh
    have hq := mul_le_of_le_one_left hh ht1
    have hm := le_min hh ht
    have hn := min_le_left (Int.fract (x j)) t
    have he : F j - t * x j = min (Int.fract (x j)) t - t * Int.fract (x j) := by
      dsimp only [F]; unfold Int.fract; ring
    rw [he, abs_le]; constructor <;> linarith
  have g : G H - G 0 ≤ s * (2 * (H * s) + 2) := by
    dsimp only [G]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have ex : x H - x 0 = H * s := by simp [x]; ring
    linarith [Int.floor_le (x H), Int.floor_le (x H-t), Int.lt_floor_add_one (x 0),
      Int.lt_floor_add_one (x 0-t)]
  have fe : |F H - F 0 - H * t * s| ≤ 2 := by
    have e : F H - F 0 - H * t * s = (F H - t * x H) - (F 0 - t * x 0) := by
      simp [x]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith [f H, f 0])
  apply le_of_mul_le_mul_right _ hs
  rw [show ∀ z : ℝ, |z| * s = |z * s| from fun z => by rw [abs_mul, abs_of_pos hs], sub_mul]
  have hh := hsum.trans g
  rw [abs_le] at hh fe ⊢
  have hs' : 1 / s * s = 1 := div_mul_cancel₀ _ hs.ne'
  have hp : 0 ≤ (H : ℝ) * s * s := by positivity
  constructor <;> nlinarith

theorem affine_window (b s : ℝ) (H : ℕ) (l u : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    |(((Finset.range H).filter (fun j : ℕ => l ≤ Int.fract (b + s * j) ∧ Int.fract (b + s * j) < u)).card : ℝ) - H * (u - l)| ≤ 6 * (H * s + 1 / s + 2) := by
  have a := affine_prefix b s H l hs hs1 hl (hlu.trans hu)
  have c := affine_prefix b s H u hs hs1 (hl.trans hlu) hu
  let P : ℕ → ℝ := fun j => Int.fract (b + s * j)
  have e : ((range H).filter (fun j : ℕ => P j < u)) =
      ((range H).filter (fun j : ℕ => P j < l)) ∪ ((range H).filter (fun j : ℕ => l ≤ P j ∧ P j < u)) := by
    ext j
    simp only [mem_filter, mem_union]
    by_cases h : P j < l
    · simp [h, h.trans_le hlu]
    · simp [h, le_of_not_gt h]
  have d : Disjoint ((range H).filter (fun j : ℕ => P j < l)) ((range H).filter (fun j : ℕ => l ≤ P j ∧ P j < u)) := by
    exact disjoint_left.mpr fun j hj hk => (not_lt.mpr (mem_filter.mp hk).2.1) (mem_filter.mp hj).2
  have he := congrArg (fun z : Finset ℕ => (z.card : ℝ)) e
  rw [card_union_of_disjoint d, Nat.cast_add] at he
  dsimp only [P] at he
  rw [abs_le] at a c ⊢
  constructor <;> linarith

end Phase28

open Filter Real
namespace Phase28

private lemma normalized {t L : ℝ} (ht : 0 ≤ t) (hL : 2 ≤ L) :
    |√((1+t)/(1+log (1+t)/L)) - (1 + (1-1/L)/2*t)| ≤ 2*t^2 := by
  have hl : 0 < L := by linarith
  have hp : 0 < 1+t := by linarith
  have hlog := log_le_sub_one_of_pos hp
  have hlow := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv, inv_eq_one_div, le_sub_iff_add_le, le_div_iff₀ hp] at hlow
  let u := log (1+t) / L
  have hu : 0 ≤ u := div_nonneg (log_nonneg (by linarith)) hl.le
  have hut : u ≤ t := by
    apply (div_le_iff₀ hl).2
    nlinarith
  have heu : 0 ≤ t/L-u := sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hl.le)
  have heu' : t/L-u ≤ t^2 := by
    unfold u
    rw [← sub_div, div_le_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hlog ht, mul_le_mul_of_nonneg_left hL (sq_nonneg t)]
  let z := √((1+t)/(1+u))
  have hz : 0 ≤ z := sqrt_nonneg _
  have eq : z^2 * (1+u) = 1+t := by
    unfold z
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hlo : 1 ≤ z := by
    by_contra! h
    have : z^2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this (show 0 < 1+u by positivity)]
  have hhi : z^2 ≤ 1+t := by nlinarith [mul_nonneg (sq_nonneg z) hu]
  have hd : (z-1)^2 ≤ t^2 := by
    have : z-1 ≤ t := by nlinarith
    exact pow_le_pow_left₀ (by linarith) this _
  have hm := mul_le_mul hut (show z^2-1 ≤ t by linarith) (by nlinarith) ht
  have hm' := mul_nonneg hu (show 0 ≤ z^2-1 by nlinarith)
  change |z - (1 + (1-1/L)/2*t)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [eq, heu, heu', hd, hm, hm', sq_nonneg (z-1), sq_nonneg t,
    show 1/L*t = t/L by ring]

private lemma slope_bounds {k δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ)
    (hL : 2 ≤ log (k^3)) (hbig : 100 < δ*√k) (hbig' : 100 < δ^2*√k) :
    let b := √(k^3/log (k^3))
    let s := b * ((1-1/log (k^3))/2) / k^3
    0 < s ∧ s < δ ∧ 1 < δ*(k^2*s) ∧ b*(2*(7/k)^2) < δ := by
  have kp : 0 < k := by linarith
  let L := log (k^3)
  have hl : 0 < L := by change 2 ≤ L at hL; linarith
  let b := √(k^3/L)
  have bp : 0 < b := by unfold b; positivity
  have eb : b^2*L = k^3 := by
    unfold b
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  change 2 ≤ L at hL
  have hr := sq_sqrt kp.le
  have hroot : 0 < √k := by positivity
  have hlog : L ≤ 6*√k := by
    unfold L
    rw [log_pow]
    have hh := log_le_sub_one_of_pos hroot
    rw [log_sqrt kp.le] at hh
    norm_num
    linarith
  have ub : b ≤ k*√k := by
    have he : (k*√k)^2 = k^3 := by rw [mul_pow, hr]; ring
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg b), mul_pos kp hroot]
  have lb : 4*k < δ*b := by
    have t : 16*L < δ^2*k := by
      nlinarith [mul_lt_mul_of_pos_right hbig' hroot,
        show δ^2 * √k * √k = δ^2*k by rw [mul_assoc, ← sq, hr]]
    have hh := mul_lt_mul_of_pos_right t (show 0 < k^2 by positivity)
    have hh' : (4*k)^2 * L < (δ*b)^2 * L := by
      rw [mul_pow δ, mul_assoc, eb]
      linarith
    have := lt_of_mul_lt_mul_right hh' hl.le
    nlinarith [mul_pos hδ bp]
  let c := (1-1/L)/2
  have hc : 1/4 ≤ c := by
    have : 1/L ≤ 1/2 := (div_le_iff₀ hl).2 (by linarith)
    unfold c
    linarith
  have hc' : c ≤ 1 := by unfold c; linarith [one_div_pos.mpr hl]
  have small : 98*b < δ*k^2 := by
    have hh := mul_lt_mul_of_pos_right hbig (mul_pos kp hroot)
    have he : δ*√k*(k*√k) = δ*k^2 := by
      calc
        _ = δ*k*(√k)^2 := by ring
        _ = _ := by rw [hr]; ring
    rw [he] at hh
    linarith
  change 0 < b*c/k^3 ∧ b*c/k^3 < δ ∧ 1 < δ*(k^2*(b*c/k^3)) ∧ b*(2*(7/k)^2) < δ
  refine ⟨by have : 0 < c := by linarith
             positivity, (div_lt_iff₀ (by positivity : 0 < k^3)).2 ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hc' bp.le,
      mul_le_mul_of_nonneg_left hk (show 0 ≤ δ*k^2 by positivity)]
  · rw [show δ*(k^2*(b*c/k^3)) = δ*b*c/k by field_simp]
    apply (lt_div_iff₀ kp).2
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hδ bp).le]
  · rw [show b*(2*(7/k)^2) = 98*b/k^2 by ring]
    exact (div_lt_iff₀ (by positivity : 0 < k^2)).2 small

private lemma interval {k x : ℝ} (hk : 1 ≤ k) (hx : k^3 ≤ x) (hx' : x < (k+1)^3)
    (hL : 2 ≤ log (k^3)) :
    let b := √(k^3/log (k^3))
    let s := b*((1-1/log (k^3))/2)/k^3
    |√(x/log x) - (b+s*(x-k^3))| ≤ b*(2*(7/k)^2) := by
  have kp : 0 < k := by linarith
  have ka : 0 < k^3 := by positivity
  have xp : 0 < x := ka.trans_le hx
  let L := log (k^3)
  change 2 ≤ L at hL
  have lp : 0 < L := by linarith
  let t := (x-k^3)/k^3
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) ka.le
  have ht' : t ≤ 7/k := by
    apply (div_le_iff₀ ka).2
    rw [show 7/k*k^3 = 7*k^2 by field_simp]
    nlinarith
  have et : 1+t = x/k^3 := by unfold t; field_simp; ring
  have el : 1+log (1+t)/L = log x/L := by
    rw [et, log_div xp.ne' ka.ne']
    change 1+(log x-L)/L = _
    field_simp
    ring
  let b := √(k^3/L)
  have bp : 0 < b := by unfold b; positivity
  have hxl : 0 < log x := by linarith [log_le_log ka hx, show log (k^3) = L from rfl]
  have ex : √(x/log x) = b*√((1+t)/(1+log (1+t)/L)) := by
    unfold b
    rw [← sqrt_mul (by positivity), el, et]
    congr 1
    field_simp
  change |√(x/log x) - (b+b*((1-1/L)/2)/k^3*(x-k^3))| ≤ _
  rw [ex, show b+b*((1-1/L)/2)/k^3*(x-k^3) = b*(1+(1-1/L)/2*t) by unfold t; ring,
    ← mul_sub, abs_mul, abs_of_pos bp]
  exact mul_le_mul_of_nonneg_left ((normalized ht hL).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) (by norm_num))) bp.le

theorem cubic_approx : ∀ δ:ℝ, 0<δ → ∀ᶠ k:ℕ in Filter.atTop, ∃ b s:ℝ,
    0<s ∧ s<δ ∧ 1<δ*((k:ℝ)^2*s) ∧ ∀ x:ℕ, k^3 ≤ x → x < (k+1)^3 →
    |Real.sqrt ((x:ℝ)/Real.log (x:ℝ)) - (b+s*((x:ℝ)-(k:ℝ)^3))| < δ := by
  intro δ hδ
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 2),
    hs.eventually (eventually_gt_atTop (100/δ)),
    hs.eventually (eventually_gt_atTop (100/δ^2))] with k hk hl h1 h2
  change 2 ≤ log (k:ℝ) at hl
  have hL : 2 ≤ log ((k:ℝ)^3) := by rw [log_pow]; norm_num; linarith
  obtain ⟨hp,hu,hw,he⟩ := slope_bounds hk hδ hL
    ((div_lt_iff₀' hδ).mp h1) ((div_lt_iff₀' (by positivity : 0 < δ^2)).mp h2)
  refine ⟨√((k:ℝ)^3/log ((k:ℝ)^3)), _, hp, hu, hw, ?_⟩
  intro x hx hx'
  exact lt_of_le_of_lt (interval (x := (x:ℝ)) hk (by exact_mod_cast hx)
    (by exact_mod_cast hx') hL) he

end Phase28

namespace Phase28
open Filter Topology

theorem cubic_blocks_density (P : ℕ → Prop) [DecidablePred P] (α : ℝ)
    (ha : 0 ≤ α) (hb : α ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      |(((Finset.Ico (k^3) ((k+1)^3)).filter P).card : ℝ) -
        α * (((k:ℝ)+1)^3 - (k:ℝ)^3)| ≤ ε * (((k:ℝ)+1)^3 - (k:ℝ)^3)) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter P).card : ℝ) / (n : ℝ))
      atTop (𝓝 α) := by
  let E := fun n : ℕ => (((Finset.range n).filter P).card : ℝ) - α * n
  have splitE (a b : ℕ) (hab : a ≤ b) :
      E b = E a + ((((Finset.Ico a b).filter P).card : ℝ) - α * ((b:ℝ) - a)) := by
    have hu : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint ((Finset.range a).filter P) ((Finset.Ico a b).filter P) := by
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      intros
      omega
    dsimp [E]
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint hd, Nat.cast_add]
    ring
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  let C := |E (K^3)|
  have hC : 0 ≤ C := abs_nonneg _
  have acc (k : ℕ) (hk : K ≤ k) : |E (k^3)| ≤ C + ε / 2 * (k:ℝ)^3 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      rw [splitE (k^3) ((k+1)^3) (by gcongr; omega)]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith only [ih, hK k hk]
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 7) / (ε / 2))
  filter_upwards [eventually_ge_atTop ((K + M + 1)^3)] with n hn
  have hex : ∃ k : ℕ, n < (k+1)^3 :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  let k := Nat.find hex
  have hu : n < (k+1)^3 := Nat.find_spec hex
  have hl : k^3 ≤ n := by
    by_cases hz : k = 0
    · simp [hz]
    have hm : ¬ n < (k-1+1)^3 := Nat.find_min hex (show k-1 < k by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hm
    exact le_of_not_gt hm
  have hk : K + M + 1 ≤ k := by
    by_contra! hsmall
    have hp : (k+1)^3 ≤ (K+M+1)^3 := by gcongr; omega
    omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkl : (k:ℝ)^3 ≤ n := by exact_mod_cast hl
  have hku : (n:ℝ) < ((k:ℝ)+1)^3 := by exact_mod_cast hu
  have hnp : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hkl
  have hbig : C + 7 < (k:ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
      (hM.trans_le (by exact_mod_cast (show M ≤ k by omega)))
  have hrem : C + ((n:ℝ) - (k:ℝ)^3) < ε / 2 * (k:ℝ)^3 := by
    have hs : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk1
    have ht : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [hk1]
    linarith only [hku, hs, ht, mul_le_mul_of_nonneg_left hs hC,
      mul_lt_mul_of_pos_right hbig (by positivity : 0 < (k:ℝ)^2)]
  have tail : |E n| ≤ |E (k^3)| + ((n:ℝ) - (k:ℝ)^3) := by
    rw [splitE _ _ hl]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    have hc := Finset.card_filter_le (Finset.Ico (k^3) n) P
    rw [Nat.card_Ico] at hc
    have hc' : (((Finset.Ico (k^3) n).filter P).card : ℝ) ≤ (n:ℝ) - (k:ℝ)^3 := by
      have ht := Nat.cast_le (α := ℝ) |>.2 hc
      rwa [Nat.cast_sub hl, Nat.cast_pow] at ht
    push_cast
    have hd := sub_nonneg.mpr hkl
    have hn0 : (0:ℝ) ≤ ((Finset.Ico (k^3) n).filter P).card := by positivity
    exact abs_le.mpr ⟨by linarith only [hn0, mul_le_mul_of_nonneg_right hb hd],
      by linarith only [hc', mul_nonneg ha hd]⟩
  rw [Real.dist_eq, div_sub' hnp.ne', mul_comm (n:ℝ) α, abs_div, abs_of_pos hnp, div_lt_iff₀ hnp]
  change |E n| < ε * (n:ℝ)
  linarith only [tail, acc k (by omega), hrem, mul_le_mul_of_nonneg_left hkl he.le]

end Phase28

open Filter Finset
namespace Phase28

private theorem window_shift {x y l u d : ℝ} (h : |x - y| < d)
    (hl : 0 ≤ l - d) (hu : u + d ≤ 1)
    (hx : l ≤ Int.fract x ∧ Int.fract x < u) :
    l - d ≤ Int.fract y ∧ Int.fract y < u + d := by
  rw [Int.fract] at hx
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have a : l - d ≤ y - (⌊x⌋ : ℝ) := by linarith
  have b : y - (⌊x⌋ : ℝ) < u + d := by linarith
  rw [← Int.fract_sub_intCast y ⌊x⌋, Int.fract_eq_self.mpr ⟨hl.trans a, b.trans_le hu⟩]
  exact ⟨a,b⟩

private theorem window_translate (A H : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico A (A+H)).filter P).card =
    ((range H).filter fun j => P (A+j)).card := by
  symm
  apply card_bij (fun j _ => A+j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico] at *
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  · intro x hx
    simp only [mem_filter, mem_range, mem_Ico] at *
    refine ⟨x-A, ⟨by omega, ?_⟩, by omega⟩
    rw [Nat.add_sub_of_le hx.1.1]
    exact hx.2

set_option maxHeartbeats 800000 in
theorem patch_window (f : ℕ → ℝ)
    (haff : ∀ (b s : ℝ) (H : ℕ) (l u : ℝ), 0 < s → s ≤ 1 → 0 ≤ l → l ≤ u → u ≤ 1 →
      |(((Finset.range H).filter (fun j : ℕ => l ≤ Int.fract (b + s * j) ∧ Int.fract (b + s * j) < u)).card : ℝ) - H * (u - l)| ≤ 6 * (H * s + 1 / s + 2))
    (happ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∃ b s : ℝ,
      0 < s ∧ s < δ ∧ 1 < δ * ((k:ℝ)^2*s) ∧
      ∀ x : ℕ, k^3 ≤ x → x < (k+1)^3 → |f x - (b+s*((x:ℝ)-(k:ℝ)^3))| < δ)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    |(((Finset.Ico (k^3) ((k+1)^3)).filter (fun x => l ≤ Int.fract (f x) ∧ Int.fract (f x) < u)).card : ℝ) -
      (u-l) * (((k:ℝ)+1)^3 - (k:ℝ)^3)| ≤ ε * (((k:ℝ)+1)^3 - (k:ℝ)^3) := by
  intro ε hε
  obtain ⟨d, hd, hdm⟩ := exists_between (show (0:ℝ) < min (min l (1-u)) (min ((u-l)/2) (ε/26)) from
    lt_min (lt_min hl (by linarith)) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at hdm
  filter_upwards [happ d hd] with k hk
  obtain ⟨b,s,hs,hsd,hks,hf⟩ := hk
  let H := (k+1)^3 - k^3
  have hk3 : k^3 ≤ (k+1)^3 := Nat.pow_le_pow_left (by omega) _
  have hH : (H:ℝ) = ((k:ℝ)+1)^3 - (k:ℝ)^3 := by
    unfold H
    rw [Nat.cast_sub hk3]
    push_cast
    rfl
  have hHk : (k:ℝ)^2 ≤ H := by rw [hH]; nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hs1 : s ≤ 1 := by linarith
  have hi : 1 / s ≤ d * H := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [hks, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHk hs.le) hd.le]
  have hone : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by linarith)
  have herr : 6 * (H * s + 1 / s + 2) + 2*d*H ≤ ε*H := by
    have hnn : 0 ≤ (H:ℝ) := by positivity
    nlinarith only [hi, hone, mul_le_mul_of_nonneg_right hsd.le hnn,
      mul_le_mul_of_nonneg_right (show 26*d ≤ ε by linarith) hnn]
  have hclose (j : ℕ) (hj : j < H) : |f (k^3+j) - (b+s*j)| < d := by
    have hh := hf (k^3+j) (by omega) (by unfold H at hj; omega)
    push_cast at hh
    simpa only [add_sub_cancel_left] using hh
  have low := (abs_le.mp (haff b s H (l+d) (u-d) hs hs1 (by linarith) (by linarith) (by linarith))).1
  have high := (abs_le.mp (haff b s H (l-d) (u+d) hs hs1 (by linarith) (by linarith) (by linarith))).2
  rw [← hH, show (k+1)^3 = k^3 + H from (Nat.add_sub_of_le hk3).symm, window_translate]
  apply abs_le.mpr
  constructor
  · have hc : ((range H).filter (fun j : ℕ => l+d ≤ Int.fract (b+s*j) ∧ Int.fract (b+s*j) < u-d)).card ≤
        ((range H).filter (fun j : ℕ => l ≤ Int.fract (f (k^3+j)) ∧ Int.fract (f (k^3+j)) < u)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have h := hclose j (mem_range.mp hj)
      rw [abs_sub_comm] at h
      have hw := window_shift h (l := l+d) (u := u-d) (by linarith) (by linarith) hp
      exact mem_filter.mpr ⟨hj, by simpa using hw⟩
    linarith only [low, herr, Nat.cast_le (α := ℝ) |>.mpr hc]
  · have hc : ((range H).filter (fun j : ℕ => l ≤ Int.fract (f (k^3+j)) ∧ Int.fract (f (k^3+j)) < u)).card ≤
        ((range H).filter (fun j : ℕ => l-d ≤ Int.fract (b+s*j) ∧ Int.fract (b+s*j) < u+d)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, window_shift (hclose j (mem_range.mp hj)) (l := l) (u := u)
        (by linarith) (by linarith) hp⟩
    linarith only [high, herr, Nat.cast_le (α := ℝ) |>.mpr hc]

end Phase28

namespace Phase28

theorem icc_quarter (W : ℕ → Prop) [DecidablePred W]
    (h : Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter W).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1/4 : ℝ))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((q : ℤ)+1)*|4*(((Finset.Icc 2 n).filter W).card : ℤ)-(n : ℤ)| < 4*(n : ℤ) := by
  intro q
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 h) (1 / (2 * ((q : ℝ)+1))) (by positivity))
  refine ⟨max K (4*(q+1)), fun n hn => ?_⟩
  have hn' : 4*((q : ℝ)+1) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right K (4*(q+1))).trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  let A := (Finset.range n).filter W
  let B := (Finset.Icc 2 n).filter W
  have hA : A.card ≤ B.card + 2 := by
    have hs : A ⊆ B ∪ Finset.range 2 := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at *
      exact if h2 : t < 2 then Or.inr h2 else Or.inl ⟨⟨by omega,ht.1.le⟩,ht.2⟩
    exact (Finset.card_le_card hs).trans (by simpa using Finset.card_union_le B (Finset.range 2))
  have hB : B.card ≤ A.card + 1 := by
    have hs : B ⊆ A ∪ {n} := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
        Finset.mem_Icc, Finset.mem_singleton] at ht ⊢
      exact if he : t = n then Or.inr he else Or.inl ⟨by omega,ht.2⟩
    exact (Finset.card_le_card hs).trans (by simpa using Finset.card_union_le A {n})
  have h₁ : (A.card : ℝ) ≤ B.card + 2 := by exact_mod_cast hA
  have h₂ : (B.card : ℝ) ≤ A.card + 1 := by exact_mod_cast hB
  have hq : 0 < (q : ℝ)+1 := by positivity
  have hm := hK n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq, abs_lt] at hm
  change -(1 / (2 * ((q : ℝ)+1))) < (A.card : ℝ) / n - 1/4 ∧
    (A.card : ℝ) / n - 1/4 < 1 / (2 * ((q : ℝ)+1)) at hm
  obtain ⟨hl,hu⟩ := hm
  field_simp at hl hu
  have goal : ((q : ℝ)+1)*|4*(B.card : ℝ)-(n : ℝ)| < 4*(n : ℝ) := by
    rw [← abs_of_pos hq, ← abs_mul, abs_lt]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ hq.le]
    · linarith [mul_le_mul_of_nonneg_left h₂ hq.le]
  change ((q : ℤ)+1)*|4*(B.card : ℤ)-(n : ℤ)| < 4*(n : ℤ)
  exact_mod_cast goal

end Phase28

namespace Crossing28
open OMA.S_oeis_a306521 Filter

theorem multiples_lower {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    N / n + 1 ≤ zeroCount n N := by
  classical
  have hn' : 0 < n := by omega
  let f : ℕ ↪ ℕ := ⟨fun k => k * n, fun _ _ h => Nat.eq_of_mul_eq_mul_right hn' h⟩
  rw [← Finset.card_range (N / n + 1), ← Finset.card_map f]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
  · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hn').mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  · change HasZero n (k * n)
    by_cases h : k * n = 0
    · exact Or.inl h
    · right
      rw [Nat.digits_def' hn (Nat.pos_of_ne_zero h)]
      simp

theorem eventual_strict {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ N : ℕ in atTop, Nat.primeCounting N < zeroCount n N := by
  have hn' : 0 < n := by omega
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    (Real.tendsto_log_atTop.comp hc).eventually
      (eventually_ge_atTop ((Real.log 4 + 1) * (n : ℝ))),
    hc.eventually (eventually_gt_atTop 1)] with N h hlog hN
  rw [Nat.floor_natCast] at h
  change (Real.log 4 + 1) * (n : ℝ) ≤ Real.log N at hlog
  have hmul : (Nat.primeCounting N : ℝ) * n ≤ N := by
    calc
      _ ≤ ((Real.log 4 + 1) * N / Real.log N) * n :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos hN)]
        convert mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N) using 1
        ring
  have hp : Nat.primeCounting N ≤ N / n :=
    (Nat.le_div_iff_mul_le hn').mpr (by exact_mod_cast hmul)
  exact lt_of_le_of_lt hp (multiples_lower hn N)

theorem a_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {N : ℕ | 2 < N ∧ Nat.primeCounting N ≤ zeroCount n N}.Nonempty := by
  obtain ⟨N, hN, hp⟩ := ((eventually_gt_atTop 2).and (eventual_strict hn)).exists
  exact ⟨N, hN, hp.le⟩

theorem b_bddAbove {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {N : ℕ | zeroCount n N ≤ Nat.primeCounting N} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventual_strict hn)
  exact ⟨M, fun N hN => le_of_not_gt fun h => (hM N h.le).not_ge hN⟩

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521

theorem prime_step (t : ℕ) :
    Nat.primeCounting (t+1) = Nat.primeCounting t + if Nat.Prime (t+1) then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

open scoped Classical in
theorem zero_step (n t : ℕ) :
    zeroCount n (t+1) = zeroCount n t + if HasZero n (t+1) then 1 else 0 := by
  unfold zeroCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

theorem three {n : ℕ} (hn : 4 ≤ n) : zeroCount n 3 < Nat.primeCounting 3 := by
  have h1 : ¬ HasZero n 1 := by simp [HasZero, Nat.digits_of_lt n 1 (by decide : 1 ≠ 0) (by omega : 1 < n)]
  have h2 : ¬ HasZero n 2 := by simp [HasZero, Nat.digits_of_lt n 2 (by decide : 2 ≠ 0) (by omega : 2 < n)]
  have h3 : ¬ HasZero n 3 := by simp [HasZero, Nat.digits_of_lt n 3 (by decide : 3 ≠ 0) (by omega : 3 < n)]
  have h0 : zeroCount n 0 = 1 := by
    unfold zeroCount
    rw [Finset.range_add_one, Finset.filter_insert]
    rw [Finset.range_zero, Finset.filter_empty]
    simp [HasZero]
  have hp : Nat.primeCounting 3 = 2 := by decide
  rw [hp, show 3 = 2+1 from rfl, zero_step, zero_step n 1, zero_step n 0, h0]
  simp [h1, h2, h3]

theorem crossing_iff {n : ℕ} (hn : 4 ≤ n)
    (eventual : ∃ K, ∀ t ≥ K, Nat.primeCounting t < zeroCount n t) :
    a n = b n ↔ ∃ N > 2, Nat.primeCounting N = zeroCount n N ∧
      (∀ t, 2 < t → t < N → zeroCount n t < Nat.primeCounting t) ∧
      (∀ t, N < t → Nat.primeCounting t < zeroCount n t) := by
  obtain ⟨K, hK⟩ := eventual
  let A := {t : ℕ | 2 < t ∧ Nat.primeCounting t ≤ zeroCount n t}
  let B := {t : ℕ | zeroCount n t ≤ Nat.primeCounting t}
  have ha : A.Nonempty := ⟨K+3, by omega, (hK _ (by omega : K ≤ K+3)).le⟩
  have hb : B.Nonempty := ⟨3, (three hn).le⟩
  have bd : BddAbove B := by
    refine ⟨K, fun t ht => ?_⟩
    exact le_of_not_gt fun h => (hK t h.le).not_ge ht
  have am : 2 < a n ∧ Nat.primeCounting (a n) ≤ zeroCount n (a n) := Nat.sInf_mem ha
  have bm : zeroCount n (b n) ≤ Nat.primeCounting (b n) := Nat.sSup_mem hb bd
  have amin : ∀ t ∈ A, a n ≤ t := fun _ ht => csInf_le (OrderBot.bddBelow A) ht
  have bmax : ∀ t ∈ B, t ≤ b n := fun _ ht => le_csSup bd ht
  constructor
  · intro h
    rw [← h] at bm
    refine ⟨a n, am.1, le_antisymm am.2 bm, ?_, ?_⟩
    · exact fun t ht lt => lt_of_not_ge fun x => lt.not_ge (amin t ⟨ht,x⟩)
    · rw [h]
      exact fun t lt => lt_of_not_ge fun x => lt.not_ge (bmax t x)
  · rintro ⟨N,hN,he,hl,hr⟩
    have h₁ := amin N ⟨hN,he.le⟩
    have h₂ := bmax N he.ge
    have h₃ : N ≤ a n := le_of_not_gt fun h => (hl _ am.1 h).not_ge am.2
    have h₄ : b n ≤ N := le_of_not_gt fun h => (hr _ h).not_ge bm
    omega

theorem drop {n t : ℕ}
    (h : Nat.primeCounting (t+1) + zeroCount n t <
      Nat.primeCounting t + zeroCount n (t+1)) :
    ¬ Nat.Prime (t+1) ∧ HasZero n (t+1) := by
  rw [prime_step, zero_step] at h
  split at h <;> split at h <;> first | omega | exact ⟨by assumption, by assumption⟩

theorem neighbors {n : ℕ} (hn : 4 ≤ n)
    (eventual : ∃ K, ∀ t ≥ K, Nat.primeCounting t < zeroCount n t)
    (eq : a n = b n) :
    ∃ N > 3, a n = N ∧ (¬ Nat.Prime N ∧ HasZero n N) ∧
      (¬ Nat.Prime (N+1) ∧ HasZero n (N+1)) := by
  obtain ⟨N,hN,he,hl,hr⟩ := (crossing_iff hn eventual).mp eq
  have gt : 3 < N := by
    have := three hn
    by_contra! h
    obtain rfl : N = 3 := by omega
    omega
  have ha : a n = N := by
    have hm : 2 < a n ∧ Nat.primeCounting (a n) ≤ zeroCount n (a n) :=
      Nat.sInf_mem (s := {t : ℕ | 2 < t ∧ Nat.primeCounting t ≤ zeroCount n t}) ⟨N,hN,he.le⟩
    exact le_antisymm (csInf_le (OrderBot.bddBelow _) (show N ∈ {t : ℕ | 2 < t ∧ Nat.primeCounting t ≤ zeroCount n t} from ⟨hN,he.le⟩))
      (le_of_not_gt fun h => (hl _ hm.1 h).not_ge hm.2)
  refine ⟨N,gt,ha,?_,drop ?_⟩
  · have hp := hl (N-1) (by omega) (by omega)
    have hs : N-1+1 = N := by omega
    have hd := drop (n := n) (t := N-1) (by rw [hs]; omega)
    rwa [hs] at hd
  · have := hr (N+1) (by omega)
    omega

theorem a_spec {n : ℕ} (hn : 4 ≤ n)
    (eventual : ∃ K, ∀ t ≥ K, Nat.primeCounting t < zeroCount n t) :
    3 < a n ∧ Nat.primeCounting (a n) = zeroCount n (a n) ∧ a n ≤ b n := by
  obtain ⟨K,hK⟩ := eventual
  let A := {t : ℕ | 2 < t ∧ Nat.primeCounting t ≤ zeroCount n t}
  have ha : A.Nonempty := ⟨K+3, by omega, (hK _ (by omega : K ≤ K+3)).le⟩
  have am : 2 < a n ∧ Nat.primeCounting (a n) ≤ zeroCount n (a n) := Nat.sInf_mem ha
  have gt : 3 < a n := by
    by_contra! h
    have he : a n = 3 := by omega
    rw [he] at am
    exact (three hn).not_ge am.2
  have prev : zeroCount n (a n - 1) < Nat.primeCounting (a n - 1) := by
    apply lt_of_not_ge
    intro h
    have hm : a n ≤ a n - 1 := csInf_le (OrderBot.bddBelow A)
      (show a n - 1 ∈ A from ⟨by omega,h⟩)
    omega
  have hp := prime_step (a n - 1)
  have hz := zero_step n (a n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a n)] at hp hz
  have he : Nat.primeCounting (a n) = zeroCount n (a n) := by
    split at hp <;> split at hz <;> omega
  refine ⟨gt,he,?_⟩
  have bd : BddAbove {t : ℕ | zeroCount n t ≤ Nat.primeCounting t} :=
    ⟨K, fun t ht => le_of_not_gt fun h => (hK t h.le).not_ge ht⟩
  exact le_csSup bd he.ge

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Finset

theorem zeroCount_le_of_lt_pow_sharp {n N d : ℕ} (hn : 2 ≤ n)
    (hd : N < n^d) : (zeroCount n N - 1) * n ≤ d*N := by
  classical
  let S := fun M : ℕ => (range (M + 1)).filter (fun m => HasZero n m)
  have hcard (M : ℕ) : (S M).card = zeroCount n M := by rfl
  have he (M : ℕ) : ((S M).erase 0).card = zeroCount n M - 1 := by
    rw [card_erase_of_mem, hcard]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩
  have hn' : 0 < n := by omega
  induction d generalizing N with
  | zero =>
    rw [pow_zero] at hd
    have h : zeroCount n N ≤ N + 1 := by
      rw [← hcard, ← card_range (N+1)]
      exact card_filter_le _ _
    have : zeroCount n N - 1 = 0 := by omega
    rw [this, zero_mul, zero_mul]
  | succ d ih =>
    rw [pow_succ] at hd
    have hi := ih ((Nat.div_lt_iff_lt_mul hn').mpr hd)
    let A := (Icc 1 (N/n)).image (fun k => k*n)
    let B := (((S (N/n)).erase 0) ×ˢ (range n)).image (fun p => n*p.1+p.2)
    have hs : (S N).erase 0 ⊆ A ∪ B := by
      intro m hm
      obtain ⟨hm0, hm⟩ := mem_erase.mp hm
      obtain ⟨hmN, hmz⟩ := mem_filter.mp hm
      have hmn := Nat.le_of_lt_succ (mem_range.mp hmN)
      have hq : m/n ≤ N/n := Nat.div_le_div_right hmn
      have hz : 0 ∈ Nat.digits n m := Or.resolve_left hmz hm0
      rw [Nat.digits_def' hn (Nat.pos_of_ne_zero hm0), List.mem_cons] at hz
      apply mem_union.mpr
      rcases hz with hz | hz
      · left
        have heq : m / n * n = m := by
          have := Nat.div_add_mod m n
          rw [← hz, add_zero, mul_comm] at this
          exact this
        exact mem_image.mpr ⟨m/n, mem_Icc.mpr ⟨by
          change 1 ≤ m / n
          apply Nat.pos_of_ne_zero
          intro hzero
          rw [hzero, zero_mul] at heq
          exact hm0 heq.symm, hq⟩, heq⟩
      · right
        refine mem_image.mpr ⟨(m/n,m%n), mem_product.mpr ⟨mem_erase.mpr ⟨?_,
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq), Or.inr hz⟩⟩,
          mem_range.mpr (Nat.mod_lt _ hn')⟩, Nat.div_add_mod m n⟩
        intro h
        change m / n = 0 at h
        simp [h] at hz
    have ha : A.card ≤ N/n := by
      unfold A
      exact card_image_le.trans (by simp)
    have hb : B.card ≤ d * (N/n) := by
      unfold B
      apply card_image_le.trans
      rw [card_product, he, card_range]
      exact hi
    have hc := (card_le_card hs).trans ((card_union_le A B).trans (Nat.add_le_add ha hb))
    rw [he] at hc
    calc
      _ ≤ (N/n + d*(N/n))*n := Nat.mul_le_mul_right _ hc
      _ = (d+1) * (N/n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem zeroCount_le_of_lt_pow {n N d : ℕ} (hn : 2 ≤ n) (_hN : n ≤ N)
    (hd : N < n^d) : (zeroCount n N - 1) * n ≤ 2*d*N := by
  exact (zeroCount_le_of_lt_pow_sharp hn hd).trans
    (Nat.mul_le_mul_right N (by omega))

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Finset

lemma zero_block_lower {n M : ℕ} (hn : 2 ≤ n) (hM : 0 < M) :
    M + (zeroCount n (M-1) - 1) * (n-1) ≤ zeroCount n (M*n-1) := by
  classical
  let S := (range M).filter (HasZero n)
  let A := range M ×ˢ ({0} : Finset ℕ)
  let B := S.erase 0 ×ˢ Ico 1 n
  have hs : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr hM, Or.inl rfl⟩
  have hd : Disjoint A B := by
    simp only [Finset.disjoint_left, A, B, mem_product, mem_singleton, mem_Ico]
    rintro p ⟨_,h⟩ ⟨_,h',_⟩
    omega
  have hc : (A ∪ B).card = M + (zeroCount n (M-1) - 1) * (n-1) := by
    rw [card_union_of_disjoint hd]
    simp only [A, B, card_product, card_range, card_singleton, mul_one,
      card_erase_of_mem hs, Nat.card_Ico, zeroCount, Nat.sub_add_cancel hM, S]
  rw [← hc, zeroCount, Nat.sub_add_cancel (show 0 < M*n by positivity)]
  have spec : ∀ p ∈ A ∪ B, p.1 < M ∧ p.2 < n ∧
      (p.2 = 0 ∨ (p.1 ≠ 0 ∧ HasZero n p.1)) := by
    intro p hp
    rcases mem_union.mp hp with ha | hb
    · obtain ⟨ha,hb⟩ := mem_product.mp ha
      have hz := mem_singleton.mp hb
      exact ⟨mem_range.mp ha, by omega, Or.inl hz⟩
    · obtain ⟨ha,hb⟩ := mem_product.mp hb
      obtain ⟨hne,hs'⟩ := mem_erase.mp ha
      obtain ⟨hlt,hz⟩ := mem_filter.mp hs'
      exact ⟨mem_range.mp hlt, (mem_Ico.mp hb).2, Or.inr ⟨hne,hz⟩⟩
  have div : ∀ p ∈ A ∪ B, (p.2 + n*p.1) / n = p.1 := by
    intro p hp
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (spec p hp).2.1, zero_add]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + n*p.1)
  · intro p hp
    obtain ⟨hlt,hr,hz⟩ := spec p hp
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · change p.2 + n*p.1 < M*n
      have h := Nat.mul_le_mul_left n hlt
      rw [Nat.mul_succ, mul_comm n M] at h
      omega
    · by_cases he : p.2 + n*p.1 = 0
      · exact Or.inl he
      right
      rw [Nat.digits_def' hn (Nat.pos_of_ne_zero he), div p hp,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, List.mem_cons]
      exact hz.imp Eq.symm fun h => h.2.resolve_left h.1
  · intro p hp q hq he
    change p.2 + n*p.1 = q.2 + n*q.1 at he
    have h : p.1 = q.1 := by rw [← div p hp, he, div q hq]
    rw [h] at he
    exact Prod.ext h (Nat.add_right_cancel he)

lemma zero_pow_lower_aux {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k+1 ≤ n) :
    k*n^k ≤ 2*(zeroCount n (n^(k+1)-1)-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < n^k := by positivity
    have hb := zero_block_lower hn (show 0 < n^(k+1) by positivity)
    rw [← pow_succ] at hb
    have hi := Nat.mul_le_mul_right (n-1) (ih (by omega))
    have he : n-1+1 = n := by omega
    have hz := Nat.sub_add_cancel (show 1 ≤ zeroCount n (n^(k+1+1)-1) by
      have hpos : 0 < n^(k+1) := by positivity
      omega)
    have ht' : 2 ≤ (n-k)*n^k := by
      have : 2 ≤ n-k := by omega
      exact le_trans (by simpa using this : 2 ≤ (n-k)*1) (Nat.mul_le_mul_left _ hp)
    rw [pow_succ n k] at hb hi ⊢
    have hdiff := congrArg (fun x => x*n^k) (Nat.sub_add_cancel (show k ≤ n by omega))
    nlinarith [congrArg (fun x => k*n^k*x) he,
      congrArg (fun x => (zeroCount n (n^k*n-1)-1)*x) he]

theorem zero_pow_lower {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    (d-1)*n^d ≤ 2*n*zeroCount n (n^d-1) := by
  obtain _ | k := d
  · omega
  have h := Nat.mul_le_mul_right n (zero_pow_lower_aux hn k hdn)
  rw [Nat.succ_sub_one, pow_succ n k]
  rw [pow_succ n k] at h
  nlinarith [Nat.mul_le_mul_right n (Nat.sub_le (zeroCount n (n^k*n-1)) 1)]

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Filter Real

private theorem growth_pi {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) * log 2 ≤ 2 * Nat.primeCounting N * log N := by
  have hp : (N+1)^2 ≤ 2^N := by
    induction N, hN using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      nlinarith
  have hr : ((N : ℝ)+1)^2 ≤ 2^N := by exact_mod_cast hp
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  have h := (div_le_iff₀ (Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega)))).mp
    (Chebyshev.pi_ge N)
  linarith

theorem a_log_lower {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) * log 2 * log n ≤ 6 * log (a n) ^ 2 := by
  let N := a n
  have hn2 : 2 ≤ n := by omega
  have ha : 2 < N ∧ Nat.primeCounting N ≤ zeroCount n N := Nat.sInf_mem (a_nonempty hn2)
  have hz : 2 ≤ zeroCount n N := (show 2 ≤ Nat.primeCounting 3 by decide).trans
    ((Nat.monotone_primeCounting ha.1).trans ha.2)
  have hN : n ≤ N := by
    by_contra! h
    have ht := zeroCount_le_of_lt_pow_sharp hn2 (d := 1) (by simpa using h : N < n^1)
    have hu := Nat.mul_le_mul_right n (show 1 ≤ zeroCount n N - 1 by omega)
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hnr
  have hmono := Real.log_le_log (by linarith : (0:ℝ) < n) (show (n:ℝ) ≤ N by exact_mod_cast hN)
  have hlogN := hlog.trans_le hmono
  let k := Nat.log n N
  have hd := zeroCount_le_of_lt_pow_sharp hn2 (Nat.lt_pow_succ_log_self hn2 N)
  have hc : Nat.primeCounting N * n ≤ (k+2)*N := by
    calc
      _ ≤ ((zeroCount n N - 1) + 1)*n := Nat.mul_le_mul_right _ (by omega)
      _ = (zeroCount n N - 1)*n + n := by ring
      _ ≤ (k+1)*N + N := Nat.add_le_add hd hN
      _ = _ := by ring
  have hcr : (Nat.primeCounting N : ℝ) * n ≤ ((k:ℝ)+2)*N := by exact_mod_cast hc
  have hk : (n:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self n (show N ≠ 0 by omega)
  have hkl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hkl
  have hkl' : ((k:ℝ)+2)*log n ≤ 3*log N := by linarith
  change _ ≤ 6 * log N ^ 2
  apply le_of_mul_le_mul_left _ hNr
  calc
    _ = ((N:ℝ)*log 2) * (n * log n) := by ring
    _ ≤ (2 * Nat.primeCounting N * log N) * (n * log n) :=
      mul_le_mul_of_nonneg_right (growth_pi (hn.trans hN)) (by positivity)
    _ = ((Nat.primeCounting N:ℝ)*n) * (2*log N*log n) := by ring
    _ ≤ (((k:ℝ)+2)*N) * (2*log N*log n) := mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = (((k:ℝ)+2)*log n) * (2*N*log N) := by ring
    _ ≤ (3*log N) * (2*N*log N) := mul_le_mul_of_nonneg_right hkl' (by positivity)
    _ = _ := by ring

theorem eventually_pow_le_a (d : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ d ≤ a n := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hc : 0 < 6*(d:ℝ)^2+1 := by positivity
  have he := Real.isLittleO_log_id_atTop.bound (div_pos h2 hc)
  filter_upwards [eventually_ge_atTop 8, tendsto_natCast_atTop_atTop.eventually he] with n hn h
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hln := Real.log_pos hnr
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hln, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc] at h
  have ha : 2 < a n ∧ Nat.primeCounting (a n) ≤ zeroCount n (a n) :=
    Nat.sInf_mem (a_nonempty (show 2 ≤ n by omega))
  have har : (1:ℝ) < a n := by exact_mod_cast (show 1 < a n by omega)
  by_contra! hlt
  have hl := Real.log_lt_log (by linarith : (0:ℝ) < a n)
    (show (a n:ℝ) < (n:ℝ)^d by exact_mod_cast hlt)
  rw [Real.log_pow] at hl
  have hsq := pow_le_pow_left₀ (Real.log_pos har).le hl.le 2
  have hb := a_log_lower hn
  linarith [mul_le_mul_of_nonneg_right h hln.le, sq_pos_of_pos hln]

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Filter Real

theorem a_pow_threshold : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 2 ≤ d → d ≤ n →
    8*(n:ℝ) ≤ d*((d:ℝ)-1)*log n → a n < n^d := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hc.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 4] with n hk hn
  intro d hd hdn ht
  have hpow : n ≤ n^d := Nat.le_self_pow (by omega) n
  have hnr : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hnr
  have hp := hK (n^d) (hk.trans hpow)
  rw [Nat.floor_natCast, Nat.cast_pow, Real.log_pow] at hp
  have hπ := (le_div_iff₀ (by positivity : 0 < (d:ℝ)*log n)).mp hp
  have hz := zero_pow_lower (by omega : 2 ≤ n) hd hdn
  have hzr : ((d:ℝ)-1)*(n:ℝ)^d ≤ 2*n*(zeroCount n (n^d-1):ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ d by omega)]
    exact_mod_cast hz
  have h4 : log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hu : (Nat.primeCounting (n^d):ℝ) ≤ zeroCount n (n^d-1) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)*log n*(2*n))
    calc
      _ = ((Nat.primeCounting (n^d):ℝ)*(d*log n))*(2*n) := by ring
      _ ≤ ((log 4+1)*(n:ℝ)^d)*(2*n) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ ≤ (4*(n:ℝ)^d)*(2*n) := by gcongr
      _ = 8*(n:ℝ)*n^d := by ring
      _ ≤ (d*((d:ℝ)-1)*log n)*n^d := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (((d:ℝ)-1)*n^d)*(d*log n) := by ring
      _ ≤ (2*n*(zeroCount n (n^d-1):ℝ))*(d*log n) := mul_le_mul_of_nonneg_right hzr (by positivity)
      _ = _ := by ring
  have hnat : Nat.primeCounting (n^d) ≤ zeroCount n (n^d-1) := by exact_mod_cast hu
  have hmem : n^d-1 ∈ {N : ℕ | 2 < N ∧ Nat.primeCounting N ≤ zeroCount n N} :=
    ⟨by omega, (Nat.monotone_primeCounting (Nat.sub_le _ _)).trans hnat⟩
  exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hmem) (by omega)



theorem a_log_upper : ∀ᶠ n : ℕ in atTop,
    log (a n) ≤ 5 * Real.sqrt ((n:ℝ) * log n) := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [a_pow_threshold, eventually_ge_atTop 25,
    (Real.tendsto_log_atTop.comp hc).eventually (eventually_ge_atTop 1)] with n h hn hl
  change 1 ≤ log (n:ℝ) at hl
  have hlp : 0 < log (n:ℝ) := by linarith
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.sqrt ((n:ℝ) / log n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 * log n = (n:ℝ) := by
    unfold x
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hlp.ne']
  have hxn : x^2 ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x)]
  have hx1 : 1 ≤ x := by
    have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))
    by_contra! hlt
    have h1 : x^2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h1 hlp]
  let d := ⌈3*x⌉₊ + 1
  have hdlo : 3*x+1 ≤ (d:ℝ) := by
    unfold d
    push_cast
    linarith [Nat.le_ceil (3*x)]
  have hdhi : (d:ℝ) ≤ 5*x := by
    unfold d
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*x)]
  have hd : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith)
  have hdn : d ≤ n := by
    have h5 : 5*x ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hnr (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hdhi.trans h5
  have ht : 8*(n:ℝ) ≤ d*((d:ℝ)-1)*log n := by
    have hsq : 9*x^2 ≤ (d:ℝ)*(d-1:ℝ) := by
      nlinarith [mul_le_mul (show 3*x ≤ (d:ℝ) by linarith)
        (show 3*x ≤ (d:ℝ)-1 by linarith) (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsq hlp.le]
  have ha := h d hd hdn ht
  by_cases hzero : a n = 0
  · simp only [hzero, Nat.cast_zero, Real.log_zero]
    positivity
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < a n)
    (show (a n:ℝ) ≤ (n:ℝ)^d by exact_mod_cast ha.le)
  rw [Real.log_pow] at hlog
  have hs : x*log n = Real.sqrt ((n:ℝ)*log n) := by
    rw [← Real.sqrt_sq (show 0 ≤ x*log n by positivity), mul_pow,
      show x^2 * log n ^ 2 = (n:ℝ)*log n by rw [sq (log _), ← mul_assoc, he]]
  rw [← hs, ← mul_assoc]
  exact hlog.trans (mul_le_mul_of_nonneg_right hdhi hlp.le)

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Finset

theorem hasZero_shift {n d x : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hx : x < n^d) (hz : HasZero n x) (q : ℕ) : HasZero n (x + n^d*q) := by
  have hn' : 0 < n := by omega
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    rw [pow_succ'] at hx ⊢
    rw [mul_assoc]
    by_cases he : x + n*(n^d*q) = 0
    · exact Or.inl he
    right
    rw [Nat.digits_def' hn (Nat.pos_of_ne_zero he), Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hn', List.mem_cons]
    rcases hz with rfl | hz
    · left
      simp
    have hx0 : x ≠ 0 := by
      intro h
      simp [h] at hz
    rw [Nat.digits_def' hn (Nat.pos_of_ne_zero hx0), List.mem_cons] at hz
    rcases hz with h | h
    · exact Or.inl h
    have hpos : x/n ≠ 0 := by
      intro he'
      simp [he'] at h
    have hlt : x/n < n^d := (Nat.div_lt_iff_lt_mul hn').mpr (by rwa [mul_comm])
    have hd' : 1 ≤ d := by
      by_contra! hsmall
      rw [show d = 0 by omega, pow_zero] at hlt
      exact hpos (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
    right
    exact (ih hd' hlt (Or.inr h)).resolve_left (Nat.ne_of_gt
      (lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (Nat.le_add_right _ _)))

theorem zero_full_blocks {n d N : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    N/n^d * zeroCount n (n^d-1) ≤ zeroCount n N := by
  classical
  have hp : 0 < n^d := by positivity
  let A := range (N/n^d) ×ˢ ((range (n^d)).filter (HasZero n))
  have ha : A.card = N/n^d * zeroCount n (n^d-1) := by
    simp only [A, card_product, card_range, zeroCount, Nat.sub_add_cancel hp]
  have spec (p : ℕ × ℕ) (h : p ∈ A) :
      p.1 < N/n^d ∧ p.2 < n^d ∧ HasZero n p.2 := by
    simpa only [A, mem_product, mem_range, mem_filter] using h
  have hdiv (p : ℕ × ℕ) (h : p ∈ A) : (p.2 + n^d*p.1)/n^d = p.1 := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (spec p h).2.1, zero_add]
  rw [← ha, zeroCount]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + n^d*p.1)
  · intro p h
    obtain ⟨hq,hx,hz⟩ := spec p h
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hasZero_shift hn hd hx hz p.1⟩
    change p.2 + n^d*p.1 < N+1
    have hl := (Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul, mul_comm p.1] at hl
    omega
  · intro p hp' r hr he
    change p.2 + n^d*p.1 = r.2 + n^d*r.1 at he
    have h : p.1 = r.1 := by rw [← hdiv p hp', he, hdiv r hr]
    rw [h] at he
    exact Prod.ext h (Nat.add_right_cancel he)

theorem zero_tail_lower {n d N : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n)
    (hN : n^d ≤ N) : (d-1)*N ≤ 4*n*zeroCount n N := by
  have hp : 0 < n^d := by positivity
  have hq : 1 ≤ N/n^d := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hl : N ≤ 2*(N/n^d)*n^d := by
    have hlt := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N/n^d))
    exact hlt.le.trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ (d-1)*(2*(N/n^d)*n^d) := Nat.mul_le_mul_left _ hl
    _ = 2*(N/n^d)*((d-1)*n^d) := by ring
    _ ≤ 2*(N/n^d)*(2*n*zeroCount n (n^d-1)) :=
      Nat.mul_le_mul_left _ (zero_pow_lower hn hd hdn)
    _ = 4*n*(N/n^d*zeroCount n (n^d-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (zero_full_blocks hn (by omega : 1 ≤ d))

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Filter Real

variable (hTail : ∀ {n d N : ℕ}, 2 ≤ n → 2 ≤ d → d ≤ n → n^d ≤ N →
    (d-1)*N ≤ 4*n*zeroCount n N)
include hTail

theorem b_pow_threshold : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 2 ≤ d → d ≤ n →
    16*(n:ℝ) < d*((d:ℝ)-1)*log n → b n ≤ n^d := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hc.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 4] with n hk hn
  intro d hd hdn ht
  unfold b
  apply csSup_le'
  intro N hN
  change zeroCount n N ≤ Nat.primeCounting N at hN
  by_contra! hgt
  have hpow : n ≤ n^d := Nat.le_self_pow (by omega) n
  have hnr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hnr
  have hp := hK N (by omega)
  rw [Nat.floor_natCast] at hp
  have hπ := (le_div_iff₀ hlog).mp hp
  have hz := (hTail (by omega : 2 ≤ n) hd hdn hgt.le).trans (Nat.mul_le_mul_left _ hN)
  have hzr : ((d:ℝ)-1)*(N:ℝ) ≤ 4*n*(Nat.primeCounting N:ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ d by omega)]
    exact_mod_cast hz
  have h4 : log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hmono := Real.log_le_log (by positivity : 0 < (n:ℝ)^d)
    (show (n:ℝ)^d ≤ N by exact_mod_cast hgt.le)
  rw [Real.log_pow] at hmono
  have hdp : 0 ≤ (d:ℝ)-1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  apply (lt_irrefl (16*(n:ℝ)*N))
  calc
    _ < (d*((d:ℝ)-1)*log n)*N := mul_lt_mul_of_pos_right ht (by linarith)
    _ = (((d:ℝ)-1)*N)*(d*log n) := by ring
    _ ≤ (((d:ℝ)-1)*N)*log N := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ (4*n*(Nat.primeCounting N:ℝ))*log N := mul_le_mul_of_nonneg_right hzr hlog.le
    _ = (4*(n:ℝ))*((Nat.primeCounting N:ℝ)*log N) := by ring
    _ ≤ (4*(n:ℝ))*((log 4+1)*N) := mul_le_mul_of_nonneg_left hπ (by positivity)
    _ ≤ (4*(n:ℝ))*(4*N) := by gcongr
    _ = _ := by ring

theorem b_log_upper : ∀ᶠ n : ℕ in atTop,
    log (b n) ≤ 7 * Real.sqrt ((n:ℝ) * log n) := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [b_pow_threshold hTail, eventually_ge_atTop 49,
    (Real.tendsto_log_atTop.comp hc).eventually (eventually_ge_atTop 1)] with n h hn hl
  change 1 ≤ log (n:ℝ) at hl
  have hlp : 0 < log (n:ℝ) := by linarith
  have hnr : (49:ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.sqrt ((n:ℝ) / log n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 * log n = (n:ℝ) := by
    unfold x
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hlp.ne']
  have hxn : x^2 ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x)]
  have hx1 : 1 ≤ x := by
    have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))
    by_contra! hlt
    have h1 : x^2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h1 hlp]
  let d := ⌈5*x⌉₊ + 1
  have hdlo : 5*x+1 ≤ (d:ℝ) := by
    unfold d
    push_cast
    linarith [Nat.le_ceil (5*x)]
  have hdhi : (d:ℝ) ≤ 7*x := by
    unfold d
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5*x)]
  have hd : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith)
  have hdn : d ≤ n := by
    have h5 : 7*x ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hnr (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hdhi.trans h5
  have ht : 16*(n:ℝ) < d*((d:ℝ)-1)*log n := by
    have hsq : 25*x^2 ≤ (d:ℝ)*(d-1:ℝ) := by
      nlinarith [mul_le_mul (show 5*x ≤ (d:ℝ) by linarith)
        (show 5*x ≤ (d:ℝ)-1 by linarith) (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsq hlp.le]
  have ha := h d hd hdn ht
  by_cases hzero : b n = 0
  · simp only [hzero, Nat.cast_zero, Real.log_zero]
    positivity
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < b n)
    (show (b n:ℝ) ≤ (n:ℝ)^d by exact_mod_cast ha)
  rw [Real.log_pow] at hlog
  have hs : x*log n = Real.sqrt ((n:ℝ)*log n) := by
    rw [← Real.sqrt_sq (show 0 ≤ x*log n by positivity), mul_pow,
      show x^2 * log n ^ 2 = (n:ℝ)*log n by rw [sq (log _), ← mul_assoc, he]]
  rw [← hs, ← mul_assoc]
  exact hlog.trans (mul_le_mul_of_nonneg_right hdhi hlp.le)

omit hTail in
theorem b_log_upper_unconditional : ∀ᶠ n : ℕ in atTop,
    log (b n) ≤ 7 * Real.sqrt ((n:ℝ) * log n) :=
  b_log_upper zero_tail_lower

end Crossing28

namespace Phase28

theorem density_phase (l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun m : ℕ => l ≤ Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∧
        Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) < u)).card : ℝ) / n) Filter.atTop (nhds (u-l)) :=
  cubic_blocks_density _ _ (by linarith) (by linarith)
    (patch_window _ affine_window cubic_approx l u hl hlu hu)

theorem quarter_phase :
    let W := fun m : ℕ => Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∈ Set.Ico (1/2 : ℝ) (3/4)
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q:ℤ)+1) *
      |4 * (((Finset.Icc 2 n).filter W).card : ℤ) - n| < 4 * (n:ℤ) := by
  apply icc_quarter
  have h := density_phase (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3/4 : ℝ) - 1/2 = 1/4 by norm_num] at h
  exact h

end Phase28

namespace Crossing28
open OMA.S_oeis_a306521

theorem distinct_iff_pair {m : ℕ} (hm : 4 ≤ m) :
    a m ≠ b m ↔ ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i ≤ zeroCount m i ∧
      zeroCount m j ≤ Nat.primeCounting j := by
  have h₂ : 2 ≤ m := by omega
  obtain ⟨ha,he,hab⟩ := a_spec hm (Filter.eventually_atTop.1 (eventual_strict h₂))
  constructor
  · intro h
    exact ⟨a m,b m,by omega,lt_of_le_of_ne hab h,he.le,
      Nat.sSup_mem ⟨3,(three hm).le⟩ (b_bddAbove h₂)⟩
  · rintro ⟨i,j,hi,hij,hI,hJ⟩
    have hai : a m ≤ i := csInf_le (OrderBot.bddBelow _) ⟨hi,hI⟩
    have hjb : j ≤ b m := le_csSup (b_bddAbove h₂) hJ
    omega

end Crossing28

namespace Crossing28
open OMA.S_oeis_a306521 Filter Real

private theorem two_log_bound {x y : ℝ} (hx : 1 < x) (hy : 0 < y)
    (hlo : x * log 2 * log x ≤ 6 * y^2)
    (hhi : y ≤ 7 * Real.sqrt (x * log x)) :
    |log y - (log x + log (log x))/2| ≤ 3 := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  have h7 : log 7 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 7) (by norm_num : (7:ℝ) ≤ 2^3)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hr : Real.sqrt (x * log x) ≤ 7 * y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ x * log x by positivity)]
  have ha := Real.log_le_log (by positivity) hr
  have hb := Real.log_le_log hy hhi
  rw [Real.log_sqrt (by positivity), Real.log_mul hx'.ne' hl.ne',
    Real.log_mul (by norm_num) hy.ne'] at ha
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul hx'.ne' hl.ne'] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem two_log_bounds : ∀ᶠ n : ℕ in atTop,
    |log (log (a n)) - (log n + log (log n))/2| ≤ 3 ∧
    |log (log (b n)) - (log n + log (log n))/2| ≤ 3 := by
  filter_upwards [eventually_ge_atTop 8, a_log_upper, b_log_upper zero_tail_lower]
    with n hn hu hv
  have hs := a_spec (show 4 ≤ n by omega)
    (eventually_atTop.1 (eventual_strict (by omega)))
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha : (1:ℝ) < a n := by exact_mod_cast (show 1 < a n by omega)
  have hp := Real.log_pos ha
  have hm := Real.log_le_log (by linarith : (0:ℝ) < a n)
    (show (a n:ℝ) ≤ b n by exact_mod_cast hs.2.2)
  have hl := a_log_lower hn
  refine ⟨two_log_bound hx hp hl (hu.trans ?_), two_log_bound hx (hp.trans_le hm) (hl.trans ?_) hv⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hm 2) (by norm_num)

private theorem two_log_limit (v : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, |log (log (v n)) - (log n + log (log n))/2| ≤ 3) :
    Tendsto (fun n : ℕ => (log (log (v n)) - log n / 2) / log (log n)) atTop
      (nhds (1/2 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := tendsto_const_nhds (x := (3:ℝ)) |>.div_atTop ht
  have hc := tendsto_const_nhds (x := (1/2:ℝ)) (f := (atTop : Filter ℕ))
  have hlo := hc.sub he
  have hhi := hc.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [h, ht.eventually (eventually_gt_atTop 0)] with n hn hp
    change (1:ℝ)/2 - 3 / log (log n) ≤ _
    rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
    linarith [(abs_le.mp hn).1]
  · filter_upwards [h, ht.eventually (eventually_gt_atTop 0)] with n hn hp
    change _ ≤ (1:ℝ)/2 + 3 / log (log n)
    rw [add_div' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
    linarith [(abs_le.mp hn).2]

theorem a_second_order :
    Tendsto (fun n : ℕ => (log (log (a n)) - log n / 2) / log (log n)) atTop
      (nhds (1/2 : ℝ)) :=
  two_log_limit a (two_log_bounds.mono fun _ h => h.1)

theorem b_second_order :
    Tendsto (fun n : ℕ => (log (log (b n)) - log n / 2) / log (log n)) atTop
      (nhds (1/2 : ℝ)) :=
  two_log_limit b (two_log_bounds.mono fun _ h => h.2)

end Crossing28

namespace OMA.R_oeis_a306521_R1_H2_R2
open OMA.S_oeis_a306521
open scoped Classical

/-- In the phase window, a single strict crossing fails on a set of bases of density zero. -/
def H1 : Prop :=
  let W := fun m : ℕ => Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∈ Set.Ico (1/2 : ℝ) (3/4)
  let S := fun m : ℕ => ∃ t > 2, Nat.primeCounting t = zeroCount m t ∧
    (∀ i, 2 < i → i < t → zeroCount m i < Nat.primeCounting i) ∧
    (∀ j, t < j → Nat.primeCounting j < zeroCount m j)
  ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q:ℤ)+1) *
    (((Finset.Icc 4 n).filter (fun m => W m ∧ ¬ S m)).card : ℤ) < n

/-- Outside the phase window, two separated comparison witnesses fail to exist on
a set of bases of density zero. -/
def H2 : Prop :=
  let W := fun m : ℕ => Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∈ Set.Ico (1/2 : ℝ) (3/4)
  let P := fun m : ℕ => ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i ≤ zeroCount m i ∧
    zeroCount m j ≤ Nat.primeCounting j
  ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q:ℤ)+1) *
    (((Finset.Icc 4 n).filter (fun m => ¬ W m ∧ ¬ P m)).card : ℤ) < n

theorem main : H1 → H2 → OMA.R_oeis_a306521_R1.H2 := by
  intro h₁ h₂ k
  let W := fun m : ℕ => Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∈ Set.Ico (1/2 : ℝ) (3/4)
  let S := fun m : ℕ => ∃ t > 2, Nat.primeCounting t = zeroCount m t ∧
    (∀ i, 2 < i → i < t → zeroCount m i < Nat.primeCounting i) ∧
    (∀ j, t < j → Nat.primeCounting j < zeroCount m j)
  let P := fun m : ℕ => ∃ i j : ℕ, 2 < i ∧ i < j ∧ Nat.primeCounting i ≤ zeroCount m i ∧
    zeroCount m j ≤ Nat.primeCounting j
  have hS {m : ℕ} (hm : 4 ≤ m) : a m = b m ↔ S m :=
    Crossing28.crossing_iff hm (Filter.eventually_atTop.1 (Crossing28.eventual_strict (by omega)))
  have hP {m : ℕ} (hm : 4 ≤ m) : a m ≠ b m ↔ P m := Crossing28.distinct_iff_pair hm
  obtain ⟨A,hA⟩ := h₁ (4*k+3)
  obtain ⟨B,hB⟩ := h₂ (4*k+3)
  obtain ⟨C,hC⟩ := Phase28.quarter_phase (4*k+3)
  refine ⟨max (max A B) (max C (16*(k+1))), fun n hn => ?_⟩
  let D₁ := (Finset.Icc 4 n).filter (fun m => W m ∧ ¬ S m)
  let D₂ := (Finset.Icc 4 n).filter (fun m => ¬ W m ∧ ¬ P m)
  let G := (Finset.Icc 2 n).filter W
  let E := (Finset.Icc 2 n).filter (fun m => a m = b m)
  have low : G ⊆ E ∪ D₁ ∪ Finset.range 4 := by
    intro m hm
    obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hm
    have hi' := Finset.mem_Icc.mp hi
    by_cases h4 : 4 ≤ m
    · apply Finset.mem_union_left
      by_cases he : a m = b m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h4,hi'.2⟩,hw,fun hs => he ((hS h4).mpr hs)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have high : E ⊆ G ∪ D₂ ∪ Finset.range 4 := by
    intro m hm
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hm
    have hi' := Finset.mem_Icc.mp hi
    by_cases h4 : 4 ≤ m
    · apply Finset.mem_union_left
      by_cases hw : W m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h4,hi'.2⟩,hw,fun hp => ((hP h4).mpr hp) he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have cardBound (U V D : Finset ℕ) (hh : U ⊆ V ∪ D ∪ Finset.range 4) :
      U.card ≤ V.card + D.card + 4 := by
    have h := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h
    exact h.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hl : (G.card : ℤ) ≤ E.card + D₁.card + 4 := by exact_mod_cast cardBound _ _ _ low
  have hu : (E.card : ℤ) ≤ G.card + D₂.card + 4 := by exact_mod_cast cardBound _ _ _ high
  let K : ℤ := (k:ℤ)+1
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hnum : 16*K ≤ n := by dsimp [K]; exact_mod_cast (show 16*(k+1) ≤ n by omega)
  have h₁' := hA n (by omega)
  have h₂' := hB n (by omega)
  have hf := hC n (by omega)
  have mult : ((4*k+3:ℕ):ℤ)+1 = 4*K := by dsimp [K]; ring
  rw [mult] at h₁' h₂' hf
  change 4*K*(D₁.card:ℤ) < n at h₁'
  change 4*K*(D₂.card:ℤ) < n at h₂'
  change 4*K*|4*(G.card:ℤ)-n| < 4*n at hf
  have hdev : |4*(E.card:ℤ)-n| ≤ |4*(G.card:ℤ)-n| + 4*(D₁.card+D₂.card+4:ℤ) := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (4*(G.card:ℤ)-n), neg_abs_le (4*(G.card:ℤ)-n),
      Nat.cast_nonneg (α := ℤ) D₁.card, Nat.cast_nonneg (α := ℤ) D₂.card]
  simp only [one_mul]
  change K*|4*(E.card:ℤ)-n| < 4*n
  linarith only [mul_le_mul_of_nonneg_left hdev hk,hf,h₁',h₂',hnum]

end OMA.R_oeis_a306521_R1_H2_R2
