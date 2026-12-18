import OMAReductions.R_arxiv_2411_06953_R2
import Mathlib

-- Credit: @longvvy
/-!
# Opposite signs under the isolated-root and single-edit hypotheses

Adapted from @sobrien032's proof of arxiv-2411.06953.R1.H2, Apache-2.0,
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2411.06953.R1.H2.lean
Git blob 50056b043b4adb21d38a285c5d50a6ed01484f87.
The power series calculus, binary address packing, fibre construction and
most of the finite polynomial bounds below are from that proof.

For R2 we show directly that the two restrictions on witnesses force
the product of the root moduli to be at least one half. We use an
eighth-coefficient test for the exceptional prefix, order the roots by
modulus and use the single-edit hypothesis to force a constant tail.
The fibre construction supplies a witness violating that requirement.
-/

open Filter Topology Set
namespace Rosler

def Valid (a : ℕ → ℤ) : Prop := ∀ n, -1 ≤ a n ∧ a n ≤ 1

noncomputable def F (a : ℕ → ℤ) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)

def Joint (x y : ℝ) : Prop :=
  |x| < 1 ∧ |y| < 1 ∧ ∃ a, Valid a ∧ F a x = 0 ∧ F a y = 0

def Near (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, Joint q.1 q.2 ∧ q ≠ (x,y) ∧ dist q (x,y) < ε

def Cross (a : ℕ → ℤ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l r, |l - x| < ε ∧ |r - x| < ε ∧ F a l < 0 ∧ 0 < F a r

def change (a : ℕ → ℤ) (n : ℕ) (d : ℤ) : ℕ → ℤ :=
  fun i => if i = n then d else a i

variable {x y u v r ε : ℝ} {a : ℕ → ℤ} {n : ℕ} {d : ℤ}

lemma digit_abs (ha : Valid a) (i : ℕ) : |(a i : ℝ)| ≤ 1 := by
  obtain ⟨h,g⟩ := ha i
  exact abs_le.mpr ⟨by exact_mod_cast h, by exact_mod_cast g⟩

lemma bound_term (ha : Valid a) (i : ℕ) (hr : |x| ≤ r) :
    ‖(a i : ℝ) * x ^ (i+1)‖ ≤ r ^ i * r := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ]
  calc
    _ ≤ 1 * |x| ^ (i+1) := mul_le_mul_of_nonneg_right (digit_abs ha i) (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg x) hr (i+1)

lemma summableF (ha : Valid a) (hx : |x| < 1) :
    Summable fun i : ℕ => (a i : ℝ) * x ^ (i + 1) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|)
    fun i => bound_term ha i le_rfl

lemma change_valid (ha : Valid a) (n : ℕ) (hd : -1 ≤ d ∧ d ≤ 1) :
    Valid (change a n d) := by
  intro i
  by_cases h : i = n
  · simpa [change,h] using hd
  · simpa [change,h] using ha i

lemma F_change (ha : Valid a) (hx : |x| < 1) (n : ℕ) (hd : -1 ≤ d ∧ d ≤ 1) :
    F (change a n d) x = F a x + ((d:ℝ) - (a n:ℝ)) * x ^ (n+1) := by
  have h := (summableF (change_valid ha n hd) hx).tsum_sub (summableF ha hx)
  rw [tsum_eq_single n] at h
  · rw [show change a n d n = d by simp [change]] at h
    unfold F
    linarith
  · intro i hi
    simp [change,hi]

lemma inside (hu : |u-x| < min ε (1-|x|)) : |u| < 1 ∧ |u-x| < ε := by
  obtain ⟨h,g⟩ := lt_min_iff.mp hu
  have hb := abs_add_le (u-x) x
  rw [sub_add_cancel] at hb
  exact ⟨by linarith,h⟩

end Rosler
namespace Rosler

def Bd (f : ℕ → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |f n| ≤ M

noncomputable def ev (f : ℕ → ℝ) (x : ℝ) := ∑' n, f n * x ^ n

noncomputable def shift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

noncomputable def lin (a b : ℝ) (f : ℕ → ℝ) (n : ℕ) := a * f n + b * shift f n

noncomputable def divRoot (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  ev (fun k => f (k+(n+1))) x

noncomputable def coeff (a : ℕ → ℤ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (a n : ℝ)

variable {f g : ℕ → ℝ} {x y t : ℝ} {a : ℕ → ℤ}

lemma Bd.sum (hf : Bd f) (hx : |x| < 1) : Summable (fun n => f n * x ^ n) := by
  obtain ⟨M,_,hb⟩ := hf
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) hx).mul_left M)
  intro n
  simp only [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

lemma Bd.cont (hf : Bd f) (hx : |x| < 1) : ContinuousAt (ev f) x := by
  obtain ⟨M,_,hb⟩ := hf
  obtain ⟨r,hr,hr1⟩ := exists_between hx
  have hr0 := (abs_nonneg x).trans hr.le
  have hc : ContinuousOn (ev f) {z : ℝ | |z| < r} := by
    unfold ev
    refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow _)).continuousOn)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left M) ?_
    intro n z hz
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (abs_nonneg z) (le_of_lt hz) n)
      (by positivity) ((abs_nonneg _).trans (hb n))
  exact hc.continuousAt ((isOpen_lt continuous_abs continuous_const).mem_nhds hr)

lemma Bd.sh (hf : Bd f) : Bd (shift f) := by
  obtain ⟨M,h,hb⟩ := hf
  refine ⟨M,h,?_⟩
  rintro (_|n)
  · simpa [shift] using h
  · exact hb n

lemma Bd.lin (hf : Bd f) (a b : ℝ) : Bd (Rosler.lin a b f) := by
  obtain ⟨N,hN,hn⟩ := hf.sh
  obtain ⟨M,hM,hm⟩ := hf
  refine ⟨|a| * M + |b| * N,by positivity,fun i => ?_⟩
  unfold Rosler.lin
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hn i) (abs_nonneg _))

lemma Bd.offset (hf : Bd f) (n : ℕ) : Bd (fun k => f (k+n)) := by
  obtain ⟨M,h,hb⟩ := hf
  exact ⟨M,h,fun i => hb (i+n)⟩

lemma Bd.divRoot (hf : Bd f) (hx : |x| < 1) : Bd (Rosler.divRoot f x) := by
  obtain ⟨M,h,hb⟩ := hf
  have hg := (summable_geometric_of_lt_one (abs_nonneg _) hx).mul_left M
  refine ⟨∑' n : ℕ, M * |x| ^ n,tsum_nonneg (fun _ => by positivity), fun n => ?_⟩
  have he : ∀ k : ℕ, ‖f (k+(n+1)) * x ^ k‖ ≤ M * |x| ^ k := by
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) he hg
  unfold Rosler.divRoot ev
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he hg)

lemma ev_rec (hf : Bd f) (hx : |x| < 1) :
    ev f x = f 0 + x * ev (fun k => f (k+1)) x := by
  unfold ev
  rw [(hf.sum hx).tsum_eq_zero_add, pow_zero,mul_one,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

lemma recover (hf : Bd f) (hx : |x| < 1) (h0 : ev f x = 0) :
    f = lin (-x) 1 (divRoot f x) := by
  funext i
  cases i with
  | zero =>
    have h := ev_rec hf hx
    rw [h0] at h
    change f 0 = -x * ev (fun k => f (k+1)) x + 1 * 0
    linarith
  | succ n =>
    have h := ev_rec (hf.offset (n+1)) hx
    simp only [Nat.zero_add, Nat.add_assoc, Nat.add_left_comm 1] at h
    change f (n+1) = -x * ev (fun k => f (k+(n+1+1))) x +
      1 * ev (fun k => f (k+(n+1))) x
    simp only [Nat.add_assoc]
    linarith

lemma ev_shift (hf : Bd f) (ht : |t| < 1) : ev (shift f) t = t * ev f t := by
  rw [ev_rec hf.sh ht]
  simp only [shift,zero_add]

lemma ev_lin (hf : Bd f) (a b : ℝ) (ht : |t| < 1) :
    ev (lin a b f) t = (a + b*t) * ev f t := by
  have h := ((hf.sum ht).mul_left a).tsum_add ((hf.sh.sum ht).mul_left b)
  rw [tsum_mul_left,tsum_mul_left] at h
  calc
    _ = a * ev f t + b * ev (shift f) t := by
      unfold ev
      rw [← h]
      apply tsum_congr
      intro n
      unfold lin
      ring
    _ = _ := by rw [ev_shift hf ht]; ring

lemma ev_div (hf : Bd f) (hx : |x| < 1) (h0 : ev f x = 0) (ht : |t| < 1) :
    ev f t = (t-x) * ev (divRoot f x) t := by
  conv_lhs => rw [recover hf hx h0]
  rw [ev_lin (hf.divRoot hx) _ _ ht]
  ring

lemma coeff_abs (ha : Valid a) (n : ℕ) : |coeff a n| ≤ 1 := by
  cases n with
  | zero => simp [coeff]
  | succ n => exact digit_abs ha n

lemma coeff_bd (ha : Valid a) : Bd (coeff a) := ⟨1,by norm_num,coeff_abs ha⟩

lemma ev_coeff (ha : Valid a) (hx : |x| < 1) : ev (coeff a) x = F a x := by
  unfold ev F
  rw [((coeff_bd ha).sum hx).tsum_eq_zero_add]
  simp only [coeff,pow_zero,mul_one]

end Rosler
namespace Rosler

variable {f : ℕ → ℝ} {x y t : ℝ} {a : ℕ → ℤ}

lemma touch_zero {u w : ℝ → ℝ} (hx : |x| < 1) (hc : ¬ Cross a x)
    (hu : ContinuousAt u x) (hw : ContinuousAt w x) (hn : w x ≠ 0)
    (h : ∀ t, |t| < 1 → F a t * w t = (t-x) * u t) : u x = 0 := by
  by_contra he
  apply hc
  intro ε hε
  have hz := mul_ne_zero he hn
  have hc' : ContinuousAt (fun t => u t * w t) x := hu.mul hw
  have hd : ∀ᶠ t in 𝓝 x, 0 < (u t * w t) * (u x * w x) :=
    continuousAt_const.eventually_lt (hc'.mul continuousAt_const) (mul_self_pos.mpr hz)
  obtain ⟨δ,hδ,hq⟩ := Metric.eventually_nhds_iff.mp hd
  obtain ⟨b,hb,hd⟩ := exists_between (lt_min hδ (lt_min hε (sub_pos.mpr hx)))
  obtain ⟨hbδ,hbε⟩ := lt_min_iff.mp hd
  have hl : |x-b-x| = b := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hb]
  have hr : |x+b-x| = b := by rw [add_sub_cancel_left,abs_of_pos hb]
  obtain ⟨hl1,hl2⟩ := inside (hl.trans_lt hbε)
  obtain ⟨hr1,hr2⟩ := inside (hr.trans_lt hbε)
  have h1 := hq (y := x-b) (by rw [Real.dist_eq,hl]; exact hbδ)
  have h2 := hq (y := x+b) (by rw [Real.dist_eq,hr]; exact hbδ)
  have hmul : ∀ t, |t| < 1 →
      F a t * (w t)^2 = (t-x) * (u t * w t) := by
    intro t ht
    rw [sq,← mul_assoc,h t ht,mul_assoc]
  rcases lt_or_gt_of_ne hz with hg|hg
  · refine ⟨x+b,x-b,hr2,hl2,?_,?_⟩
    · apply neg_of_mul_neg_left _ (sq_nonneg (w (x+b)))
      rw [hmul _ hr1]
      exact mul_neg_of_pos_of_neg (by linarith) (neg_of_mul_pos_left h2 hg.le)
    · apply pos_of_mul_pos_left _ (sq_nonneg (w (x-b)))
      rw [hmul _ hl1]
      exact mul_pos_of_neg_of_neg (by linarith) (neg_of_mul_pos_left h1 hg.le)
  · refine ⟨x-b,x+b,hl2,hr2,?_,?_⟩
    · apply neg_of_mul_neg_left _ (sq_nonneg (w (x-b)))
      rw [hmul _ hl1]
      exact mul_neg_of_neg_of_pos (by linarith) (pos_of_mul_pos_left h1 hg.le)
    · apply pos_of_mul_pos_left _ (sq_nonneg (w (x+b)))
      rw [hmul _ hr1]
      exact mul_pos (by linarith) (pos_of_mul_pos_left h2 hg.le)

end Rosler
namespace Rosler

abbrev Bits := ℕ → Bool

noncomputable def addr (a : Bits) (x : ℝ) : ℝ := ev (fun k => ((a k).toNat : ℝ)) x

def diff (a b : Bits) (i : ℕ) : ℤ := ((a i).toNat : ℤ) - ((b i).toNat : ℤ)

lemma valid_diff (a b : Bits) : Valid (diff a b) := by
  intro i
  unfold diff
  cases a i <;> cases b i <;> decide

variable {x y δ : ℝ} {a b : Bits} {n : ℕ}

lemma bit_bound (b : Bool) : |(b.toNat : ℝ)| ≤ 1 := by cases b <;> norm_num

lemma addr_bd (a : Bits) : Bd (fun k => ((a k).toNat : ℝ)) :=
  ⟨1,by norm_num,fun k => bit_bound _⟩

lemma norm_bit (a : Bits) (x : ℝ) (i : ℕ) : ‖((a i).toNat : ℝ) * x^i‖ ≤ |x|^i := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_left (by positivity) (bit_bound _)

lemma addr_cont (hx : |x| < 1) : Continuous fun a : Bits => addr a x := by
  unfold addr ev
  refine continuous_tsum (fun i => ?_) (summable_geometric_of_lt_one (abs_nonneg x) hx)
    (fun n a => norm_bit a x n)
  exact ((continuous_of_discreteTopology (f := fun b : Bool => (b.toNat : ℝ))).comp
    (continuous_apply i)).mul continuous_const

lemma addr_bound (a : Bits) (hx : |x| < 1) : |addr a x| ≤ (1-|x|)⁻¹ := by
  have hs := summable_geometric_of_lt_one (abs_nonneg x) hx
  have h := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (norm_bit a x) hs
  unfold addr ev
  rw [← Real.norm_eq_abs,← tsum_geometric_of_lt_one (abs_nonneg x) hx]
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (norm_bit a x) hs)

lemma addr_rec (a : Bits) (hx : |x| < 1) :
    addr a x = ((a 0).toNat : ℝ) + x * addr (fun k => a (k+1)) x :=
  ev_rec (addr_bd a) hx

lemma addr_diff (a b : Bits) (hx : |x| < 1) :
    F (diff a b) x = 1 + x * (addr a x - addr b x) := by
  unfold F addr ev
  rw [← ((addr_bd a).sum hx).tsum_sub ((addr_bd b).sum hx),← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  unfold diff
  push_cast
  rw [pow_succ]
  ring

lemma gap (hx : |x| < 1) (hy : |y| < 1) (h : ¬ Joint x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y| := by
  let cost := fun p : Bits × Bits => max |1 + x * (addr p.1 x - addr p.2 x)|
    |1 + y * (addr p.1 y - addr p.2 y)|
  have hc : Continuous cost := by
    have h1 := addr_cont hx
    have h2 := addr_cont hy
    exact (continuous_const.add (continuous_const.mul
      ((h1.comp continuous_fst).sub (h1.comp continuous_snd)))).abs.max
        (continuous_const.add (continuous_const.mul
          ((h2.comp continuous_fst).sub (h2.comp continuous_snd)))).abs
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hδ : 0 < cost p := by
    by_contra! hn
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    apply h
    refine ⟨hx,hy,diff p.1 p.2,valid_diff _ _,?_,?_⟩
    · rw [addr_diff _ _ hx]
      exact abs_nonpos_iff.mp h1
    · rw [addr_diff _ _ hy]
      exact abs_nonpos_iff.mp h2
  refine ⟨cost p,hδ,?_⟩
  have hor : ∀ a b : Bits, a 0 = true → b 0 = false →
      cost p ≤ |addr a x - addr b x| ∨ cost p ≤ |addr a y - addr b y| := by
    intro a b ha hb
    have hl : cost p ≤ cost (fun k => a (k+1),fun k => b (k+1)) :=
      hm (mem_univ _)
    rw [addr_rec a hx,addr_rec b hx,addr_rec a hy,addr_rec b hy,ha,hb]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one,Nat.cast_zero,zero_add]
    rw [← le_max_iff]
    simp only [cost,mul_sub,add_sub_assoc] at hl ⊢
    exact hl
  intro a b hn
  cases ha : a 0 <;> cases hb : b 0
  · exact False.elim (hn (ha.trans hb.symm))
  · rw [abs_sub_comm (addr a x),abs_sub_comm (addr a y)]
    exact hor b a hb ha
  · exact hor a b ha hb
  · exact False.elim (hn (ha.trans hb.symm))

lemma prefix_gap (hx : |x| < 1) (hy : |y| < 1) (hδ : 0 < δ)
    (hg : ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y|)
    (n : ℕ) (a b : Bits) (hne : ∃ i < n, a i ≠ b i) :
    δ * |x|^n ≤ |addr a x - addr b x| ∨ δ * |y|^n ≤ |addr a y - addr b y| := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨i,hi,_⟩ := hne
    omega
  | succ n ih =>
    by_cases h : a 0 = b 0
    · have hn : ∃ i < n, a (i+1) ≠ b (i+1) := by
        obtain ⟨_|i,hi,hne⟩ := hne
        · contradiction
        exact ⟨i,by omega,hne⟩
      have he : ∀ t : ℝ, |t| < 1 →
          |addr a t - addr b t| =
          |addr (fun k => a (k+1)) t - addr (fun k => b (k+1)) t| * |t| := by
        intro t ht
        rw [addr_rec a ht,addr_rec b ht,h,add_sub_add_left_eq_sub,← mul_sub,abs_mul,mul_comm]
      rw [he x hx,he y hy,pow_succ,pow_succ,← mul_assoc,← mul_assoc]
      exact (ih (fun k => a (k+1)) (fun k => b (k+1)) hn).imp
        (fun hl => mul_le_mul_of_nonneg_right hl (abs_nonneg x))
        (fun hr => mul_le_mul_of_nonneg_right hr (abs_nonneg y))
    · exact (hg a b h).imp
        (fun hl => (mul_le_of_le_one_right hδ.le (pow_le_one₀ (abs_nonneg _) hx.le)).trans hl)
        (fun hr => (mul_le_of_le_one_right hδ.le (pow_le_one₀ (abs_nonneg _) hy.le)).trans hr)

end Rosler
namespace Rosler

noncomputable def width (x δ : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * (1-|x|)⁻¹) / (δ * |x|^n)⌋₊ + 1

noncomputable def bin {x δ : ℝ} (hx : |x| < 1) (hδ : 0 < δ)
    (n : ℕ) (a : Bits) : Fin (width x δ n) :=
  ⟨⌊(addr a x + (1-|x|)⁻¹) / (δ * |x|^n)⌋₊, by
    unfold width
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (addr_bound a hx)).2]⟩

variable {x y δ : ℝ} {n : ℕ} {a b : Bits}

lemma bin_dist (hx : |x| < 1) (hx' : x ≠ 0) (hδ : 0 < δ)
    (he : bin hx hδ n a = bin hx hδ n b) :
    |addr a x - addr b x| < δ * |x|^n := by
  have h : ∀ u v : Bits, bin hx hδ n u = bin hx hδ n v →
      addr u x - addr v x < δ * |x|^n := by
    intro u v huv
    let M := (1-|x|)⁻¹
    let S := δ * |x|^n
    have hS : 0 < S := by unfold S; positivity
    have ht : ⌊(addr u x + M)/S⌋₊ = ⌊(addr v x + M)/S⌋₊ := congrArg Fin.val huv
    have hm : 0 ≤ (addr v x + M)/S :=
      div_nonneg (by unfold M; linarith [(abs_le.mp (addr_bound v hx)).1]) hS.le
    have hi := Nat.lt_floor_add_one ((addr u x + M)/S)
    rw [ht] at hi
    have hh : (addr u x + M)/S - (addr v x + M)/S < 1 := by
      linarith [Nat.floor_le hm]
    rw [← sub_div, div_lt_iff₀ hS] at hh
    change addr u x - addr v x < S
    linarith
  exact abs_sub_lt_iff.mpr ⟨h a b he,h b a he.symm⟩

lemma width_bound (hx : |x| < 1) (hx' : x ≠ 0) (hδ : 0 < δ) (n : ℕ) :
    (width x δ n : ℝ) * |x|^n ≤ 2 * (1-|x|)⁻¹ / δ + 1 := by
  have hp : 0 < 1-|x| := sub_pos.mpr hx
  have hpow : 0 < |x|^n := by positivity
  have h0 : 0 ≤ 2 * (1-|x|)⁻¹ / (δ * |x|^n) := by positivity
  have h := Nat.floor_le h0
  rw [div_mul_eq_div_div] at h
  have ht := (le_div_iff₀ hpow).mp h
  unfold width
  push_cast
  rw [add_mul,one_mul,div_mul_eq_div_div]
  exact add_le_add ht (pow_le_one₀ (abs_nonneg x) hx.le)

def pad (v : Fin n → Bool) : Bits :=
  fun i => if h : i < n then v ⟨i,h⟩ else false

lemma too_many (hx : |x| < 1) (hy : |y| < 1) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (hδ : 0 < δ) (hg : ∀ a b : Bits, a 0 ≠ b 0 →
      δ ≤ |addr a x - addr b x| ∨ δ ≤ |addr a y - addr b y|) (n : ℕ) :
    (2 : ℝ)^n ≤ (width x δ n : ℝ) * (width y δ n : ℝ) := by
  let m : (Fin n → Bool) → Fin (width x δ n) × Fin (width y δ n) :=
    fun v => (bin hx hδ n (pad v), bin hy hδ n (pad v))
  have hi : Function.Injective m := by
    intro v w he
    funext i
    by_contra hne
    have hn : ∃ j < n, pad v j ≠ pad w j :=
      ⟨i.val,i.isLt,by simpa [pad,i.isLt] using hne⟩
    rcases prefix_gap hx hy hδ hg n _ _ hn with h|h
    · exact (not_lt.mpr h) (bin_dist hx hx' hδ (congrArg Prod.fst he))
    · exact (not_lt.mpr h) (bin_dist hy hy' hδ (congrArg Prod.snd he))
  have h := Fintype.card_le_of_injective m hi
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact_mod_cast h

lemma area_joint (hx : |x| < 1) (hy : |y| < 1) (hp : 1/2 < |x*y|) :
    Joint x y := by
  by_contra hn
  obtain ⟨δ,hδ,hg⟩ := gap hx hy hn
  have hx' : x ≠ 0 := by rintro rfl; norm_num at hp
  have hy' : y ≠ 0 := by rintro rfl; norm_num at hp
  have h1 : 1 < 2 * |x*y| := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((2 * (1-|x|)⁻¹ / δ + 1) * (2 * (1-|y|)⁻¹ / δ + 1)) h1
  have hb := width_bound hx hx' hδ n
  have hd := width_bound hy hy' hδ n
  apply (not_le.mpr hn)
  calc
    _ = (2 : ℝ)^n * (|x|^n * |y|^n) := by rw [mul_pow,abs_mul,mul_pow]
    _ ≤ (width x δ n : ℝ) * (width y δ n : ℝ) * (|x|^n * |y|^n) :=
      mul_le_mul_of_nonneg_right (too_many hx hy hx' hy' hδ hg n) (by positivity)
    _ = ((width x δ n : ℝ) * |x|^n) * ((width y δ n : ℝ) * |y|^n) := by ring
    _ ≤ _ := mul_le_mul hb hd (by positivity) (le_trans (by positivity) hb)

end Rosler
namespace Rosler

variable {x y ε : ℝ} {a : ℕ → ℤ}

lemma root_half (ha : Valid a) (hx : |x| < 1) (hax : F a x = 0) : 1/2 ≤ |x| := by
  have h := norm_tsum_le_tsum_norm (summableF ha hx).norm
  have ht := h.trans (((summableF ha hx).norm).tsum_le_tsum (fun n => bound_term ha n le_rfl)
    ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|))
  unfold F at hax
  rw [Real.norm_eq_abs,show (∑' n, (a n:ℝ)*x^(n+1)) = -1 by linarith,
    abs_neg,abs_one,tsum_mul_right,tsum_geometric_of_lt_one (abs_nonneg x) hx,
    inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr hx)] at ht
  linarith

lemma increase_abs (hx : |x| < 1) (he : 0 < ε) :
    ∃ z : ℝ, |x| < |z| ∧ |z| < 1 ∧ |z-x| < ε := by
  obtain ⟨t,ht,hb⟩ := exists_between (lt_min he (sub_pos.mpr hx))
  rcases le_total 0 x with h|h
  · have hi : |x+t-x| < min ε (1-|x|) := by
      simpa only [add_sub_cancel_left,abs_of_pos ht] using hb
    exact ⟨x+t,by rw [abs_of_nonneg h, abs_of_pos (by linarith : 0 < x+t)]; linarith,
      inside hi⟩
  · have hi : |x-t-x| < min ε (1-|x|) := by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht]
      exact hb
    exact ⟨x-t,by rw [abs_of_nonpos h,abs_of_neg (by linarith : x-t < 0)]; linarith,
      inside hi⟩

lemma area_near (hx : |x| < 1) (hy : |y| < 1) (hp : 1/2 ≤ |x*y|) : Near x y := by
  have hy' : y ≠ 0 := by rintro rfl; norm_num at hp
  intro ε he
  obtain ⟨z,hz,hz1,hz2⟩ := increase_abs hx he
  have hp' : 1/2 < |z*y| := by
    rw [abs_mul] at hp ⊢
    exact hp.trans_lt (mul_lt_mul_of_pos_right hz (abs_pos.mpr hy'))
  refine ⟨(z,y),area_joint hz1 hy hp',fun h => hz.ne (congrArg abs (congrArg Prod.fst h)).symm,?_⟩
  simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff,sub_self,abs_zero] using And.intro hz2 he

end Rosler
namespace Rosler

def flip (a : ℕ → ℤ) (i : ℕ) := (-1:ℤ)^(i+1) * a i

variable {a b : ℕ → ℤ} {x y u v ε : ℝ}

lemma flip_valid (ha : Valid a) : Valid (flip a) := by
  intro i
  rw [← abs_le]
  unfold flip
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_le.mpr (ha i)

lemma flip_flip (a : ℕ → ℤ) : flip (flip a) = a := by
  funext i
  unfold flip
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

lemma F_flip (a : ℕ → ℤ) (x : ℝ) : F (flip a) x = F a (-x) := by
  unfold F
  congr 1
  apply tsum_congr
  intro n
  unfold flip
  push_cast
  rw [show -x = (-1:ℝ)*x by ring,mul_pow]
  ring

lemma Cross.neg (h : Cross a x) : Cross (flip a) (-x) := by
  intro ε he
  obtain ⟨u,v,hu,hv,h1,h2⟩ := h ε he
  refine ⟨-u,-v,?_,?_,by rwa [F_flip,neg_neg],by rwa [F_flip,neg_neg]⟩
  · rwa [neg_sub_neg,abs_sub_comm]
  · rwa [neg_sub_neg,abs_sub_comm]

end Rosler

namespace Rosler
namespace Fiber

abbrev Dig := ℕ → ℤ

def tail (c : Dig) : Dig := fun i => c (i+1)
def cut (c : Dig) (n : ℕ) : Dig := fun i => c (i+n)
def first (d : ℤ) (c : Dig) : Dig
  | 0 => d
  | i+1 => c i

noncomputable def val (c : Dig) : ℝ → ℝ := ev (fun i => (c i : ℝ))

noncomputable def slope (c : Dig) (t : ℝ) : ℝ :=
  ev (fun i => val (cut c (i+1)) t) t

def Reach (s t x y : ℝ) : Prop := ∃ c, Valid c ∧ val c (-s) = x ∧ val c t = y

def Above (s t x y : ℝ) : Prop := ∃ z, Reach s t x z ∧ y < z

def Band (s t x y : ℝ) : Prop := Above s t x y ∧ Above s t (-x) (-y)

variable {c a : Dig} {s t x y z : ℝ} {d : ℤ}

lemma tail_ok (h : Valid c) : Valid (tail c) := fun i => h (i+1)

lemma cut_ok (h : Valid c) (n : ℕ) : Valid (cut c n) := fun i => h (i+n)

lemma cut_succ (c : Dig) (n : ℕ) : cut c (n+1) = tail (cut c n) := by
  funext i
  simp [cut,tail,Nat.add_comm,Nat.add_left_comm]

lemma cut_tail (c : Dig) (n : ℕ) : cut (tail c) n = cut c (n+1) := by
  funext i
  simp [cut,tail,Nat.add_assoc]

lemma neg_ok (h : Valid c) : Valid (-c) := by
  intro i
  rw [Pi.neg_apply]
  obtain ⟨h1,h2⟩ := h i
  omega

lemma first_ok (hd : -1 ≤ d ∧ d ≤ 1) (h : Valid c) : Valid (first d c) := by
  rintro (_|i)
  · exact hd
  · exact h i

lemma digits_bd (h : Valid c) : Bd (fun i => (c i : ℝ)) :=
  ⟨1,by norm_num,digit_abs h⟩

lemma val_rec (hc : Valid c) (ht : |t| < 1) :
    val c t = (c 0 : ℝ) + t * val (tail c) t := ev_rec (digits_bd hc) ht

lemma val_first (hc : Valid c) (hd : -1 ≤ d ∧ d ≤ 1) (ht : |t| < 1) :
    val (first d c) t = (d : ℝ) + t * val c t := val_rec (first_ok hd hc) ht

lemma val_neg (c : Dig) (t : ℝ) : val (-c) t = -val c t := by
  simp [val,ev,neg_mul,tsum_neg]

lemma F_val (hc : Valid c) (ht : |t| < 1) :
    F c t = 1 + t * val c t := by
  rw [← ev_coeff hc ht,ev_rec (coeff_bd hc) ht]
  rfl

lemma val_bound (hc : Valid c) (ht : |t| < 1) :
    |val c t| ≤ (1-|t|)⁻¹ := by
  have he : ∀ i, ‖(c i : ℝ)*t^i‖ ≤ |t|^i := by
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_of_le_one_left (by positivity) (digit_abs hc i)
  have hs := summable_geometric_of_lt_one (abs_nonneg t) ht
  have h := ((digits_bd hc).sum ht).norm
  rw [← Real.norm_eq_abs,← tsum_geometric_of_lt_one (abs_nonneg t) ht]
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum he hs)

lemma states_bd (hc : Valid c) (ht : |t| < 1) :
    Bd (fun i => val (cut c i) t) :=
  ⟨(1-|t|)⁻¹,inv_nonneg.mpr (sub_nonneg.mpr ht.le),fun i => val_bound (cut_ok hc i) ht⟩

lemma slope_rec (hc : Valid c) (ht : |t| < 1) :
    slope c t = val (tail c) t + t * slope (tail c) t := by
  have h := ev_rec ((states_bd hc ht).offset 1) ht
  unfold slope
  simp only [cut_tail]
  exact h

lemma slope_neg (c : Dig) (t : ℝ) : slope (-c) t = -slope c t := by
  have he : ∀ n, cut (-c) n = -cut c n := fun n => rfl
  simp [slope,he,val_neg,ev,neg_mul,tsum_neg]

lemma slope_bound (hc : Valid c) (ht : |t| < 1) :
    |slope c t| ≤ ((1-|t|)⁻¹)^2 := by
  have he : ∀ i, ‖val (cut c (i+1)) t * t^i‖ ≤ (1-|t|)⁻¹ * |t|^i := by
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (val_bound (cut_ok hc _) ht) (by positivity)
  have hs := (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left (1-|t|)⁻¹
  have h := (((states_bd hc ht).offset 1).sum ht).norm
  rw [← Real.norm_eq_abs,sq]
  have hh := (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum he hs)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (abs_nonneg t) ht] at hh
  exact hh

lemma touch_slope (hc : Valid c) (ht : |t| < 1) (hz : F c t = 0) (hn : ¬ Cross c t) :
    val c t + t * slope c t = 0 := by
  have hf := coeff_bd hc
  have hf0 := (ev_coeff hc ht).trans hz
  have h : ev (divRoot (coeff c) t) t = 0 := by
    apply touch_zero (w := fun _ => 1) ht hn ((hf.divRoot ht).cont ht)
      continuousAt_const one_ne_zero
    intro u hu
    rw [mul_one,← ev_coeff hc hu]
    exact ev_div hf ht hf0 hu
  have he : divRoot (coeff c) t = (fun i => val (cut c i) t) := by
    funext i
    rfl
  rw [he,ev_rec (states_bd hc ht) ht] at h
  exact h

lemma Reach.neg (h : Reach s t x y) : Reach s t (-x) (-y) := by
  obtain ⟨c,hc,hx,hy⟩ := h
  exact ⟨-c,neg_ok hc,by rw [val_neg,hx],by rw [val_neg,hy]⟩

lemma Reach.prepend (h : Reach s t x y) (hs : |s| < 1) (ht : |t| < 1)
    (hd : -1 ≤ d ∧ d ≤ 1) : Reach s t ((d : ℝ) - s*x) ((d : ℝ) + t*y) := by
  obtain ⟨c,hc,hx,hy⟩ := h
  exact ⟨first d c,first_ok hd hc,by rw [val_first hc hd (by rwa [abs_neg]),hx]; ring,
    by rw [val_first hc hd ht,hy]⟩

lemma Above.mono (h : Above s t x y) (hl : z ≤ y) : Above s t x z := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨w,hw,hl.trans_lt h⟩

lemma Band.neg (h : Band s t x y) : Band s t (-x) (-y) :=
  ⟨h.2,by rw [neg_neg,neg_neg]; exact h.1⟩

end Fiber
end Rosler

namespace Rosler.Fiber

variable {a c : Dig} {s t x y u v m p : ℝ}

lemma discount {w : ℕ → ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hr : ∀ n, w n ≤ t * w (n+1)) (hb : ∃ B, ∀ n, w n ≤ B) : w 0 ≤ 0 := by
  obtain ⟨B,hB⟩ := hb
  have he : ∀ n, w 0 ≤ t^n * w n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hr n) (pow_nonneg ht n))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht1).mul_const B
  rw [zero_mul] at h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall fun n =>
    (he n).trans (mul_le_mul_of_nonneg_left (hB n) (pow_nonneg ht n)))

lemma shadows {u v : ℕ → ℝ} (ht : |t| < 1) (hu : Bd u) (hv : Bd v)
    (h : ∀ n, u n - v n = t * (u (n+1) - v (n+1))) : u 0 = v 0 := by
  obtain ⟨B,_,hb⟩ := hu
  obtain ⟨C,_,hc⟩ := hv
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine discount (w := fun n => |u n - v n|) (abs_nonneg _) ht (fun n => ?_)
    ⟨B+C,fun n => (abs_sub _ _).trans (add_le_add (hb n) (hc n))⟩
  rw [h n,abs_mul]

lemma readStream (hc : Valid c) (ht : |t| < 1) {u : ℕ → ℝ} (hu : Bd u)
    (hr : ∀ n, u n = (c n:ℝ) + t * u (n+1)) : val c t = u 0 := by
  apply shadows ht (states_bd hc ht) hu
  intro n
  rw [val_rec (cut_ok hc n) ht,hr n,cut_succ]
  simp only [cut,Nat.zero_add]
  ring

lemma iterateChoice {ι κ : Type} {P : ℕ → ι → Prop} {R : ℕ → ι → κ → ι → Prop}
    {x : ι} (h0 : P 0 x)
    (step : ∀ n y, P n y → ∃ d z, P (n+1) z ∧ R n y d z) :
    ∃ (u : ℕ → ι) (w : ℕ → κ), u 0 = x ∧ (∀ n, P n (u n)) ∧
      ∀ n, R n (u n) (w n) (u (n+1)) := by
  choose d v hv hr using step
  let u : (n : ℕ) → {y // P n y} := Nat.rec ⟨x,h0⟩
    (fun n y => ⟨v n y.val y.property,hv n y.val y.property⟩)
  exact ⟨fun n => (u n).val,fun n => d n (u n).val (u n).property,
    rfl,fun n => (u n).property,fun n => hr n (u n).val (u n).property⟩

structure Param (s t m p : ℝ) : Prop where
  hs : 1/2 ≤ s
  hs1 : s < 1
  ht : 0 < t
  ht1 : t < 1
  em : (1-s)*m = 1
  ep : (1+t)*p = 1

namespace Param

variable (H : Param s t m p)
include H

lemma sp : 0 < s := by linarith [H.hs]
lemma sa : |s| < 1 := by rw [abs_of_pos H.sp]; exact H.hs1
lemma sn : |-s| < 1 := by rw [abs_neg]; exact H.sa
lemma ta : |t| < 1 := by rw [abs_of_pos H.ht]; exact H.ht1
lemma mp : 0 < m := pos_of_mul_pos_right (by rw [H.em]; exact zero_lt_one : 0 < (1-s)*m) (by linarith [H.hs1])
lemma pp : 0 < p := pos_of_mul_pos_right (by rw [H.ep]; exact zero_lt_one : 0 < (1+t)*p) (by linarith [H.ht])
lemma m2 : 2 ≤ m := by nlinarith [H.em,H.hs,H.mp]
lemma sm : s*m = m-1 := by linarith [H.em]
lemma tp : t*p = 1-p := by linarith [H.ep]
lemma pm : p < 1 := by linarith [H.tp,mul_pos H.ht H.pp]
lemma vbound (hc : Valid c) : |val c (-s)| ≤ m := by
  have h := val_bound hc H.sn
  rw [abs_neg,abs_of_pos H.sp,inv_eq_of_mul_eq_one_right H.em] at h
  exact h

lemma sel (hx : |x| ≤ m) :
    ∃ (d : ℤ) (z : ℝ), |z| ≤ m ∧ (-1 ≤ d ∧ d ≤ 1) ∧ x = (d:ℝ) - s*z ∧
      (if 0 ≤ x then p else -p) ≤ (d:ℝ) + t * (if 0 ≤ z then p else -p) := by
  have hs := H.sp
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  by_cases h0 : 0 ≤ x
  · refine ⟨1,(1-x)/s,?_,by decide,?_,?_⟩
    · rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
      constructor <;> nlinarith [H.sm,H.m2]
    · push_cast
      field_simp
      ring
    · rw [if_pos h0]
      push_cast
      split <;> linarith [H.tp,H.pm]
  · by_cases h1 : -1 ≤ x
    · refine ⟨0,-x/s,?_,by decide,?_,?_⟩
      · rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
        constructor <;> nlinarith [H.sm,H.m2]
      · push_cast
        field_simp
        ring
      · have hz := div_nonneg (by linarith : 0 ≤ -x) hs.le
        rw [if_neg h0,if_pos hz]
        push_cast
        linarith [H.tp]
    · refine ⟨-1,(-1-x)/s,?_,by decide,?_,?_⟩
      · rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
        constructor <;> nlinarith [H.sm,H.m2]
      · push_cast
        field_simp
        ring
      · have hz := div_nonneg (by linarith : 0 ≤ -1-x) hs.le
        rw [if_neg h0,if_pos hz]
        push_cast
        linarith [H.tp]

lemma basic (hx : |x| ≤ m) :
    ∃ y, Reach s t x y ∧ (if 0 ≤ x then p else -p) ≤ y := by
  let g : ℝ → ℝ := fun z => if 0 ≤ z then p else -p
  obtain ⟨u,c,hu,hb,hr⟩ := iterateChoice
    (P := fun _ z => |z| ≤ m)
    (R := fun _ z (d : ℤ) w => (-1 ≤ d ∧ d ≤ 1) ∧ z = (d : ℝ) - s*w ∧
      g z ≤ (d:ℝ) + t*g w) hx (fun _ _ h => H.sel h)
  have hc : Valid c := fun n => (hr n).1
  refine ⟨val c t,⟨c,hc,?_,rfl⟩,?_⟩
  · rw [← hu]
    apply readStream hc H.sn ⟨m,H.mp.le,hb⟩
    intro n
    rw [neg_mul,← sub_eq_add_neg]
    exact (hr n).2.1
  · let w := fun n => g (u n) - val (cut c n) t
    have h0 : w 0 ≤ 0 := by
      apply discount H.ht.le H.ht1
      · intro n
        unfold w
        rw [val_rec (cut_ok hc n) H.ta,cut_succ]
        have he : cut c n 0 = c n := by simp [cut]
        rw [he]
        linarith only [(hr n).2.2]
      · refine ⟨p+(1-|t|)⁻¹,fun n => ?_⟩
        have hl : g (u n) ≤ p := by unfold g; split <;> linarith [H.pp]
        linarith only [hl,(abs_le.mp (val_bound (cut_ok hc n) H.ta)).1]
    change g (u 0) - val c t ≤ 0 at h0
    rw [hu] at h0
    exact sub_nonpos.mp h0

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {a c : Dig} {s t x y u v m p : ℝ}

namespace Param

variable (H : Param s t m p)
include H

lemma weak (hx : |x| ≤ m) : ∃ y, Reach s t x y ∧ -p ≤ y := by
  obtain ⟨y,hy,h⟩ := H.basic hx
  refine ⟨y,hy,?_⟩
  split at h <;> linarith [H.pp]

lemma plus (hx : |x| ≤ m) (hx0 : 0 ≤ x) : ∃ y, Reach s t x y ∧ p ≤ y := by
  simpa only [if_pos hx0] using H.basic hx

lemma lower_max (hc : Valid c) (hm : ¬ Above s t (val c (-s)) (val c t)) :
    -p ≤ val c t ∧ (0 ≤ val c (-s) → p ≤ val c t) := by
  obtain ⟨y,hy,h⟩ := H.basic (H.vbound hc)
  have h0 := le_of_not_gt (fun h1 => hm ⟨y,hy,h1⟩)
  split at h
  · exact ⟨by linarith [H.pp],fun _ => h.trans h0⟩
  · exact ⟨h.trans h0,by intro; contradiction⟩

lemma tail_max (hc : Valid c) (hm : ¬ Above s t (val c (-s)) (val c t)) :
    ¬ Above s t (val (tail c) (-s)) (val (tail c) t) := by
  rintro ⟨z,hz,hl⟩
  apply hm
  rw [val_rec hc H.sn,val_rec hc H.ta,neg_mul,← sub_eq_add_neg]
  exact ⟨_,hz.prepend H.sa H.ta (hc 0),by linarith [mul_lt_mul_of_pos_left hl H.ht]⟩

lemma cut_max (hc : Valid c) (hm : ¬ Above s t (val c (-s)) (val c t)) (n : ℕ) :
    ¬ Above s t (val (cut c n) (-s)) (val (cut c n) t) := by
  induction n with
  | zero => exact hm
  | succ n ih => rw [cut_succ]; exact H.tail_max (cut_ok hc n) ih

lemma pair_max (hc : Valid c) (hm : ¬ Above s t (val c (-s)) (val c t)) :
    0 ≤ val c t + val (tail c) t := by
  obtain ⟨h1,hx⟩ := H.lower_max hc hm
  obtain ⟨h2,hy⟩ := H.lower_max (tail_ok hc) (H.tail_max hc hm)
  have e := val_rec hc H.ta
  obtain ⟨hl,hu⟩ := hc 0
  rcases (show c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1 by omega) with hd|hd|hd
  · rw [hd] at e
    push_cast at e
    apply nonneg_of_mul_nonneg_left _ H.ht
    nlinarith only [e,h1,H.ep,mul_le_mul_of_nonneg_left h1 H.ht.le]
  · rw [hd,Int.cast_zero,zero_add] at e
    by_cases h : 0 ≤ val (tail c) (-s)
    · linarith [hy h,H.pp,mul_pos H.ht (H.pp.trans_le (hy h))]
    · have h0 : 0 ≤ val c (-s) := by
        rw [val_rec hc H.sn,hd,Int.cast_zero,zero_add,neg_mul,neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos H.sp.le (le_of_not_ge h)
      linarith [hx h0,h2]
  · rw [hd,Int.cast_one] at e
    nlinarith only [e,h2,H.ep,mul_le_mul_of_nonneg_left h2 H.ht.le]

lemma improve (hc : Valid c) (hy : 0 < val c t)
    (hz : val c t + t * slope c t = 0) : Above s t (val c (-s)) (val c t) := by
  by_contra hn
  let w := fun n => val (cut c n) t + val (cut c (n+1)) t
  have hw : 0 ≤ ev w t := by
    apply tsum_nonneg
    intro n
    apply mul_nonneg _ (pow_nonneg H.ht.le _)
    dsimp only [w]
    rw [cut_succ]
    exact H.pair_max (cut_ok hc n) (H.cut_max hc hn n)
  have he : ev w t = val c t + t * slope c t + slope c t := by
    have h := states_bd hc H.ta
    calc
      ev w t = ev (fun n => val (cut c n) t) t + slope c t := by
        unfold w slope ev
        rw [← (h.sum H.ta).tsum_add ((h.offset 1).sum H.ta)]
        apply tsum_congr
        intro n
        rw [add_mul]
      _ = _ := by rw [ev_rec h H.ta]; rfl
  rw [he,hz,zero_add] at hw
  linarith [mul_nonneg H.ht.le hw]

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {a b c : Dig} {s t x y u v m p : ℝ}

lemma sum_val (ha : Valid a) (hb : Valid b) (ht : |t| < 1)
    (he : ∀ i, a i + b i = c i) : val a t + val b t = val c t := by
  unfold val ev
  rw [← ((digits_bd ha).sum ht).tsum_add ((digits_bd hb).sum ht)]
  apply tsum_congr
  intro i
  dsimp only
  rw [← he i,Int.cast_add,add_mul]

namespace Param

variable (H : Param s t m p)
include H

lemma split_digit {k : ℤ} (hk : -1 ≤ k ∧ k ≤ 1) (hx : |x| ≤ m) :
    ∃ (d : ℤ × ℤ) (z : ℝ), |z| ≤ m ∧ (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧
      (-1 ≤ d.2 ∧ d.2 ≤ 1) ∧ d.1 + d.2 = k ∧ x = (d.1:ℝ) - (d.2:ℝ) - s*z := by
  have hs := H.sp
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have aux : ∀ d e : ℤ, (-1 ≤ d ∧ d ≤ 1) → (-1 ≤ e ∧ e ≤ 1) → d+e=k →
      |((d:ℝ) - e) - x| ≤ m-1 →
      ∃ (f : ℤ × ℤ) (z : ℝ), |z| ≤ m ∧ (-1 ≤ f.1 ∧ f.1 ≤ 1) ∧
        (-1 ≤ f.2 ∧ f.2 ≤ 1) ∧ f.1 + f.2 = k ∧ x = (f.1:ℝ) - (f.2:ℝ) - s*z := by
    intro d e hd he h h1
    refine ⟨(d,e),((d:ℝ)-e-x)/s,?_,hd,he,h,?_⟩
    · rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm m,H.sm]
      exact h1
    · dsimp
      rw [mul_div_cancel₀ _ hs.ne']
      ring
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl
  · by_cases h : x ≤ 0
    · exact aux (-1) 0 (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
    · exact aux 0 (-1) (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
  · rcases le_or_gt x (-1) with h|h
    · exact aux (-1) 1 (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
    rcases le_or_gt x 1 with h1|h1
    · exact aux 0 0 (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
    · exact aux 1 (-1) (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
  · by_cases h : x ≤ 0
    · exact aux 0 1 (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])
    · exact aux 1 0 (by decide) (by decide) rfl (by norm_num; rw [abs_le]; constructor <;> linarith [H.m2])

lemma split_reach (h : Reach s t (u+v) y) (hx : |u-v| ≤ m) :
    ∃ r q, Reach s t u r ∧ Reach s t v q ∧ r+q=y := by
  obtain ⟨c,hc,h1,h2⟩ := h
  obtain ⟨w,d,hw,hb,hr⟩ := iterateChoice
    (P := fun _ z => |z| ≤ m)
    (R := fun n z (d : ℤ × ℤ) z' => (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧
      (-1 ≤ d.2 ∧ d.2 ≤ 1) ∧ d.1+d.2=c n ∧ z=(d.1:ℝ) - d.2 - s*z')
    hx (fun n _ h => H.split_digit (hc n) h)
  let a : Dig := fun n => (d n).1
  let b : Dig := fun n => (d n).2
  have ha : Valid a := fun n => (hr n).1
  have hg : Valid b := fun n => (hr n).2.1
  have he : ∀ n, a n + b n = c n := fun n => (hr n).2.2.1
  have hs := (sum_val ha hg H.sn he).trans h1
  have hd : val a (-s) - val b (-s) = u-v := by
    let q : ℕ → ℝ := fun n => val (cut a n) (-s) - val (cut b n) (-s)
    have hq : Bd q :=
      ⟨m+m,add_nonneg H.mp.le H.mp.le,fun n =>
        (abs_sub _ _).trans (add_le_add (H.vbound (cut_ok ha n)) (H.vbound (cut_ok hg n)))⟩
    rw [← hw]
    apply shadows H.sn hq ⟨m,H.mp.le,hb⟩
    intro n
    unfold q
    rw [val_rec (cut_ok ha n) H.sn,val_rec (cut_ok hg n) H.sn,cut_succ,cut_succ]
    have h3 : w n = (a n:ℝ) - b n - s*w (n+1) := (hr n).2.2.2
    rw [h3,show cut a n 0 = a n by simp [cut],show cut b n 0 = b n by simp [cut]]
    ring
  exact ⟨_,_,⟨a,ha,by linarith,rfl⟩,⟨b,hg,by linarith,rfl⟩,(sum_val ha hg H.ta he).trans h2⟩

end Param
end Rosler.Fiber

namespace Rosler.Fiber

def Bridge (s t m : ℝ) : Prop :=
  ∀ u v : ℝ, |u| ≤ m → |v| ≤ m → s*(u+v) = -1 →
    ∃ r q, Reach s t u r ∧ Reach s t v q ∧ 1 < t*(r+q)

def Feas (s m x : ℝ) (d : ℤ) : Prop :=
  (-1 ≤ d ∧ d ≤ 1) ∧ |((d:ℝ)-x)/s| ≤ m

variable {a c : Dig} {s t x y u v m p : ℝ} {d e : ℤ}

namespace Param

variable (H : Param s t m p)
include H

lemma high_digit (h : Above s t x y) :
    ∃ d : ℤ, Feas s m x d ∧ Above s t (((d:ℝ)-x)/s) ((y-d)/t) := by
  obtain ⟨z,⟨c,hc,hx,hy⟩,hz⟩ := h
  have h1 : ((c 0:ℝ)-x)/s = val (tail c) (-s) := by
    rw [div_eq_iff H.sp.ne']
    linarith [val_rec hc H.sn]
  refine ⟨c 0,⟨hc 0,by rw [h1]; exact H.vbound (tail_ok hc)⟩,_,⟨tail c,tail_ok hc,h1.symm,rfl⟩,?_⟩
  rw [div_lt_iff₀ H.ht]
  linarith [val_rec hc H.ta]

lemma low_digit (h : Above s t (-x) (-y)) :
    ∃ d : ℤ, Feas s m x d ∧ Above s t (-(((d:ℝ)-x)/s)) (-((y-d)/t)) := by
  obtain ⟨d,⟨h1,h2⟩,h3⟩ := H.high_digit h
  refine ⟨-d,⟨by omega,?_⟩,?_⟩
  · rw [Int.cast_neg,show -(d:ℝ)-x = -(d- -x) by ring,neg_div,abs_neg]
    exact h2
  · rw [Int.cast_neg,← neg_div,← neg_div,show -(-(d:ℝ)-x)=d- -x by ring,
      show -(y- -(d:ℝ))= -y-d by ring]
    exact h3

lemma overlap (hbr : Bridge s t m)
    (hu : |u| ≤ m) (hv : |v| ≤ m) (h : s*(u+v) = -1 ∨ s*(u+v) = 1) :
    ∃ r q, Reach s t u r ∧ Reach s t v q ∧ -(s*(u+v)) < t*(r+q) := by
  rcases h with h|h
  · rw [h,neg_neg]
    exact hbr _ _ hu hv h
  · obtain ⟨r,hr,h1⟩ := H.weak hu
    obtain ⟨q,hq,h2⟩ := H.weak hv
    refine ⟨r,q,hr,hq,?_⟩
    nlinarith only [h,H.tp,H.ep,mul_lt_mul_of_pos_right H.ht1 H.pp,
      mul_le_mul_of_nonneg_left h1 H.ht.le,mul_le_mul_of_nonneg_left h2 H.ht.le]

lemma adjacent (hbr : Bridge s t m) (hd : Feas s m x d) (he : Feas s m x e)
    (hde : d-e = -1 ∨ d-e = 1) :
    Above s t (((d:ℝ)-x)/s) ((y-d)/t) ∨ Above s t (-(((e:ℝ)-x)/s)) (-((y-e)/t)) := by
  have heq : s*(((d:ℝ)-x)/s + -(((e:ℝ)-x)/s)) = (d:ℝ)-e := by
    have hs := H.sp.ne'
    field_simp
    ring
  have h1 : (d:ℝ)-e = -1 ∨ (d:ℝ)-e = 1 := by exact_mod_cast hde
  obtain ⟨r,q,hr,hq,h⟩ := H.overlap hbr hd.2 (by rw [abs_neg]; exact he.2)
    (by rwa [heq])
  rw [heq] at h
  rcases lt_or_ge ((y-(d:ℝ))/t) r with hl|hl
  · exact Or.inl ⟨_,hr,hl⟩
  · right
    refine ⟨q,hq,?_⟩
    rw [← neg_div,div_lt_iff₀ H.ht]
    rw [le_div_iff₀ H.ht] at hl
    linarith

lemma mid_digit (hd : Feas s m x d) (he : Feas s m x e) (hsum : d+e = 0) :
    Feas s m x 0 := by
  have h : (d:ℝ)+e = 0 := by exact_mod_cast hsum
  obtain ⟨h1,h2⟩ := abs_le.mp hd.2
  obtain ⟨h3,h4⟩ := abs_le.mp he.2
  rw [le_div_iff₀ H.sp] at h1 h3
  rw [div_le_iff₀ H.sp] at h2 h4
  refine ⟨by decide,?_⟩
  rw [Int.cast_zero,abs_le,le_div_iff₀ H.sp,div_le_iff₀ H.sp]
  constructor <;> linarith

lemma band_step (hbr : Bridge s t m) (h : Band s t x y) :
    ∃ d : ℤ, (-1 ≤ d ∧ d ≤ 1) ∧ Band s t (((d:ℝ)-x)/s) ((y-d)/t) := by
  obtain ⟨d,hd,h1⟩ := H.high_digit h.1
  obtain ⟨e,he,h2⟩ := H.low_digit h.2
  by_contra hn
  have hl : ¬ Above s t (-(((d:ℝ)-x)/s)) (-((y-d)/t)) :=
    fun h3 => hn ⟨d,hd.1,h1,h3⟩
  have hu : ¬ Above s t (((e:ℝ)-x)/s) ((y-e)/t) :=
    fun h3 => hn ⟨e,he.1,h3,h2⟩
  have hdne : d ≠ e := by rintro rfl; exact hu h1
  have hn1 : ¬ (e-d = -1 ∨ e-d = 1) := fun h3 => (H.adjacent hbr he hd h3).elim hu hl
  obtain ⟨d1,d2⟩ := hd.1
  obtain ⟨e1,e2⟩ := he.1
  have h0 := H.mid_digit hd he (by omega)
  exact hn ⟨0,h0.1,(H.adjacent hbr h0 hd (by omega)).resolve_right hl,
    (H.adjacent hbr he h0 (by omega)).resolve_left hu⟩

lemma band_bound (h : Band s t x y) :
    |x| ≤ m ∧ |y| < (1-|t|)⁻¹ := by
  obtain ⟨⟨_,⟨a,ha,rfl,rfl⟩,h1⟩,_,⟨b,hb,_,rfl⟩,h2⟩ := h
  refine ⟨H.vbound ha,abs_lt.mpr ⟨?_,h1.trans_le (abs_le.mp (val_bound ha H.ta)).2⟩⟩
  linarith [(abs_le.mp (val_bound hb H.ta)).2]

lemma band_stream (hbr : Bridge s t m) (h : Band s t x y) :
    ∃ c, Valid c ∧ val c (-s) = x ∧ val c t = y ∧ ∀ n, |val (cut c n) t| < (1-|t|)⁻¹ := by
  obtain ⟨w,c,h0,hb,hr⟩ := iterateChoice
    (ι := ℝ × ℝ) (x := (x,y)) (P := fun _ z => Band s t z.1 z.2)
    (R := fun _ z (d : ℤ) z' => (-1 ≤ d ∧ d ≤ 1) ∧ z.1 = (d:ℝ) + (-s)*z'.1 ∧
      z.2 = (d:ℝ) + t*z'.2)
    h (fun _ z hz => by
      obtain ⟨d,hd,hg⟩ := H.band_step hbr hz
      refine ⟨d,(_, _),hg,hd,?_,?_⟩
      · dsimp
        rw [neg_mul,mul_div_cancel₀ _ H.sp.ne']
        ring
      · dsimp
        rw [mul_div_cancel₀ _ H.ht.ne']
        ring)
  have hc : Valid c := fun n => (hr n).1
  have he : ∀ n, val (cut c n) t = (w n).2 := by
    intro n
    have hp : 0 ≤ (1-|t|)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr H.ta.le)
    have hu : Bd (fun i => (w (i+n)).2) :=
      ⟨_,hp,fun i => (H.band_bound (hb (i+n))).2.le⟩
    have hq := readStream (cut_ok hc n) H.ta hu (by
      intro i
      simp only [cut,Nat.add_right_comm i 1 n]
      exact (hr (i+n)).2.2)
    simpa only [zero_add] using hq
  refine ⟨c,hc,?_,?_,fun n => by rw [he]; exact (H.band_bound (hb n)).2⟩
  · have hu : Bd (fun i => (w i).1) := ⟨m,H.mp.le,fun i => (H.band_bound (hb i)).1⟩
    rw [readStream hc H.sn hu (fun i => (hr i).2.1),h0]
  · exact (he 0).trans (congrArg Prod.snd h0)

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {a c : Dig} {s t x y u v m p : ℝ}

noncomputable def variance (c : Dig) (t : ℝ) : ℝ :=
  ((1-t)*val c t)^2 + t * ((1-t)*val c t - (1-t)^2*slope c t)^2

lemma variance_step (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) :
    variance c t - 1 ≤ t * (variance (tail c) t - 1) := by
  have ha : |t| < 1 := by rwa [abs_of_pos ht]
  have e : (c 0 : ℝ)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (digit_abs hc 0) 2
  have ep : 0 ≤ 1-t := sub_nonneg.mpr ht1.le
  unfold variance
  rw [val_rec hc ha,slope_rec hc ha]
  have h := mul_nonneg (mul_nonneg (sq_nonneg t) ep)
    (sq_nonneg ((c 0 : ℝ) - 2*(1-t)*val (tail c) t + (1-t)^2*slope (tail c) t))
  linear_combination h + (1-t) * e

lemma variance_le (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) :
    variance c t ≤ 1 := by
  have ha : |t| < 1 := by rwa [abs_of_pos ht]
  have hp := sub_pos.mpr ht1
  suffices h : variance (cut c 0) t - 1 ≤ 0 from sub_nonpos.mp h
  apply discount (w := fun n => variance (cut c n) t - 1) ht.le ht1
  · intro n
    rw [cut_succ]
    exact variance_step (cut_ok hc n) ht ht1
  · refine ⟨5,fun n => ?_⟩
    have hu := val_bound (cut_ok hc n) ha
    have hv := slope_bound (cut_ok hc n) ha
    rw [abs_of_pos ht] at hu hv
    have hu1 : |(1-t)*val (cut c n) t| ≤ 1 := by
      rw [abs_mul,abs_of_pos hp]
      simpa [hp.ne'] using mul_le_mul_of_nonneg_left hu hp.le
    have hv1 : |(1-t)^2*slope (cut c n) t| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      simpa [inv_pow,hp.ne'] using mul_le_mul_of_nonneg_left hv (sq_nonneg (1-t))
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hu1 hv1)) 2
    rw [sq_abs] at h1 h2
    unfold variance
    linarith [mul_le_mul_of_nonneg_left h2 ht.le]

lemma hard_slope (hc : Valid c) (ht : 4/5 ≤ t) (ht1 : t < 1)
    (h : t * slope c t ≤ -2 * val c t) :
    (1-t)*val c t < 2*t-1 := by
  by_contra! hn
  have ht0 : 0 < t := by linarith
  have h1 := variance_le hc ht0 ht1
  have u : 0 ≤ 2*t-1 := by linarith
  have v : 0 ≤ (2-t)*(2*t-1) := mul_nonneg (by linarith) u
  have h2 : (2-t)*(2*t-1) ≤ t*((1-t)*val c t - (1-t)^2*slope c t) := by
    have e := mul_le_mul_of_nonneg_left h (sq_nonneg (1-t))
    have f := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 2-t)
    linarith only [e,f]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u hn 2) ht0.le
  have h4 := pow_le_pow_left₀ v h2 2
  unfold variance at h1
  have h5 : (t+(2-t)^2)*(2*t-1)^2 ≤ t := by
    linarith only [h3,h4,mul_le_mul_of_nonneg_left h1 ht0.le]
  have hn0 : 0 ≤ t-4/5 := by linarith
  have h6 := mul_nonneg (sq_nonneg (t-4/5)) (sub_nonneg.mpr ht1.le)
  linarith only [h5,pow_nonneg hn0 4,pow_nonneg hn0 3,pow_nonneg hn0 2,hn0,h6]

end Rosler.Fiber

namespace Rosler.Fiber

def alt (n : ℕ) : ℤ := -(-1:ℤ)^n

lemma alt_succ (n : ℕ) : alt (n+1) = -alt n := by simp [alt,pow_succ]
lemma alt_two (n : ℕ) : alt n = 1 ∨ alt n = -1 := by
  induction n with
  | zero => right; rfl
  | succ n ih => rw [alt_succ]; omega

variable {c : Dig} {s t m p b r : ℝ} {n : ℕ}

lemma has_break (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) (hy : 0 < val c t) :
    ∃ n, c n ≠ alt n ∧ ∀ i < n, c i = alt i := by
  have h : ∃ n, c n ≠ alt n := by
    by_contra! he
    have hneg : tail c = -c := by
      funext i
      simp only [tail,Pi.neg_apply,he,alt_succ]
    have h0 := val_rec hc (by rwa [abs_of_pos ht] : |t| < 1)
    rw [hneg,val_neg,he 0,show alt 0 = -1 from rfl,Int.cast_neg,Int.cast_one] at h0
    linarith [mul_pos ht hy]
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => not_not.mp (Nat.find_min h hi)⟩

noncomputable def errX (s m : ℝ) (c : Dig) (i : ℕ) :=
  m - (alt i:ℝ)*val (cut c i) (-s)

noncomputable def errY (t p : ℝ) (c : Dig) (i : ℕ) :=
  val (cut c i) t - (alt i:ℝ)*p

noncomputable def errD (t p : ℝ) (c : Dig) (i : ℕ) :=
  t * slope (cut c i) t + (alt i:ℝ)*t*p^2

namespace Param

variable (H : Param s t m p)
include H

lemma errX_rec (hc : Valid c) (i : ℕ) :
    errX s m c i = 1 - (alt i:ℝ)*(c i:ℝ) + s*errX s m c (i+1) := by
  unfold errX
  rw [val_rec (cut_ok hc i) H.sn,cut_succ,alt_succ,Int.cast_neg,
    show cut c i 0 = c i by simp [cut]]
  linarith only [H.em]

lemma errX_pos (hc : Valid c) (i : ℕ) : 0 ≤ errX s m c i := by
  unfold errX
  obtain ⟨h1,h2⟩ := abs_le.mp (H.vbound (cut_ok hc i))
  rcases alt_two i with h|h <;> rw [h] <;> push_cast <;> linarith

lemma errY_rec (hc : Valid c) (i : ℕ) (hi : c i = alt i) :
    errY t p c i = t * errY t p c (i+1) := by
  unfold errY
  rw [val_rec (cut_ok hc i) H.ta,cut_succ,alt_succ,Int.cast_neg,
    show cut c i 0 = c i by simp [cut],hi]
  linear_combination -(alt i:ℝ) * H.ep

lemma errD_rec (hc : Valid c) (i : ℕ) :
    errD t p c i = t * (errD t p c (i+1) + errY t p c (i+1)) := by
  unfold errD errY
  rw [slope_rec (cut_ok hc i) H.ta,cut_succ,alt_succ,Int.cast_neg]
  linear_combination (alt i:ℝ) * t * p * H.ep

lemma preX (hc : Valid c) (hx : val c (-s) = -b) (hn : c n ≠ alt n)
    (hf : ∀ i < n, c i = alt i) : s^n ≤ m-b := by
  have he : ∀ j ≤ n, m-b = s^j * errX s m c j := by
    intro j
    induction j with
    | zero =>
      intro
      change m-b = s^0 * (m - ((-1:ℤ):ℝ)*val c (-s))
      rw [hx]
      push_cast
      ring
    | succ j ih =>
      intro hj
      rw [ih (by omega),H.errX_rec hc j,hf j hj,pow_succ]
      rcases alt_two j with h|h <;> rw [h] <;> push_cast <;> ring
  have h : (alt n:ℝ) * (c n:ℝ) ≤ 0 := by
    obtain ⟨h1,h2⟩ := hc n
    have hv : alt n * c n ≤ 0 := by
      rcases alt_two n with h|h <;> rw [h] <;> simp only [one_mul,neg_mul] <;> omega
    exact_mod_cast hv
  rw [he n le_rfl]
  apply le_mul_of_one_le_right (pow_nonneg H.sp.le _)
  rw [H.errX_rec hc]
  linarith [mul_nonneg H.sp.le (H.errX_pos hc (n+1))]

lemma preY (hc : Valid c) (hy : val c t = r) (hr : 1 ≤ r)
    (hz : val c t + t * slope c t = 0) (hf : ∀ i < n, c i = alt i) :
    r+p = t^n * errY t p c n ∧ r+p ≤ errY t p c n ∧
    errD t p c n ≤ -(n:ℝ) * errY t p c n := by
  induction n with
  | zero =>
    change r+p = t^0 * (val c t - ((-1:ℤ):ℝ)*p) ∧
      r+p ≤ val c t - ((-1:ℤ):ℝ)*p ∧
      t*slope c t + ((-1:ℤ):ℝ)*t*p^2 ≤ -((0:ℕ):ℝ) * (val c t - ((-1:ℤ):ℝ)*p)
    push_cast
    rw [pow_zero]
    constructor
    · linarith
    constructor
    · linarith
    · linarith [mul_nonneg H.ht.le (sq_nonneg p)]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun i hi => hf i (by omega))
    rw [H.errY_rec hc _ (hf n (by omega))] at h1 h2 h3
    have he : 0 < errY t p c (n+1) := pos_of_mul_pos_right
      (by linarith [H.pp] : 0 < t * errY t p c (n+1)) H.ht.le
    refine ⟨by rw [h1,pow_succ,mul_assoc],by linarith [mul_lt_mul_of_pos_right H.ht1 he],?_⟩
    rw [H.errD_rec hc] at h3
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ H.ht
    linarith only [h3]

lemma large_break (hc : Valid c) (hy : val c t = r) (hr : t*r = 1)
    (hz : val c t + t * slope c t = 0) (hf : ∀ i < n, c i = alt i) (hn : 3 ≤ n)
    (ht : 4/5 ≤ t) : (1-t)*(r+p) < t^n * (2*t^2*p) := by
  have hr0 : 1 ≤ r := le_of_mul_le_mul_left (by linarith [H.ht1] : t*1 ≤ t*r) H.ht
  obtain ⟨he,hl,hd⟩ := H.preY hc hy hr0 hz hf
  have hp : 2*p+t*p^2 ≤ r+p := by
    nlinarith [H.ep,H.tp,H.pp,H.pm,mul_le_mul_of_nonneg_left H.pm.le
      (mul_nonneg H.ht.le H.pp.le)]
  have hh : errD t p c n ≤ -3*errY t p c n := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact hd.trans (mul_le_mul_of_nonneg_right (neg_le_neg hn') (by linarith [H.pp]))
  have hd' : t*slope (cut c n) t ≤ -2*val (cut c n) t := by
    have h0 := hp.trans hl
    unfold errD errY at hh h0
    rcases alt_two n with h|h <;> rw [h] at hh h0 <;> push_cast at hh h0 <;>
      linarith [H.pp,mul_nonneg H.ht.le (sq_nonneg p)]
  have h1 := hard_slope (cut_ok hc n) ht H.ht1 hd'
  rw [he,mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (pow_pos H.ht _)
  unfold errY
  rcases alt_two n with h|h <;> rw [h] <;> push_cast <;>
    linarith only [h1,H.ep,congrArg (fun z : ℝ => t*z) H.ep,mul_pos (sub_pos.mpr H.ht1) H.pp]

lemma break_bound (hc : Valid c) (hx : val c (-s) = -b) (hy : val c t = r)
    (hr : t*r = 1) (hz : val c t + t * slope c t = 0) (ht : 4/5 ≤ t) :
    ∃ n : ℕ, s^n ≤ m-b ∧ (1-t)*(r+p) < t^n * (2*t^2*p) := by
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith : 0 < t*r) H.ht.le
  obtain ⟨n,hn,hf⟩ := has_break hc H.ht H.ht1 (by rwa [hy])
  refine ⟨n,H.preX hc hx hn hf,?_⟩
  by_cases h : 3 ≤ n
  · exact H.large_break hc hy hr hz hf h ht
  have h2 : t^2 ≤ t^n := pow_le_pow_of_le_one H.ht.le H.ht1.le (by omega)
  have hp := H.pp
  have hl : 1/2 ≤ p := by nlinarith [H.ep,H.ht1]
  have hr1 : r ≤ 5/4 := by nlinarith
  have hq : p ≤ 5/9 := by nlinarith [H.ep]
  have h3 : (4/5:ℝ)^2 ≤ t^n := (pow_le_pow_left₀ (by norm_num) ht 2).trans h2
  have h4 : 16/25 ≤ 2*t^2*p := by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t)]
  have h5 := mul_le_mul h3 h4 (by norm_num) (by positivity)
  nlinarith only [h5,mul_le_mul (by linarith : 1-t ≤ 1/5)
    (by linarith : r+p ≤ 5/4+5/9) (by positivity) (by norm_num)]

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {c : Dig} {s t m p x y u v b r : ℝ} {n : ℕ}

namespace Param

variable (H : Param s t m p)
include H

lemma bonus_inner (hx : |x| ≤ 1) (n : ℕ) :
    ∃ y, Reach s t x y ∧ (if 0 ≤ x then p else -p) + t^n*(2*t*p) ≤ y := by
  have hs := H.sp
  have hp := H.pp
  have ht := H.ht
  have hb : t^n * (2*t*p) ≤ 2*t*p := mul_le_of_le_one_left (by positivity : 0 ≤ 2*t*p) (pow_le_one₀ H.ht.le H.ht1.le)
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  by_cases h : 0 ≤ x
  · have hu0 : 0 ≤ (1-x)/s := div_nonneg (by linarith) hs.le
    have hu1 : |(1-x)/s| ≤ m := by
      rw [abs_of_nonneg hu0,div_le_iff₀ hs]
      nlinarith [H.m2,H.em]
    obtain ⟨q,hq,hh⟩ := H.plus hu1 hu0
    have he := hq.prepend H.sa H.ta (d := 1) (by decide)
    rw [Int.cast_one,mul_div_cancel₀ _ hs.ne',sub_sub_cancel] at he
    rw [if_pos h]
    exact ⟨_,he,by linarith [H.ep,mul_le_mul_of_nonneg_left hh H.ht.le]⟩
  · have hu0 : 0 ≤ -x/s := div_nonneg (by linarith) hs.le
    have hu1 : |-x/s| ≤ m := by
      rw [abs_of_nonneg hu0,div_le_iff₀ hs]
      nlinarith [H.m2,H.em]
    obtain ⟨q,hq,hh⟩ := H.plus hu1 hu0
    have he := hq.prepend H.sa H.ta (d := 0) (by decide)
    rw [Int.cast_zero,mul_div_cancel₀ _ hs.ne',zero_sub,neg_neg] at he
    rw [if_neg h]
    exact ⟨_,he,by linarith [H.ep,mul_le_mul_of_nonneg_left hh H.ht.le,
      mul_lt_mul_of_pos_right H.ht1 H.pp]⟩

lemma bonus (n : ℕ) (hx : (m-1)*s^n ≤ m-|x|) :
    ∃ y, Reach s t x y ∧ (if 0 ≤ x then p else -p) + t^n*(2*t*p) ≤ y := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at hx
    exact H.bonus_inner (by linarith) 0
  | succ n ih =>
    by_cases h : |x| ≤ 1
    · exact H.bonus_inner h _
    have hs := H.sp
    rw [pow_succ] at hx
    rcases lt_or_ge x 0 with hl|hl
    · rw [abs_of_neg hl] at hx h
      have hu : 0 < (-1-x)/s := div_pos (by linarith) hs
      have hu' : (m-1)*s^n ≤ m-|(-1-x)/s| := by
        rw [abs_of_pos hu]
        apply le_of_mul_le_mul_left _ hs
        rw [mul_sub s m,mul_div_cancel₀ _ hs.ne']
        linarith only [hx,H.em]
      obtain ⟨q,hq,hh⟩ := ih hu'
      rw [if_pos hu.le] at hh
      have he := hq.prepend H.sa H.ta (d := -1) (by decide)
      rw [Int.cast_neg,Int.cast_one,mul_div_cancel₀ _ hs.ne',sub_sub_cancel] at he
      rw [if_neg (not_le.mpr hl),pow_succ]
      exact ⟨_,he,by linarith only [H.ep,mul_le_mul_of_nonneg_left hh H.ht.le]⟩
    · rw [abs_of_nonneg hl] at hx h
      have hu : (1-x)/s < 0 := div_neg_of_neg_of_pos (by linarith) hs
      have hu' : (m-1)*s^n ≤ m-|(1-x)/s| := by
        rw [abs_of_neg hu,sub_neg_eq_add]
        apply le_of_mul_le_mul_left _ hs
        rw [mul_add,mul_div_cancel₀ _ hs.ne']
        linarith only [hx,H.em]
      obtain ⟨q,hq,hh⟩ := ih hu'
      rw [if_neg (not_le.mpr hu)] at hh
      have he := hq.prepend H.sa H.ta (d := 1) (by decide)
      rw [Int.cast_one,mul_div_cancel₀ _ hs.ne',sub_sub_cancel] at he
      rw [if_pos hl,pow_succ]
      exact ⟨_,he,by linarith only [H.ep,mul_le_mul_of_nonneg_left hh H.ht.le]⟩

lemma outer (hb : s*b = 1) (hr : t*r = 1)
    (hm : m-b ≤ 1) (hu : m-b ≤ 2*u) (hv : u ≤ m-b)
    (hn : s^n ≤ m-b) (hk : (1-t)*(r+p) < t^n * (2*t^2*p)) :
    Above s t u (r+p) := by
  have hs := H.sp
  have hp := H.pp
  have hm' : s*(m-1) ≤ s+1/2 := by
    linarith [mul_le_mul_of_nonneg_left hm hs.le,H.hs]
  have hu0 : 0 ≤ (1-u)/s := div_nonneg (by linarith) hs.le
  have hu1 : (m-1)*s^n ≤ m-|(1-u)/s| := by
    rw [abs_of_nonneg hu0]
    apply le_of_mul_le_mul_left _ hs
    rw [mul_sub s m,mul_div_cancel₀ _ hs.ne']
    have he := mul_le_mul_of_nonneg_right hm' (pow_nonneg hs.le n)
    have hf := mul_le_mul_of_nonneg_left hn hs.le
    linarith only [he,hf,hu,hn,hb]
  obtain ⟨q,hq,hh⟩ := H.bonus n hu1
  rw [if_pos hu0] at hh
  have he := hq.prepend H.sa H.ta (d := 1) (by decide)
  rw [Int.cast_one,mul_div_cancel₀ _ hs.ne',sub_sub_cancel] at he
  exact ⟨_,he,by linarith only [hr,hk,mul_le_mul_of_nonneg_left hh H.ht.le]⟩

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {c a : Dig} {s t m p x y u v b r : ℝ}

namespace Param

variable (H : Param s t m p)
include H

lemma bridge (hc : Valid c) (hx : val c (-s) = -b) (hy : val c t = r)
    (hb : s*b = 1) (hr : t*r = 1) (hz : val c t + t * slope c t = 0)
    (ht : 4/5 ≤ t) (hm : m-b ≤ 1) : Bridge s t m := by
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith : 0 < t*r) H.ht.le
  have ha := H.improve hc (by rwa [hy]) hz
  obtain ⟨n,hn,hk⟩ := H.break_bound hc hx hy hr hz ht
  intro u v hu hv he
  have he' : u+v = -b := mul_left_cancel₀ H.sp.ne' (by linarith)
  by_cases h : |u-v| ≤ m
  · rw [hx,hy,← he'] at ha
    obtain ⟨y,h1,h2⟩ := ha
    obtain ⟨z,w,hz',hw,heq⟩ := H.split_reach h1 h
    exact ⟨_,_,hz',hw,by rw [heq]; linarith [mul_lt_mul_of_pos_left h2 H.ht]⟩
  obtain ⟨hl1,hl2⟩ := abs_le.mp hu
  obtain ⟨hr1,hr2⟩ := abs_le.mp hv
  rw [abs_le] at h
  push Not at h
  by_cases h1 : m-b ≤ 2*u
  · obtain ⟨q,hq,hq'⟩ := H.outer hb hr hm h1 (by linarith) hn hk
    obtain ⟨z,hz',hzl⟩ := H.weak hv
    exact ⟨_,_,hq,hz',by linarith [mul_lt_mul_of_pos_left (by linarith : r < q+z) H.ht]⟩
  · have h2 : m-b ≤ 2*v := by by_contra! hq; linarith [h (by linarith)]
    obtain ⟨q,hq,hq'⟩ := H.outer hb hr hm h2 (by linarith) hn hk
    obtain ⟨z,hz',hzl⟩ := H.weak hu
    exact ⟨_,_,hz',hq,by linarith [mul_lt_mul_of_pos_left (by linarith : r < z+q) H.ht]⟩

lemma produce (hc : Valid c) (hx : val c (-s) = -b) (hy : val c t = r)
    (hb : s*b = 1) (hr : t*r = 1) (hz : val c t + t * slope c t = 0)
    (ht : 4/5 ≤ t) (hm : m-b ≤ 1) :
    ∃ a, Valid a ∧ F a (-s) = 0 ∧ F a t = 0 ∧
      (∀ d : ℤ, |(d:ℝ)| = 1 → ¬ (∀ᶠ i in atTop, a i = d)) := by
  have hr0 : 1 ≤ r := le_of_mul_le_mul_left (by linarith [H.ht1] : t*1 ≤ t*r) H.ht
  have h : Band s t (-b) r := by
    constructor
    · rw [← hx,← hy]
      exact H.improve hc (by rw [hy]; linarith) hz
    · obtain ⟨z,hz',hl⟩ := H.weak (by rw [abs_neg,← hx]; exact H.vbound hc : |- -b| ≤ m)
      exact ⟨_,hz',by linarith [H.pm]⟩
  obtain ⟨a,ha,ha1,ha2,hs⟩ := H.band_stream (H.bridge hc hx hy hb hr hz ht hm) h.neg
  rw [neg_neg] at ha1
  refine ⟨a,ha,by rw [F_val ha H.sn,ha1]; linarith,by rw [F_val ha H.ta,ha2]; linarith,?_⟩
  have hno : ∀ d : ℤ, |(d:ℝ)| = 1 → ¬ (∀ᶠ i in atTop, a i = d) := by
    intro d hd hq
    obtain ⟨n,hn⟩ := eventually_atTop.1 hq
    have he : cut a n = fun _ => d := by
      funext i
      exact hn _ (by omega)
    have hh := hs n
    unfold val ev at hh
    rw [he] at hh
    simp only [tsum_mul_left,tsum_geometric_of_lt_one H.ht.le H.ht1,abs_mul,hd,one_mul,
      abs_of_pos H.ht,abs_of_pos (inv_pos.mpr (sub_pos.mpr H.ht1))] at hh
    exact lt_irrefl _ hh
  exact hno

end Param
end Rosler.Fiber

namespace Rosler.Fiber

variable {c : Dig} {s t m p b r : ℝ} {d e g : ℝ}

def polyS (s d e g : ℝ) : ℝ :=
  (1-s)*(1+(1-d)*s+(1-e)*s^3+(1-g)*s^5)-s

def polyT (t : ℝ) (k : ℕ) (d e g : ℝ) : ℝ :=
  k*(1-t)*(1-2*t)+t-2*t^(k+1)+(1-t)^2*
    (((k:ℝ)-1)*(d+1)*t+((k:ℝ)-3)*(e+1)*t^3+((k:ℝ)-5)*(g+1)*t^5)

noncomputable def delta (c : Dig) (t : ℝ) (k : ℕ) :=
  (1-t)^2 * (k * val c t - t * slope c t)

lemma delta_rec (hc : Valid c) (ht : |t| < 1) (k : ℕ) :
    delta c t (k+1) = (1-t)^2*((k:ℝ)+1)*(c 0:ℝ)+t*delta (tail c) t k := by
  unfold delta
  rw [val_rec hc ht,slope_rec hc ht,Nat.cast_succ]
  ring

lemma delta_lb (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    -(k:ℝ)*(1-t)+t-2*t^(k+1) ≤ delta c t k := by
  have hu : |t| < 1 := by rwa [abs_of_pos ht]
  have hp := sub_pos.mpr ht1
  induction k generalizing c with
  | zero =>
    have h := (abs_le.mp (slope_bound hc hu)).2
    rw [abs_of_pos ht] at h
    have h1 : (1-t)^2*slope c t ≤ 1 := by
      simpa [inv_pow,hp.ne'] using mul_le_mul_of_nonneg_left h (sq_nonneg (1-t))
    unfold delta
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h1 ht.le]
  | succ k ih =>
    have he := (abs_le.mp (digit_abs hc 0)).1
    have hv := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1-t)^2*((k:ℝ)+1))
    rw [delta_rec hc hu,Nat.cast_succ,pow_succ t (k+1)]
    linarith only [mul_le_mul_of_nonneg_left (ih (tail_ok hc)) ht.le,hv]

lemma delta_two (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) (k : ℕ) (i : ℕ)
    (hd : d ≤ (c i:ℝ)) :
    (1-t)^2*(((k:ℝ)+2)*d - t*((k:ℝ)+1)) + t^2 * delta (cut c (i+2)) t k ≤
      delta (cut c i) t (k+2) := by
  have ha : |t| < 1 := by rwa [abs_of_pos ht]
  have hl := (abs_le.mp (digit_abs (cut_ok hc (i+1)) 0)).1
  rw [delta_rec (cut_ok hc i) ha,← cut_succ,delta_rec (cut_ok hc (i+1)) ha,← cut_succ,
    show cut c i 0 = c i by simp [cut],Nat.cast_succ]
  have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (1-t)^2*((k:ℝ)+2))
  have h2 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t*(1-t)^2*((k:ℝ)+1))
  linarith only [h1,h2]

lemma delta_start (hc : Valid c) (hz : F c t = 0)
    (ht : 0 < t) (ht1 : t < 1) (hn : ¬ Cross c t) (k : ℕ) :
    (1-t)^2*((k:ℝ)+1) + t * delta (cut c 0) t k = 0 := by
  have hu : |t| < 1 := by rwa [abs_of_pos ht]
  have hh := touch_slope hc hu hz hn
  rw [F_val hc hu] at hz
  unfold delta
  rw [show cut c 0 = c by rfl]
  linear_combination (1-t)^2*((k:ℝ)+1)*hz - (1-t)^2*t*hh

lemma testT4 (hc : Valid c) (hz : F c t = 0)
    (ht : 0 < t) (ht1 : t < 1) (hn : ¬ Cross c t) :
    polyT t 4 (-1) (-1) (-1) ≤ 0 := by
  have he := delta_start hc hz ht ht1 hn 3
  have h1 := mul_le_mul_of_nonneg_left (delta_lb (cut_ok hc 0) ht ht1 3) ht.le
  unfold polyT
  norm_num at he h1 ⊢
  linarith only [he,h1]

set_option maxHeartbeats 600000 in
lemma testT (hc : Valid c) (hz : F c t = 0)
    (ht : 0 < t) (ht1 : t < 1) (hn : ¬ Cross c t) (k : ℕ)
    (hd : d ≤ (c 0:ℝ)) (he : e ≤ (c 2:ℝ)) (hg : g ≤ (c 4:ℝ)) :
    polyT t (k+6) d e g ≤ 0 := by
  have h0 := delta_start hc hz ht ht1 hn (k+5)
  have h1 := mul_le_mul_of_nonneg_left (delta_two hc ht ht1 (k+3) 0 hd) ht.le
  have h2 := mul_le_mul_of_nonneg_left (delta_two hc ht ht1 (k+1) 2 he) (pow_nonneg ht.le 3)
  have h3 := mul_le_mul_of_nonneg_left (delta_lb (cut_ok hc 5) ht ht1 k) (pow_nonneg ht.le 6)
  have h4 := delta_rec (cut_ok hc 4) (by rwa [abs_of_pos ht] : |t| < 1) k
  rw [← cut_succ,show cut c 4 0 = c 4 by simp [cut]] at h4
  have h5 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ t^5*(1-t)^2*((k:ℝ)+1))
  unfold polyT
  rw [pow_add t (k+6),pow_add t k]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_assoc,Nat.reduceAdd,pow_one,pow_succ t k] at h0 h1 h2 h3 h4 ⊢
  linarith only [h0,h1,h2,h3,congrArg (fun z : ℝ => t^5*z) h4,h5]

lemma testS (hc : Valid c) (hz : F c (-s) = 0)
    (hs : 0 < s) (hs1 : s < 1)
    (hd : (c 0:ℝ) ≤ d) (he : (c 2:ℝ) ≤ e) (hg : (c 4:ℝ) ≤ g) :
    polyS s d e g ≤ 0 := by
  have ha : |-s| < 1 := by rwa [abs_neg,abs_of_pos hs]
  rw [F_val hc ha] at hz
  have rc (i : ℕ) : val (cut c i) (-s) = (c i:ℝ) - s * val (cut c (i+1)) (-s) := by
    rw [val_rec (cut_ok hc i) ha,cut_succ,show cut c i 0 = c i by simp [cut]]
    ring
  rw [← show cut c 0 = c by rfl,rc 0,rc 1,rc 2,rc 3,rc 4] at hz
  have h := (abs_le.mp (val_bound (cut_ok hc 5) ha)).1
  rw [abs_neg,abs_of_pos hs] at h
  have hp := sub_pos.mpr hs1
  have h1 : -1 ≤ (1-s)*val (cut c 5) (-s) := by
    simpa [hp.ne'] using mul_le_mul_of_nonneg_left h hp.le
  unfold polyS
  linear_combination (1-s)*hz + s^6*h1 + ((1-s)*s)*hd +
    ((1-s)*s^2)*(abs_le.mp (digit_abs hc 1)).1 + ((1-s)*s^3)*he +
    ((1-s)*s^4)*(abs_le.mp (digit_abs hc 3)).1 + ((1-s)*s^5)*hg

end Rosler.Fiber

namespace Rosler.Fiber

set_option maxHeartbeats 700000 in
lemma sCert0 {u : ℝ} (hu : 0 < u) (hq : polyS u (-1) (-1) 1 ≤ 0) : 775/1000 < u := by
  by_contra! he
  have h : 0 ≤ 775/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert0 {u : ℝ} (hu : 0 < u) (hq : polyT u 4 (-1) (-1) (-1) ≤ 0) : 646/1000 < u := by
  by_contra! he
  have h : 0 ≤ 646/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 5,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 1),
    pow_pos hu 5]

set_option maxHeartbeats 700000 in
lemma sCert1 {u : ℝ} (hu : 0 < u) (hq : polyS u (-1) 0 1 ≤ 0) : 743/1000 < u := by
  by_contra! he
  have h : 0 ≤ 743/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 1300000 in
lemma sNonpos {u : ℝ} (hu : 0 < u)
    (hq : polyS u (-1) 0 0 ≤ 0) : 763/1000 < u := by
  by_contra! he
  have h : 0 ≤ 763/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 1300000 in
lemma tCoarse {u : ℝ} (hu : 0 < u)
    (hq : polyT u 6 (-1) 0 (-1) ≤ 0) : 658/1000 < u := by
  by_contra! he
  have h : 0 ≤ 658/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 7,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 1),
    pow_pos hu 7]

set_option maxHeartbeats 1300000 in
lemma sEighth {u : ℝ} (hu : 0 < u)
    (hq : polyS u (-1) 0 1 + (1-u)*u^8 ≤ 0) : 750/1000 < u := by
  by_contra! he
  have h : 0 ≤ 750/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 9,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 1),
    pow_pos hu 9]

set_option maxHeartbeats 1300000 in
lemma tFifth {u : ℝ} (hu : 0 < u)
    (hq : polyT u 6 (-1) 0 1 ≤ 0) : 670/1000 < u := by
  by_contra! he
  have h : 0 ≤ 670/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 7,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 1),
    pow_pos hu 7]

set_option maxHeartbeats 1300000 in
lemma tEighth {u : ℝ} (hu : 0 < u)
    (hq : polyT u 6 (-1) 0 1 + 2*(1-u)^2*u^8 ≤ 0) : 674/1000 < u := by
  by_contra! he
  have h : 0 ≤ 674/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 10,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 9),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 9) (pow_nonneg h 1),
    pow_pos hu 10]

set_option maxHeartbeats 700000 in
lemma sCert2 {u : ℝ} (hu : 0 < u) (hq : polyS u (-1) 1 (-1) ≤ 0) : 745/1000 < u := by
  by_contra! he
  have h : 0 ≤ 745/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert2 {u : ℝ} (hu : 0 < u) (hq : polyT u 6 (-1) 1 (-1) ≤ 0) : 690/1000 < u := by
  by_contra! he
  have h : 0 ≤ 690/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 7,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 1),
    pow_pos hu 7]

set_option maxHeartbeats 700000 in
lemma sCert3 {u : ℝ} (hu : 0 < u) (hq : polyS u (-1) 1 1 ≤ 0) : 707/1000 < u := by
  by_contra! he
  have h : 0 ≤ 707/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert3 {u : ℝ} (hu : 0 < u) (hq : polyT u 7 (-1) 1 0 ≤ 0) : 708/1000 < u := by
  by_contra! he
  have h : 0 ≤ 708/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 8,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 1),
    pow_pos hu 8]

set_option maxHeartbeats 700000 in
lemma sCert4 {u : ℝ} (hu : 0 < u) (hq : polyS u 0 (-1) 1 ≤ 0) : 700/1000 < u := by
  by_contra! he
  have h : 0 ≤ 700/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert4 {u : ℝ} (hu : 0 < u) (hq : polyT u 6 0 (-1) (-1) ≤ 0) : 730/1000 < u := by
  by_contra! he
  have h : 0 ≤ 730/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 7,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 1),
    pow_pos hu 7]

set_option maxHeartbeats 700000 in
lemma sCert5 {u : ℝ} (hu : 0 < u) (hq : polyS u 0 0 1 ≤ 0) : 660/1000 < u := by
  by_contra! he
  have h : 0 ≤ 660/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert5 {u : ℝ} (hu : 0 < u) (hq : polyT u 7 0 0 (-1) ≤ 0) : 760/1000 < u := by
  by_contra! he
  have h : 0 ≤ 760/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 8,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 1),
    pow_pos hu 8]

set_option maxHeartbeats 700000 in
lemma sCert6 {u : ℝ} (hu : 0 < u) (hq : polyS u 0 1 0 ≤ 0) : 630/1000 < u := by
  by_contra! he
  have h : 0 ≤ 630/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert6 {u : ℝ} (hu : 0 < u) (hq : polyT u 9 0 1 (-1) ≤ 0) : 800/1000 < u := by
  by_contra! he
  have h : 0 ≤ 800/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 10,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 9),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 9) (pow_nonneg h 1),
    pow_pos hu 10]

set_option maxHeartbeats 700000 in
lemma sCert7 {u : ℝ} (hu : 0 < u) (hq : polyS u 0 1 1 ≤ 0) : 617/1000 < u := by
  by_contra! he
  have h : 0 ≤ 617/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert7 {u : ℝ} (hu : 0 < u) (hq : polyT u 9 0 1 1 ≤ 0) : 820/1000 < u := by
  by_contra! he
  have h : 0 ≤ 820/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 10,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 9),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 9) (pow_nonneg h 1),
    pow_pos hu 10]

set_option maxHeartbeats 700000 in
lemma sCert8 {u : ℝ} (hu : 0 < u) (hq : polyS u 1 (-1) (-1) ≤ 0) : 627/1000 < u := by
  by_contra! he
  have h : 0 ≤ 627/1000-u := sub_nonneg.mpr he
  unfold polyS at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 6,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 1),
    pow_pos hu 6]

set_option maxHeartbeats 700000 in
lemma tCert8 {u : ℝ} (hu : 0 < u) (hq : polyT u 8 1 (-1) (-1) ≤ 0) : 800/1000 < u := by
  by_contra! he
  have h : 0 ≤ 800/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 9,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 1),
    pow_pos hu 9]

set_option maxHeartbeats 700000 in
lemma tCert9 {u : ℝ} (hu : 0 < u) (hq : polyT u 8 1 (-1) 0 ≤ 0) : 810/1000 < u := by
  by_contra! he
  have h : 0 ≤ 810/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 9,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 1),
    pow_pos hu 9]

set_option maxHeartbeats 700000 in
lemma tCert10 {u : ℝ} (hu : 0 < u) (hq : polyT u 8 1 0 (-1) ≤ 0) : 810/1000 < u := by
  by_contra! he
  have h : 0 ≤ 810/1000-u := sub_nonneg.mpr he
  unfold polyT at hq
  norm_num at hq
  linarith only [hq,
    pow_nonneg h 9,
    mul_nonneg (pow_nonneg hu.le 1) (pow_nonneg h 8),
    mul_nonneg (pow_nonneg hu.le 2) (pow_nonneg h 7),
    mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg h 6),
    mul_nonneg (pow_nonneg hu.le 4) (pow_nonneg h 5),
    mul_nonneg (pow_nonneg hu.le 5) (pow_nonneg h 4),
    mul_nonneg (pow_nonneg hu.le 6) (pow_nonneg h 3),
    mul_nonneg (pow_nonneg hu.le 7) (pow_nonneg h 2),
    mul_nonneg (pow_nonneg hu.le 8) (pow_nonneg h 1),
    pow_pos hu 9]

end Rosler.Fiber

namespace Rosler.Fiber

variable {c : Dig} {s t : ℝ}

/-- At the negative root, a nonnegative eighth coefficient improves
the geometric lower bound on the tail starting in degree six. -/
lemma even_tail (hc : Valid c) (hs : 0 < s) (hs1 : s < 1) (h8 : 0 ≤ (c 7 : ℝ)) :
    -1 + (1-s)*s^2 ≤ (1-s)*val (cut c 5) (-s) := by
  have ha : |-s| < 1 := by rwa [abs_neg, abs_of_pos hs]
  have hp := sub_pos.mpr hs1
  have rc (i : ℕ) : val (cut c i) (-s) = (c i:ℝ) - s * val (cut c (i+1)) (-s) := by
    rw [val_rec (cut_ok hc i) ha,cut_succ,show cut c i 0 = c i by simp [cut]]
    ring
  have h := (abs_le.mp (val_bound (cut_ok hc 8) ha)).2
  rw [abs_neg, abs_of_pos hs] at h
  have h1 : (1-s)*val (cut c 8) (-s) ≤ 1 := by
    simpa [hp.ne'] using mul_le_mul_of_nonneg_left h hp.le
  rw [rc 5, rc 6, rc 7]
  linear_combination (1-s)*(abs_le.mp (digit_abs hc 5)).1 +
    ((1-s)*s)*(abs_le.mp (digit_abs hc 6)).2 + ((1-s)*s^2)*h8 + s^3*h1

set_option maxHeartbeats 550000 in
lemma negative_test (hc : Valid c) (hz : F c (-s) = 0)
    (hs : 0 < s) (hs1 : s < 1) (hd : (c 0 : ℝ) = -1) (he : (c 2 : ℝ) = 0)
    (h8 : 0 ≤ (c 7 : ℝ)) : polyS s (-1) 0 1 + (1-s)*s^8 ≤ 0 := by
  have ha : |-s| < 1 := by rwa [abs_neg,abs_of_pos hs]
  rw [F_val hc ha] at hz
  have rc (i : ℕ) : val (cut c i) (-s) = (c i:ℝ) - s * val (cut c (i+1)) (-s) := by
    rw [val_rec (cut_ok hc i) ha,cut_succ,show cut c i 0 = c i by simp [cut]]
    ring
  rw [← show cut c 0 = c by rfl,rc 0,rc 1,rc 2,rc 3,rc 4,hd,he] at hz
  have hp := sub_pos.mpr hs1
  unfold polyS
  linear_combination (1-s)*hz + s^6*(even_tail hc hs hs1 h8) +
    ((1-s)*s^2)*(abs_le.mp (digit_abs hc 1)).1 +
    ((1-s)*s^4)*(abs_le.mp (digit_abs hc 3)).1 +
    ((1-s)*s^5)*(abs_le.mp (digit_abs hc 4)).2

/-- The other sign costs at least twice the seventh power in the
derivative bound (before restoring the common power of the root). -/
lemma slope_improvement (hc : Valid c) (ht : 0 < t) (ht1 : t < 1) (h8 : (c 7 : ℝ) = -1) :
    -t + 2*t^2*(1-t)^2 ≤ delta (cut c 5) t 0 := by
  have hu : |t| < 1 := by rwa [abs_of_pos ht]
  have hp := sub_pos.mpr ht1
  have hv (i : ℕ) : (1-t)*val (cut c i) t ≤ 1 := by
    have h := (abs_le.mp (val_bound (cut_ok hc i) hu)).2
    rw [abs_of_pos ht] at h
    simpa [hp.ne'] using mul_le_mul_of_nonneg_left h hp.le
  have hs : (1-t)^2 * slope (cut c 7) t ≤ 1 := by
    have h := (abs_le.mp (slope_bound (cut_ok hc 7) hu)).2
    rw [abs_of_pos ht] at h
    simpa [inv_pow,hp.ne'] using mul_le_mul_of_nonneg_left h (sq_nonneg (1-t))
  unfold delta
  rw [Nat.cast_zero, zero_mul, slope_rec (cut_ok hc 5) hu, ← cut_succ,
    slope_rec (cut_ok hc 6) hu, ← cut_succ, val_rec (cut_ok hc 7) hu, ← cut_succ,
    show cut c 7 0 = c 7 by simp [cut], h8]
  linear_combination (t*(1-t)) * hv 6 + (t^3*(1-t)) * hv 8 + t^3 * hs

set_option maxHeartbeats 900000 in
lemma positive_test (hc : Valid c) (hz : F c t = 0)
    (ht : 0 < t) (ht1 : t < 1) (hn : ¬ Cross c t)
    (hd : (c 0 : ℝ) = -1) (he : (c 2 : ℝ) = 0)
    (hg : (c 4 : ℝ) = 1) (h8 : (c 7 : ℝ) = -1) :
    polyT t 6 (-1) 0 1 + 2*(1-t)^2*t^8 ≤ 0 := by
  have h0 := delta_start hc hz ht ht1 hn 5
  have h1 := mul_le_mul_of_nonneg_left (delta_two hc ht ht1 3 0 hd.ge) ht.le
  have h2 := mul_le_mul_of_nonneg_left (delta_two hc ht ht1 1 2 he.ge) (pow_nonneg ht.le 3)
  have h3 := mul_le_mul_of_nonneg_left (slope_improvement hc ht ht1 h8) (pow_nonneg ht.le 6)
  have h4 := delta_rec (cut_ok hc 4) (by rwa [abs_of_pos ht] : |t| < 1) 0
  rw [← cut_succ,show cut c 4 0 = c 4 by simp [cut],hg] at h4
  unfold polyT
  norm_num at h0 h1 h2 h4 ⊢
  linarith only [h0,h1,h2,h3,congrArg (fun z : ℝ => t^5*z) h4]

/-- Two prefix tests suffice even when the third coefficient vanishes.
If the fifth coefficient is positive, split again at degree eight. -/
lemma third_zero (hc : Valid c) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hx : F c (-s) = 0) (hy : F c t = 0) (hn : ¬ Cross c t)
    (hd : (c 0 : ℝ) = -1) (he : (c 2 : ℝ) = 0) (hp : s*t < 1/2) : False := by
  have bad {a b : ℝ} (ha : a < s) (hb : b < t) (ha0 : 0 < a) (h : 1/2 ≤ a*b) : False :=
    (not_lt.mpr h) (((mul_lt_mul_of_pos_left hb ha0).trans (mul_lt_mul_of_pos_right ha ht)).trans hp)
  by_cases h5 : c 4 ≤ 0
  · apply bad (sNonpos hs (testS hc hx hs hs1 hd.le he.le (by exact_mod_cast h5)))
      (tCoarse ht (testT hc hy ht ht1 hn 0 hd.ge he.ge (abs_le.mp (digit_abs hc 4)).1)) <;> norm_num
  have hg : (c 4 : ℝ) = 1 := by
    have := hc 4
    exact_mod_cast (show c 4 = 1 by omega)
  by_cases h8 : 0 ≤ c 7
  · apply bad (sEighth hs (negative_test hc hx hs hs1 hd he (by exact_mod_cast h8)))
      (tFifth ht (testT hc hy ht ht1 hn 0 hd.ge he.ge hg.ge)) <;> norm_num
  have hh : (c 7 : ℝ) = -1 := by
    have := hc 7
    exact_mod_cast (show c 7 = -1 by omega)
  apply bad (sCert1 hs (testS hc hx hs hs1 hd.le he.le hg.le))
    (tEighth ht (positive_test hc hy ht ht1 hn hd he hg hh)) <;> norm_num

end Rosler.Fiber

namespace Rosler.Fiber

variable {c : Dig} {s t : ℝ}

set_option maxHeartbeats 1700000 in
lemma big_touch (hc : Valid c) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hx : F c (-s) = 0) (hy : F c t = 0) (hn : ¬ Cross c t) (hp : s*t < 1/2) :
    81/100 < t := by
  have h0 := abs_le.mp (digit_abs hc 0)
  have h2 := abs_le.mp (digit_abs hc 2)
  have h4 := abs_le.mp (digit_abs hc 4)
  have split3 (i : ℕ) : (c i:ℝ) = -1 ∨ (c i:ℝ) = 0 ∨ (c i:ℝ) = 1 := by
    have h := hc i
    exact_mod_cast (show c i = -1 ∨ c i = 0 ∨ c i = 1 by omega)
  have bad {a b : ℝ} (ha : a < s) (hb : b < t) (ha0 : 0 < a) (h : 1/2 ≤ a*b) : False :=
    (not_lt.mpr h) (((mul_lt_mul_of_pos_left hb ha0).trans (mul_lt_mul_of_pos_right ha ht)).trans hp)
  rcases split3 0 with hd|hd|hd
  · rcases split3 2 with he|he|he
    · exfalso
      apply bad (sCert0 hs (testS hc hx hs hs1 hd.le he.le h4.2))
        (tCert0 ht (testT4 hc hy ht ht1 hn)) <;> norm_num
    · exfalso
      exact third_zero hc hs hs1 ht ht1 hx hy hn hd he hp
    · rcases le_or_gt (c 4:ℝ) (-1) with hg|hg
      · exfalso
        apply bad (sCert2 hs (testS hc hx hs hs1 hd.le he.le hg))
          (tCert2 ht (testT hc hy ht ht1 hn 0 hd.ge he.ge h4.1)) <;> norm_num
      · have hg0 : (0:ℝ) ≤ c 4 := by rcases split3 4 with h|h|h <;> linarith
        exfalso
        apply bad (sCert3 hs (testS hc hx hs hs1 hd.le he.le h4.2))
          (tCert3 ht (testT hc hy ht ht1 hn 1 hd.ge he.ge hg0)) <;> norm_num
  · rcases split3 2 with he|he|he
    · exfalso
      apply bad (sCert4 hs (testS hc hx hs hs1 hd.le he.le h4.2))
        (tCert4 ht (testT hc hy ht ht1 hn 0 hd.ge he.ge h4.1)) <;> norm_num
    · exfalso
      apply bad (sCert5 hs (testS hc hx hs hs1 hd.le he.le h4.2))
        (tCert5 ht (testT hc hy ht ht1 hn 1 hd.ge he.ge h4.1)) <;> norm_num
    · rcases le_or_gt (c 4:ℝ) 0 with hg|hg
      · exfalso
        apply bad (sCert6 hs (testS hc hx hs hs1 hd.le he.le hg))
          (tCert6 ht (testT hc hy ht ht1 hn 3 hd.ge he.ge h4.1)) <;> norm_num
      · have hg0 : (1:ℝ) ≤ c 4 := by rcases split3 4 with h|h|h <;> linarith
        exfalso
        apply bad (sCert7 hs (testS hc hx hs hs1 hd.le he.le h4.2))
          (tCert7 ht (testT hc hy ht ht1 hn 3 hd.ge he.ge hg0)) <;> norm_num
  · rcases lt_or_ge (c 2:ℝ) 0 with he|he
    · have he0 : (c 2:ℝ) ≤ -1 := by rcases split3 2 with h|h|h <;> linarith
      rcases lt_or_ge (c 4:ℝ) 0 with hg|hg
      · have hg0 : (c 4:ℝ) ≤ -1 := by rcases split3 4 with h|h|h <;> linarith
        exfalso
        apply bad (sCert8 hs (testS hc hx hs hs1 hd.le he0 hg0))
          (tCert8 ht (testT hc hy ht ht1 hn 2 hd.ge h2.1 h4.1)) <;> norm_num
      · linarith only [tCert9 ht (testT hc hy ht ht1 hn 2 hd.ge h2.1 hg)]
    · linarith only [tCert10 ht (testT hc hy ht ht1 hn 2 hd.ge he h4.1)]

end Rosler.Fiber

namespace Rosler.Fiber

variable {c : Dig} {s t x y : ℝ}

lemma limits (hs : 0 < s) (ht : 81/100 < t) (hp : s*t < 1/2) :
    s < 50/81 ∧ (1-s)⁻¹ - s⁻¹ ≤ 1 := by
  have hs' : s < 50/81 := by nlinarith
  have h1 : s < 1 := by linarith
  have h2 : s*s ≤ (50/81) * (50/81) :=
    mul_le_mul hs'.le hs'.le hs.le (by norm_num)
  refine ⟨hs',?_⟩
  have h3 := sub_pos.mpr h1
  field_simp
  linarith

lemma free_tail (hc : Valid c) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hx : F c (-s) = 0) (hy : F c t = 0) (hn : ¬ Cross c t) (hp : s*t < 1/2) :
    ∃ a, Valid a ∧ F a (-s) = 0 ∧ F a t = 0 ∧
      ∀ d : ℤ, |(d:ℝ)| = 1 → ¬ (∀ᶠ i in atTop, a i = d) := by
  have hta : |t| < 1 := by rwa [abs_of_pos ht]
  have hsa : |-s| < 1 := by rwa [abs_neg,abs_of_pos hs]
  have ht8 := big_touch hc hs hs1 ht ht1 hx hy hn hp
  have hhalf := root_half hc hsa hx
  rw [abs_neg,abs_of_pos hs] at hhalf
  have H : Param s t (1-s)⁻¹ (1+t)⁻¹ := ⟨hhalf,hs1,ht,ht1,
    mul_inv_cancel₀ (sub_pos.mpr hs1).ne',mul_inv_cancel₀ (by positivity)⟩
  have he : val (-c) (-s) = -s⁻¹ := by
    rw [val_neg,neg_inj]
    apply mul_left_cancel₀ hs.ne'
    rw [mul_inv_cancel₀ hs.ne']
    rw [F_val hc hsa] at hx
    linarith
  have hf : val (-c) t = t⁻¹ := by
    rw [val_neg]
    apply mul_left_cancel₀ ht.ne'
    rw [mul_inv_cancel₀ ht.ne']
    rw [F_val hc hta] at hy
    linarith
  have hg : val (-c) t + t*slope (-c) t = 0 := by
    rw [val_neg,slope_neg]
    linarith [touch_slope hc hta hy hn]
  exact H.produce (neg_ok hc) he hf (mul_inv_cancel₀ hs.ne')
    (mul_inv_cancel₀ ht.ne') hg (by linarith) (limits hs ht8 hp).2

end Rosler.Fiber

namespace Rosler

/-- The proposed edit has the opposite sign to values arbitrarily near the root. -/
def Pushes (a b : ℕ → ℤ) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ w : ℝ, |w-x| < η ∧ F a w * F b x < 0

def Rigid (x y : ℝ) : Prop :=
  ∀ a, Valid a → F a x = 0 → F a y = 0 →
    (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
      (0 < |z-x| → |z-x| < η → F a z ≠ 0) ∧
      (0 < |z-y| → |z-y| < η → F a z ≠ 0)) ∧
    ¬ (∃ᶠ n in atTop, ∃ b, (Valid b ∧ ∀ i, i ≠ n → b i = a i) ∧
      Pushes a b x ∧ Pushes a b y)

variable {x y : ℝ} {a b : ℕ → ℤ}

lemma Rigid.swap (h : Rigid x y) : Rigid y x := by
  intro a ha hy hx
  obtain ⟨⟨η,hη,hi⟩,hf⟩ := h a ha hx hy
  refine ⟨⟨η,hη,fun z => (hi z).symm⟩,fun he => hf (he.mono ?_)⟩
  rintro n ⟨b, hb, py, px⟩
  exact ⟨b,hb,px,py⟩

lemma Pushes.reflect (h : Pushes (flip a) b x) : Pushes a (flip b) (-x) := by
  intro η hη
  obtain ⟨u,hu,hs⟩ := h η hη
  refine ⟨-u, by rwa [neg_sub_neg,abs_sub_comm], ?_⟩
  rw [F_flip] at hs
  rwa [F_flip,neg_neg]

lemma Rigid.reflect (h : Rigid x y) : Rigid (-x) (-y) := by
  intro a ha hx hy
  obtain ⟨⟨η,hη,hi⟩,hf⟩ := h (flip a) (flip_valid ha)
    (by rwa [F_flip]) (by rwa [F_flip])
  refine ⟨⟨η,hη,fun z => ?_⟩,fun he => hf (he.mono ?_)⟩
  · have hz := hi (-z)
    have hx' : |-z-x| = |z- -x| := by rw [show -z-x = -(z- -x) by ring,abs_neg]
    have hy' : |-z-y| = |z- -y| := by rw [show -z-y = -(z- -y) by ring,abs_neg]
    rw [F_flip,neg_neg,hx',hy'] at hz
    exact hz
  · rintro n ⟨b,⟨hb,hn⟩,px,py⟩
    refine ⟨flip b,⟨flip_valid hb,fun i hne => ?_⟩,?_,?_⟩
    · simp only [flip,hn i hne]
    · simpa only [flip_flip,neg_neg] using
        (Pushes.reflect (a := flip a) (b := b) (x := -x) (by rwa [flip_flip]))
    · simpa only [flip_flip,neg_neg] using
        (Pushes.reflect (a := flip a) (b := b) (x := -y) (by rwa [flip_flip]))

lemma Cross.push (hx : Cross a x) (hb : F b x ≠ 0) : Pushes a b x := by
  intro η hη
  obtain ⟨l,r,hl,hr,hn,hp⟩ := hx η hη
  rcases lt_or_gt_of_ne hb with h|h
  · exact ⟨r,hr,mul_neg_of_pos_of_neg hp h⟩
  · exact ⟨l,hl,mul_neg_of_neg_of_pos hn h⟩

/-- A crossing at the first coordinate leaves the second one in control
of the sign of an edit. At a positive root there is no parity dependence. -/
lemma forced_sign (h : Rigid x y) (ha : Valid a) (hx : |x| < 1) (hy : |y| < 1)
    (nx : x ≠ 0) (py : 0 < y) (zx : F a x = 0) (zy : F a y = 0) (cx : Cross a x)
    (d : ℤ) (hd : d = 1 ∨ d = -1)
    (sign : ∀ η : ℝ, 0 < η → ∃ w, |w-y| < η ∧ F a w * (d:ℝ) < 0) :
    ∀ᶠ n in atTop, a n = d := by
  have no := (h a ha zx zy).2
  rw [Filter.Frequently, not_not] at no
  filter_upwards [no] with n hn
  by_contra ne
  apply hn
  have dd : -1 ≤ d ∧ d ≤ 1 := by omega
  refine ⟨change a n d, ⟨change_valid ha n dd,fun i hi => by simp [change,hi]⟩,
    cx.push ?_, ?_⟩
  · rw [F_change ha hx n dd,zx,zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm ne))) (pow_ne_zero _ nx)
  · intro η hη
    obtain ⟨w,hw,hs⟩ := sign η hη
    refine ⟨w,hw,?_⟩
    rw [F_change ha hy n dd,zy,zero_add,← mul_assoc]
    apply mul_neg_of_neg_of_pos _ (pow_pos py _)
    have bounds := ha n
    rcases hd with rfl|rfl
    · simp only [Int.cast_one,mul_one] at hs ⊢
      exact mul_neg_of_neg_of_pos hs (sub_pos.mpr (by exact_mod_cast (show a n < 1 by omega)))
    · simp only [Int.cast_neg,Int.cast_one] at hs ⊢
      exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr
        (by exact_mod_cast (show -1 < a n by omega)))

/-- Isolated zeros have nonzero neighbours arbitrarily close on at least
one side of the horizontal axis. Both signs would force incompatible tails. -/
lemma forces_tail (h : Rigid x y) (ha : Valid a) (hx : |x| < 1) (hy : |y| < 1)
    (nx : x ≠ 0) (py : 0 < y) (zx : F a x = 0) (zy : F a y = 0) (cx : Cross a x) :
    ¬ Cross a y ∧ ∃ d : ℤ, |(d:ℝ)| = 1 ∧ ∀ᶠ n in atTop, a n = d := by
  have up (hn : ∀ η : ℝ, 0 < η → ∃ w, |w-y| < η ∧ F a w < 0) :
      ∀ᶠ n in atTop, a n = 1 :=
    forced_sign h ha hx hy nx py zx zy cx 1 (Or.inl rfl) (by simpa using hn)
  have down (hp : ∀ η : ℝ, 0 < η → ∃ w, |w-y| < η ∧ 0 < F a w) :
      ∀ᶠ n in atTop, a n = -1 :=
    forced_sign h ha hx hy nx py zx zy cx (-1) (Or.inr rfl) (by simpa using hp)
  constructor
  · intro cy
    have h1 := up fun η hη => by
      obtain ⟨l,r,hl,_,hn,_⟩ := cy η hη
      exact ⟨l,hl,hn⟩
    have h2 := down fun η hη => by
      obtain ⟨l,r,_,hr,_,hp⟩ := cy η hη
      exact ⟨r,hr,hp⟩
    obtain ⟨n,hp,hn⟩ := (h1.and h2).exists
    omega
  · by_cases hn : ∀ η : ℝ, 0 < η → ∃ w, |w-y| < η ∧ F a w < 0
    · exact ⟨1,by norm_num,up hn⟩
    push Not at hn
    obtain ⟨r,hr,hn⟩ := hn
    obtain ⟨δ,hδ,hi⟩ := (h a ha zx zy).1
    refine ⟨-1,by norm_num,down ?_⟩
    intro η hη
    obtain ⟨u,hu,hub⟩ := exists_between (lt_min hη (lt_min hr hδ))
    have e : |y+u-y| = u := by rw [add_sub_cancel_left,abs_of_pos hu]
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hub
    obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
    exact ⟨y+u,by rwa [e],lt_of_le_of_ne (hn _ (by rwa [e]))
      ((hi _).2 (by rwa [e]) (by rwa [e])).symm⟩

end Rosler

namespace Rosler.Fiber

variable {s t x y : ℝ} {c : Dig}

/-- If the smaller root in modulus were a tangency, reflecting the series
would give a positive tangency of modulus greater than 0.81. -/
lemma small_cross (hc : Valid c) (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (ht1 : t < 1)
    (hx : F c (-s) = 0) (hy : F c t = 0) (hp : s*t < 1/2) : Cross c (-s) := by
  by_contra hn
  have hh : ¬ Cross (flip c) s := by
    intro h
    have h' := h.neg
    rw [flip_flip] at h'
    exact hn h'
  have h := big_touch (flip_valid hc) ht ht1 hs (hst.trans_lt ht1)
    (by rwa [F_flip,neg_neg]) (by rwa [F_flip]) hh (by rwa [mul_comm])
  nlinarith [mul_le_mul_of_nonneg_left hst hs.le]

/-- Under the restrictions in R2 every representation would have to end
in a constant extreme digit. Apply this also to the free representation. -/
lemma ordered_bound (hc : Valid c) (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (ht1 : t < 1)
    (hx : F c (-s) = 0) (hy : F c t = 0) (h : Rigid (-s) t) : 1/2 ≤ s*t := by
  by_contra! hp
  have hsa : |-s| < 1 := by rw [abs_neg,abs_of_pos hs]; exact hst.trans_lt ht1
  have hta : |t| < 1 := by rwa [abs_of_pos ht]
  have nx : -s ≠ 0 := neg_ne_zero.mpr hs.ne'
  have hn := (forces_tail h hc hsa hta nx ht hx hy
    (small_cross hc hs ht hst ht1 hx hy hp)).1
  obtain ⟨a,ha,h1,h2,free⟩ := free_tail hc hs (hst.trans_lt ht1) ht ht1 hx hy hn hp
  obtain ⟨d,hd,hconst⟩ := (forces_tail h ha hsa hta nx ht h1 h2
    (small_cross ha hs ht hst ht1 h1 h2 hp)).2
  exact free d hd hconst

lemma modulus_order (hc : Valid c) (hy : |y| < 1) (le : |x| ≤ |y|)
    (hp : x*y < 0) (zx : F c x = 0) (zy : F c y = 0) (h : Rigid x y) :
    1/2 ≤ |x*y| := by
  rw [abs_mul]
  rcases mul_neg_iff.mp hp with ⟨hx0,hy0⟩|⟨hx0,hy0⟩
  · rw [abs_of_pos hx0, abs_of_neg hy0] at le ⊢
    exact ordered_bound (flip_valid hc) hx0 (neg_pos.mpr hy0) le
      (by rwa [abs_of_neg hy0] at hy) (by rwa [F_flip,neg_neg]) (by rwa [F_flip,neg_neg]) h.reflect
  · rw [abs_of_neg hx0, abs_of_pos hy0] at le ⊢
    exact ordered_bound hc (neg_pos.mpr hx0) hy0 le (by rwa [abs_of_pos hy0] at hy)
      (by rwa [neg_neg]) zy (by rwa [neg_neg])

end Rosler.Fiber

open Rosler

theorem OMA.solution : OMA.R_arxiv_2411_06953_R2.H2 := by
  intro p hx hy _ hp pair hr ε he
  obtain ⟨c,hc,h1,h2⟩ := pair
  have rigid : Rigid p.1 p.2 := hr
  have bound : 1/2 ≤ |p.1*p.2| := by
    rcases le_total |p.1| |p.2| with h|h
    · exact Fiber.modulus_order hc hy h hp h1 h2 rigid
    · rw [mul_comm]
      exact Fiber.modulus_order hc hx h (by rwa [mul_comm]) h2 h1 rigid.swap
  obtain ⟨q,⟨hu,hv,hq⟩,hne,hd⟩ := area_near hx hy bound ε he
  exact ⟨q,hne,hd,hu,hv,hq⟩
