import OMAReductions.R_oeis_a139004_R1_H3_R1
import Mathlib

/-!
# A single recurrent phase with irrational logarithmic multiplier suffices

The estimates on integer roots and factorials are shared with the
first stage of the A139004 argument. We build on the dyadic correction
from wzwzwz9394's desk note 2469902. The exit and transfer arguments
below also cover nondyadic mantissas.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace Return139
open Filter Topology Set
abbrev T := AddCircle (1 : ℝ)
def Omega (p : T) : Set T := ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
end Return139
namespace Return139
open Filter Topology Set Real OMA.S_oeis_a139004
noncomputable section

def L (x : ℝ) := logb 2 (logb 2 x)
def tower (t : ℝ) := (2 : ℝ)^((2:ℝ)^t)

def K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}

theorem closedK : IsClosed K := isClosed_iInter fun _ => isClosed_closure

lemma tower_pos (t : ℝ) : 0 < tower t := by unfold tower; positivity

lemma towerL {b : ℕ} (h : 2 ≤ b) : tower (L b) = b := by
  have h' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  unfold tower L
  rw [Real.rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) h'),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

lemma tower_next (t : ℝ) : tower (t+1) = tower t ^ 2 := by
  unfold tower
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]

lemma lower_one {t : ℝ} (h : Reach ⌊tower (t+1)⌋₊) : Reach ⌊tower t⌋₊ := by
  apply Reach.sqrt at h
  rw [tower_next] at h
  suffices e : Nat.sqrt ⌊tower t ^ 2⌋₊ = ⌊tower t⌋₊ by rwa [e] at h
  have h0 := (tower_pos t).le
  symm
  apply Nat.eq_of_le_of_lt_succ
  · rw [← Nat.lt_succ_iff, Nat.sqrt_lt, Nat.floor_lt (sq_nonneg _)]
    push_cast
    nlinarith [Nat.lt_floor_add_one (tower t)]
  · rw [Nat.lt_succ_iff, Nat.le_sqrt, Nat.le_floor_iff (sq_nonneg _)]
    push_cast
    nlinarith [Nat.floor_le h0]

lemma lower {x y : ℝ} (hx : Reach ⌊tower x⌋₊) (eq : (y : T) = (x : T)) (le : y ≤ x) :
    Reach ⌊tower y⌋₊ := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp eq)
  have he : (k : ℝ) = -y + x := by simpa using hk
  have hk0 : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have hxy : x = y + (k.toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
    linarith
  rw [hxy] at hx
  clear hxy hk hk0 he
  generalize k.toNat = m at hx
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc] at hx
    exact ih (lower_one hx)

lemma lift_closure {p : Set T} {t : ℝ} (ht : (t : T) ∈ closure p) :
    t ∈ closure ((fun x : ℝ => (x : T)) ⁻¹' p) := by
  have h : IsOpenMap (fun x : ℝ => (x : T)) := QuotientAddGroup.isOpenMap_coe
  exact h.preimage_closure_subset_closure_preimage ht

theorem near {t : ℝ} (ht : (t : T) ∈ K) :
    ∃ b : ℕ, Reach b ∧ |(b : ℝ) - tower t| ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (lift_closure ((mem_iInter.mp ht) m))
  have hl : Tendsto (fun n => tower (s n)) atTop (𝓝 (tower t)) := by
    exact (show Continuous tower by unfold tower; fun_prop (disch := norm_num)).continuousAt.tendsto.comp lim
  obtain ⟨i,hi,hlt,hgt⟩ := ((lim.eventually (gt_mem_nhds hm)).and
    ((hl.eventually (gt_mem_nhds (Nat.lt_floor_add_one (tower t)))).and
     (hl.eventually (lt_mem_nhds (show (⌊tower t⌋₊:ℝ) - 1 < tower t by
       linarith [Nat.floor_le (tower_pos t).le]))))).exists
  obtain ⟨b,hb,h2,hbig,he⟩ := hs i
  have hr : Reach ⌊tower (L b)⌋₊ := by rw [towerL h2, Nat.floor_natCast]; exact hb
  have h1 : ⌊tower (s i)⌋₊ ≤ ⌊tower t⌋₊ := Nat.lt_succ_iff.mp
    ((Nat.floor_lt (tower_pos _).le).mpr (by push_cast; exact hlt))
  have h2' : ⌊tower t⌋₊ ≤ ⌊tower (s i)⌋₊ + 1 := by
    by_contra! h
    have hh : (⌊tower (s i)⌋₊:ℝ)+2 ≤ (⌊tower t⌋₊:ℝ) := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one (tower (s i))]
  have hh : (⌊tower (s i)⌋₊:ℝ) ≤ (⌊tower t⌋₊:ℝ) := by exact_mod_cast h1
  by_cases e : tower t = ⌊tower t⌋₊
  · refine ⟨⌊tower (s i)⌋₊,lower hr he.symm (le_trans hi.le hbig), ?_⟩
    have hh' : (⌊tower t⌋₊:ℝ) ≤ (⌊tower (s i)⌋₊:ℝ)+1 := by exact_mod_cast h2'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have l := lt_of_le_of_ne (Nat.floor_le (tower_pos t).le) (Ne.symm e)
  obtain ⟨j,hj,hjl,hju⟩ := ((lim.eventually (gt_mem_nhds hm)).and
    ((hl.eventually (lt_mem_nhds l)).and (hl.eventually (gt_mem_nhds (Nat.lt_floor_add_one (tower t)))))).exists
  obtain ⟨b',hr',h2'',hb',he'⟩ := hs j
  have hy : Reach ⌊tower (s j)⌋₊ := lower (x:=L b') (by rw [towerL h2'', Nat.floor_natCast]; exact hr') he'.symm (le_trans hj.le hb')
  rw [(Nat.floor_eq_iff (tower_pos _).le).mpr ⟨hjl.le,hju⟩] at hy
  exact ⟨_,hy,abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (tower t)], by linarith⟩⟩

theorem inK {b : ℕ → ℕ} {u : T} (hr : ∀ᶠ i in atTop, Reach (b i))
    (hb : Tendsto b atTop atTop)
    (hu : Tendsto (fun i => (L (b i) : T)) atTop (𝓝 u)) : u ∈ K := by
  have ht : Tendsto (fun i => L (b i)) atTop atTop := by
    have hl := Real.tendsto_logb_atTop (b := 2) (by norm_num)
    exact hl.comp (hl.comp (tendsto_natCast_atTop_atTop.comp hb))
  refine mem_iInter.mpr fun n => isClosed_closure.mem_of_tendsto hu ?_
  filter_upwards [hr, hb.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (n:ℝ))] with i hi h2 h3
  exact subset_closure ⟨b i,hi,h2,h3,rfl⟩

def c : ℝ := 1 / Real.log 2

lemma log_ratio : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero

theorem fac_log :
    Tendsto (fun n : ℕ => logb 2 (n.factorial : ℝ) / n - logb 2 (n : ℝ)) atTop (𝓝 (-c)) := by
  have ha := (Real.continuousAt_log (x := √π) (by positivity)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => log (2 * (n : ℝ)) / n) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := log 2)).div_atTop hn).add (log_ratio.comp hn)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply]
    rw [log_mul (by norm_num) (by positivity), add_div]
  have hl := (((ha.div_atTop hn).add (hb.const_mul (1/2))).sub
    (tendsto_const_nhds (x := (1:ℝ)))).div_const (log 2)
  simp only [mul_zero, add_zero, zero_sub, neg_div] at hl
  unfold c
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, logb]
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  have hnz : (n : ℝ) ≠ 0 := by positivity
  have hlz : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp
  ring

theorem fac_zoom {Y : ℕ → ℝ} {b : ℕ → ℕ} (hY : Tendsto Y atTop atTop)
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1) :
    Tendsto (fun n => logb 2 ((b n).factorial : ℝ) / (2 : ℝ) ^ Y n - Y n)
      atTop (𝓝 (-c)) := by
  let X := fun n => (2 : ℝ) ^ Y n
  have hX : Tendsto X atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hY
  have hb' : ∀ᶠ n in atTop, |(b n : ℝ) - X n| ≤ 1 := hb
  have hbR : Tendsto (fun i => (b i : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hb', hX.eventually (eventually_ge_atTop (z+1))] with n hh hz
    change z ≤ (b n : ℝ)
    linarith [(abs_le.mp hh).1]
  have hbN : Tendsto b atTop atTop := tendsto_natCast_atTop_iff.mp hbR
  have pos (i : ℕ) : 0 < X i := by unfold X; positivity
  have shrink {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun i => ((b i : ℝ) - X i) * f i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hf.norm.trans_eq (by simp))
    filter_upwards [hb'] with n hh
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  have ratio : Tendsto (fun i => (b i : ℝ) / X i) atTop (𝓝 1) := by
    have h := (shrink hX.inv_tendsto_atTop).add_const 1
    rw [zero_add] at h
    apply h.congr
    intro i
    have := pos i
    simp only [Pi.inv_apply]
    field_simp
    ring
  have lratio : Tendsto (fun i => logb 2 ((b i : ℝ) / X i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_logb (b:=2) (x:=1) one_ne_zero).tendsto.comp ratio
  have hs := (log_ratio.comp hX).div_const (Real.log 2)
  rw [zero_div] at hs
  have small := shrink hs
  have h := (((fac_log.comp hbN).add lratio).mul ratio).add small
  simp only [add_zero, mul_one] at h
  apply h.congr'
  filter_upwards [hbR.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  have e : logb 2 (X i) = Y i := Real.logb_rpow (by norm_num) (by norm_num)
  rw [logb_div hi.ne' (pos i).ne']
  change _ = _ / X i - Y i
  rw [← e]
  have := pos i
  have hlz : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold logb
  field_simp
  ring

lemma cont_cast : Continuous (fun t : ℝ => (t : T)) := AddCircle.continuous_mk' _
lemma cast_nat (n : ℕ) : ((n : ℝ) : T) = 0 := by
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨n, by simp⟩

lemma grow {Y : ℕ → ℝ} {b : ℕ → ℕ} (hY : Tendsto Y atTop atTop)
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1) :
    Tendsto b atTop atTop := by
  have hx := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hY
  apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hb, hx.eventually (eventually_ge_atTop (z+1))] with i h hi
  change z+1 ≤ (2:ℝ)^Y i at hi
  change z ≤ (b i:ℝ)
  linarith [(abs_le.mp h).1]

lemma log_perturb {X Y : ℕ → ℝ} {d : ℝ} (hY : Tendsto Y atTop atTop)
    (he : Tendsto (fun n => X n - Y n) atTop (𝓝 d)) :
    Tendsto (fun n => logb 2 (X n) - logb 2 (Y n)) atTop (𝓝 0) := by
  have ht := (he.div_atTop hY).add_const 1
  rw [zero_add] at ht
  have hr : Tendsto (fun i => X i / Y i) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [hY.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
    ring
  have hs : Tendsto (fun i => logb 2 (X i / Y i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_logb (b:=2) (x:=1) one_ne_zero).tendsto.comp hr
  apply hs.congr'
  filter_upwards [hY.eventually (eventually_gt_atTop 0),hr.eventually (lt_mem_nhds zero_lt_one)]
    with i hi he'
  have := ne_of_gt he'
  have hx : X i ≠ 0 := fun h => this (by rw [h,zero_div])
  exact logb_div hx hi.ne'

lemma zoom {Y : ℕ → ℝ} {b : ℕ → ℕ} {u : T} (hY : Tendsto Y atTop atTop)
    (hr : ∀ᶠ n in atTop, Reach (b n))
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1)
    (hu : Tendsto (fun i => ((Y i + logb 2 (Y i) : ℝ) : T)) atTop (𝓝 u)) :
    u ∈ K := by
  have hbt := grow hY hb
  have hf : Tendsto (fun i => (b i).factorial) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.self_le_factorial (b i)) hbt
  refine inK (b := fun i => (b i).factorial) (hr.mono fun _ h => .fact h) hf ?_
  have hd := log_perturb (X:=fun i => logb 2 ((b i).factorial:ℝ) / (2:ℝ)^Y i)
    hY (fac_zoom hY hb)
  have he := hu.add (cont_cast.continuousAt.tendsto.comp hd)
  simp only [AddCircle.coe_zero, add_zero] at he
  apply he.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 1)] with i h
  have hx : 0 < logb 2 ((b i).factorial:ℝ) := Real.logb_pos (by norm_num)
    (by exact_mod_cast h)
  simp only [Function.comp_apply]
  rw [← AddCircle.coe_add, Real.logb_div hx.ne' (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  unfold L
  congr 1
  ring

lemma add_big {f g : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop (𝓝 a)) : Tendsto (fun n => f n + g n) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [hf.eventually (eventually_ge_atTop (z-a+1)),
    hg.eventually (lt_mem_nhds (show a-1 < a by linarith))] with i h h'
  linarith

lemma prod_scale {j : ℕ → ℕ} {t : ℕ → ℝ} {a : ℝ} (hj : Tendsto j atTop atTop)
    (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => (2 : ℝ)^(j n) * (2:ℝ)^(t n)) atTop atTop := by
  have hh : Tendsto (fun i => (j i : ℝ) + t i) atTop atTop :=
    add_big (tendsto_natCast_atTop_atTop.comp hj) ht
  apply ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hh).congr
  intro i
  simp only [Function.comp_apply, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]

lemma scale_log (j : ℕ) (t : ℝ) : logb 2 ((2:ℝ)^j * (2:ℝ)^t) = j + t := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.logb_rpow (by norm_num) (by norm_num)]

lemma scale_cast (j : ℕ) (t : ℝ) :
    (((2:ℝ)^j * (2:ℝ)^t : ℝ) : T) = (2^j:ℕ) • (((2:ℝ)^t:ℝ) : T) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  push_cast
  rfl

theorem mag {j : ℕ → ℕ} {t : ℕ → ℝ} {a : ℝ} {z : T}
    (hj : Tendsto j atTop atTop) (ht : Tendsto t atTop (𝓝 a))
    (hm : ∀ i, (t i : T) ∈ K)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^t i : ℝ) : T)) atTop (𝓝 z)) :
    (a : T) + z ∈ K := by
  have h (i : ℕ) := near (t:=(j i:ℝ)+t i) (by rw [AddCircle.coe_add,cast_nat,zero_add]; exact hm i)
  choose b hr he using h
  refine zoom (prod_scale hj ht) (Eventually.of_forall hr) (Eventually.of_forall ?_) ?_
  · intro i
    simpa only [tower, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast] using he i
  apply ((cont_cast.continuousAt.tendsto.comp ht).add hz).congr
  intro i
  rw [scale_log, AddCircle.coe_add, AddCircle.coe_add, cast_nat, zero_add,add_comm]
  rfl

lemma omega_step {t : ℝ} (ht : (t:T) ∈ K) {z : T}
    (hz : z ∈ Omega (((2:ℝ)^t:ℝ) : T)) : (t:T) + z ∈ K := by
  have h (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ dist ((2^k:ℕ) • (((2:ℝ)^t:ℝ):T)) z < 1 / ((i:ℝ)+1) := by
    obtain ⟨_,⟨k,hk,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hz i)
      (1 / ((i:ℝ)+1)) (by positivity)
    exact ⟨k,hk,by rw [dist_comm]; exact hd⟩
  choose j hj he using h
  refine mag (t:=fun _ => t) (j:=j) (tendsto_atTop_mono hj tendsto_id)
    tendsto_const_nhds (fun _ => ht) ?_
  simp only [scale_cast]
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (he i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma down_zoom {X : ℕ → ℝ} {u : T} (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ i in atTop, Reach ⌊(2:ℝ)^X i⌋₊)
    (hu : Tendsto (fun i => ((X i + logb 2 (X i) : ℝ) : T)) atTop (𝓝 u)) :
    u ∈ K := by
  refine zoom hX hr (Eventually.of_forall fun i => ?_) hu
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((2:ℝ)^X i)],
    by linarith [Nat.floor_le (show 0 ≤ (2:ℝ)^X i by positivity)]⟩

lemma lowered {h b : ℕ} (hr : Reach b) (hb : 2 ≤ b) {y : ℝ} (hy : 0 < y)
    (he : (y:T) = 0) :
    Reach ⌊(2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^y / (2:ℝ)^h)⌋₊ := by
  have hl : 0 < logb 2 (b:ℝ) := Real.logb_pos (by norm_num)
    (by exact_mod_cast (show 1 < b by omega))
  have ee : tower (L b - y - h) = (2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^y / (2:ℝ)^h) := by
    unfold tower L
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_logb (by norm_num) (by norm_num) hl, Real.rpow_natCast]
  rw [← ee]
  refine lower (x:=L b) ?_ ?_ (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  · rw [towerL hb,Nat.floor_natCast]
    exact hr
  rw [AddCircle.coe_sub,AddCircle.coe_sub,he,cast_nat,sub_zero,sub_zero]

theorem dyadic {t : ℝ} (ht : (t:T) ∈ K) {m : ℕ}
    (hm : (2^m:ℕ) • (((2:ℝ)^t : ℝ):T) = 0) (h : ℕ) :
    (t:T) + ((-c / (2:ℝ)^h : ℝ) : T) ∈ K := by
  let Y := fun i : ℕ => (2:ℝ)^i * (2:ℝ)^t
  have hY : Tendsto Y atTop atTop := prod_scale tendsto_id tendsto_const_nhds
  have hy (i : ℕ) : 0 < Y i := by unfold Y; positivity
  have hy0 (i : ℕ) (hi : m ≤ i) : (Y i : T) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold Y
    rw [scale_cast,add_comm,pow_add,mul_smul,hm,smul_zero]
  have hn (i : ℕ) := near (t:=(i:ℝ)+t) (by rw [AddCircle.coe_add,cast_nat,zero_add]; exact ht)
  choose b hr he using hn
  have hb : ∀ᶠ i in atTop, |(b i : ℝ) - (2:ℝ)^Y i| ≤ 1 :=
    Eventually.of_forall fun i => by
      simpa only [tower,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] using he i
  let X := fun i => logb 2 ((b i).factorial : ℝ) / (2:ℝ)^Y i / (2:ℝ)^h
  let V := fun i => Y i / (2:ℝ)^h
  have hV : Tendsto V atTop atTop := hY.atTop_div_const (by positivity)
  have he' : Tendsto (fun i => X i - V i) atTop (𝓝 (-c / (2:ℝ)^h)) := by
    simpa only [X,V,sub_div] using (fac_zoom hY hb).div_const ((2:ℝ)^h)
  have hX : Tendsto X atTop atTop := (add_big hV he').congr (by intro i; ring)
  refine down_zoom hX ?_ ?_
  · filter_upwards [eventually_ge_atTop m, (grow hY hb).eventually (eventually_ge_atTop 2)]
      with i hi hi'
    exact lowered (h:=h) (.fact (hr i)) (hi'.trans (Nat.self_le_factorial _)) (hy i) (hy0 i hi)
  have hp := log_perturb hV he'
  have hg := (cont_cast.continuousAt.tendsto.comp he').add (cont_cast.continuousAt.tendsto.comp hp)
  simp only [AddCircle.coe_zero,add_zero] at hg
  apply ((tendsto_const_nhds (x:=(t:T))).add hg).congr'
  filter_upwards [eventually_ge_atTop (m+h)] with i hi
  have hv : V i = (2:ℝ)^(i-h) * (2:ℝ)^t := by
    unfold V Y
    rw [show (2:ℝ)^i = 2^(i-h) * 2^h by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  have ev : (V i : T) = 0 := by rw [hv]; exact hy0 (i-h) (by omega)
  have el : (logb 2 (V i) : T) = (t:T) := by
    rw [hv,scale_log,AddCircle.coe_add,cast_nat,zero_add]
  simp only [Function.comp_apply, AddCircle.coe_add, AddCircle.coe_sub, ev, el]
  abel


private lemma return97 {p : T} (hp : (0:T) ∈ Omega p) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun i => (2^j i : ℕ) • p) atTop (𝓝 0) := by
  have h (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ dist ((2^k:ℕ) • p) 0 < 1 / ((i:ℝ)+1) := by
    obtain ⟨_,⟨k,hk,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hp i)
      (1 / ((i:ℝ)+1)) (by positivity)
    exact ⟨k,hk,by rw [dist_comm]; exact hd⟩
  choose j hj he using h
  refine ⟨j, tendsto_atTop_mono hj tendsto_id, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (he i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private lemma scaled97 (p : T) (hp : p ≠ 0) :
    ∃ (m : ℕ) (d : ℝ), 1/2 ≤ |d| ∧ |d| ≤ 1 ∧ |d| = (2:ℝ)^m * ‖p‖ ∧
      ∀ h : ℕ, h ≤ m → ((d / (2:ℝ)^h : ℝ) : T) = (2^(m-h):ℕ) • p := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  let y := x - (round x : ℝ)
  have he : (↑y : T) = ↑x := by
    have hi : (↑(↑(round x) : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
    rw [show y = x - (round x : ℝ) from rfl, AddCircle.coe_sub, hi, sub_zero]
  have hy : ‖(↑x : T)‖ = |y| := by simp [AddCircle.norm_eq, y]
  have hpos : 0 < |y| := hy ▸ norm_pos_iff.mpr hp
  have hle : |y| ≤ 1 := by
    rw [← hy]
    exact (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero).trans (by norm_num)
  obtain ⟨m,hl,hu⟩ := exists_nat_pow_near ((one_le_div hpos).mpr hle)
    (by norm_num : (1:ℝ) < 2)
  have h1 := (le_div_iff₀ hpos).mp hl
  have h2 := (div_lt_iff₀ hpos).mp hu
  rw [pow_succ] at h2
  have e : |(2:ℝ)^m * y| = 2^m * |y| :=
    by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)]
  refine ⟨m, 2^m * y, by rw [e]; linarith, e.le.trans h1, ?_, ?_⟩
  · change |(2:ℝ)^m * y| = 2^m * ‖(↑x:T)‖
    rw [hy,e]
  · intro h hh
    change ((2^m * y / 2^h : ℝ) : T) = (2^(m-h):ℕ) • (↑x:T)
    rw [← he, ← AddCircle.coe_nsmul,nsmul_eq_mul]
    push_cast
    congr 1
    rw [show (2:ℝ)^m = 2^(m-h)*2^h by rw [← pow_add,Nat.sub_add_cancel hh]]
    field_simp

private lemma exit97 {p : T} (hp : (0:T) ∈ Omega p)
    (hn : ¬∃ k : ℕ, (2^k:ℕ) • p = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ h : ℕ, ((d / (2:ℝ)^h : ℝ) : T) ∈ Omega p := by
  obtain ⟨j,hj,h0⟩ := return97 hp
  choose m d hl hu he hw using fun i =>
    scaled97 ((2^j i : ℕ) • p) (fun h => hn ⟨j i,h⟩)
  have hd (i : ℕ) : d i ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (hu i)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hd
  have ha0 : (1:ℝ)/2 ≤ |a| := le_of_tendsto_of_tendsto
    tendsto_const_nhds ha.abs (Eventually.of_forall fun i => hl (φ i))
  refine ⟨a, abs_pos.mp (by linarith), fun h => ?_⟩
  have hm : ∀ᶠ i in atTop, h ≤ m i := by
    have hz := (h0.norm.const_mul ((2:ℝ)^h))
    rw [norm_zero, mul_zero] at hz
    filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with i hi
    by_contra! hlt
    have hg := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt.le) (norm_nonneg ((2^j i:ℕ) • p))
    exact hi.not_ge ((hl i).trans ((he i).le.trans hg))
  refine mem_iInter.mpr fun n => isClosed_closure.mem_of_tendsto
    ((cont_cast.tendsto _).comp (ha.div_const ((2:ℝ)^h))) ?_
  filter_upwards [hφ.tendsto_atTop.eventually hm,
    (hj.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop n)] with i hi hi'
  apply subset_closure
  refine ⟨m (φ i)-h+j (φ i), le_add_left (show n ≤ j (φ i) from hi'), ?_⟩
  simp only [Function.comp_apply,pow_add,mul_smul,hw _ _ hi]

private lemma geometric97 {t : ℝ} (ht : (t:T) ∈ K) (hp : (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ h : ℕ, (t:T) + ((d / (2:ℝ)^h : ℝ) : T) ∈ K := by
  by_cases hn : ∃ k : ℕ, (2^k:ℕ) • (((2:ℝ)^t : ℝ):T) = 0
  · obtain ⟨m,hm⟩ := hn
    exact ⟨-c, neg_ne_zero.mpr (one_div_pos.mpr (Real.log_pos (by norm_num))).ne', dyadic ht hm⟩
  obtain ⟨d,hd,hh⟩ := exit97 hp hn
  exact ⟨d,hd,fun h => omega_step ht (hh h)⟩

private lemma transfer97 {t a : ℝ} (ha : a ≠ 0)
    (hp : (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T))
    (hw : ∀ h : ℕ, (t:T) + ((a / (2:ℝ)^h : ℝ) : T) ∈ K) (m : ℤ) :
    (t:T) + ((a * ((2:ℝ)^t * log 2) * (2:ℝ)^m : ℝ) : T) ∈ K := by
  obtain ⟨j,hj,h0⟩ := return97 hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.eventually (eventually_ge_atTop m.toNat))
  let J := fun i : ℕ => j (N+i)
  have ht : Tendsto (fun i : ℕ => N+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  have hJ : Tendsto J atTop atTop := hj.comp ht
  have hz : Tendsto (fun i => (((2:ℝ)^J i * (2:ℝ)^t : ℝ):T)) atTop (𝓝 0) := by
    simp only [scale_cast]
    exact h0.comp ht
  let b := a * (2:ℝ)^m
  have hb : b ≠ 0 := mul_ne_zero ha (by positivity)
  let v := fun i : ℕ => b / (2:ℝ)^J i
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hJ)
  have hv' : Tendsto v atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun i => div_ne_zero hb (by positivity)⟩
  have ht' : Tendsto (fun i => t + v i) atTop (𝓝 t) := by
    simpa only [add_zero] using hv.const_add t
  refine mag hJ ht' (fun i => ?_) ?_
  · have hm : m ≤ (J i : ℤ) := by
      have hh : m.toNat ≤ J i := hN _ (Nat.le_add_right _ _)
      omega
    have e : v i = a / (2:ℝ)^((J i : ℤ)-m).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),zpow_sub₀ (by norm_num),zpow_natCast]
      dsimp [v,b]
      field_simp
    rw [AddCircle.coe_add,e]
    exact hw _
  · have hder : HasDerivAt (fun x : ℝ => (2:ℝ)^x) ((2:ℝ)^t * log 2) t := by
      simpa only [mul_one,mul_comm (log (2:ℝ)) ((2:ℝ)^t)] using
        (hasDerivAt_id' t).const_rpow (by norm_num : (0:ℝ) < 2)
    have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hder).comp hv').const_mul b
    have hl : Tendsto (fun i => (2:ℝ)^J i * ((2:ℝ)^(t+v i) - (2:ℝ)^t)) atTop
        (𝓝 (a * ((2:ℝ)^t * log 2) * (2:ℝ)^m)) := by
      rw [show a * ((2:ℝ)^t * log 2) * (2:ℝ)^m = b * ((2:ℝ)^t * log 2) by unfold b; ring]
      apply hlim.congr
      intro i
      simp only [Function.comp_apply,smul_eq_mul,v]
      field_simp
    have H := hz.add ((cont_cast.tendsto _).comp hl)
    rw [zero_add] at H
    exact H.congr fun i => by simp only [Function.comp_apply,← AddCircle.coe_add,mul_sub]; ring_nf

private lemma propagate97 {t a : ℝ} (ha : a ≠ 0)
    (hp : (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T))
    (hw : ∀ h : ℕ, (t:T) + ((a / (2:ℝ)^h : ℝ) : T) ∈ K) (n : ℕ) (m : ℤ) :
    (t:T) + ((a * ((2:ℝ)^t * log 2)^(n+1) * (2:ℝ)^m : ℝ) : T) ∈ K := by
  let l := (2:ℝ)^t * log 2
  have lp : 0 < l := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hall (j : ℕ) : ∀ h : ℕ, (t:T) + ((a * l^j / (2:ℝ)^h : ℝ) : T) ∈ K := by
    induction j with
    | zero => simpa only [pow_zero,mul_one] using hw
    | succ k ih =>
      intro h
      have ht := transfer97 (mul_ne_zero ha (pow_ne_zero k lp.ne')) hp ih (-(h:ℤ))
      rw [zpow_neg,zpow_natCast,← div_eq_mul_inv] at ht
      rw [pow_succ,← mul_assoc]
      exact ht
  change (t:T) + ((a * l^(n+1) * (2:ℝ)^m : ℝ) : T) ∈ K
  rw [pow_succ,← mul_assoc]
  exact transfer97 (mul_ne_zero ha (pow_ne_zero n lp.ne')) hp (hall n) m

private lemma dense97 {t a l : ℝ} (hl : 0 < l)
    (hi : Irrational (logb 2 l))
    (hm : ∀ (n : ℕ) (m : ℤ), (t:T) + ((a*l^(n+1)*(2:ℝ)^m : ℝ):T) ∈ K) (y : ℝ) :
    (t:T) + ((a*l*(2:ℝ)^y : ℝ):T) ∈ K := by
  let f : ℕ → T := fun n => n • ((logb 2 l : ℝ):T)
  have hd : DenseRange f := denseRange_zsmul_iff_nsmul.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using hi))
  let g : ℝ → T := fun x => (t:T) + ((a*l*(2:ℝ)^x : ℝ):T)
  have hc : Continuous g := continuous_const.add (cont_cast.comp
    (show Continuous fun x : ℝ => a*l*(2:ℝ)^x by fun_prop (disch := norm_num)))
  have hy : y ∈ closure ((fun x : ℝ => (x:T)) ⁻¹' Set.range f) :=
    lift_closure (hd (y:T))
  have hs : ((fun x : ℝ => (x:T)) ⁻¹' Set.range f) ⊆ g ⁻¹' K := by
    rintro x ⟨n,hx⟩
    have he : (((n:ℝ) * logb 2 l : ℝ):T) = (x:T) := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      exact hx
    obtain ⟨m,hm'⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp he)
    have hmx : (m:ℝ) = -((n:ℝ)*logb 2 l)+x := by simpa using hm'
    have hxx : x = (n:ℝ)*logb 2 l + (m:ℝ) := by linarith
    change (t:T) + ((a*l*(2:ℝ)^x : ℝ):T) ∈ K
    rw [hxx,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_intCast,
      ← Real.logb_pow,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [show a*l*(l^n*(2:ℝ)^m) = a*l^(n+1)*(2:ℝ)^m by ring]
    exact hm n m
  exact closure_minimal hs (closedK.preimage hc) hy

theorem returning_full {t : ℝ} (ht : (t:T) ∈ K)
    (hp : (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T))
    (hi : Irrational (logb 2 ((2:ℝ)^t * log 2))) : K = Set.univ := by
  obtain ⟨a,ha,hw⟩ := geometric97 ht hp
  let l := (2:ℝ)^t * log 2
  have hl : 0 < l := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have he := dense97 hl hi (propagate97 ha hp hw)
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  have hs : ∃ k : ℤ, 0 < (x - t + (k:ℝ))/(a*l) := by
    rcases lt_or_gt_of_ne ha with hn|hn
    · obtain ⟨k,hk⟩ := exists_int_lt (t-x)
      exact ⟨k,div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hn hl)⟩
    · obtain ⟨k,hk⟩ := exists_int_gt (t-x)
      exact ⟨k,div_pos (by linarith) (mul_pos hn hl)⟩
  obtain ⟨k,hk⟩ := hs
  have H := he (logb 2 ((x-t+(k:ℝ))/(a*l)))
  have hk0 : (((k:ℝ):ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) hk,mul_div_cancel₀ _ (mul_ne_zero ha hl.ne'),
    AddCircle.coe_add,hk0,add_zero,AddCircle.coe_sub,add_sub_cancel] at H
  exact H

end
end Return139

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R1.H2 := by
  rintro ⟨t, ht, hp, hi⟩
  exact Return139.returning_full (t := t) ht hp hi
