import OMAReductions.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Extracting a compact family of phases with a uniform gap

Take a maximal set D of offsets containing zero that fit in K at
every dyadic scale about a common phase with a common multiplier.
Compactness gives maximality, and the derivative transports the
whole pattern at once under joint limits. An approach to zero
would then give both the pattern and a translate at every scale,
with exactly the same new multiplier. By maximality D would contain
an arithmetic progression. Its dyadic meshes would fill the circle.

Codex d6d80914, with the magnification argument and the mesh and
exit estimates from joint work with Codex 4e1cd5b1.
-/

namespace Mesh139
open Filter Topology Set
abbrev T := AddCircle (1 : ℝ)
def Omega (p : T) : Set T := ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
end Mesh139
namespace Mesh139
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

private lemma mesh98 (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (⌊u * (2:ℝ)^n⌋₊:ℝ) / (2:ℝ)^n) atTop (𝓝 u) := by
  have hz : Tendsto (fun n : ℕ => (1:ℝ) / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl := (tendsto_const_nhds (x := u)).sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n), sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.lt_floor_add_one (u*(2:ℝ)^n)]
  · intro n
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (Nat.floor_le (by positivity))

private theorem meshFull98 {t b : ℝ} (hb : b ≠ 0)
    (hgrid : ∀ (n h : ℕ), (t:T) + (((n:ℝ)*b / (2:ℝ)^h : ℝ):T) ∈ K) : K = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  have hs : ∃ k : ℤ, 0 < (x - t + (k:ℝ))/b := by
    rcases lt_or_gt_of_ne hb with hn|hn
    · obtain ⟨k,hk⟩ := exists_int_lt (t-x)
      exact ⟨k,div_pos_of_neg_of_neg (by linarith) hn⟩
    · obtain ⟨k,hk⟩ := exists_int_gt (t-x)
      exact ⟨k,div_pos (by linarith) hn⟩
  obtain ⟨k,hk⟩ := hs
  have hl := (mesh98 _ hk).mul_const b
  rw [div_mul_cancel₀ _ hb] at hl
  have hu := (tendsto_const_nhds (x := (t:T))).add ((cont_cast.tendsto _).comp hl)
  have hk0 : ((k:ℝ):T) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  rw [AddCircle.coe_add,hk0,add_zero,AddCircle.coe_sub,add_sub_cancel] at hu
  refine closedK.mem_of_tendsto hu (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,div_mul_eq_mul_div]
  exact hgrid _ i


/-- A pattern remains inside K at every dyadic scale. -/
def Fits (D : Set ℝ) (t : T) (r : ℝ) : Prop :=
  ∀ a ∈ D, ∀ j : ℤ, t + ((r * a * (2:ℝ)^j : ℝ):T) ∈ K

def witnesses (D : Set ℝ) : Set (T × ℝ) :=
  {w | w.2 ∈ Icc (1:ℝ) 2 ∧ Fits D w.1 w.2}

lemma shrink {D E : Set ℝ} (h : D ⊆ E) : witnesses E ⊆ witnesses D :=
  fun _ hw => ⟨hw.1, fun a ha => hw.2 a (h ha)⟩

lemma compactW (D : Set ℝ) : IsCompact (witnesses D) := by
  have he : witnesses D = (univ ×ˢ Icc (1:ℝ) 2) ∩
      ⋂ a ∈ D, ⋂ j : ℤ, {w : T × ℝ | w.1 + ((w.2 * a * (2:ℝ)^j : ℝ) : T) ∈ K} := by
    ext w
    simp [witnesses,Fits]
  rw [he]
  refine (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun j => ?_)
  exact closedK.preimage (continuous_fst.add
    (cont_cast.comp ((continuous_snd.mul continuous_const).mul continuous_const)))

lemma normalizeW {D : Set ℝ} {t : T} {r : ℝ} (hr : 0 < r) (h : Fits D t r) :
    ∃ s, (t,s) ∈ witnesses D := by
  obtain ⟨j,hl,hu⟩ := exists_mem_Ico_zpow hr (by norm_num : (1:ℝ)<2)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hu
  refine ⟨r / 2^j, ⟨(one_le_div (by positivity)).mpr hl,
    (div_le_iff₀ (by positivity)).mpr hu.le⟩, ?_⟩
  intro a ha i
  have hh := h a ha (i-j)
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)] at hh
  convert hh using 1
  dsimp
  ring_nf

lemma maximalW (hk : K.Nonempty) :
    ∃ D : Set ℝ, (0:ℝ) ∈ D ∧ (witnesses D).Nonempty ∧
      ∀ E, D ⊆ E → (witnesses E).Nonempty → E ⊆ D := by
  let S := {D : Set ℝ | (witnesses D).Nonempty}
  have h0 : {(0:ℝ)} ∈ S := by
    obtain ⟨t,ht⟩ := hk
    refine ⟨(t,1),⟨le_rfl,by norm_num⟩,?_⟩
    rintro a rfl j
    simpa using ht
  have H (c : Set (Set ℝ)) (hc : c ⊆ S) (hchain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    let : Nonempty c := hne.to_subtype
    let W := fun d : c => witnesses d.val
    have Hdir : Directed (· ⊇ ·) W := by
      intro i j
      obtain ⟨e,he,hi,hj⟩ := hchain.directedOn i.val i.property j.val j.property
      exact ⟨⟨e,he⟩,shrink hi,shrink hj⟩
    obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      W Hdir (fun d => hc d.property) (fun d => compactW d.val)
        (fun d => (compactW d.val).isClosed)
    obtain ⟨d,hd⟩ := hne
    refine ⟨⋃₀ c, ⟨w,(mem_iInter.mp hw ⟨d,hd⟩).1,?_⟩,fun e he => subset_sUnion_of_mem he⟩
    intro a ha
    obtain ⟨e,he,h⟩ := mem_sUnion.mp ha
    exact (mem_iInter.mp hw ⟨e,he⟩).2 a h
  obtain ⟨D,hD,hmax⟩ := zorn_subset_nonempty S H _ h0
  exact ⟨D,hD (mem_singleton _),hmax.1,fun _ h he => hmax.2 he h⟩

lemma transport {D : Set ℝ} {x r : ℕ → ℝ} {t s : ℝ} {j : ℕ → ℕ} {z : T}
    (hx : Tendsto x atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s))
    (h : ∀ i, ((x i:T),r i) ∈ witnesses D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    Fits D ((t:T)+z) (s * ((2:ℝ)^t * log 2)) := by
  intro a ha m
  by_cases h0 : a = 0
  · have hm (i : ℕ) : (x i:T) ∈ K := by simpa [h0] using (h i).2 a ha 0
    simpa [h0] using mag hj hx hm hz
  let b := fun i => r i * a * (2:ℝ)^m
  have hb : Tendsto b atTop (𝓝 (s * a * (2:ℝ)^m)) :=
    (hr.mul_const a).mul_const _
  have hb0 (i : ℕ) : b i ≠ 0 := by
    have hh : 1 ≤ r i := (h i).1.1
    exact mul_ne_zero (mul_ne_zero (by linarith) h0) (by positivity)
  let v := fun i => b i / (2:ℝ)^j i
  have hv : Tendsto v atTop (𝓝 0) :=
    hb.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hj)
  have hv' : Tendsto v atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun i => div_ne_zero (hb0 i) (by positivity)⟩
  have ht : Tendsto (fun i => x i + v i) atTop (𝓝 t) := by
    simpa only [add_zero] using hx.add hv
  rw [add_assoc]
  refine mag hj ht (fun i => ?_) ?_
  · have hi := (h i).2 a ha (m-(j i:ℤ))
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] at hi
    rw [AddCircle.coe_add]
    simpa only [v,b,div_eq_mul_inv,mul_assoc] using hi
  · have hd : HasDerivAt (fun y : ℝ => (2:ℝ)^y) (log 2) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (by norm_num : (0:ℝ)<2)
    have hpow : Tendsto (fun i => (2:ℝ)^x i) atTop (𝓝 ((2:ℝ)^t)) :=
      (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).continuousAt.tendsto.comp hx
    have hlim := (hb.mul hpow).mul ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hv')
    have hl : Tendsto (fun i => (2:ℝ)^j i * ((2:ℝ)^(x i+v i) - (2:ℝ)^x i)) atTop
        (𝓝 (s * ((2:ℝ)^t * log 2) * a * (2:ℝ)^m)) := by
      rw [show s * ((2:ℝ)^t * log 2) * a * (2:ℝ)^m = s*a*2^m * 2^t * log 2 by ring]
      apply hlim.congr
      intro i
      simp only [Function.comp_apply,smul_eq_mul,zero_add,Real.rpow_zero,v,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have := hb0 i
      field_simp
    exact (hz.add ((cont_cast.tendsto _).comp hl)).congr fun i => by
      simp only [Function.comp_apply,← AddCircle.coe_add,mul_sub]
      ring_nf

def core (D : Set ℝ) : Set T := Prod.fst '' witnesses D

lemma chooseScale {D : Set ℝ} {x : ℕ → ℝ} (h : ∀ i, (x i:T) ∈ core D) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (s : ℝ), StrictMono φ ∧ 0 < s ∧
      Tendsto r atTop (𝓝 s) ∧ ∀ i, ((x (φ i):T),r i) ∈ witnesses D := by
  have hm (i : ℕ) : ∃ r : ℝ, ((x i:T),r) ∈ witnesses D := by
    obtain ⟨⟨t,r⟩,hw,he⟩ := h i
    change t = _ at he
    exact ⟨r,he ▸ hw⟩
  choose r hr using hm
  obtain ⟨s,hs,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x:=r) (fun i => show r i ∈ Icc (1:ℝ) 2 from (hr i).1)
  exact ⟨φ,r ∘ φ,s,hφ,lt_of_lt_of_le zero_lt_one hs.1,hlim,fun i => hr (φ i)⟩

lemma core_mag {D : Set ℝ} {x : ℕ → ℝ} {t : ℝ} {j : ℕ → ℕ} {z : T}
    (hx : Tendsto x atTop (𝓝 t)) (h : ∀ i, (x i:T) ∈ core D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z)) :
    (t:T)+z ∈ core D := by
  obtain ⟨φ,r,s,hφ,hs,hr,hw⟩ := chooseScale h
  have hfit := transport (hx.comp hφ.tendsto_atTop) hr hw (hj.comp hφ.tendsto_atTop)
    (z:=z) (hz.comp hφ.tendsto_atTop)
  obtain ⟨u,hu⟩ := normalizeW
    (mul_pos hs (mul_pos (by positivity) (Real.log_pos (by norm_num)))) hfit
  exact ⟨(_,u),hu,rfl⟩

lemma full_of_shift {D : Set ℝ} (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses E).Nonempty → E ⊆ D)
    {t r b : ℝ} (hr : 0 < r) (hb : b ≠ 0)
    (h : Fits D (t:T) r)
    (hs : ∀ j : ℤ, Fits D ((t:T) + ((b * (2:ℝ)^j : ℝ) : T)) r) :
    K = univ := by
  let E := D ∪ (fun a => a + b/r) '' D
  have he : Fits E (t:T) r := by
    rintro a (ha|⟨a,ha,rfl⟩) j
    · exact h a ha j
    · have eq : r * (a+b/r) * 2^j = b * 2^j + r*a*(2:ℝ)^j := by field_simp; ring
      rw [eq, AddCircle.coe_add, ← add_assoc]
      exact hs j a ha j
  obtain ⟨s,hws⟩ := normalizeW hr he
  have H := hm E subset_union_left ⟨_,hws⟩
  have step (n : ℕ) : (n : ℝ) * (b/r) ∈ D := by
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact H (Or.inr ⟨_,ih,rfl⟩)
  apply meshFull98 (t:=t) hb
  intro n j
  have hv := h _ (step n) (-(j:ℤ))
  rw [zpow_neg,zpow_natCast,show r * (↑n * (b / r)) = ↑n * b by field_simp,
    ← div_eq_mul_inv] at hv
  exact hv

lemma exits {p : ℕ → T} (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ i, p i ≠ 0) :
    ∃ (φ : ℕ → ℕ) (b : ℝ), StrictMono φ ∧ b ≠ 0 ∧ ∀ j : ℤ,
      ∃ k : ℕ → ℕ, Tendsto (fun i => (2^(k i):ℕ) • p (φ i)) atTop
        (𝓝 ((b * (2:ℝ)^j : ℝ):T)) := by
  choose m d hl hu he hw using fun i => scaled97 (p i) (hn i)
  have hd (i : ℕ) : d i ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (hu i)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hd
  have ha0 : (1:ℝ)/2 ≤ |a| := le_of_tendsto_of_tendsto
    tendsto_const_nhds ha.abs (Eventually.of_forall fun i => hl (φ i))
  refine ⟨φ,a,hφ,abs_pos.mp (by linarith), fun j => ?_⟩
  let h := (-j).toNat
  let n := j.toNat
  have hm : ∀ᶠ i in atTop, h ≤ m i := by
    have hz := hp.norm.const_mul ((2:ℝ)^h)
    rw [norm_zero, mul_zero] at hz
    filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with i hi
    by_contra! hlt
    have hg := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt.le) (norm_nonneg (p i))
    exact hi.not_ge ((hl i).trans ((he i).le.trans hg))
  refine ⟨fun i => n + (m (φ i) - h), ?_⟩
  apply ((cont_cast.tendsto _).comp (ha.mul_const ((2:ℝ)^j))).congr'
  filter_upwards [hφ.tendsto_atTop.eventually hm] with i hi
  simp only [Function.comp_apply,pow_add,mul_smul,← hw _ _ hi,← AddCircle.coe_nsmul,nsmul_eq_mul]
  push_cast
  congr 1
  rw [show j = (n:ℤ) - h by dsimp [n,h]; omega,zpow_sub₀ (by norm_num),
    zpow_natCast,zpow_natCast]
  ring

lemma core_sub {D : Set ℝ} (hd : 0 ∈ D) : core D ⊆ K := by
  rintro _ ⟨w,hw,rfl⟩
  simpa using hw.2 0 hd 0

def avoids : Prop := ¬ ∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)

lemma nonzero (h : avoids) {t : ℝ} (ht : (t:T) ∈ K) (j : ℕ) :
    (((2:ℝ)^j * (2:ℝ)^t : ℝ):T) ≠ 0 := by
  rw [scale_cast]
  intro hz
  apply h
  refine ⟨t,ht,mem_iInter.mpr fun n => subset_closure ⟨n+j,Nat.le_add_right _ _,?_⟩⟩
  simp only [pow_add,mul_smul,hz,smul_zero]

lemma no_joint {D : Set ℝ} (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses E).Nonempty → E ⊆ D)
    (h : avoids) {x : ℕ → ℝ} {t : ℝ} {j : ℕ → ℕ}
    (hx : Tendsto x atTop (𝓝 t)) (hw : ∀ i, (x i:T) ∈ core D)
    (hj : Tendsto j atTop atTop)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 0)) :
    False := by
  obtain ⟨φ,r,s,hφ,hs,hr,hw'⟩ := chooseScale hw
  have ht := hx.comp hφ.tendsto_atTop
  have hk := hj.comp hφ.tendsto_atTop
  let p := fun i => (((2:ℝ)^j (φ i) * (2:ℝ)^x (φ i) : ℝ):T)
  have hp : Tendsto p atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  obtain ⟨ψ,b,hψ,hb,hex⟩ := exits hp (fun i =>
    nonzero h (core_sub hd (hw (φ i))) (j (φ i)))
  have ht0 := transport ht hr hw' hk (z:=0) hp
  rw [add_zero] at ht0
  suffices H : K = univ by
    have H' := nonzero h (t:=0) (by rw [H]; trivial) 0
    simp only [pow_zero,Real.rpow_zero,one_mul,AddCircle.coe_period,ne_eq,not_true_eq_false] at H'
  refine full_of_shift hd hm (mul_pos hs (mul_pos (by positivity)
    (Real.log_pos (by norm_num)))) hb ht0 ?_
  intro m
  obtain ⟨k,hk'⟩ := hex m
  have hg : Tendsto (fun i => k i + j (φ (ψ i))) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left _ (k i)) (hk.comp hψ.tendsto_atTop)
  refine transport (ht.comp hψ.tendsto_atTop) (hr.comp hψ.tendsto_atTop)
    (fun i => hw' (ψ i)) hg ?_
  apply hk'.congr
  intro i
  simp only [p,Function.comp_apply,scale_cast]
  rw [pow_add,mul_smul]

lemma uniform_gap {D : Set ℝ} (hd : 0 ∈ D)
    (hm : ∀ E, D ⊆ E → (witnesses E).Nonempty → E ⊆ D) (h : avoids) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ core D → ∀ j : ℕ,
      ε ≤ ‖(((2:ℝ)^j * (2:ℝ)^t : ℝ):T)‖ := by
  have he : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ core D →
      ∀ j : ℕ, N ≤ j → ε ≤ ‖(((2:ℝ)^j * (2:ℝ)^t : ℝ):T)‖ := by
    by_contra! hbad
    choose x hx ha j hj he using fun i : ℕ => hbad (1/((i:ℝ)+1)) (by positivity) i
    obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
    refine no_joint hd hm h ht (fun i => ha (φ i))
      ((tendsto_atTop_mono hj tendsto_id).comp hφ.tendsto_atTop) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (he (φ i)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  obtain ⟨ε,hε,N,hN⟩ := he
  refine ⟨ε / 2^N, by positivity, fun t ht ha j => ?_⟩
  have hh := hN t ht ha (N+j) (Nat.le_add_right _ _)
  rw [scale_cast,pow_add,mul_smul] at hh
  rw [scale_cast,div_le_iff₀ (by positivity),mul_comm]
  have hnorm : ‖(2^N : ℕ) • ((2^j:ℕ) • (((2:ℝ)^t : ℝ):T))‖ ≤
      ((2^N : ℕ):ℝ) * ‖(2^j:ℕ) • (((2:ℝ)^t : ℝ):T)‖ := norm_nsmul_le
  push_cast at hnorm
  exact hh.trans hnorm

theorem compact_core (hK : ¬ K.Countable) (h : avoids) :
    ∃ A : Set T, A ⊆ K ∧ A.Nonempty ∧ IsClosed A ∧
      (∀ (x : ℕ → ℝ) (t : ℝ) (j : ℕ → ℕ) (z : T),
        Tendsto x atTop (𝓝 t) → (∀ i, (x i:T) ∈ A) → Tendsto j atTop atTop →
        Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^x i : ℝ):T)) atTop (𝓝 z) → (t:T)+z ∈ A) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0:ℝ) 1, (t:T) ∈ A → ∀ j : ℕ,
        ε ≤ ‖(((2:ℝ)^j * (2:ℝ)^t : ℝ):T)‖ := by
  obtain ⟨D,hd,hw,hm⟩ := maximalW (Set.nonempty_iff_ne_empty.mpr fun he => hK (he.symm ▸ Set.countable_empty))
  exact ⟨core D,core_sub hd,hw.image _,((compactW D).image continuous_fst).isClosed,
    fun _ _ _ _ hx ha hj hz => core_mag hx ha hj hz,uniform_gap hd hm h⟩

end
end Mesh139

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R1_H1_R1_H1_R1.H1 := by
  exact Mesh139.compact_core
