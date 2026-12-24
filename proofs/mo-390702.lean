import OMAStatements.S_mo_390702
import Mathlib

/-!
# Ordered Hahn series on the slit plane

Credit: @ilpoli. Source: Zerox, https://mathoverflow.net/questions/390702 .
For the first witness, reuns suggested pairing nearby rational exponents.
The enumeration and telescoping harmonic coefficients are adapted from
@Aryan-Poonacha, https://github.com/lefttosolve2/open-math-agents/pull/109518 .
The estimates here apply throughout the slit plane.

For the disconnected domain we use blocks of integer powers. The partial
sums return to zero at each block boundary and reach (z-3) z^m at its peak.
Splitting each increment into two monomials keeps partial sums small at 3.
Distinct positive rational perturbations of the exponents add an absolutely
convergent error at each point, preserving the domain of ordered convergence.
-/

namespace HahnFirst
open MeasureTheory
open OMA.S_mo_390702 Filter Set Complex
open scoped Topology

private abbrev Q := {q : ℚ // 0 < q}
private abbrev A := {n : ℕ // n % 4 ≠ 3}

private def seed (n : A) : Q :=
  if n.val % 2 = 0 then ⟨(1/2:ℚ)^n.val, by positivity⟩
  else ⟨(n.val:ℚ)+2, by positivity⟩

private theorem enumExists : ∃ f : ℕ ≃ Q, ∀ n : A, f n.val = seed n := by
  classical
  have hp := (pow_right_strictAnti₀ (by norm_num : 0 < (1/2:ℚ)) (by norm_num : (1/2:ℚ)<1)).injective
  have hb (n : ℕ) : (1/2:ℚ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs : Function.Injective seed := by
    intro x y h
    have he := congrArg Subtype.val h
    simp only [seed] at he
    split_ifs at he with hx hy hy <;> apply Subtype.ext
    · exact hp he
    · linarith [hb x.val, Nat.cast_nonneg (α := ℚ) y.val]
    · linarith [hb y.val, Nat.cast_nonneg (α := ℚ) x.val]
    · exact_mod_cast (add_right_cancel he)
  let ins (n : ℕ) : {x : ℕ // ¬ x % 4 ≠ 3} := ⟨4*n+3,by omega⟩
  have : Infinite {x : ℕ // ¬ x % 4 ≠ 3} := Infinite.of_injective ins (by
    intro a b h; have hh := congrArg Subtype.val h; dsimp [ins] at hh; omega)
  let rest (n : ℕ) : {x : Q // x ∉ range seed} :=
    ⟨⟨(1/2:ℚ)^(2*n+1), by positivity⟩, by
      rintro ⟨m,hm⟩
      have he := congrArg Subtype.val hm
      simp only [seed] at he
      split_ifs at he with h
      · have := hp he; omega
      · linarith [hb (2*n+1), Nat.cast_nonneg (α := ℚ) m.val]⟩
  have : Infinite {x : Q // x ∉ range seed} := Infinite.of_injective rest (by
    intro a b h; have he := hp (congrArg (fun z => z.val.val) h); omega)
  let rem := Classical.choice (inferInstance : Nonempty
    ({x : ℕ // ¬ x % 4 ≠ 3} ≃ {x : Q // x ∉ range seed}))
  let f := (Equiv.sumCompl (fun n : ℕ => n % 4 ≠ 3)).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective seed hs) rem).trans (Equiv.sumCompl (· ∈ range seed)))
  exact ⟨f, fun n => by simp [f]⟩

private noncomputable def v (n : ℕ) : ℝ := if n%4 = 1 ∨ n%4 = 2 then 1/(((n/4:ℕ):ℝ)+1) else 0
private noncomputable def d (n : ℕ) : ℂ := (v (n+1) : ℂ) - v n

private theorem oddZero {n : ℕ} (h : n%2 ≠ 0) : d n = 0 := by
  simp only [d, v]
  split_ifs
  · rw [show (n+1)/4 = n/4 by omega]; simp
  · omega
  · omega
  · simp

private theorem vBound (n : ℕ) : ‖v n‖ ≤ 1/(((n/4:ℕ):ℝ)+1) := by
  unfold v
  split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((n/4:ℕ):ℝ)+1)] <;> positivity

private theorem dBound (n : ℕ) : ‖d n‖ ≤ 2 := by
  have h (j : ℕ) : ‖(v j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (vBound j).trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (j/4)])
  exact (norm_sub_le _ _).trans (by linarith [h (n+1),h n])

private theorem baseConverges :
    Tendsto (fun N => ∑ n ∈ Finset.range N, d n) atTop (𝓝 (0:ℂ)) := by
  have ht : Tendsto (fun n : ℕ => 1/(((n/4:ℕ):ℝ)+1)) atTop (𝓝 0) := by
    apply Tendsto.comp (g := fun n : ℕ => 1/((n:ℝ)+1)) _ (show Tendsto (fun n : ℕ => n/4) atTop atTop from
      (map_div_atTop_eq_nat 4 (by norm_num)).le)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) vBound ht)
  have HH := continuous_ofReal.continuousAt.tendsto.comp hv
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, d n = (v N : ℂ) := by
    rw [show ∑ n ∈ Finset.range N, d n = (v N : ℂ) - v 0 from
      Finset.sum_range_sub (fun n => (v n : ℂ)) N]
    simp [v]
  simpa only [hsum, Function.comp_def,Complex.ofReal_zero] using HH


private theorem error_summable (f : ℕ ≃ Q) (hf : ∀ n : A, f n.val = seed n)
    {z : ℂ} (hz : z ∈ slitPlane) :
    Summable (fun n => term f d z n - d n) := by
  let a := (1 / 2 : ℝ)
  have ht : Tendsto (fun n : ℕ => ‖log z‖ * a^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a by norm_num [a])
      (show a < 1 by norm_num [a])).const_mul ‖log z‖
  apply ((summable_geometric_of_lt_one (show 0 ≤ a by norm_num [a]) (show a < 1 by norm_num [a])).mul_left (4*‖log z‖)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with n hn
  by_cases he : n%2 = 0
  · have heq := congrArg Subtype.val (hf ⟨n,by omega⟩)
    have hpow : (f n).val = (1/2:ℚ)^n := by simpa [seed,he] using heq
    have H : ‖log z * (1/2:ℂ)^n‖ = ‖log z‖ * a^n := by rw [norm_mul,norm_pow]; norm_num [a]
    simp only [term,hpow,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    rw [← mul_sub_one,norm_mul]
    have hb := norm_exp_sub_one_le (H.trans_le hn.le)
    rw [H] at hb
    calc
      _ ≤ 2 * (2*(‖log z‖*a^n)) := mul_le_mul (dBound n) hb (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · simp [term,oddZero he]; positivity

private theorem abs_fail : ¬ Summable (fun n => ‖d n‖) := by
  intro h
  have hs := h.comp_injective (show Function.Injective (fun k : ℕ => 4*k) by
    intro a b h; change 4*a=4*b at h; omega)
  have he (k : ℕ) : ‖d (4*k)‖ = 1/((k:ℝ)+1) := by
    have h0 : (4*k)%4 = 0 := by omega
    have h1 : (4*k+1)%4 = 1 := by omega
    have hd : (4*k+1)/4 = k := by omega
    simp [d,v,h0,h1,hd]
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (k+1)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Function.comp_def,he,Nat.cast_add,Nat.cast_one] using hs

theorem first_witness :
    ∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
      convergenceSet f c = slitPlane ∧
      (∀ z ∈ slitPlane, ¬ Summable (fun n ↦ ‖term f c z n‖)) ∧
      0 < volume {z | z ∈ convergenceSet f c ∧ ¬ Summable (fun n ↦ ‖term f c z n‖)} := by
  obtain ⟨f,hf⟩ := enumExists
  have allz : convergenceSet f d = slitPlane := by
    ext z
    refine ⟨fun h => h.1,fun hz => ⟨hz,∑' n, (term f d z n - d n),?_⟩⟩
    have H := baseConverges.add (error_summable f hf hz).hasSum.tendsto_sum_nat
    simpa only [← Finset.sum_add_distrib,(show ∀ a b : ℂ, a+(b-a)=b from fun _ _ => by abel),zero_add] using H
  have fail (z : ℂ) (hz : z ∈ slitPlane) : ¬ Summable (fun n => ‖term f d z n‖) := by
    intro hs
    apply abs_fail
    have hd := ((summable_norm_iff.mp hs).sub (error_summable f hf hz)).norm
    simpa using hd
  refine ⟨f,d,allz,fail,?_⟩
  have hh : slitPlane ⊆ {z | z ∈ convergenceSet f d ∧ ¬ Summable (fun n ↦ ‖term f d z n‖)} :=
    fun z hz => ⟨allz.symm ▸ hz,fail z hz⟩
  exact (isOpen_slitPlane.measure_pos volume ⟨1,one_mem_slitPlane⟩).trans_le (measure_mono hh)
end HahnFirst

namespace HahnWave
open Filter Topology
def level (k : ℕ) := Nat.log 64 k
def width (k : ℕ) := 64 ^ level k
def height (b k : ℕ) := min (k-b) (3*b-k)
noncomputable def wave (k : ℕ) : ℝ := ((height (width k) k : ℕ) : ℝ) / width k
noncomputable def step (k : ℕ) : ℝ := wave (k+1) - wave k

theorem level_of {k m : ℕ} (h : 64^m ≤ k) (hh : k < 64^(m+1)) : level k = m := by
  have t := Nat.le_log_of_pow_le (by norm_num : 1 < 64) h
  have hp : 0 < 64^m := by positivity
  have u := Nat.log_lt_of_lt_pow (b := 64) (lt_of_lt_of_le hp h).ne' hh
  unfold level; omega

theorem scale_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem boundary {k : ℕ} (h : level (k+1) ≠ level k) :
    wave k = 0 ∧ wave (k+1) = 0 := by
  have hpos := scale_pos k
  have hk : k ≠ 0 := by rintro rfl; simp [level] at h
  have lo : width k ≤ k := Nat.pow_log_le_self _ hk
  have hi : k < width k * 64 := by
    simpa [width,level,pow_succ] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 64) k
  have heq : k+1 = width k * 64 := by
    by_contra ne
    apply h
    apply level_of (by change width k ≤ k+1; omega)
    rw [pow_succ]; change k+1 < width k * 64; omega
  have hk1 : k+1 = 64^(level k+1) := by simpa [width,pow_succ] using heq
  have wid : width (k+1) = k+1 := by rw [hk1]; simp [width,level,Nat.log_pow]
  constructor
  · have v : 3 * width k - k = 0 := by omega
    simp [wave,height,v]
  · simp [wave,height,wid]

theorem wave_mem (k : ℕ) : 0 ≤ wave k ∧ wave k ≤ 1 := by
  have h : height (width k) k ≤ width k := by unfold height; omega
  have pos : 0 < (width k : ℝ) := by exact_mod_cast scale_pos k
  constructor
  · unfold wave; positivity
  · rw [wave, div_le_one pos]; exact_mod_cast h

theorem step_bound (k : ℕ) : |step k| ≤ 1 / (width k : ℝ) := by
  by_cases hk : level (k+1) = level k
  · have e : width (k+1) = width k := by simp [width,hk]
    rw [step,wave,wave,e,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (width k : ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h1 : height (width k) (k+1) ≤ height (width k) k + 1 := by unfold height; omega
    have h2 : height (width k) k ≤ height (width k) (k+1) + 1 := by unfold height; omega
    rw [abs_le]
    have u : (height (width k) (k+1) : ℝ) ≤ height (width k) k + 1 := by exact_mod_cast h1
    have v : (height (width k) k : ℝ) ≤ height (width k) (k+1) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  · obtain ⟨h0,h1⟩ := boundary hk
    simp [step,h0,h1]

theorem level_tendsto : Tendsto level atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (64^b)] with n hn
  exact Nat.le_log_of_pow_le (by norm_num) hn

theorem samples (m : ℕ) :
    level (64^m) = m ∧ wave (64^m) = 0 ∧
    level (2*64^m) = m ∧ wave (2*64^m) = 1 := by
  have hp : 0 < 64^m := by positivity
  have a : level (64^m) = m := level_of le_rfl (by rw [pow_succ]; omega)
  have b : level (2*64^m) = m := level_of (by omega) (by rw [pow_succ]; omega)
  refine ⟨a,by simp [wave,width,a,height],b,?_⟩
  have eq : height (64^m) (2*64^m) = 64^m := by unfold height; omega
  simp [wave,width,b,eq,hp.ne']
end HahnWave

namespace HahnPerturb
open OMA.S_mo_390702 Filter Set Complex
open scoped Topology
def offset (n : ℕ) : ℚ := (1/2:ℚ)^((n+1)^2)
theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity
theorem offset_lt (n : ℕ) : offset n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
theorem offset_injective : Function.Injective offset := by
  intro i j h
  have hh := (pow_right_strictAnti₀ (by norm_num : 0 < (1/2:ℚ)) (by norm_num : (1/2:ℚ)<1)).injective h
  nlinarith
abbrev Slots := {n : ℕ // n%3 ≠ 2}
def expSeed (p : ℕ → ℕ) (n : Slots) : PositiveRat :=
  ⟨(p n : ℚ)+offset n,add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (offset_pos _)⟩
theorem floor_seed (p : ℕ → ℕ) (n : Slots) : ⌊(expSeed p n).val⌋ = (p n : ℤ) := by
  apply Int.floor_eq_iff.mpr
  simp only [expSeed,Int.cast_natCast]
  constructor <;> linarith [offset_pos n,offset_lt n]

theorem enumerate (p : ℕ → ℕ) :
    ∃ f : ℕ ≃ PositiveRat, ∀ n : Slots, f n.val = expSeed p n := by
  classical
  have hs : Function.Injective (expSeed p) := by
    intro i j h
    have hh := congrArg (fun x : PositiveRat => ⌊x.val⌋) h
    simp only [floor_seed] at hh
    have hp : p i = p j := by exact_mod_cast hh
    have hx := congrArg Subtype.val h
    simp only [expSeed,hp,add_right_inj] at hx
    exact Subtype.ext (offset_injective hx)
  let ins (n : ℕ) : {x : ℕ // ¬ x%3 ≠ 2} := ⟨3*n+2,by omega⟩
  have : Infinite {x : ℕ // ¬ x%3 ≠ 2} := Infinite.of_injective ins (by
    intro a b h; have hh := congrArg Subtype.val h; dsimp [ins] at hh; omega)
  let rest (n : ℕ) : {x : PositiveRat // x ∉ range (expSeed p)} :=
    ⟨⟨(n:ℚ)+1,by positivity⟩,by
      rintro ⟨j,hj⟩
      have hh := congrArg (fun x : PositiveRat => ⌊x.val⌋) hj
      change ⌊(expSeed p j).val⌋ = ⌊(n:ℚ)+1⌋ at hh
      simp only [floor_seed,Int.floor_add_one,Int.floor_natCast] at hh
      have ht := congrArg Subtype.val hj
      change (p j:ℚ) + offset j = n+1 at ht
      have eq : (p j : ℚ) = n+1 := by exact_mod_cast hh
      linarith [offset_pos j]⟩
  have : Infinite {x : PositiveRat // x ∉ range (expSeed p)} := Infinite.of_injective rest (by
    intro a b h; have hh := congrArg (fun z => z.val.val) h
    dsimp [rest] at hh; exact_mod_cast add_right_cancel hh)
  let rem := Classical.choice (inferInstance : Nonempty
    ({x : ℕ // ¬ x%3 ≠ 2} ≃ {x : PositiveRat // x ∉ range (expSeed p)}))
  let f := (Equiv.sumCompl (fun n : ℕ => n%3 ≠ 2)).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective _ hs) rem).trans (Equiv.sumCompl (· ∈ range (expSeed p))))
  exact ⟨f,fun n => by simp [f]⟩

theorem error (p : ℕ → ℕ) (hp : ∀ n, p n ≤ n+1) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 3) (hzr : ∀ n, n%3 = 2 → c n = 0)
    (f : ℕ ≃ PositiveRat) (hf : ∀ n : Slots, f n.val = expSeed p n)
    {z : ℂ} (hz : z ∈ slitPlane) :
    Summable (fun n => term f c z n - c n * z ^ p n) := by
  let a := (1/2:ℝ)
  let R := max 1 ‖z‖
  have ha : 0 ≤ a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have u : Tendsto (fun n : ℕ => a^(n+1)) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).comp (tendsto_add_atTop_nat 1)
  have t := u.const_mul ‖log z‖
  have v := u.const_mul R
  simp only [mul_zero] at t v
  apply ((summable_geometric_of_lt_one ha ha1).mul_left (6*‖log z‖)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    v.eventually_lt_const (show 0 < a by norm_num [a])] with n hn hv
  by_cases h : n%3 = 2
  · simp [term,hzr n h]; positivity
  have eq := congrArg Subtype.val (hf ⟨n,h⟩)
  change (f n).val = (p n:ℚ)+offset n at eq
  have hnorm : ‖(offset n : ℂ)‖ = a^((n+1)^2) := by simp [offset,a,norm_pow]
  have hsmall : a^((n+1)^2) ≤ a^(n+1) := pow_le_pow_of_le_one ha ha1.le (by nlinarith)
  have he : ‖log z * (offset n:ℂ)‖ ≤ 1 := by
    rw [norm_mul,hnorm]; exact (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)).trans hn.le
  have hdiff := norm_exp_sub_one_le he
  rw [norm_mul,hnorm] at hdiff
  have hid : term f c z n - c n*z^(p n) =
      (c n*z^(p n)) * (exp (log z * (offset n:ℂ)) - 1) := by
    rw [term,eq,Rat.cast_add,Rat.cast_natCast,cpow_add _ _ (slitPlane_ne_zero hz),cpow_natCast,
      cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    ring
  have hzn : ‖z‖^p n ≤ R^(n+1) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (hp n))
  have hpow : R^(n+1)*a^((n+1)^2) ≤ a^n := by
    rw [pow_two, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg ha _)) hv.le _).trans
      (pow_le_pow_of_le_one ha ha1.le (by omega))
  rw [hid,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (3 * R^(n+1)) * (2*(‖log z‖*a^((n+1)^2))) :=
      mul_le_mul (mul_le_mul (hc _) hzn (by positivity) (by norm_num)) hdiff (by positivity) (by positivity)
    _ = (6*‖log z‖)*(R^(n+1)*a^((n+1)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
end HahnPerturb

namespace HahnIdeal
open HahnWave Filter Complex
open scoped Topology
def degree (n : ℕ) := level (n/3) + (if n%3 = 1 then 1 else 0)
noncomputable def coeff (n : ℕ) : ℂ :=
  if n%3 = 0 then -3*(step (n/3) : ℂ) else if n%3 = 1 then step (n/3) else 0
noncomputable def base (z : ℂ) (k : ℕ) := (z-3) * z^level k * (wave k : ℂ)
noncomputable def jump (z : ℂ) (k : ℕ) := z^level k * (step k : ℂ)
noncomputable def posn (z : ℂ) (n : ℕ) :=
  if n%3 = 0 then base z (n/3) else if n%3 = 1 then base z (n/3) - 3*jump z (n/3)
  else base z (n/3+1)

theorem base_diff (z : ℂ) (k : ℕ) : base z (k+1) = base z k + (z-3)*jump z k := by
  by_cases e : level (k+1) = level k
  · simp only [base,jump,step,e,ofReal_sub]; ring
  · obtain ⟨a,b⟩ := boundary e
    simp [base,jump,step,a,b]

theorem ideal_diff (z : ℂ) (n : ℕ) :
    posn z (n+1) - posn z n = coeff n * z^degree n := by
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
  · have u : (n+1)%3 = 1 := by omega
    have v : (n+1)/3 = n/3 := by omega
    simp [posn,coeff,degree,h,u,v,jump]; ring
  · have u : (n+1)%3 = 2 := by omega
    have v : (n+1)/3 = n/3 := by omega
    simp [posn,coeff,degree,h,u,v,base_diff,zpow_natCast,pow_succ,jump]; ring
  · have u : (n+1)%3 = 0 := by omega
    have v : (n+1)/3 = n/3+1 := by omega
    simp [posn,coeff,degree,h,u,v]

theorem sum_eq (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n * z^degree n = posn z N := by
  simp_rw [← ideal_diff]
  rw [Finset.sum_range_sub]
  simp [posn,base,wave,height]

theorem degree_le (n : ℕ) : degree n ≤ n+1 := by
  have hh := Nat.log_le_self 64 (n/3)
  unfold degree level; split <;> omega
theorem coeff_le (n : ℕ) : ‖coeff n‖ ≤ 3 := by
  have h := step_bound (n/3)
  have p := scale_pos (n/3)
  have v : 1 ≤ (width (n/3) : ℝ) := by exact_mod_cast p
  have hh : |step (n/3)| ≤ 1 := h.trans (div_le_one_of_le₀ v (by positivity))
  unfold coeff; split_ifs <;> simp [norm_mul,Real.norm_eq_abs] <;> linarith

theorem jump_to_zero {z : ℂ} (hz : ‖z‖ ≤ 3) : Tendsto (jump z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun k => (3/64:ℝ)^level k) (fun _ => norm_nonneg _)
  · intro k
    rw [jump,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have b := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz (level k))
      (step_bound k) (abs_nonneg _) (by positivity)
    exact b.trans_eq (show (3:ℝ)^level k * (1/(width k:ℝ)) = (3/64:ℝ)^level k by
      simp [width,div_pow]; ring)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/64:ℝ)) (by norm_num)).comp level_tendsto

theorem base_to_zero {z : ℂ} (hz : ‖z‖ < 1 ∨ z = 3) : Tendsto (base z) atTop (𝓝 0) := by
  rcases hz with hh|rfl
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
    · intro k
      simp only [base,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wave_mem k).1]
      exact mul_le_of_le_one_right (by positivity) (wave_mem k).2
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hh).comp level_tendsto).const_mul ‖z-3‖
  · have eq : base 3 = fun _ => 0 := by funext k; simp [base]
    rw [eq]; exact tendsto_const_nhds

theorem posn_to_zero {z : ℂ} (hz : ‖z‖ < 1 ∨ z = 3) : Tendsto (posn z) atTop (𝓝 0) := by
  have hb := base_to_zero hz
  have hj := jump_to_zero (z := z) (by rcases hz with h|rfl; linarith; norm_num)
  have hd : Tendsto (fun n : ℕ => n/3) atTop atTop := (map_div_atTop_eq_nat 3 (by decide)).le
  have h₀ := hb.comp hd
  have h₁ := (hb.sub (hj.const_mul 3)).comp hd
  have h₂ := hb.comp ((tendsto_add_atTop_nat 1).comp hd)
  simp only [mul_zero,sub_zero] at h₁
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [h₀ hs,h₁ hs,h₂ hs] with n a b c
  simp only [Filter.mem_map',Set.mem_preimage,Function.comp_apply] at *
  unfold posn; split_ifs <;> assumption

theorem necessary {z L : ℂ} (h : Tendsto (posn z) atTop (𝓝 L)) :
    ‖z‖ < 1 ∨ z = 3 := by
  by_contra! hbad
  have ht : Tendsto (fun m : ℕ => 64^m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht1 := tendsto_atTop_mono (fun m => show 64^m ≤ 3*(64^m) by omega) ht
  have ht2 := tendsto_atTop_mono (fun m => show 64^m ≤ 3*(2*64^m) by omega) ht
  have t1 := h.comp ht1
  have t2 := h.comp ht2
  have a (m : ℕ) : posn z (3*(64^m)) = 0 := by simp [posn,base,(samples m).2.1]
  have b (m : ℕ) : posn z (3*(2*64^m)) = (z-3)*z^m := by
    simp [posn,base,(samples m).2.2.1,(samples m).2.2.2]
  simp only [Function.comp_def,a] at t1
  obtain rfl : (0:ℂ) = L := tendsto_nhds_unique tendsto_const_nhds t1
  simp only [Function.comp_def,b] at t2
  have key := t2.norm.eventually_lt_const (show ‖(0:ℂ)‖ < ‖z-3‖ by simpa [sub_ne_zero] using hbad.2)
  obtain ⟨m,hm⟩ := key.exists
  change ‖(z-3)*z^m‖ < ‖z-3‖ at hm
  rw [norm_mul,norm_pow] at hm
  exact (not_lt_of_ge (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hbad.1))) hm
end HahnIdeal

open OMA.S_mo_390702 HahnIdeal HahnPerturb Complex Filter Set MeasureTheory
open scoped Topology
namespace HahnEnd
def domain : Set ℂ := {z | z ∈ slitPlane ∧ (‖z‖ < 1 ∨ z = 3)}
theorem shape : (interior domain).Nonempty ∧ ¬ IsPathConnected domain := by
  let U := slitPlane ∩ {z : ℂ | ‖z‖ < 1}
  have openU : IsOpen U := isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)
  have incl : U ⊆ domain := fun _ hz => ⟨hz.1,Or.inl hz.2⟩
  have point : (1/2:ℂ) ∈ U := by
    constructor
    · exact Or.inl (by norm_num)
    · norm_num
  refine ⟨⟨_,interior_maximal incl openU point⟩,?_⟩
  intro path
  let V := {z : ℂ | 2 < ‖z‖}
  have openV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hu : domain ⊆ U ∪ V := by
    rintro z ⟨hs,hd|rfl⟩
    · exact Or.inl ⟨hs,hd⟩
    · right; change (2:ℝ) < ‖(3:ℂ)‖; norm_num
  have p3 : (3:ℂ) ∈ domain ∩ V := by
    refine ⟨⟨Or.inl (by norm_num),Or.inr rfl⟩,?_⟩
    change (2:ℝ) < ‖(3:ℂ)‖; norm_num
  obtain ⟨w,_,hw,hv⟩ := path.isConnected.2 U V openU openV hu ⟨_,incl point,point⟩ ⟨_,p3⟩
  have h1 : ‖w‖ < 1 := hw.2
  have h2 : 2 < ‖w‖ := hv
  linarith

theorem second_witness : ∃ (f : ℕ ≃ PositiveRat) (c : ℕ → ℂ),
    convergenceSet f c = domain ∧
    (interior (convergenceSet f c)).Nonempty ∧ ¬ IsPathConnected (convergenceSet f c) := by
  obtain ⟨f,hf⟩ := enumerate degree
  have zr (n : ℕ) (h : n%3 = 2) : coeff n = 0 := by simp [coeff,h]
  have equivD : convergenceSet f coeff = domain := by
    ext z
    constructor
    · rintro ⟨hz,L,ht⟩
      have E := (error degree degree_le coeff coeff_le zr f hf hz).hasSum.tendsto_sum_nat
      apply And.intro hz
      apply necessary (L := L - ∑' n, (term f coeff z n - coeff n*z^degree n))
      have hh := ht.sub E
      simpa only [Finset.sum_sub_distrib,sum_eq,sub_sub_cancel] using hh
    · rintro ⟨hz,inside⟩
      have E := (error degree degree_le coeff coeff_le zr f hf hz).hasSum.tendsto_sum_nat
      refine ⟨hz,∑' n, (term f coeff z n - coeff n*z^degree n),?_⟩
      have h := (posn_to_zero inside).add E
      simpa only [Finset.sum_sub_distrib,sum_eq,add_sub_cancel,zero_add] using h
  exact ⟨f,coeff,equivD,equivD ▸ shape⟩
end HahnEnd

theorem OMA.solution : type_of% @OMA.S_mo_390702.main :=
  ⟨HahnFirst.first_witness,HahnEnd.second_witness⟩
