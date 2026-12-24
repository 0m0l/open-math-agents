import OMAReductions.R_oeis_a139004_R1
/-!
# Knuth's phase set via finite simultaneous binary patterns

For a fixed spacing m, take a finite set of positions m,2m,...,rm.
The masks in H1 are precisely the sums over subsets of these positions
in the binary fraction. The same reachable integer b must work for all
masks of lengths r up to n. Each mask may use a different shift h of
the binary expansion of log₂ b, with at least n left before taking the
fractional part. H1 is the remaining arithmetic question.

Taking h successive floor square roots and a factorial promotes these
finite approximations to a single translate of a sparse Cantor set in
the limiting phases. The common translate comes from the single b.
H2 is the separate rigidity lemma for this Cantor set, see desk note
3019787 for a proof using finite sums and the derivative of the mantissa.
-/

namespace OMA.R_oeis_a139004_R1_H3_R2

open Filter Topology Set Real OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  ¬ K.Countable → ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    ∀ r : ℕ, r ≤ n → ∀ s : Finset ℕ, (∀ i ∈ s, i < r) →
      ∃ h k : ℕ, let Y := logb 2 (b:ℝ) / (2:ℝ)^h
                 n ≤ Y ∧ |Y - k - ((2:ℝ)^(m*r))⁻¹ * ∑ i ∈ s, ((2^m:ℕ):ℝ)^i| ≤
                   1/((n:ℝ)+1)

def H2 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  ∀ t : ℝ, ∀ m : ℕ, 0 < m →
    (∀ r : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i < r) →
      ((t + ((2:ℝ)^(m*r))⁻¹ * ∑ i ∈ s, ((2^m:ℕ):ℝ)^i : ℝ):T) ∈ K) →
    K = univ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48fffdffb04dedb15904d8c3ba5c2b57c397f51f/proofs/oeis-a139004.R1.H1.lean
-- Factorial asymptotics and zoom adapted from dzako and collaborators.
theorem inK {b : ℕ → ℕ} {u : AddCircle (1:ℝ)} (hr : ∀ᶠ i in atTop, Reach (b i))
    (hb : Tendsto b atTop atTop)
    (hu : Tendsto (fun i => (logb 2 (logb 2 (b i : ℝ)) : AddCircle (1:ℝ))) atTop (𝓝 u)) : u ∈ ⋂ n : ℕ, closure {p : AddCircle (1:ℝ) | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
      (n : ℝ) ≤ logb 2 (logb 2 (b:ℝ)) ∧ (logb 2 (logb 2 (b:ℝ)) : AddCircle (1:ℝ)) = p} := by
  have ht : Tendsto (fun i => logb 2 (logb 2 (b i : ℝ))) atTop atTop := by
    have hl := Real.tendsto_logb_atTop (b := 2) (by norm_num)
    exact hl.comp (hl.comp (tendsto_natCast_atTop_atTop.comp hb))
  refine mem_iInter.mpr fun n => isClosed_closure.mem_of_tendsto hu ?_
  filter_upwards [hr, hb.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (n:ℝ))] with i hi h2 h3
  exact subset_closure ⟨b i,hi,h2,h3,rfl⟩

lemma log_ratio : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero

theorem fac_log :
    Tendsto (fun n : ℕ => logb 2 (n.factorial : ℝ) / n - logb 2 (n : ℝ)) atTop (𝓝 (-(1 / Real.log 2))) := by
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
      atTop (𝓝 (-(1 / Real.log 2))) := by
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

lemma cont_cast : Continuous (fun t : ℝ => (t : AddCircle (1:ℝ))) := AddCircle.continuous_mk' _
lemma cast_nat (n : ℕ) : ((n : ℝ) : AddCircle (1:ℝ)) = 0 := by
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

lemma zoom {Y : ℕ → ℝ} {b : ℕ → ℕ} {u : AddCircle (1:ℝ)} (hY : Tendsto Y atTop atTop)
    (hr : ∀ᶠ n in atTop, Reach (b n))
    (hb : ∀ᶠ n in atTop, |(b n : ℝ) - (2 : ℝ) ^ Y n| ≤ 1)
    (hu : Tendsto (fun i => ((Y i + logb 2 (Y i) : ℝ) : AddCircle (1:ℝ))) atTop (𝓝 u)) :
    u ∈ ⋂ n : ℕ, closure {p : AddCircle (1:ℝ) | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
      (n : ℝ) ≤ logb 2 (logb 2 (b:ℝ)) ∧ (logb 2 (logb 2 (b:ℝ)) : AddCircle (1:ℝ)) = p} := by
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
  congr 1
  ring

lemma down_zoom {X : ℕ → ℝ} {u : AddCircle (1:ℝ)} (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ i in atTop, Reach ⌊(2:ℝ)^X i⌋₊)
    (hu : Tendsto (fun i => ((X i + logb 2 (X i) : ℝ) : AddCircle (1:ℝ))) atTop (𝓝 u)) :
    u ∈ ⋂ n : ℕ, closure {p : AddCircle (1:ℝ) | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
      (n : ℝ) ≤ logb 2 (logb 2 (b:ℝ)) ∧ (logb 2 (logb 2 (b:ℝ)) : AddCircle (1:ℝ)) = p} := by
  refine zoom hX hr (Eventually.of_forall fun i => ?_) hu
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((2:ℝ)^X i)],
    by linarith [Nat.floor_le (show 0 ≤ (2:ℝ)^X i by positivity)]⟩

lemma lower_shift {b : ℕ} (hb : Reach b) (hb2 : 2 ≤ b) (n : ℕ) :
    Reach ⌊(2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^n)⌋₊ := by
  induction n with
  | zero =>
    rw [pow_zero,div_one,Real.rpow_logb (by norm_num) (by norm_num)
      (show 0 < (b:ℝ) by exact_mod_cast (show 0 < b by omega)),Nat.floor_natCast]
    exact hb
  | succ n ih =>
    let x := (2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^(n+1))
    have hx : 0 < x := by unfold x; positivity
    have eq : x ^ 2 = (2:ℝ)^(logb 2 (b:ℝ) / (2:ℝ)^n) := by
      unfold x
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),pow_succ]
      congr 1
      push_cast
      field_simp
    rw [← eq] at ih
    suffices hh : Nat.sqrt ⌊x^2⌋₊ = ⌊x⌋₊ by rw [← hh]; exact .sqrt ih
    symm
    apply Nat.eq_of_le_of_lt_succ
    · rw [← Nat.lt_succ_iff,Nat.sqrt_lt,Nat.floor_lt (sq_nonneg _)]
      push_cast
      nlinarith [Nat.lt_floor_add_one x]
    · rw [Nat.lt_succ_iff,Nat.le_sqrt,Nat.le_floor_iff (sq_nonneg _)]
      push_cast
      nlinarith [Nat.floor_le hx.le]

theorem main : H1 → H2 → OMA.R_oeis_a139004_R1.H3 := by
  intro one two uncountable
  obtain ⟨m,hm,rich⟩ := one uncountable
  choose b reach hb block using rich
  let L (n : ℕ) := logb 2 (logb 2 (b n:ℝ))
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq (fun n => (L n : AddCircle (1:ℝ)))
  obtain ⟨t,rfl⟩ := (show Function.Surjective (fun t : ℝ => (t : AddCircle (1:ℝ))) from
    QuotientAddGroup.mk_surjective) p
  apply two t m hm
  intro r s hs
  let a := ((2:ℝ)^(m*r))⁻¹ * ∑ i ∈ s, ((2^m:ℕ):ℝ)^i
  let j (i : ℕ) := φ (i+r)
  have hj (i : ℕ) : i+r ≤ j i := hφ.id_le _
  choose h k hh using fun i => block (j i) r (by have := hj i; omega) s hs
  let Y (i : ℕ) := logb 2 (b (j i):ℝ) / (2:ℝ)^h i
  have large : Tendsto Y atTop atTop := by
    apply tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    exact le_trans (Nat.cast_le.mpr ((Nat.le_add_right i r).trans (hj i))) (hh i).1
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono (f:=id)
    (fun i => (Nat.le_add_right i r).trans (hj i)) tendsto_id
  have near : Tendsto (fun i => Y i - k i) atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hjt)
    intro i
    rw [Real.dist_eq]
    exact (hh i).2
  have shift : Tendsto (fun i : ℕ => i+r) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => Nat.le_add_right i r) tendsto_id
  apply down_zoom large (Eventually.of_forall fun i => lower_shift (reach (j i)) (hb (j i)) (h i))
  rw [AddCircle.coe_add]
  apply ((hp.comp shift).add (cont_cast.continuousAt.tendsto.comp near)).congr
  intro i
  have hpos : 0 < logb 2 (b (j i):ℝ) := Real.logb_pos (by norm_num)
    (by exact_mod_cast (show 1 < b (j i) from hb _))
  have logY : logb 2 (Y i) = L (j i) - h i := by
    unfold Y L
    rw [Real.logb_div hpos.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one
      (by norm_num),mul_one]
  change (L (j i):AddCircle (1:ℝ)) + ((Y i-k i:ℝ):AddCircle (1:ℝ)) = _
  rw [logY,AddCircle.coe_add,AddCircle.coe_sub,AddCircle.coe_sub,
    cast_nat,cast_nat,sub_zero,sub_zero,add_comm]

end OMA.R_oeis_a139004_R1_H3_R2
