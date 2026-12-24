import OMAStatements.S_oeis_a139004

-- Reduction oeis-a139004.R2 of OEIS A139004
-- Credit: @Cameron-Lyons (Codex)

/-!
# Knuth's conjecture from nonzero returns to the integers

See https://oeis.org/A139004 and board note 2994549. The phase
transport idea is due to @wzwzwz9394 in note 2469902. The proof of
the floor step and the choice of dyadic scales adapt arguments from
@dzako's PR 297431. This criterion uses a single phase, with no
cardinality assumption on the set of all limiting phases.

H1 asks for one phase t of the orbit whose mantissa 2^t has arbitrarily
close, nonzero returns to the integers under doubling and whose local
multiplier C has irrational binary logarithm. H2 is a first-order
Stirling estimate independent of the orbit.

Normalize a subsequence of the returns to obtain t + a 2^m at all
integral scales. Transport the resulting perturbations through the
same return times. The derivative replaces a by a C. Iteration and
irrational rotation fill a half-line, enough by periodicity.
-/
namespace OMA.R_oeis_a139004_R2

open Filter Topology Set Real OMA.S_oeis_a139004

/-- A single limiting phase with nonzero returns to the integers.
    The closure includes both possible one-sided limits at a jump of the floor. -/
def H1 : Prop :=
  ∃ (t : ℝ) (r : ℕ → ℕ) (q : ℕ → ℤ),
    (∀ m : ℤ, (2:ℝ)^((2:ℝ)^(t + (m:ℝ))) ∈ closure {z : ℝ | Reach ⌊z⌋₊}) ∧
    Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2)) ∧ Tendsto r atTop atTop ∧
    (∀ i, (2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ) ≠ 0) ∧
    Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ)) atTop (𝓝 0)

/-- First-order factorial estimate with bounded rounding error. -/
def H2 : Prop :=
  ∀ (Y : ℕ → ℝ) (b : ℕ → ℕ), Tendsto Y atTop atTop →
    (∀ i, |(b i:ℝ) - (2:ℝ)^(Y i)| ≤ 2) →
    Tendsto (fun i => Real.logb 2 (Real.logb 2 ((b i).factorial:ℝ)) -
      (Y i + Real.logb 2 (Y i))) atTop (𝓝 0)

namespace Turn
variable {K : Set ℝ} {a t b : ℝ}

/-- An irrational logarithm lets us fill in the missing scalings. -/
lemma fill (hk : IsClosed K) (hb : Irrational b)
    (h : ∀ (n : ℕ) (m : ℤ), t + a * (2:ℝ)^((n:ℝ) * b + (m:ℝ)) ∈ K) :
    ∀ x : ℝ, t + a * (2:ℝ)^x ∈ K := by
  have hz : DenseRange (fun n : ℤ => n • (b : AddCircle (1:ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hb)
  have hn := denseRange_zsmul_iff_nsmul.mp hz
  let S := Set.range (fun n : ℕ => n • (b : AddCircle (1:ℝ)))
  let p := fun x : ℝ => (x : AddCircle (1:ℝ))
  have ho : IsOpenMap p := QuotientAddGroup.isOpenMap_coe
  have he : p ⁻¹' S ⊆ (fun x : ℝ => t + a * (2:ℝ)^x) ⁻¹' K := by
    rintro x ⟨n,hnx⟩
    change n • (b : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) at hnx
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at hnx
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hnx)
    have em : (m:ℝ) = -((n:ℝ) * b) + x := by simpa using hm
    have hx : x = (n:ℝ) * b + (m:ℝ) := by linarith
    rw [hx]
    exact h n m
  have hc : Continuous (fun x : ℝ => t + a * (2:ℝ)^x) := by fun_prop (disch := norm_num)
  intro x
  exact closure_minimal he (hk.preimage hc) (ho.preimage_closure_subset_closure_preimage (hn (p x)))

lemma full (hk : IsClosed K) (hp : ∀ x ∈ K, ∀ m : ℤ, x + (m:ℝ) ∈ K)
    (ha : a ≠ 0) (hb : Irrational b)
    (h : ∀ (n : ℕ) (m : ℤ), t + a * (2:ℝ)^((n:ℝ) * b + (m:ℝ)) ∈ K) :
    ∀ y : ℝ, y ∈ K := by
  intro y
  obtain ⟨m,hm⟩ : ∃ m : ℤ, 0 < (y + (m:ℝ) - t) / a := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · obtain ⟨m,hm⟩ := exists_int_lt (t-y)
      exact ⟨m,div_pos_of_neg_of_neg (by linarith) hneg⟩
    · obtain ⟨m,hm⟩ := exists_int_gt (t-y)
      exact ⟨m,div_pos (by linarith) hpos⟩
  have hi := hp _ (fill hk hb h (Real.logb 2 ((y + (m:ℝ) - t)/a))) (-m)
  rw [Real.rpow_logb (by norm_num) (by norm_num) hm, mul_div_cancel₀ _ ha, Int.cast_neg] at hi
  convert hi using 1
  ring

variable
  {r l : ℕ → ℕ} {q : ℕ → ℤ}

lemma grow
    (mag : ∀ (x : ℕ → ℝ) (r : ℕ → ℕ) (q : ℕ → ℤ) (s w : ℝ),
      (∀ i, x i ∈ K) → Tendsto x atTop (𝓝 s) → Tendsto r atTop atTop →
      Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^(x i) - (q i:ℝ)) atTop (𝓝 w) → s + w ∈ K)
    (hr : Tendsto r atTop atTop)
    (hz : Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ)) atTop (𝓝 0))
    (ha : a ≠ 0) (h : ∀ m : ℤ, t + a * (2:ℝ)^(m:ℝ) ∈ K) :
    ∀ m : ℤ, t + (a * ((2:ℝ)^t * Real.log 2)) * (2:ℝ)^(m:ℝ) ∈ K := by
  intro m
  let u := a * (2:ℝ)^(m:ℝ)
  have hu : u ≠ 0 := mul_ne_zero ha (by positivity)
  let v (i : ℕ) := u / (2:ℝ)^(r i)
  have hv : Tendsto v atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hr)
  have hvm (i : ℕ) : t + v i ∈ K := by
    have hh := h (m - (r i:ℤ))
    rw [Int.cast_sub, Int.cast_natCast, Real.rpow_sub (by norm_num),
      Real.rpow_natCast, ← mul_div_assoc] at hh
    exact hh
  have hvo : Tendsto v atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hv, Eventually.of_forall (fun i => div_ne_zero hu (by positivity))⟩
  have hd : HasDerivAt (fun x : ℝ => (2:ℝ)^x) ((2:ℝ)^t * Real.log 2) t := by
    simpa only [id_eq, one_mul, mul_one, mul_comm] using
      (hasDerivAt_id t).const_rpow (by norm_num : (0:ℝ)<2)
  have he : Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^(t + v i) - (q i:ℝ)) atTop
      (𝓝 (a * ((2:ℝ)^t * Real.log 2) * (2:ℝ)^(m:ℝ))) := by
    have hs := ((hd.tendsto_slope_zero.comp hvo).const_mul u).add hz
    rw [add_zero, show u * ((2:ℝ)^t * Real.log 2) =
      a * ((2:ℝ)^t * Real.log 2) * (2:ℝ)^(m:ℝ) by dsimp [u]; ring] at hs
    apply hs.congr
    intro i
    simp only [Function.comp_apply, smul_eq_mul]
    have hcancel : u * (v i)⁻¹ = (2:ℝ)^(r i) := by
      dsimp [v]
      field_simp
    rw [← mul_assoc, hcancel]
    ring
  apply mag _ r q t _ hvm _ hr he
  simpa using hv.const_add t

lemma seed
    (mag : ∀ (x : ℕ → ℝ) (r : ℕ → ℕ) (q : ℕ → ℤ) (s w : ℝ),
      (∀ i, x i ∈ K) → Tendsto x atTop (𝓝 s) → Tendsto r atTop atTop →
      Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^(x i) - (q i:ℝ)) atTop (𝓝 w) → s + w ∈ K)
    (ht : t ∈ K) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    (hv : Tendsto (fun i => (2:ℝ)^(l i) * ((2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ))) atTop (𝓝 a)) :
    ∀ m : ℤ, t + a * (2:ℝ)^(m:ℝ) ∈ K := by
  intro m
  let j (i : ℕ) := ((l i:ℤ) + m).toNat
  have htop : Tendsto (fun i => r i + j i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (r i) (j i)) hr
  apply mag (fun _ => t) (fun i => r i + j i) (fun i => q i * 2^(j i)) t _
    (fun _ => ht) tendsto_const_nhds htop
  apply (hv.mul_const ((2:ℝ)^(m:ℝ))).congr'
  filter_upwards [hl.eventually (eventually_ge_atTop (-m).toNat)] with i hi
  have h0 : 0 ≤ (l i:ℤ) + m := by omega
  have hj : (2:ℝ)^(j i) = (2:ℝ)^(l i) * (2:ℝ)^(m:ℝ) := by
    rw [← Real.rpow_natCast, show (j i:ℝ) = (l i:ℝ) + (m:ℝ) by
      dsimp [j]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, Int.cast_add, Int.cast_natCast],
      Real.rpow_add (by norm_num), Real.rpow_natCast]
  push_cast
  rw [pow_add, hj]
  ring

lemma normalize (d : ℕ → ℝ) (hne : ∀ i, d i ≠ 0)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∃ (l f : ℕ → ℕ) (a : ℝ), Tendsto l atTop atTop ∧ StrictMono f ∧ a ≠ 0 ∧
      Tendsto (fun i => (2:ℝ)^(l (f i)) * d (f i)) atTop (𝓝 a) := by
  have hex (i : ℕ) : ∃ j : ℕ, |d i| ≤ 1 → |(2:ℝ)^j * d i| ∈ Icc (1/2:ℝ) 1 := by
    by_cases hi : |d i| ≤ 1
    · have hh := abs_pos.mpr (hne i)
      obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
        (show 1 ≤ 1/|d i| by rw [le_div_iff₀ hh, one_mul]; exact hi)
        (by norm_num : (1:ℝ)<2)
      rw [pow_succ, div_lt_iff₀ hh] at hj'
      rw [le_div_iff₀ hh] at hj
      refine ⟨j,fun _ => ?_⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
      exact ⟨by linarith, hj⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose l hl using hex
  have hd' : Tendsto (fun i => |d i|) atTop (𝓝 0) := by simpa using hd.abs
  have he : ∀ᶠ i in atTop, |(2:ℝ)^(l i) * d i| ∈ Icc (1/2:ℝ) 1 :=
    (hd'.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).mono fun i hi => hl i hi.le
  have ht : Tendsto l atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    have hn := hd'.const_mul ((2:ℝ)^j)
    rw [mul_zero] at hn
    filter_upwards [he, hn.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi hc
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(l i))] at hi
    by_contra! h
    exact hc.not_ge (hi.1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.le) (abs_nonneg _)))
  obtain ⟨a,_,f,hf,ha⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).tendsto_subseq'
    (x := fun i => (2:ℝ)^(l i) * d i) (he.mono fun i hi => abs_le.mp hi.2).frequently
  have hab : |a| ∈ Icc (1/2:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ha.abs (hf.tendsto_atTop.eventually he)
  refine ⟨l,f,a,ht,hf,?_,ha⟩
  exact abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hab.1)

theorem returns
    (mag : ∀ (x : ℕ → ℝ) (r : ℕ → ℕ) (q : ℕ → ℤ) (s w : ℝ),
      (∀ i, x i ∈ K) → Tendsto x atTop (𝓝 s) → Tendsto r atTop atTop →
      Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^(x i) - (q i:ℝ)) atTop (𝓝 w) → s + w ∈ K)
    (hk : IsClosed K)
    (hp : ∀ x ∈ K, ∀ m : ℤ, x + (m:ℝ) ∈ K)
    (ht : t ∈ K) (hb : Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2)))
    (hr : Tendsto r atTop atTop)
    (hne : ∀ i, (2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ) ≠ 0)
    (hz : Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^t - (q i:ℝ)) atTop (𝓝 0)) :
    ∀ y : ℝ, y ∈ K := by
  obtain ⟨l,f,a,hl,hf,ha,hs⟩ := normalize _ hne hz
  have hi := hf.tendsto_atTop
  have base := seed (q := q ∘ f) mag ht (hr.comp hi) (hl.comp hi) hs
  apply full hk hp ha hb
  let b := Real.logb 2 ((2:ℝ)^t * Real.log 2)
  intro n
  have step : ∀ j : ℕ, ∀ m : ℤ,
      t + (a * (2:ℝ)^((j:ℝ) * b)) * (2:ℝ)^(m:ℝ) ∈ K := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have h := grow mag hr hz (mul_ne_zero ha (by positivity : (2:ℝ)^((j:ℝ)*b) ≠ 0)) ih
      have he : (2:ℝ)^b = (2:ℝ)^t * Real.log 2 := Real.rpow_logb
        (by norm_num) (by norm_num) (mul_pos (by positivity) (Real.log_pos (by norm_num)))
      rw [Nat.cast_succ, add_mul, one_mul, Real.rpow_add (by norm_num), he, ← mul_assoc]
      exact h
  intro m
  rw [Real.rpow_add (by norm_num), ← mul_assoc]
  exact step n m

end Turn

lemma down_once {x : ℝ} (h : Reach ⌊(2:ℝ)^((2:ℝ)^(x+1))⌋₊) :
    Reach ⌊(2:ℝ)^((2:ℝ)^x)⌋₊ := by
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_two] at h
  let u := (2:ℝ)^((2:ℝ)^x)
  have h0 : 0 ≤ u := by dsimp [u]; positivity
  have hl : ⌊u⌋₊ ≤ Nat.sqrt ⌊u^2⌋₊ := by
    rw [Nat.le_sqrt, Nat.le_floor_iff (sq_nonneg _)]
    push_cast
    nlinarith [Nat.floor_le h0]
  have hu : Nat.sqrt ⌊u^2⌋₊ < ⌊u⌋₊+1 := by
    rw [Nat.sqrt_lt, Nat.floor_lt (sq_nonneg _)]
    push_cast
    nlinarith [Nat.lt_floor_add_one u]
  have he : ⌊u⌋₊ = Nat.sqrt ⌊u^2⌋₊ := le_antisymm hl (Nat.lt_succ_iff.mp hu)
  change Reach ⌊u⌋₊
  rw [he]
  exact Reach.sqrt h

lemma down_many (x : ℝ) (n : ℕ) (h : Reach ⌊(2:ℝ)^((2:ℝ)^(x+(n:ℝ)))⌋₊) :
    Reach ⌊(2:ℝ)^((2:ℝ)^x)⌋₊ := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at h
    exact ih (down_once h)

lemma select_near {x : ℝ} (hx : 0 < x) (h : x ∈ closure {z : ℝ | Reach ⌊z⌋₊}) :
    ∃ b : ℕ, Reach b ∧ |(b:ℝ) - x| ≤ 2 := by
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp h (min 1 x) (lt_min one_pos hx)
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hd
  have hn : 0 ≤ z := by linarith
  exact ⟨⌊z⌋₊,hz,abs_le.mpr (by constructor <;> linarith [Nat.floor_le hn,Nat.lt_floor_add_one z])⟩

lemma get_back (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ y : ℝ, (2:ℝ)^((2:ℝ)^y) ∈ closure {z : ℝ | Reach ⌊z⌋₊}) :
    Reach n := by
  have hl : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (1:ℝ) < (n:ℝ) + 1/2 := by linarith
  specialize h (Real.logb 2 (Real.logb 2 ((n:ℝ)+1/2)))
  rw [Real.rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) hp),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp h (1/2) (by norm_num)
  rw [Real.dist_eq, abs_lt] at hd
  have he : ⌊z⌋₊ = n := Nat.floor_eq_iff (by linarith : 0 ≤ z) |>.mpr ⟨by linarith,by linarith⟩
  rw [← he]
  exact hz

/-- Lower an accessible factorial by an integral number of square roots. -/
lemma lift_back (x : ℕ) (hx : Reach x) (hx' : 2 ≤ x)
    (q : ℤ) (hq : 0 ≤ q) :
    Reach ⌊(2:ℝ)^((2:ℝ)^(Real.logb 2 (Real.logb 2 (x:ℝ)) - (q:ℝ)))⌋₊ := by
  apply down_many _ q.toNat
  have hc : (q.toNat:ℝ) = (q:ℝ) := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hq]
  have hp : (1:ℝ) < (x:ℝ) := by exact_mod_cast (show 1 < x from hx')
  rw [hc,sub_add_cancel,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) hp),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Nat.floor_natCast]
  exact hx

lemma drift (h : H2)
    (x : ℕ → ℝ) (r : ℕ → ℕ) (q : ℕ → ℤ) (s w : ℝ)
    (hm : ∀ i, ∀ m : ℤ, (2:ℝ)^((2:ℝ)^(x i + (m:ℝ))) ∈ closure {z : ℝ | Reach ⌊z⌋₊})
    (hx : Tendsto x atTop (𝓝 s)) (hr : Tendsto r atTop atTop)
    (hw : Tendsto (fun i => (2:ℝ)^(r i) * (2:ℝ)^(x i) - (q i:ℝ)) atTop (𝓝 w)) :
    ∀ m : ℤ, (2:ℝ)^((2:ℝ)^(s + w + (m:ℝ))) ∈ closure {z : ℝ | Reach ⌊z⌋₊} := by
  let Y (i : ℕ) := (2:ℝ)^((r i:ℝ) + x i)
  have hy : Tendsto Y atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2
    (by norm_num)).comp ((tendsto_natCast_atTop_atTop.comp hr).atTop_add hx)
  have hz : Tendsto (fun i => Y i - (q i:ℝ)) atTop (𝓝 w) := by
    simpa only [Y, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast] using hw
  have hq : Tendsto (fun i => (q i:ℝ)) atTop atTop := by
    apply (hy.atTop_add hz.neg).congr
    intro i
    ring
  have ha (i : ℕ) : ∃ b : ℕ, Reach b ∧ |(b:ℝ) - (2:ℝ)^(Y i)| ≤ 2 := by
    apply select_near (by positivity)
    simpa only [Y, Int.cast_natCast, add_comm] using hm i (r i)
  choose b hb he using ha
  have hb2 : ∀ᶠ i in atTop, 2 ≤ b i := by
    have hg := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hy
    filter_upwards [hg.eventually (eventually_ge_atTop 4)] with i hi
    change (4:ℝ) ≤ (2:ℝ)^(Y i) at hi
    exact_mod_cast (show (2:ℝ) ≤ (b i:ℝ) by linarith [(abs_le.mp (he i)).1])
  intro m
  let J (i : ℕ) := (r i:ℤ) + q i - m
  let B (i : ℕ) := Real.logb 2 (Real.logb 2 ((b i).factorial:ℝ))
  have ht : Tendsto (fun i => B i - (J i:ℝ)) atTop (𝓝 (s + w + (m:ℝ))) := by
    have hf := (((h Y b hy he).add hx).add hz).add_const (m:ℝ)
    rw [zero_add] at hf
    apply hf.congr
    intro i
    have hY : Real.logb 2 (Y i) = (r i:ℝ) + x i :=
      Real.logb_rpow (by norm_num) (by norm_num)
    rw [hY]
    dsimp [B,J]
    push_cast
    ring
  have hc := Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)
  apply isClosed_closure.mem_of_tendsto ((hc.comp hc).continuousAt.tendsto.comp ht)
  filter_upwards [hb2,hq.eventually (eventually_ge_atTop (m:ℝ))] with i hi hi'
  have hm' : m ≤ q i := by exact_mod_cast hi'
  have hj : 0 ≤ J i := by dsimp [J]; omega
  have hf : 2 ≤ (b i).factorial := hi.trans (Nat.self_le_factorial _)
  exact subset_closure (lift_back _ (Reach.fact (hb i)) hf _ hj)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139004.main := by
  rintro ⟨t,r,q,ht,hb,hr,hne,hz⟩ h n hn
  let K : Set ℝ := {x | ∀ m : ℤ,
    (2:ℝ)^((2:ℝ)^(x + (m:ℝ))) ∈ closure {z : ℝ | Reach ⌊z⌋₊}}
  have hc : IsClosed K := by
    unfold K
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro m
    exact isClosed_closure.preimage (show Continuous
      (fun x : ℝ => (2:ℝ)^((2:ℝ)^(x + (m:ℝ)))) by fun_prop (disch := norm_num))
  have hp : ∀ x ∈ K, ∀ m : ℤ, x + (m:ℝ) ∈ K := by
    intro x hx m j
    simpa only [Int.cast_add,add_assoc] using hx (m+j)
  have hall := Turn.returns (K := K) (drift h) hc hp ht hb hr hne hz
  apply get_back n hn
  intro y
  simpa only [Int.cast_zero,add_zero] using hall y 0

end OMA.R_oeis_a139004_R2
