import OMAStatements.S_mo_335807

/-!
# Continuity of the return Green function

Source: https://mathoverflow.net/questions/335807

For groups with Følner sets we tilt the weights and use finite energy.
For the other groups we count chords in return words and bound the
radial variation uniformly on bounded sublevel sets.
-/

section

/-!
Reduction to radial continuity uniform on a bounded sublevel set.
-/
open OMA.S_mo_335807 Filter Topology Set

namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G} {u v w : S → ℝ}

theorem coeff_nonneg (hu : 0 ≤ u) (n : ℕ) : 0 ≤ convPowAtOne u n := by
  classical
  unfold convPowAtOne
  refine Finset.sum_nonneg fun f _ => ?_
  split
  · exact Finset.prod_nonneg fun i _ => hu (f i)
  · exact le_rfl

theorem coeff_mono (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    convPowAtOne u n ≤ convPowAtOne v n := by
  classical
  unfold convPowAtOne
  refine Finset.sum_le_sum fun f _ => ?_
  split
  · exact Finset.prod_le_prod (fun i _ => hu (f i)) fun i _ => huv (f i)
  · exact le_rfl

theorem coeff_cont (n : ℕ) : Continuous (fun w : S → ℝ => convPowAtOne w n) := by
  classical
  unfold convPowAtOne
  refine continuous_finsetSum _ fun f _ => ?_
  split
  · exact continuous_finsetProd _ fun i _ => continuous_apply (f i)
  · exact continuous_const

theorem mono (hu : 0 ≤ u) (huv : u ≤ v) : green u ≤ green v :=
  ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (coeff_mono hu huv n)

theorem real_mono (hu : 0 ≤ u) (huv : u ≤ v) (hv : green v ≠ ⊤) :
    (green u).toReal ≤ (green v).toReal :=
  ENNReal.toReal_mono hv (mono hu huv)

theorem continuous_below (hv : 0 ≤ v) (hfin : green v ≠ ⊤) :
    ContinuousOn (fun w : S → ℝ => (green w).toReal) (Icc 0 v) := by
  have hs := ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (convPowAtOne v n)) hfin
  simp only [ENNReal.toReal_ofReal (coeff_nonneg hv _)] at hs
  have h := continuousOn_tsum (s := Icc (0 : S → ℝ) v)
    (f := fun n x => convPowAtOne x n) (fun n => (coeff_cont n).continuousOn) hs
    (fun n x hx => by
      rw [Real.norm_of_nonneg (coeff_nonneg hx.1 n)]
      exact coeff_mono hx.1 hx.2 n)
  refine h.congr fun x hx => ?_
  unfold green
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n => ENNReal.toReal_ofReal (coeff_nonneg hx.1 n)

theorem radial_cont (hv : 0 ≤ v) (hfin : green v ≠ ⊤) :
    ContinuousOn (fun r : ℝ => (green (r • v)).toReal) (Icc 0 1) := by
  refine (continuous_below hv hfin).comp (continuous_id.smul continuous_const).continuousOn
    (fun r hr => ⟨smul_nonneg hr.1 hv, ?_⟩)
  exact smul_le_of_le_one_left hv hr.2

theorem interior (hw : ∀ s, 0 < w s) (h : ∃ v : S → ℝ, (∀ s, w s < v s) ∧ green v ≠ ⊤) :
    ContinuousAt (fun u : S → ℝ => (green u).toReal) w := by
  obtain ⟨v, hv, hfin⟩ := h
  refine (continuous_below (v := v) (fun s => (hw s).le.trans (hv s).le) hfin).continuousAt ?_
  have he : ∀ᶠ u : S → ℝ in 𝓝 w, ∀ s, u s ∈ Ioo 0 (v s) :=
    eventually_all.mpr fun s => (continuous_apply s).continuousAt
      (Ioo_mem_nhds (hw s) (hv s))
  exact he.mono fun u hu => ⟨fun s => (hu s).1.le, fun s => (hu s).2.le⟩


/-- It suffices to control radial variations at weights whose Green value
is bounded by one more than the value at the point of interest. -/
theorem of_radial_estimate (hw : ∀ s, 0 < w s) (hfin : green w ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ u : S → ℝ, (∀ s, w s / 4 ≤ u s ∧ u s ≤ 2 * w s) →
        green u ≠ ⊤ → (green u).toReal ≤ (green w).toReal + 1 →
        (green u).toReal < (green (r • u)).toReal + ε) :
    ContinuousWithinAt (fun u : S → ℝ => (green u).toReal)
      {u | (∀ s, 0 < u s) ∧ green u ≠ ⊤} w := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hr', he⟩ := h (min ε 1) (lt_min hε zero_lt_one)
  have hn : ∀ᶠ v : S → ℝ in 𝓝 w, ∀ s, w s / 2 < v s ∧ v s < 2 * w s ∧
      r * w s < v s ∧ r * v s < w s := by
    refine eventually_all.mpr fun s => ?_
    have ht := (continuous_apply (A := fun _ : S => ℝ) s).continuousAt (x := w)
    have hlt : r * w s < w s := mul_lt_of_lt_one_left (hw s) hr'
    exact (ht.eventually (lt_mem_nhds (half_lt_self (hw s)))).and
      ((ht.eventually (gt_mem_nhds (by linarith [hw s] : w s < 2 * w s))).and
        ((ht.eventually (lt_mem_nhds hlt)).and
          ((continuousAt_const.mul ht).eventually (gt_mem_nhds hlt))))
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv'
  have hv0 : 0 ≤ v := fun s => (hv'.1 s).le
  have hw0 : 0 ≤ w := fun s => (hw s).le
  have hhalf : (1 / 2 : ℝ) • v ≤ w := by
    intro s
    change 1 / 2 * v s ≤ w s
    linarith [(hv s).2.1]
  have upper (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1)
      (hle : (green (t • v)).toReal ≤ (green w).toReal + 1) :
      (green (t • v)).toReal < (green w).toReal + min ε 1 := by
    have ht0 : 0 ≤ t := le_trans (by norm_num) ht.1
    have ht1 : t • v ≤ v := smul_le_of_le_one_left hv0 ht.2
    have htv := smul_nonneg ht0 hv0
    have hu : ∀ s, w s / 4 ≤ (t • v) s ∧ (t • v) s ≤ 2 * w s := by
      intro s
      refine ⟨?_, (ht1 s).trans (hv s).2.1.le⟩
      change w s / 4 ≤ t * v s
      nlinarith [(hv s).1, ht.1, show 0 ≤ v s from hv0 s]
    have htv' := ne_top_of_le_ne_top hv'.2 (mono htv ht1)
    refine (he _ hu htv' hle).trans_le (add_le_add_left ?_ _)
    apply real_mono (smul_nonneg hr htv) _ hfin
    exact fun s => (mul_le_mul_of_nonneg_left (ht1 s) hr).trans (hv s).2.2.2.le
  have cap : (green v).toReal ≤ (green w).toReal + 1 := by
    by_contra! hc
    have hf := (radial_cont hv0 hv'.2).mono
      (show Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 from Icc_subset_Icc_left (by norm_num))
    have hm := real_mono (smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hv0) hhalf hfin
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hf
      (show (green w).toReal + 1 ∈ _ from ⟨by linarith, by simpa using hc.le⟩)
    have hf' := upper t ht heq.le
    linarith [min_le_right ε (1 : ℝ)]
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · have hf := upper 1 (by constructor <;> norm_num) (by simpa using cap)
    rw [one_smul] at hf
    linarith [min_le_left ε (1 : ℝ)]
  · have hb := he w (fun s => by constructor <;> linarith [hw s]) hfin (by linarith)
    have hm := real_mono (smul_nonneg hr hw0) (v := v) (fun s => (hv s).2.2.1.le) hv'.2
    linarith [min_le_left ε (1 : ℝ)]

end LoopGreen

end

section

/-!
An energy estimate for a ratio of two translates of a positive kernel.
-/
namespace LoopEnergy

variable {G : Type} [Group G] {ι : Type} [Fintype ι]

theorem energy (r : ι → G) (F : G → ι → ℝ) (u : G → ℝ)
    (hn : ∀ x i, 0 ≤ F x i) (hs : ∀ i, Summable fun x => F x i)
    (hb : ∀ x, ∑ i, F x i = ∑ i, F (x * (r i)⁻¹) i)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (d : G → ℝ) (D : ℝ) (hd : HasSum d D)
    (hdrift : ∀ x, 0 ≤ d x ∧ ∑ i, F x i * (u x - u (x * r i)) ≤ d x) :
    ∃ E : ℝ, E ≤ 2 * D ∧
      HasSum (fun x => ∑ i, F x i * (u (x * r i) - u x) ^ 2) E := by
  let H (i : ι) (x : G) := F x i * u (x * r i) ^ 2
  have hsH (i : ι) : Summable (H i) := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hn x i) (sq_nonneg _))
      (fun x => mul_le_of_le_one_right (hn x i) ?_) (hs i)
    exact pow_le_one₀ (hu _).1 (hu _).2
  have htel (i : ι) : HasSum (fun x => H i x - H i (x * (r i)⁻¹)) 0 := by
    have h := (hsH i).hasSum
    have hr := (Equiv.mulRight (r i)⁻¹).hasSum_iff.mpr h
    have hw := h.sub hr
    rw [sub_self] at hw
    exact hw
  have ht : HasSum (fun x => ∑ i, (H i x - H i (x * (r i)⁻¹))) 0 := by
    simpa only [Finset.sum_const_zero] using
      (hasSum_sum (s := Finset.univ) (fun i _ => htel i))
  have hmaj := ht.add (hd.mul_left 2)
  have hle (x : G) : ∑ i, F x i * (u (x * r i) - u x) ^ 2 ≤
      (∑ i, (H i x - H i (x * (r i)⁻¹))) + 2 * d x := by
    have h₁ : ∑ i, F x i * (u (x * r i) - u x) ^ 2 =
        (∑ i, (H i x - F x i * u x ^ 2)) +
        2 * u x * ∑ i, F x i * (u x - u (x * r i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold H
      ring
    rw [h₁, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hb x,
      Finset.sum_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [H, inv_mul_cancel_right]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hdrift x).2 (hu x).1).trans
          (mul_le_of_le_one_left (hdrift x).1 (hu x).2)) (by norm_num)
  have he := Summable.of_nonneg_of_le (fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hn x i) (sq_nonneg (u (x * r i) - u x))) hle hmaj.summable
  exact ⟨_, by simpa only [zero_add] using hasSum_le hle he.hasSum hmaj, he.hasSum⟩


/-- The energy of the ratio of a normalized translate of K to K
is bounded independently of the translating element a. -/
theorem translate [DecidableEq G] (r : ι → G) (p : ι → ℝ) (K : G → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ x, 0 < K x)
    (hr : ∀ x, ∑ i, p i * K (x * r i) = K x - if x = 1 then 1 else 0)
    (hl : ∀ x, ∑ i, p i * K (r i * x) = K x - if x = 1 then 1 else 0)
    (hh : ∀ x y, K x * K y ≤ K 1 * K (x * y))
    (hs : Summable (fun x => K x⁻¹ * K x)) (a : G) :
    let u := fun x => (K a / K 1 * K (a⁻¹ * x)) / K x
    ∃ E : ℝ, E ≤ 2 * K 1 ∧ HasSum (fun x =>
      ∑ i, K x⁻¹ * (p i * K (x * r i)) * (u (x * r i) - u x) ^ 2) E := by
  intro u
  let F (x : G) (i : ι) := K x⁻¹ * (p i * K (x * r i))
  have hn (x : G) (i : ι) : 0 ≤ F x i :=
    mul_nonneg (hk _).le (mul_nonneg (hp i) (hk _).le)
  have hrow (x : G) : ∑ i, F x i = K x⁻¹ * (K x - if x = 1 then 1 else 0) := by
    simp only [F, ← Finset.mul_sum, hr]
  have hb (x : G) : ∑ i, F x i = ∑ i, F (x * (r i)⁻¹) i := by
    rw [hrow]
    have hc : ∑ i, F (x * (r i)⁻¹) i = (∑ i, p i * K (r i * x⁻¹)) * K x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      ring
    simp only [hc, hl, inv_eq_one]
    by_cases hx : x = 1
    · simp [hx, mul_comm]
    · simp [hx]
  have hf (i : ι) : Summable (fun x => F x i) := by
    refine Summable.of_nonneg_of_le (fun x => hn x i) (fun x => ?_) hs
    refine (Finset.single_le_sum (f := F x) (fun j _ => hn x j)
      (Finset.mem_univ i)).trans ?_
    rw [hrow]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num)) (hk _).le
  have hu (x : G) : u x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (div_nonneg (hk _).le (hk _).le) (hk _).le)
      (hk _).le, (div_le_one (hk x)).mpr ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (hk 1)]
    simpa only [mul_inv_cancel_left, mul_comm (K 1)] using hh a (a⁻¹ * x)
  refine energy r F u hn hf hb hu (fun x => if x = a then K 1 else 0) (K 1)
    (hasSum_ite_eq a (K 1)) (fun x => ⟨by split <;> simp [le_of_lt (hk 1)], ?_⟩)
  have hm : ∑ i, F x i * u (x * r i) =
      K x⁻¹ * (K a / K 1) * ∑ i, p i * K (a⁻¹ * x * r i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, u, mul_assoc a⁻¹]
    field_simp [(hk (x * r i)).ne', (hk 1).ne']
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hrow, hm, hr]
  have hux : K x * u x = K a / K 1 * K (a⁻¹ * x) :=
    mul_div_cancel₀ _ (hk x).ne'
  have hle : K x⁻¹ * (K x - if x = 1 then 1 else 0) * u x ≤
      K x⁻¹ * (K x * u x) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num)) (hk _).le) (hu x).1
  refine (sub_le_sub hle le_rfl).trans ?_
  simp only [hux, inv_mul_eq_one]
  by_cases hxa : x = a
  · subst x
    simp only [↓reduceIte]
    have ha : K a⁻¹ * (K a / K 1) ≤ K 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (hk 1)]
      simpa only [inv_mul_cancel] using hh a⁻¹ a
    linarith only [ha]
  · simp only [hxa, Ne.symm hxa, ↓reduceIte]
    exact le_of_eq (by ring)

end LoopEnergy

end

section

/-!
A finite moment obstruction for rooted loops. The two observables are the
rescaled length N and the rescaled sum X over pairs of equal vertices.
The measure includes a factor of the reciprocal of the length.
-/

namespace LoopMoment

noncomputable def exponent : ℝ := 99999 / 100000

theorem obstruction {ι : Type*} (s : Finset ι) (p N X : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (h₂ : ∑ i ∈ s, p i * N i ^ 2 = 1)
    (h₃ : ∑ i ∈ s, p i * N i ^ 3 = exponent)
    (h₄ : ∑ i ∈ s, p i * N i ^ 4 ≤ 2)
    (h₅ : 1 + exponent / 10 + (∑ i ∈ s, p i * N i ^ 4) / 200 +
      (∑ i ∈ s, p i * N i ^ 5) / 6000 ≤ 10 / 9)
    (h₆ : ∑ i ∈ s, p i * N i ^ 6 ≤ 768)
    (hx₁ : ∑ i ∈ s, p i * X i * N i = 2 * exponent)
    (hx₂ : ∑ i ∈ s, p i * X i * N i ^ 2 =
      2 * (∑ i ∈ s, p i * N i ^ 4) + 2 * exponent ^ 2)
    (hx₃ : ∑ i ∈ s, p i * X i * N i ^ 3 =
      2 * (∑ i ∈ s, p i * N i ^ 5) + 6 * exponent * (∑ i ∈ s, p i * N i ^ 4)) :
    12 * exponent ^ 2 + 4 * (∑ i ∈ s, p i * N i ^ 4) + 1 / 1000 <
      ∑ i ∈ s, p i * X i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, (p i * X i ^ 2 + 4 * exponent * (p i * X i * N i)
      - 8 * (p i * X i * N i ^ 2) - (p i * X i * N i ^ 3) / 500
      + 4 * exponent ^ 2 * (p i * N i ^ 2) - 16 * exponent * (p i * N i ^ 3)
      + (16 - exponent / 250) * (p i * N i ^ 4) + (p i * N i ^ 5) / 125
      + (p i * N i ^ 6) / 1000000) := by
    refine Finset.sum_nonneg fun i hi => ?_
    convert mul_nonneg (hp i hi)
      (sq_nonneg (X i + 2 * exponent * N i - 4 * N i ^ 2 - N i ^ 3 / 1000)) using 1
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, hx₁, hx₂, hx₃, h₂, h₃] at h
  unfold exponent at *
  linarith only [h, h₄, h₅, h₆]

end LoopMoment

end

section

/-!
A second moment estimate for a measure on loops. The observable N is
rescaled length and X is a weighted count of pairs of equal vertices.
-/
namespace LoopMoment

noncomputable def alpha : ℝ := 99999 / 100000

theorem variance {ι : Type*} (p N X : ι → ℝ) (y z v b : ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h₂ : HasSum (fun i => p i * N i ^ 2) 1)
    (h₃ : HasSum (fun i => p i * N i ^ 3) alpha)
    (h₄ : HasSum (fun i => p i * N i ^ 4) y)
    (h₅ : HasSum (fun i => p i * N i ^ 5) z)
    (h₆ : HasSum (fun i => p i * N i ^ 6) v)
    (hx₁ : HasSum (fun i => p i * X i * N i) (2 * alpha))
    (hx₂ : HasSum (fun i => p i * X i * N i ^ 2) (2 * y + 2 * alpha ^ 2))
    (hx₃ : HasSum (fun i => p i * X i * N i ^ 3) (2 * z + 6 * alpha * y))
    (hb : HasSum (fun i => p i * X i ^ 2) b)
    (hy : y ≤ 2) (hz : 1 + alpha / 10 + y / 200 + z / 6000 ≤ 10 / 9)
    (hv : v ≤ 768) :
    12 * alpha ^ 2 + 4 * y + 1 / 1000 < b := by
  have ha := (hb.add (hx₁.mul_left (4 * alpha))).sub (hx₂.mul_left 8)
  have hc := (ha.sub (hx₃.mul_left (1 / 500))).add (h₂.mul_left (4 * alpha ^ 2))
  have hd := (hc.sub (h₃.mul_left (16 * alpha))).add (h₄.mul_left (16 - alpha / 250))
  have he := (hd.add (h₅.mul_left (1 / 125))).add (h₆.mul_left (1 / 1000000))
  have h := hasSum_le (fun i => by
    change (0 : ℝ) ≤ _
    convert mul_nonneg (hp i)
      (sq_nonneg (X i + 2 * alpha * N i - 4 * N i ^ 2 - N i ^ 3 / 1000)) using 1
    all_goals first | rfl | ring) hasSum_zero he
  unfold alpha at h hz ⊢
  linarith only [h, hy, hz, hv]

end LoopMoment

end

/-!
The coefficient A counts products at every group element. To compare two
kernels, iterate the convolution equation off the identity and use the
known comparison at the identity. This gives the first-hit inequality
without a choice of first-hit words.
-/

section

open OMA.S_mo_335807 Filter Topology

noncomputable section
namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

def A (v : S → ℝ) (n : ℕ) (x : G) : ℝ :=
  ∑ f : Fin n → S, if (List.ofFn fun i => ((f i : S) : G)).prod = x then ∏ i, v (f i) else 0

def K (v : S → ℝ) (x : G) := ∑' n, A v n x

def F (v : S → ℝ) (x : G) := K v x⁻¹ * K v x

theorem A_zero (v : S → ℝ) (x : G) : A v 0 x = if x = 1 then 1 else 0 := by
  simp [A, eq_comm]

theorem A_nonneg (hv : 0 ≤ v) (n : ℕ) (x : G) : 0 ≤ A v n x := by
  refine Finset.sum_nonneg fun f _ => ?_
  split
  · exact Finset.prod_nonneg fun i _ => hv _
  · exact le_rfl

theorem A_left (v : S → ℝ) (n : ℕ) (x : G) :
    A v (n+1) x = ∑ s, v s * A v n (s.val⁻¹ * x) := by
  unfold A
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [List.ofFn_succ, Fin.prod_univ_succ, eq_inv_mul_iff_mul_eq]

theorem A_right (v : S → ℝ) (n : ℕ) (x : G) :
    A v (n+1) x = ∑ s, v s * A v n (x * s.val⁻¹) := by
  induction n generalizing x with
  | zero =>
    rw [A_left]
    simp only [A_zero, inv_mul_eq_one, mul_inv_eq_one, eq_comm]
  | succ n ih =>
    rw [A_left]
    conv_lhs => simp only [ih, Finset.mul_sum, mul_assoc]
    conv_rhs => simp only [A_left v n, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem K_one (hv : 0 ≤ v) : K v 1 = (green v).toReal := by
  unfold green K
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n => (ENNReal.toReal_ofReal (coeff_nonneg hv n)).symm

structure Good (v : S → ℝ) : Prop where
  gen : Submonoid.closure (S : Set G) = ⊤
  pos : ∀ i, 0 < v i
  fin : green v ≠ ⊤

theorem Good.nn (h : Good v) : 0 ≤ v := fun i => (h.pos i).le

theorem Good.sum (h : Good v) (x : G) : HasSum (fun n => A v n x) (K v x) := by
  suffices ∀ y ∈ Submonoid.closure (S : Set G), Summable (fun n => A v n y⁻¹) by
    apply Summable.hasSum
    simpa using this x⁻¹ (by rw [h.gen]; trivial)
  intro y hy
  induction hy using Submonoid.closure_induction_left with
  | one =>
    have hs := ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (convPowAtOne v n)) h.fin
    simp only [ENNReal.toReal_ofReal (coeff_nonneg h.nn _)] at hs
    rw [inv_one]
    exact hs
  | mul_left s hs y _ ih =>
    let i : S := ⟨s, hs⟩
    refine (summable_mul_left_iff (h.pos i).ne').mp ?_
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.pos i).le (A_nonneg h.nn _ _))
      (fun n => ?_) ((summable_nat_add_iff 1).mpr ih)
    rw [mul_inv_rev, A_right]
    exact Finset.single_le_sum (f := fun j : S => v j * A v n (y⁻¹ * j.val⁻¹))
      (fun j _ => mul_nonneg (h.pos j).le (A_nonneg h.nn _ _)) (Finset.mem_univ i)

theorem Good.conv (h : Good v) (x : G) (r : S → G)
    (hr : ∀ n, A v (n+1) x = ∑ i, v i * A v n (r i)) :
    ∑ i, v i * K v (r i) = K v x - if x = 1 then 1 else 0 := by
  have hh := hasSum_sum (s := Finset.univ) (fun i _ => (h.sum (r i)).mul_left (v i))
  have hh' : HasSum (fun n => A v (n+1) x) (∑ i, v i * K v (r i)) := hh.congr_fun hr
  have he := ((hasSum_nat_add_iff (f := fun n => A v n x) 1).mp hh').unique (h.sum x)
  rw [eq_sub_iff_add_eq]
  simpa [A_zero] using he

theorem Good.left (h : Good v) (x : G) :
    ∑ i, v i * K v (i.val⁻¹ * x) = K v x - if x = 1 then 1 else 0 :=
  h.conv x _ (fun n => A_left _ n _)

theorem Good.right (h : Good v) (x : G) :
    ∑ i, v i * K v (x * i.val⁻¹) = K v x - if x = 1 then 1 else 0 :=
  h.conv x _ (fun n => A_right _ n _)

theorem Good.kn (h : Good v) (x : G) : 0 ≤ K v x := tsum_nonneg fun n => A_nonneg h.nn n x

theorem Good.one (h : Good v) : 1 ≤ K v 1 := by
  simpa [A_zero, K] using (h.sum 1).summable.le_tsum 0 (fun n _ => A_nonneg h.nn n 1)

theorem Good.step (h : Good v) (x : G) (i : S) : v i * K v x ≤ K v (x * i.val) := by
  have he := Finset.single_le_sum (f := fun j : S => v j * K v (x * i.val * j.val⁻¹))
    (fun j _ => mul_nonneg (h.pos j).le (h.kn _)) (Finset.mem_univ i)
  rw [h.right, mul_inv_cancel_right] at he
  exact he.trans (sub_le_self _ (by split <;> norm_num))

theorem Good.kp (h : Good v) (x : G) : 0 < K v x := by
  have hx : x ∈ Submonoid.closure (S : Set G) := by rw [h.gen]; trivial
  induction hx using Submonoid.closure_induction_right with
  | one => exact lt_of_lt_of_le zero_lt_one h.one
  | mul_right y _ s hs ih => exact (mul_pos (h.pos ⟨s, hs⟩) ih).trans_le (h.step y ⟨s, hs⟩)

theorem Good.hit (h : Good v) (a x : G) : K v a * K v x ≤ K v 1 * K v (a * x) := by
  have hb (n : ℕ) (y : G) : K v a * (∑ j ∈ Finset.range n, A v j y) ≤
      K v 1 * K v (a * y) := by
    induction n generalizing y with
    | zero => simpa using mul_nonneg (h.kn 1) (h.kn (a * y))
    | succ n ih =>
      by_cases hy : y = 1
      · subst y
        rw [mul_one, mul_comm (K v 1)]
        exact mul_le_mul_of_nonneg_left ((h.sum 1).summable.sum_le_tsum _
          (fun j _ => A_nonneg h.nn j _)) (h.kn _)
      rw [Finset.sum_range_succ', A_zero, if_neg hy, add_zero]
      simp only [A_right]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        _ ≤ ∑ i, v i * (K v 1 * K v (a * y * i.val⁻¹)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.mul_sum, mul_left_comm, mul_assoc a]
          exact mul_le_mul_of_nonneg_left (ih _) (h.pos i).le
        _ ≤ _ := by
          simp only [mul_left_comm (v _) (K v 1), ← Finset.mul_sum, h.right]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num)) (h.kn _)
  exact le_of_tendsto (tendsto_const_nhds.mul (h.sum x).tendsto_sum_nat)
    (Eventually.of_forall fun n => hb n x)

theorem Good.F_le (h : Good v) (x : G) : F v x ≤ K v 1 ^ 2 := by
  simpa [F, sq] using h.hit x⁻¹ x

theorem Good.F_mul (h : Good v) (x y : G) : F v x * F v y ≤ K v 1 ^ 2 * F v (x * y) := by
  have ht := mul_le_mul (h.hit y⁻¹ x⁻¹) (h.hit x y)
    (mul_nonneg (h.kn _) (h.kn _)) (mul_nonneg (h.kn _) (h.kn _))
  simp only [F, mul_inv_rev, sq]
  convert ht using 1 <;> first | rfl | ring

theorem A_split (v : S → ℝ) (m n : ℕ) (x : G) :
    HasSum (fun y => A v m y * A v n (y⁻¹ * x)) (A v (m+n) x) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add]
    refine (hasSum_ite_eq (1 : G) (A v n x)).congr_fun fun y => ?_
    by_cases hy : y = 1 <;> simp [A_zero, hy]
  | succ m ih =>
    rw [Nat.succ_add, A_left]
    have hs := hasSum_sum (s := Finset.univ) fun i _ =>
      ((Equiv.mulLeft i.val⁻¹).hasSum_iff.mpr (ih (i.val⁻¹ * x))).mul_left (v i)
    simp only [Function.comp_def, Equiv.coe_mulLeft, mul_inv_rev, inv_inv,
      mul_assoc, mul_inv_cancel_left] at hs
    simp only [A_left v m, Finset.sum_mul]
    simpa only [← mul_assoc] using hs

theorem joint {α β : Type} {f : α → β → ℝ} {g : α → ℝ} {s : ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hg : ∀ a, HasSum (f a) (g a)) (hs : HasSum g s) :
    HasSum (fun p : α × β => f p.1 p.2) s := by
  have ht := (summable_prod_of_nonneg (f := fun p : α × β => f p.1 p.2)
    (fun p => hf _ _)).mpr ⟨fun a => (hg a).summable,
      by simpa only [fun a => (hg a).tsum_eq] using hs.summable⟩
  exact ((ht.hasSum.prod_fiberwise hg).unique hs) ▸ ht.hasSum

theorem swapSum {α β : Type} {f : α → β → ℝ} {g : α → ℝ} {h : β → ℝ} {s : ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hg : ∀ a, HasSum (f a) (g a)) (hs : HasSum g s)
    (hh : ∀ b, HasSum (fun a => f a b) (h b)) : HasSum h s :=
  ((Equiv.prodComm β α).hasSum_iff.mpr (joint hf hg hs)).prod_fiberwise hh

theorem diagSum {f : ℕ → ℝ} {s : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : HasSum (fun n : ℕ => (n + 1 : ℝ) * f n) s) :
    HasSum (fun p : ℕ × ℕ => f (p.1+p.2)) s := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff]
  let g := fun p : Σ n : ℕ, ↥(Finset.HasAntidiagonal.antidiagonal n) => f p.1
  have hg (n : ℕ) : HasSum (fun x : ↥(Finset.HasAntidiagonal.antidiagonal n) => g ⟨n, x⟩)
      ((n+1 : ℝ) * f n) := by
    simpa [g, Finset.Nat.card_antidiagonal] using
      (hasSum_fintype (fun _ : ↥(Finset.HasAntidiagonal.antidiagonal n) => f n))
  have hu := (summable_sigma_of_nonneg (f := g) (fun p => hf _)).mpr
    ⟨fun n => (hg n).summable, by simpa only [fun n => (hg n).tsum_eq] using hs.summable⟩
  have ht : HasSum g s := (hu.hasSum.sigma hg).unique hs ▸ hu.hasSum
  refine ht.congr_fun fun ⟨n, x⟩ => ?_
  exact congrArg f (Finset.HasAntidiagonal.mem_antidiagonal.mp x.prop)

theorem pairSum {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : α × β => f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem Good.moment (h : Good v) {s : ℝ}
    (hs : HasSum (fun n : ℕ => (n+1 : ℝ) * convPowAtOne v n) s) : HasSum (F v) s := by
  refine swapSum (f := fun p : ℕ × ℕ => fun x => A v p.1 x⁻¹ * A v p.2 x)
    (fun _ _ => mul_nonneg (A_nonneg h.nn _ _) (A_nonneg h.nn _ _)) ?_
    (diagSum (coeff_nonneg h.nn) hs) ?_
  · intro p
    simpa [Function.comp_def, A, convPowAtOne] using
      (Equiv.inv G).hasSum_iff.mpr (A_split v p.1 p.2 1)
  · intro x
    unfold F
    exact pairSum (f := fun n => A v n x⁻¹) (g := fun n => A v n x) (h.sum x⁻¹) (h.sum x)

end LoopGreen
end

end

section

open OMA.S_mo_335807 Filter Topology

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

theorem A_scale (r : ℝ) (v : S → ℝ) (n : ℕ) (x : G) :
    A (r • v) n x = r ^ n * A v n x := by
  unfold A
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by
    simp [Pi.smul_apply, Finset.prod_mul_distrib, mul_ite]

theorem Good.scale (h : Good v) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : Good (r • v) :=
  ⟨h.gen, fun i => mul_pos hr (h.pos i), ne_top_of_le_ne_top h.fin
    (mono (smul_nonneg hr.le h.nn) (smul_le_of_le_one_left h.nn hr'))⟩

theorem Good.damped (h : Good v) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (j : ℕ) :
    Summable fun n : ℕ => (n : ℝ) ^ j * convPowAtOne (r • v) n := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one j
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])).mul_right (K v 1)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (coeff_nonneg (h.scale hr hr'.le).nn _)) (fun n => ?_) hs
  change (n : ℝ) ^ j * A (r • v) n 1 ≤ _
  rw [A_scale, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((h.sum 1).summable.le_tsum n (fun k _ => A_nonneg h.nn k 1)) (by positivity)

theorem Good.F_summable (h : Good v) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (F (r • v)) := by
  have hs : Summable fun n : ℕ => (n + 1 : ℝ) * convPowAtOne (r • v) n := by
    simpa [add_mul] using (h.damped hr hr' 1).add (h.damped hr hr' 0)
  exact ((h.scale hr hr'.le).moment hs.hasSum).summable

theorem A_mass (v : S → ℝ) (n : ℕ) :
    HasSum (A v n) ((∑ s, v s) ^ n) := by
  induction n with
  | zero =>
    simpa [funext (A_zero v)] using hasSum_ite_eq (1 : G) (1 : ℝ)
  | succ n ih =>
    rw [pow_succ', Finset.sum_mul]
    simp_rw [show A v (n+1) = _ from funext (A_left v n)]
    exact hasSum_sum fun i _ => ((Equiv.mulLeft i.val⁻¹).hasSum_iff.mpr ih).mul_left (v i)

theorem mass_finite (hv : 0 ≤ v) (hm : ∑ i, v i < 1) : green v ≠ ⊤ := by
  have hp : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  have ht : Summable (convPowAtOne v) := by
    refine Summable.of_nonneg_of_le (coeff_nonneg hv) (fun n => ?_)
      (summable_geometric_of_lt_one hp hm)
    rw [← (A_mass v n).tsum_eq]
    exact (A_mass v n).summable.le_tsum 1 (fun x _ => A_nonneg hv n x)
  exact ht.tsum_ofReal_ne_top

theorem mass_cont (hv : ∀ i, 0 < v i) (hm : ∑ i, v i < 1) :
    ContinuousAt (fun w : S → ℝ => (green w).toReal) v := by
  let t := (1 - ∑ i, v i) / ((Fintype.card S : ℝ) + 1) / 2
  have ht : 0 < t := by unfold t; exact div_pos (div_pos (by linarith) (by positivity)) (by norm_num)
  refine interior hv ⟨fun i => v i + t, fun i => lt_add_of_pos_right _ ht,
    mass_finite (fun i => add_nonneg (hv i).le ht.le) ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have he : t * 2 * ((Fintype.card S : ℝ) + 1) = 1 - ∑ i, v i := by
    unfold t
    field_simp
  nlinarith

theorem Good.finite_cont [Finite G] (h : Good v) :
    ContinuousAt (fun w : S → ℝ => (green w).toReal) v := by
  let := Fintype.ofFinite G
  have he := congrArg (fun f : G → ℝ => ∑ x, f x) (funext h.right)
  change ∑ x, ∑ i, v i * K v (x * i.val⁻¹) =
    ∑ x, (K v x - if x = 1 then 1 else 0) at he
  rw [Finset.sum_comm, Finset.sum_sub_distrib] at he
  have ht (i : S) : ∑ x, K v (x * i.val⁻¹) = ∑ x, K v x :=
    Equiv.sum_comp (Equiv.mulRight i.val⁻¹) (K v)
  simp only [← Finset.mul_sum, ht, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at he
  apply mass_cont h.pos
  by_contra! hn
  nlinarith [show 0 ≤ ∑ x, K v x from Finset.sum_nonneg fun x _ => h.kn x]

end LoopGreen
end

end

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

theorem Good.K_mono (h : Good v) (k : Good w) (hle : w ≤ v) (x : G) :
    K w x ≤ K v x := by
  classical
  refine hasSum_le (fun n => ?_) (k.sum x) (h.sum x)
  unfold A
  refine Finset.sum_le_sum fun f _ => ?_
  split
  · exact Finset.prod_le_prod (fun i _ => (k.pos _).le) fun i _ => hle _
  · exact le_rfl

theorem Good.ratios (k : Good w) (x : G) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : S → ℝ, Good v → w ≤ v → ∀ y,
      c * K v y ≤ K v (y * x) ∧ c * K v (y * x) ≤ K v y ∧
      c * K v y ≤ K v (x * y) ∧ c * K v (x * y) ≤ K v y := by
  have aux (z : G) : ∃ c : ℝ, 0 < c ∧ ∀ v : S → ℝ, Good v → w ≤ v → ∀ y,
      c * K v y ≤ K v (y * z) ∧ c * K v y ≤ K v (z * y) := by
    have hz : z ∈ Submonoid.closure (S : Set G) := by rw [k.gen]; trivial
    induction hz using Submonoid.closure_induction_left with
    | one => exact ⟨1, one_pos, fun v h _ y => by simp⟩
    | mul_left s hs z _ ih =>
      let i : S := ⟨s, hs⟩
      obtain ⟨c, hc, he⟩ := ih
      refine ⟨w i * c, mul_pos (k.pos i) hc, fun v h hl y => ?_⟩
      have hx (u : G) : w i * K v u ≤ K v (s * u) := by
        have ha := Finset.single_le_sum (f := fun j : S => v j * K v (j.val⁻¹ * (s * u)))
          (fun j _ => mul_nonneg (h.pos j).le (h.kn _)) (Finset.mem_univ i)
        rw [h.left, show i.val = s from rfl, inv_mul_cancel_left] at ha
        exact (mul_le_mul_of_nonneg_right (hl i) (h.kn _)).trans
          (ha.trans (sub_le_self _ (by split <;> norm_num)))
      constructor
      · rw [← mul_assoc y, mul_comm (w i), mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (hl i) (h.kn y)).trans (h.step y i)) hc.le).trans
            (he _ h hl _).1
      · rw [mul_assoc s, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (he _ h hl y).2 (k.pos i).le).trans (hx _)
  obtain ⟨c, hc, he⟩ := aux x
  obtain ⟨d, hd, hf⟩ := aux x⁻¹
  refine ⟨min c d, lt_min hc hd, fun v h hl y => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c d) (h.kn y)
  have h₂ (u : G) := mul_le_mul_of_nonneg_right (min_le_right c d) (h.kn u)
  exact ⟨h₁.trans (he v h hl y).1, (h₂ _).trans (by simpa using (hf v h hl (y * x)).1),
    h₁.trans (he v h hl y).2, (h₂ _).trans (by simpa using (hf v h hl (x * y)).2)⟩

end LoopGreen
end

end

/-!
An additive character changes every word weight by a factor determined
by its product. At a minimum of the tilted mass, the weight vector
annihilates every character. We use this through Critical.rep.
-/

section

open OMA.S_mo_335807 Filter Topology Real
noncomputable section
namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

def Char (d : G → ℝ) := ∀ x y, d (x * y) = d x + d y
def tilt (v : S → ℝ) (d : G → ℝ) (s : S) := v s * exp (d s.val)

theorem Char.one {d : G → ℝ} (h : Char d) : d 1 = 0 := by
  simpa using (h 1 1).symm

theorem Char.inv {d : G → ℝ} (h : Char d) (x : G) : d x⁻¹ = -d x := by
  have he := h x⁻¹ x
  rw [inv_mul_cancel, h.one] at he
  linarith

theorem Char.A {d : G → ℝ} (h : Char d) (v : S → ℝ) (n : ℕ) (x : G) :
    LoopGreen.A (tilt v d) n x = exp (d x) * LoopGreen.A v n x := by
  induction n generalizing x with
  | zero =>
    rw [A_zero, A_zero]
    split
    · subst x; simp [h.one]
    · exact (mul_zero _).symm
  | succ n ih =>
    rw [A_left, A_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, tilt, h _ _, h.inv, exp_add, exp_neg]
    field_simp

theorem Char.green {d : G → ℝ} (h : Char d) (v : S → ℝ) :
    OMA.S_mo_335807.green (tilt v d) = OMA.S_mo_335807.green v := by
  apply tsum_congr
  intro n
  exact congrArg ENNReal.ofReal (show LoopGreen.A _ _ 1 = LoopGreen.A _ _ 1 by
    rw [h.A, h.one, exp_zero, one_mul])

theorem Good.tilted (h : Good v) {d : G → ℝ} (hd : Char d) : Good (tilt v d) :=
  ⟨h.gen, fun i => mul_pos (h.pos i) (exp_pos _), by rw [hd.green]; exact h.fin⟩

omit [Group G] in
theorem tilt_cont (d : G → ℝ) :
    Continuous (fun v : S → ℝ => tilt v d) :=
  continuous_pi fun i => (continuous_apply i).mul continuous_const

theorem Good.slack (h : Good v) {d : G → ℝ} (hd : Char d)
    (hm : ∑ i, tilt v d i < 1) :
    ContinuousAt (fun w : S → ℝ => (green w).toReal) v := by
  have hh := (mass_cont (h.tilted hd).pos hm).comp (x := v)
    (tilt_cont d).continuousAt
  simpa only [Function.comp_def, hd.green] using hh

def Critical (v : S → ℝ) := ∀ d : G → ℝ, Char d → 1 ≤ ∑ i, tilt v d i

theorem Critical.tilted (h : Critical v) {d : G → ℝ} (hd : Char d) :
    Critical (tilt v d) := by
  intro e he
  simpa [tilt, exp_add, mul_assoc] using h (fun x => d x + e x)
    (fun x y => by dsimp only; rw [hd, he]; ring)

theorem Critical.center (h : Critical v) (hm : ∑ i, v i = 1)
    {d : G → ℝ} (hd : Char d) : ∑ i, v i * d i.val = 0 := by
  let f := fun t : ℝ => ∑ i, v i * exp (t * d i.val)
  have hmin : IsLocalMin f 0 := by
    refine Eventually.of_forall fun t => ?_
    change f 0 ≤ f t
    have he : f 0 = 1 := by simp only [f, zero_mul, exp_zero, mul_one, hm]
    rw [he]
    exact h (fun x => t * d x) fun x y => by dsimp only; rw [hd, mul_add]
  apply hmin.hasDerivAt_eq_zero
  refine HasDerivAt.fun_sum (A := fun i : S => fun t : ℝ => v i * exp (t * d i.val))
    (fun i _ => ?_)
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i.val)).exp.const_mul (v i))

theorem Critical.rep (h : Critical v) (hm : ∑ i, v i = 1)
    (U : Submodule ℝ (S → ℝ)) (e : G → S → ℝ)
    (he : ∀ x y, e (x*y) - (e x + e y) ∈ U)
    (hs : ∀ i : S, Pi.basisFun ℝ S i - e i.val ∈ U) :
    v ∈ U := by
  by_contra hn
  obtain ⟨f, hf, hu⟩ := Submodule.exists_le_ker_of_notMem hn
  have hc : Char (fun x => f (e x)) := by
    intro x y
    have hz : f (e (x*y) - (e x + e y)) = 0 := hu (he _ _)
    simpa [sub_eq_zero] using hz
  have hh (i : S) : f (Pi.basisFun ℝ S i) = f (e i.val) := by
    have hz : f (Pi.basisFun ℝ S i - e i.val) = 0 := hu (hs _)
    simpa [sub_eq_zero] using hz
  apply hf
  conv_lhs => rw [← (Pi.basisFun ℝ S).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, hh]
  exact h.center hm hc

omit [Group G] in
theorem tilt_bound {d : G → ℝ} (hw : ∀ i, 0 < w i)
    (hle : w ≤ v) (hm : ∑ i, tilt v d i ≤ 1) (s : S) :
    d s.val ≤ -log (w s) := by
  have hp (i : S) := (hw i).trans_le (hle i)
  have ht : w s * exp (d s.val) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hle s) (exp_pos _).le).trans
      ((Finset.single_le_sum (f := tilt v d)
        (fun i _ => mul_nonneg (hp i).le (exp_pos _).le) (Finset.mem_univ s)).trans hm)
  have he := Real.log_le_log (mul_pos (hw s) (exp_pos _)) ht
  rw [log_mul (hw s).ne' (exp_pos _).ne', log_exp, log_one] at he
  linarith

theorem Good.char_bounds (h : Good w) (x : G) :
    ∃ C : ℝ, ∀ (v : S → ℝ) (d : G → ℝ), w ≤ v → Char d → (∑ i, tilt v d i ≤ 1) →
    |d x| ≤ C := by
  have aux (z : G) : ∃ C : ℝ, ∀ (v : S → ℝ) (d : G → ℝ), w ≤ v → Char d →
      (∑ i, tilt v d i ≤ 1) → d z ≤ C := by
    have hz : z ∈ Submonoid.closure (S : Set G) := by rw [h.gen]; trivial
    induction hz using Submonoid.closure_induction_left with
    | one => exact ⟨0, fun _ _ _ hd _ => hd.one.le⟩
    | mul_left s hs z _ ih =>
      obtain ⟨C, hc⟩ := ih
      refine ⟨-log (w ⟨s, hs⟩) + C, fun v d hl hd hm => ?_⟩
      rw [hd]
      exact add_le_add (tilt_bound h.pos hl hm ⟨s, hs⟩) (hc _ _ hl hd hm)
  obtain ⟨C, hc⟩ := aux x
  obtain ⟨D, hd⟩ := aux x⁻¹
  refine ⟨max C D, fun v d hl hh hm => abs_le.mpr ⟨?_, (hc _ _ hl hh hm).trans (le_max_left _ _)⟩⟩
  have he := hd _ _ hl hh hm
  rw [hh.inv] at he
  linarith [le_max_right C D]

end LoopGreen
end

end

/-!
On finitely supported functions, the pairing with a right difference
is additive in the step up to an error bounded by the two energies.
Modulo bounded pairings, the steps therefore give a homomorphism.
Linear separation yields the sector bound.
-/

section

open OMA.S_mo_335807 Filter Topology Function
noncomputable section
namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
variable {u g h : G → ℝ}

def edge (u : G → ℝ) (a : G) := ∑' x, (u x - u (x*a)) ^ 2
def E (S : Finset G) (u : G → ℝ) := ∑ i : S, edge u i.val
def D (g h : G → ℝ) (a : G) := ∑' x, g x * (h x - h (x*a))

omit [Group G] in
theorem fscomp (hu : HasFiniteSupport u) (a : G ≃ G) :
    HasFiniteSupport (fun x => u (a x)) :=
  Set.Finite.preimage a.injective.injOn hu

omit [Group G] in
theorem fsmul (hu : HasFiniteSupport u) (g : G → ℝ) : Summable fun x => u x * g x :=
  summable_of_hasFiniteSupport (hu.mul_left g)

omit [Group G] in
theorem fssq (hu : HasFiniteSupport u) : Summable fun x => u x ^ 2 := by
  simp only [sq]
  exact fsmul hu _

theorem edge_sum (hu : HasFiniteSupport u) (a : G) :
    HasSum (fun x => (u x - u (x*a)) ^ 2) (edge u a) :=
  (fssq (hu.sub (fscomp hu (Equiv.mulRight a)))).hasSum

theorem edge_nn (u : G → ℝ) (a : G) : 0 ≤ edge u a := tsum_nonneg fun _ => sq_nonneg _

theorem E_nn (S : Finset G) (u : G → ℝ) : 0 ≤ E S u :=
  Finset.sum_nonneg fun _ _ => edge_nn _ _

theorem edge_inv (u : G → ℝ) (a : G) : edge u a⁻¹ = edge u a := by
  unfold edge
  rw [← Equiv.tsum_eq (Equiv.mulRight a)]
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right, sub_sq_comm (u (_ * a))]

theorem edge_mul (hu : HasFiniteSupport u) (a b : G) :
    edge u (a*b) ≤ 2 * (edge u a + edge u b) := by
  have ht := (Equiv.mulRight a).hasSum_iff.mpr (edge_sum hu b)
  refine hasSum_le (fun x => ?_) (edge_sum hu (a*b)) (((edge_sum hu a).add ht).mul_left 2)
  simp only [Function.comp_def, Equiv.coe_mulRight, ← mul_assoc]
  nlinarith [sq_nonneg (u x - 2 * u (x*a) + u (x*a*b))]

theorem edge_bound (gen : Submonoid.closure (S : Set G) = ⊤) (a : G) :
    ∃ C : ℝ, ∀ u : G → ℝ, HasFiniteSupport u → E S u ≤ 1 → edge u a ≤ C := by
  have ha : a ∈ Submonoid.closure (S : Set G) := by rw [gen]; trivial
  induction ha using Submonoid.closure_induction_left with
  | one => exact ⟨0, fun u _ _ => by simp [edge]⟩
  | mul_left s hs x _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨2 * (1+c), fun u hu he => (edge_mul hu _ _).trans ?_⟩
    have hx : edge u s ≤ E S u := Finset.single_le_sum (f := fun i : S => edge u i.val)
      (fun _ _ => edge_nn _ _) (Finset.mem_univ ⟨s,hs⟩)
    linarith [hc u hu he]

theorem D_sum (hg : HasFiniteSupport g) (h : G → ℝ) (a : G) :
    HasSum (fun x => g x * (h x - h (x*a))) (D g h a) :=
  (fsmul hg _).hasSum

theorem D_self (hg : HasFiniteSupport g) (a : G) :
    2 * D g g a = edge g a := by
  have hs := (fssq hg).hasSum
  have ht := hs.sub ((Equiv.mulRight a).hasSum_iff.mpr hs)
  have he := ((D_sum hg g a).mul_left 2).sub ht
  rw [sub_self, sub_zero] at he
  refine HasSum.unique (he.congr_fun ?_) (edge_sum hg a)
  intro x
  simp only [Function.comp_def, Equiv.coe_mulRight]
  ring

theorem D_add (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) (a b : G) :
    |D g h (a*b) - (D g h a + D g h b)| ≤ edge g a + edge h b := by
  have ht := (D_sum hg h (a*b)).sub ((D_sum hg h a).add
    ((Equiv.mulRight a).hasSum_iff.mpr (D_sum hg h b)))
  have he := (edge_sum hg a).add ((Equiv.mulRight a).hasSum_iff.mpr (edge_sum hh b))
  rw [abs_le]
  constructor
  · refine hasSum_le (fun x => ?_) he.neg ht
    simp only [Function.comp_def, Equiv.coe_mulRight, ← mul_assoc]
    nlinarith [sq_nonneg (g x - g (x*a) + (h (x*a) - h (x*a*b))),
      sq_nonneg (g x - g (x*a)), sq_nonneg (h (x*a) - h (x*a*b))]
  · refine hasSum_le (fun x => ?_) ht he
    simp only [Function.comp_def, Equiv.coe_mulRight, ← mul_assoc]
    nlinarith [sq_nonneg (g x - g (x*a) - (h (x*a) - h (x*a*b))),
      sq_nonneg (g x - g (x*a)), sq_nonneg (h (x*a) - h (x*a*b))]

def L (v : S → ℝ) (g h : G → ℝ) := ∑ i, v i * D g h i.val

theorem L_sub (v w : S → ℝ) (g h : G → ℝ) :
    L (v-w) g h = L v g h - L w g h := by
  simp only [L, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem L_add (v w : S → ℝ) (g h : G → ℝ) :
    L (v+w) g h = L v g h + L w g h := by
  simp only [L, Pi.add_apply, add_mul, Finset.sum_add_distrib]

def UnitPair (S : Finset G) (g h : G → ℝ) :=
  HasFiniteSupport g ∧ HasFiniteSupport h ∧ E S g ≤ 1 ∧ E S h ≤ 1

def bounded (S : Finset G) : Submodule ℝ (S → ℝ) where
  carrier := {v | ∃ C : ℝ, ∀ g h, UnitPair S g h → |L v g h| ≤ C}
  zero_mem' := ⟨0, fun g h _ => by simp [L]⟩
  add_mem' := by
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun g h ht => ?_⟩
    rw [L_add]
    exact (abs_add_le _ _).trans (add_le_add (ha g h ht) (hb g h ht))
  smul_mem' := by
    rintro r v ⟨a, ha⟩
    refine ⟨|r| * a, fun g h ht => ?_⟩
    have he : L (r • v) g h = r * L v g h := by
      simp only [L, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_left (ha _ _ ht) (abs_nonneg _)

theorem approx (gen : Submonoid.closure (S : Set G) = ⊤) (x : G) :
    ∃ v : S → ℝ, ∃ C : ℝ, ∀ g h, UnitPair S g h → |L v g h - D g h x| ≤ C := by
  classical
  have hx : x ∈ Submonoid.closure (S : Set G) := by rw [gen]; trivial
  induction hx using Submonoid.closure_induction_left with
  | one => exact ⟨0, 0, fun g h _ => by simp [L, D]⟩
  | mul_left s hs x _ ih =>
    obtain ⟨v, c, hc⟩ := ih
    obtain ⟨a, ha⟩ := edge_bound gen s
    obtain ⟨b, hb⟩ := edge_bound gen x
    refine ⟨Pi.basisFun ℝ S ⟨s,hs⟩ + v, c + (a+b), fun g h ht => ?_⟩
    have h₁ := abs_le.mp (hc g h ht)
    have h₂ := abs_le.mp (D_add ht.1 ht.2.1 s x)
    have h₃ := ha g ht.1 ht.2.2.1
    have h₄ := hb h ht.2.1 ht.2.2.2
    have he : L (Pi.basisFun ℝ S ⟨s,hs⟩) g h = D g h s := by
      simp [L, Pi.basisFun_apply, Pi.single_apply]
    rw [L_add, he]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sector (gen : Submonoid.closure (S : Set G) = ⊤) (hc : Critical v)
    (hm : ∑ i, v i = 1) : v ∈ bounded S := by
  classical
  choose e C he using approx gen
  refine hc.rep hm (bounded S) e (fun x y => ?_) (fun i => ?_)
  · obtain ⟨a, ha⟩ := edge_bound gen x
    obtain ⟨b, hb⟩ := edge_bound gen y
    refine ⟨C (x*y) + C x + C y + (a+b), fun g h ht => ?_⟩
    rw [L_sub, L_add]
    have h₀ := abs_le.mp (he (x*y) g h ht)
    have h₁ := abs_le.mp (he x g h ht)
    have h₂ := abs_le.mp (he y g h ht)
    have h₃ := abs_le.mp (D_add ht.1 ht.2.1 x y)
    have h₄ := ha g ht.1 ht.2.2.1
    have h₅ := hb h ht.2.1 ht.2.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨C i.val, fun g h ht => ?_⟩
    have hh : L (Pi.basisFun ℝ S i) g h = D g h i.val := by
      simp [L, Pi.basisFun_apply, Pi.single_apply]
    rw [L_sub, hh, abs_sub_comm]
    exact he _ _ _ ht

end LoopGreen
end

end

section

open OMA.S_mo_335807 Filter Topology Function
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
variable {g h : G → ℝ}
open scoped Classical

def H (v : S → ℝ) (N : ℕ) (x : G) := ∑ j ∈ Finset.range N, A v j x⁻¹

theorem A_fs (v : S → ℝ) (n : ℕ) : HasFiniteSupport (A v n) := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : G)).subset
    intro x hx
    by_contra hn
    exact hx (by rw [A_zero, if_neg (show x ≠ 1 from hn)])
  | succ n ih =>
    rw [funext (A_left v n)]
    exact HasFiniteSupport.sum (f := fun i : S => fun x => v i * A v n (i.val⁻¹ * x))
      (fun i => HasFiniteSupport.mul_right (fun _ => v i) (fscomp ih (Equiv.mulLeft _))) _

theorem H_fs (v : S → ℝ) (N : ℕ) : HasFiniteSupport (H v N) :=
  HasFiniteSupport.sum (f := fun j => fun x => A v j x⁻¹)
    (fun j => fscomp (A_fs v j) (Equiv.inv _)) _

theorem Good.H_lim (h : Good v) (x : G) :
    Tendsto (fun N => H v N x) atTop (𝓝 (K v x⁻¹)) :=
  (h.sum _).tendsto_sum_nat

theorem H_eq (v : S → ℝ) (N : ℕ) (x : G) :
    H v N x - ∑ i, v i * H v N (x * i.val) =
    (if x = 1 then 1 else 0) - A v N x⁻¹ := by
  simp only [H, mul_inv_rev, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  simp only [← A_left]
  rw [Finset.sum_range_sub' (fun n => A v n x⁻¹), A_zero, inv_eq_one]

theorem H_pair (hg : HasFiniteSupport g) (v : S → ℝ) (N : ℕ) :
    HasSum (fun x => g x * ((if x = 1 then 1 else 0) - A v N x⁻¹ -
      (1 - ∑ i, v i) * H v N x)) (L v g (H v N)) := by
  have he := hasSum_sum (s := Finset.univ) fun i : S => fun _ =>
    (D_sum hg (H v N) i.val).mul_left (v i)
  refine he.congr_fun fun x => ?_
  rw [← H_eq]
  simp only [mul_left_comm (v _) (g x), ← Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem Good.H_bound (h : Good v) (hm : ∑ i, v i ≤ 1) {b : ℝ}
    (hb : ∀ i, b ≤ v i) (N : ℕ) : b * E S (H v N) ≤ 2 * H v N 1 := by
  have hn (x : G) : 0 ≤ H v N x := Finset.sum_nonneg fun _ _ => A_nonneg h.nn _ _
  have ht : L v (H v N) (H v N) ≤ H v N 1 := by
    refine hasSum_le (fun x => ?_) (H_pair (H_fs _ _) v N) (hasSum_ite_eq 1 _)
    have he := sub_le_self (if x = 1 then (1 : ℝ) else 0) (A_nonneg h.nn N x⁻¹)
    refine (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg (sub_nonneg.mpr hm) (hn x))).trans he) (hn x)).trans ?_
    by_cases hx : x = 1 <;> simp [hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  unfold E L
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2:ℝ), D_self (H_fs _ _)]
  exact mul_le_mul_of_nonneg_right (hb i) (edge_nn _ _)

theorem Good.pair_lim (h : Good v) (hm : ∑ i, v i = 1) (hg : HasFiniteSupport g) :
    Tendsto (fun N => L v g (H v N)) atTop (𝓝 (g 1)) := by
  have hg' : (support g).Finite := hg
  let s := hg'.toFinset
  let f := fun N x => g x * ((if x = 1 then 1 else 0) - A v N x⁻¹)
  have he (N : ℕ) : L v g (H v N) = ∑ x ∈ s, f N x := by
    have ht := (H_pair hg v N).tsum_eq
    simp only [hm, sub_self, zero_mul, sub_zero] at ht
    rw [← ht]
    refine tsum_eq_sum fun x hx => ?_
    have hz : g x = 0 := by simpa [s, mem_support] using hx
    rw [hz, zero_mul]
  simp_rw [he]
  have ht : Tendsto (fun N => ∑ x ∈ s, f N x) atTop
      (𝓝 (∑ x ∈ s, if x = 1 then g 1 else 0)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    have hu := (tendsto_const_nhds (x := if x = 1 then (1:ℝ) else 0) |>.sub
      (h.sum x⁻¹).summable.tendsto_atTop_zero).const_mul (g x)
    by_cases hx : x = 1 <;> simpa [f, hx] using hu
  by_cases hh : g 1 = 0 <;> simpa [s, mem_support, hh] using ht

theorem E_scale (S : Finset G) (t : ℝ) (g : G → ℝ) :
    E S (fun x => t * g x) = t ^ 2 * E S g := by
  simp only [E, edge, ← mul_sub, mul_pow, tsum_mul_left, ← Finset.mul_sum]

theorem E_translate (S : Finset G) (a : G) (g : G → ℝ) :
    E S (fun x => g (a*x)) = E S g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold edge
  simpa only [Equiv.coe_mulLeft, mul_assoc] using Equiv.tsum_eq (Equiv.mulLeft a)
    (fun x => (g x - g (x*i.val)) ^ 2)

def PointBound (S : Finset G) (C : ℝ) :=
  ∀ g : G → ℝ, HasFiniteSupport g → E S g ≤ 1 → ∀ x, |g x| ≤ C

omit [Group G] in
theorem fs_scale (hg : HasFiniteSupport g) (t : ℝ) :
    HasFiniteSupport (fun x => t * g x) := HasFiniteSupport.mul_right (fun _ => t) hg

theorem Good.lower (h : Good v) : ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ v i := by
  by_cases hs : (Finset.univ : Finset S).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ v hs
    exact ⟨_, h.pos i, fun j => hi _ (Finset.mem_univ j)⟩
  · exact ⟨1, one_pos, fun i => (hs ⟨i, Finset.mem_univ i⟩).elim⟩

theorem small_scale {R : ℝ} (h : 0 ≤ R) : ∃ t : ℝ, 0 < t ∧ t^2 * R ≤ 1 := by
  refine ⟨(R+1)⁻¹, by positivity, ?_⟩
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem Good.capacity (h : Good v) (hc : Critical v) (hm : ∑ i, v i = 1) :
    ∃ C : ℝ, 0 < C ∧ PointBound S C := by
  obtain ⟨b, hb, he⟩ := h.lower
  obtain ⟨a, ha⟩ := sector h.gen hc hm
  obtain ⟨t, ht, hs⟩ := small_scale (div_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.kn 1)) hb.le)
  refine ⟨max 1 (a/t), lt_of_lt_of_le one_pos (le_max_left _ _), fun u hu he' x => ?_⟩
  let g := fun y => u (x*y)
  have hg : HasFiniteSupport g := fscomp hu (Equiv.mulLeft _)
  have hge : E S g ≤ 1 := by rwa [show E S g = _ from E_translate S x u]
  have hle (N : ℕ) : |t * L v g (H v N)| ≤ a := by
    have hk : H v N 1 ≤ K v 1 := by
      unfold H
      rw [inv_one]
      exact (h.sum 1).summable.sum_le_tsum _ (fun j _ => A_nonneg h.nn j _)
    have hn := (h.H_bound hm.le he N).trans (mul_le_mul_of_nonneg_left hk (by norm_num))
    have hl : E S (H v N) ≤ 2 * K v 1 / b := by rw [le_div_iff₀ hb, mul_comm]; exact hn
    have hm' := ha g (fun y => t * H v N y) ⟨hg, fs_scale (H_fs v N) _, hge, by
      rw [E_scale]
      exact (mul_le_mul_of_nonneg_left hl (sq_nonneg t)).trans hs⟩
    simpa only [L, D, ← mul_sub, mul_left_comm (g _) t, tsum_mul_left,
      mul_left_comm (v _) t, ← Finset.mul_sum] using hm'
  have hu' := le_of_tendsto ((h.pair_lim hm hg).const_mul t).abs (Eventually.of_forall hle)
  rw [abs_mul, abs_of_pos ht, show g 1 = u x by simp [g]] at hu'
  exact le_trans ((le_div_iff₀ ht).mpr (by rwa [mul_comm])) (le_max_right _ _)

end LoopGreen
end

end

/-!
A pointwise limit of functions in a fixed energy ball vanishes at infinity.
Otherwise each neighborhood contains two approximants separated at some
point. Their midpoint lies in a strictly smaller energy ball. Iteration
contradicts nonnegativity of energy.
-/

section

open OMA.S_mo_335807 Filter Topology Function
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
variable {g h : G → ℝ} {C R : ℝ}

theorem par (S : Finset G) (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    4 * E S (fun x => (g x + h x) / 2) + E S (g-h) = 2 * (E S g + E S h) := by
  unfold E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : HasFiniteSupport (fun x => (g x + h x)/2) := by
    simpa only [div_eq_inv_mul, Pi.add_apply] using fs_scale (hg.add hh) (2:ℝ)⁻¹
  refine HasSum.unique (((edge_sum hm i.val).mul_left 4).add (edge_sum (hg.sub hh) i.val))
    ((((edge_sum hg i.val).add (edge_sum hh i.val)).mul_left 2).congr_fun ?_)
  intro x
  simp only [Pi.sub_apply]
  ring

def ballE (S : Finset G) (R : ℝ) := {g : G → ℝ | HasFiniteSupport g ∧ E S g ≤ R}

theorem PointBound.sq (hp : PointBound S C) (hg : HasFiniteSupport g) (x : G) :
    |g x| ^ 2 ≤ C ^ 2 * (E S g + 1) := by
  have he := E_nn S g
  let t := Real.sqrt (E S g + 1)
  have ht : 0 < t := by unfold t; positivity
  have hs : t^2 = E S g + 1 := Real.sq_sqrt (by positivity)
  have h₁ : E S (fun x => t⁻¹ * g x) ≤ 1 := by
    rw [E_scale, inv_pow, inv_mul_le_iff₀ (by positivity), hs]; linarith
  have hl := hp _ (fs_scale hg _) h₁ x
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hl
  rw [← hs, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hl _

theorem PointBound.vanish (hp : PointBound S C) (hc : 0 < C)
    (hcl : g ∈ closure (ballE S R)) : Tendsto g cofinite (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  by_contra he
  let t := (2*C+1)/ε
  have ht : 0 < t := by unfold t; positivity
  have ht' : C < t * (ε/2) := by unfold t; field_simp; linarith
  let δ := (t^2)⁻¹/4
  have hd : 0 < δ := by unfold δ; positivity
  have step (r : ℝ) (hr : g ∈ closure (ballE S r)) : g ∈ closure (ballE S (r-δ)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hh : ∀ᶠ p : (G → ℝ) × (G → ℝ) in 𝓝 (g,g),
        (fun x => (p.1 x + p.2 x)/2) ∈ U := by
      have hcont : Continuous (fun p : (G → ℝ) × (G → ℝ) => fun x => (p.1 x + p.2 x)/2) := by
        fun_prop
      have hid : (fun x => (g x + g x)/2) = g := funext fun _ => by ring
      exact hcont.continuousAt (x := (g,g)) (show U ∈ 𝓝 (fun x => (g x + g x)/2) by rwa [hid])
    rw [nhds_prod_eq] at hh
    obtain ⟨V, hV, W, hW, hw⟩ := Filter.mem_prod_iff.mp hh
    obtain ⟨u, hu, huf, hue⟩ := mem_closure_iff_nhds.mp hr V hV
    obtain ⟨x, hx, hx'⟩ : ∃ x, u x = 0 ∧ ε ≤ |g x| := by
      by_contra! hn
      apply he
      apply eventually_cofinite.mpr
      exact Set.Finite.subset huf fun x hxx hux => hxx (hn x hux)
    have hm : ∀ᶠ y : G → ℝ in 𝓝 g, ε/2 < |y x| :=
      (continuous_apply x).continuousAt.abs.eventually (lt_mem_nhds (by linarith : ε/2 < |g x|))
    obtain ⟨u', ⟨hu', hl⟩, huf', hue'⟩ := mem_closure_iff_nhds.mp hr _ (inter_mem hW hm)
    have hdis : 4 * δ ≤ E S (u-u') := by
      by_contra! hn
      have h₁ := hp _ (fs_scale (huf.sub huf') t) (by
        rw [E_scale, ← le_div_iff₀' (by positivity : 0 < t^2)]
        unfold δ at hn
        rw [one_div]; linarith) x
      rw [abs_mul, abs_of_pos ht, Pi.sub_apply, hx, zero_sub, abs_neg] at h₁
      exact (ht'.trans (mul_lt_mul_of_pos_left hl ht)).not_ge h₁
    refine ⟨_, hw (show (u,u') ∈ V ×ˢ W from ⟨hu,hu'⟩), ?_, ?_⟩
    · simpa only [div_eq_inv_mul, Pi.add_apply] using fs_scale (huf.add huf') (2:ℝ)⁻¹
    · linarith [par S huf huf']
  have hall (n : ℕ) : g ∈ closure (ballE S (R - n*δ)) := by
    induction n with
    | zero => simpa
    | succ n ih => convert step _ ih using 3; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (R / δ)
  obtain ⟨u, _, _, hu⟩ := mem_closure_iff_nhds.mp (hall n) _ univ_mem
  linarith [(div_lt_iff₀ hd).mp hn, E_nn S u]

theorem PointBound.uniform (hp : PointBound S C) {b : ℝ} (hb : 0 < b) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : S → ℝ, Good v → (∑ i, v i ≤ 1) → (∀ i, b ≤ v i) →
      (fun x => K v x⁻¹) ∈ closure (ballE S R) := by
  let R := 1 + 8*C^2/b^2
  refine ⟨R, by unfold R; positivity, fun v h hm hv =>
    mem_closure_of_tendsto (tendsto_pi_nhds.mpr h.H_lim) (Eventually.of_forall fun n =>
      ⟨H_fs v n, ?_⟩)⟩
  have hl := h.H_bound hm hv n
  have hs := hp.sq (H_fs v n) 1
  rw [sq_abs] at hs
  have hn := E_nn S (H v n)
  by_cases he : E S (H v n) ≤ 1
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  have hg := pow_le_pow_left₀ (mul_nonneg hb.le hn) hl 2
  have ht : b^2 * E S (H v n) ≤ 8*C^2 := by
    apply le_of_mul_le_mul_right _ (lt_of_not_ge he |>.trans' zero_lt_one)
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge he) (sq_nonneg C)]
  exact le_trans ((le_div_iff₀' (by positivity : 0 < b^2)).mpr ht) (le_add_of_nonneg_left one_pos.le)

end LoopGreen
end

end

section

open OMA.S_mo_335807 Filter Topology Function
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

theorem ultra {α : Type} (l : Ultrafilter α) (f : α → ℝ) {R : ℝ}
    (hf : ∀ᶠ x in (l : Filter α), |f x| ≤ R) :
    ∃ r, Tendsto f (l : Filter α) (𝓝 r) := by
  obtain ⟨r, _, hr⟩ := (isCompact_Icc (a := -R) (b := R)).ultrafilter_le_nhds (l.map f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hf.mono fun x hx => abs_le.mp hx)
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r, hr⟩

theorem Good.maximum [Infinite G] (h : Good v) (hm : ∑ i, v i = 1)
    {g : G → ℝ} (hg : Tendsto g cofinite (𝓝 0))
    (he : ∀ x, ∑ i, v i * g (x * i.val) = g x) (a : G) : g a ≤ 0 := by
  by_contra! ha
  have hs : {x | g a ≤ g x}.Finite := by
    simpa only [not_lt] using eventually_cofinite.mp (hg.eventually_lt_const ha)
  obtain ⟨b, hb, hu⟩ := hs.toFinset.exists_max_image g ⟨a, by simp⟩
  have hb' : g a ≤ g b := by simpa using hb
  have hmax (x : G) : g x ≤ g b := by
    by_cases hx : g a ≤ g x
    · exact hu x (by simpa)
    · exact (le_of_not_ge hx).trans hb'
  have hall (y : G) : g (b*y) = g b := by
    have hy : y ∈ Submonoid.closure (S : Set G) := by rw [h.gen]; trivial
    induction hy using Submonoid.closure_induction_right with
    | one => simp
    | mul_right x _ s hS ih =>
      have hl (i : S) (_ : i ∈ Finset.univ) : v i * g (b*x*i.val) ≤ v i * g b :=
        mul_le_mul_of_nonneg_left (hmax _) (h.pos i).le
      have heq := (Finset.sum_eq_sum_iff_of_le hl).mp (by
        rw [he, ih, ← Finset.sum_mul, hm, one_mul])
      rw [← mul_assoc]
      exact mul_left_cancel₀ (h.pos ⟨s, hS⟩).ne' (heq _ (Finset.mem_univ _))
  obtain ⟨x, hx⟩ := (hg.eventually_lt_const ha).exists
  have hx' := hall (b⁻¹*x)
  rw [mul_inv_cancel_left] at hx'
  linarith

theorem Good.unique [Infinite G] (h : Good v) (hm : ∑ i, v i = 1)
    {g u : G → ℝ} (hg : Tendsto g cofinite (𝓝 0)) (hu : Tendsto u cofinite (𝓝 0))
    (he : ∀ x, ∑ i, v i * g (x * i.val) = g x - if x = 1 then 1 else 0)
    (hf : ∀ x, ∑ i, v i * u (x * i.val) = u x - if x = 1 then 1 else 0) : g = u := by
  have hd (x : G) : ∑ i, v i * (g (x * i.val) - u (x * i.val)) = g x - u x := by
    simp only [mul_sub, Finset.sum_sub_distrib, he, hf]
    ring
  funext a
  have ha := h.maximum hm (g := fun x => g x - u x) (by simpa using hg.sub hu) hd a
  have hb := h.maximum hm (g := fun x => u x - g x) (by simpa using hu.sub hg)
    (fun x => by simp only [mul_sub, Finset.sum_sub_distrib, he, hf]; ring) a
  exact le_antisymm (sub_nonpos.mp ha) (sub_nonpos.mp hb)

theorem Good.adjoint (h : Good v) (x : G) :
    ∑ i, v i * K v (x * i.val)⁻¹ = K v x⁻¹ - if x = 1 then 1 else 0 := by
  simpa only [mul_inv_rev, inv_eq_one] using h.left x⁻¹

theorem Good.ultra_cont [Infinite G] (h : Good v) (hc : Critical v)
    {α : Type} (l : Ultrafilter α) (u : α → S → ℝ)
    (ht : Tendsto u (l : Filter α) (𝓝 v))
    (hu : ∀ᶠ x in (l : Filter α), Good (u x) ∧ ∑ i, u x i ≤ 1) :
    Tendsto (fun x => (green (u x)).toReal) (l : Filter α) (𝓝 (green v).toReal) := by
  have hm : ∑ i, v i = 1 := by
    refine le_antisymm (le_of_tendsto (tendsto_finsetSum _ (fun i _ =>
      tendsto_pi_nhds.mp ht i)) (hu.mono fun _ hx => hx.2)) ?_
    simpa only [tilt, Real.exp_zero, mul_one] using hc (fun _ => 0) (fun _ _ => by simp)
  obtain ⟨C, hc', hp⟩ := h.capacity hc hm
  obtain ⟨b, hb, he⟩ := h.lower
  obtain ⟨R, hR, hr⟩ := hp.uniform (half_pos hb)
  have hlo : ∀ᶠ x in (l : Filter α), ∀ i, b/2 ≤ u x i :=
    eventually_all.mpr fun i => ((tendsto_pi_nhds.mp ht i).eventually
      (lt_mem_nhds ((half_lt_self hb).trans_le (he i)))).mono fun _ hx => le_of_lt hx
  have hh : ∀ᶠ x in (l : Filter α), (fun y => K (u x) y⁻¹) ∈ closure (ballE S R) :=
    (hu.and hlo).mono fun x hx => hr _ hx.1.1 hx.1.2 hx.2
  have hlim (y : G) : ∃ r, Tendsto (fun x => K (u x) y⁻¹) (l : Filter α) (𝓝 r) := by
    apply ultra (R := C^2 * (R + 1) + 1)
    filter_upwards [hh] with x hx
    have hclosed : IsClosed {g : G → ℝ | |g y| ≤ C^2 * (R+1) + 1} :=
      isClosed_le (continuous_apply y).abs continuous_const
    refine closure_minimal ?_ hclosed hx
    intro g hg
    change |g y| ≤ _
    nlinarith [hp.sq hg.1 y, mul_le_mul_of_nonneg_left hg.2 (sq_nonneg C),
      sq_nonneg (|g y|-1)]
  choose g hg using hlim
  have hgg := hp.vanish hc' (isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.mpr hg) hh)
  have hEq (y : G) : ∑ i, v i * g (y * i.val) = g y - if y = 1 then 1 else 0 := by
    exact tendsto_nhds_unique ((tendsto_finsetSum _ (fun i _ =>
      (tendsto_pi_nhds.mp ht i).mul (hg (y*i.val)))).congr'
        (hu.mono fun _ hx => hx.1.adjoint y)) ((hg y).sub tendsto_const_nhds)
  have hub := hr _ h hm.le fun i => (half_lt_self hb).le.trans (he i)
  have heq := h.unique hm hgg (hp.vanish hc' hub) hEq h.adjoint
  have h1 := hg 1
  rw [heq] at h1
  simp only [inv_one, K_one h.nn] at h1
  exact h1.congr' (hu.mono fun _ hx => K_one hx.1.nn)

def Tiltable (S : Finset G) :=
  ∀ v : S → ℝ, Good v → ∃ d : G → ℝ, Char d ∧ ∑ i, tilt v d i ≤ 1

theorem of_tiltable (ha : Tiltable S) (h : Good w) :
    ContinuousWithinAt (fun u : S → ℝ => (green u).toReal)
      {u | (∀ s, 0 < u s) ∧ green u ≠ ⊤} w := by
  cases finite_or_infinite G with
  | inl hG => exact h.finite_cont.continuousWithinAt
  | inr hG =>
    by_cases hc : Critical w
    swap
    · unfold Critical at hc
      push Not at hc
      obtain ⟨d, hd, hm⟩ := hc
      exact (h.slack hd hm).continuousWithinAt
    rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
    intro l hl
    have ht : Tendsto id (l : Filter (S → ℝ)) (𝓝 w) := tendsto_id.mono_right
      (hl.trans nhdsWithin_le_nhds)
    have hu : ∀ᶠ v in (l : Filter (S → ℝ)), Good v := by
      filter_upwards [hl self_mem_nhdsWithin] with v hv
      exact ⟨h.gen,hv.1,hv.2⟩
    let z := (1/2 : ℝ) • w
    have hz : Good z := h.scale (by norm_num) (by norm_num)
    have hlow : ∀ᶠ v in (l : Filter (S → ℝ)), z ≤ v := by
      exact eventually_all.mpr fun i => ((tendsto_pi_nhds.mp ht i).eventually
        (lt_mem_nhds (show z i < w i from mul_lt_of_lt_one_left (h.pos i)
          (by norm_num : (1/2:ℝ) < 1)))).mono fun _ hi => le_of_lt hi
    choose! d hd using ha
    have dh (x : G) : ∃ r, Tendsto (fun v => d v x) (l : Filter (S → ℝ)) (𝓝 r) := by
      obtain ⟨C, hb⟩ := hz.char_bounds x
      exact ultra l _ ((hu.and hlow).mono fun v hv =>
        hb v _ hv.2 (hd v hv.1).1 (hd v hv.1).2)
    choose c hc' using dh
    have he : Char c := fun x y => tendsto_nhds_unique (hc' (x*y))
      (((hc' x).add (hc' y)).congr' (hu.mono fun v hv => ((hd v hv).1 x y).symm))
    have hq : Tendsto (fun v => tilt v (d v)) (l : Filter (S → ℝ)) (𝓝 (tilt w c)) :=
      tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp ht i).mul (hc' i.val).rexp
    have hh := (h.tilted he).ultra_cont (hc.tilted he) l _ hq
      (hu.mono fun v hv => ⟨hv.tilted (hd v hv).1, (hd v hv).2⟩)
    rw [he.green] at hh
    exact hh.congr' (hu.mono fun v hv => congrArg ENNReal.toReal ((hd v hv).1.green v))

end LoopGreen
end

end

/-!
Either some generator moves every probability density by a uniform
amount in total variation, or almost invariant densities exist.
In the latter case, average the increments of the log kernel. Their
limits define a character, and the exponential tangent inequality
bounds the tilted mass.
-/

section

open OMA.S_mo_335807 Filter Topology Real

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
variable {p : G → ℝ} {m : ℝ}

def variation (p : G → ℝ) (a : G) := ∑' x, |p x - p (x*a)|

theorem var_sum (hs : Summable p) (a : G) :
    HasSum (fun x => |p x - p (x*a)|) (variation p a) :=
  (hs.sub ((Equiv.mulRight a).summable_iff.mpr hs)).abs.hasSum

theorem var_mul (hs : Summable p) (a b : G) :
    variation p (a*b) ≤ variation p a + variation p b := by
  refine hasSum_le (fun x => ?_) (var_sum hs _) ((var_sum hs _).add
    ((Equiv.mulRight a).hasSum_iff.mpr (var_sum hs b)))
  simp only [Function.comp_def, Equiv.coe_mulRight, ← mul_assoc]
  exact abs_sub_le _ _ _

theorem var_lim (gen : Submonoid.closure (S : Set G) = ⊤) {u : ℕ → G → ℝ}
    (hs : ∀ n, Summable (u n))
    (hu : ∀ n (i : S), variation (u n) i.val ≤ 1/((n:ℝ)+1)) (x : G) :
    Tendsto (fun n => variation (u n) x) atTop (𝓝 0) := by
  have hx : x ∈ Submonoid.closure (S : Set G) := by rw [gen]; trivial
  have hn (n : ℕ) (y : G) : 0 ≤ variation (u n) y := tsum_nonneg fun _ => abs_nonneg _
  induction hx using Submonoid.closure_induction_left with
  | one => simp [variation]
  | mul_left s hs' x _ ih =>
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add ih
    rw [zero_add] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => hn _ _) fun n => (var_mul (hs n) s x).trans
        (add_le_add_left (hu n ⟨s,hs'⟩) _)

def inc (v : S → ℝ) (a x : G) := log (K v (x*a)) - log (K v x)
def avg (p : G → ℝ) (v : S → ℝ) (a : G) := ∑' x, p x * inc v a x

theorem Good.inc_bound (h : Good v) (a : G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |inc v a x| ≤ C := by
  obtain ⟨c, hc, he⟩ := h.ratios a
  refine ⟨|log c|, abs_nonneg _, fun x => ?_⟩
  obtain ⟨ha,hb,_⟩ := he _ h le_rfl x
  have hl := log_le_log (mul_pos hc (h.kp _)) ha
  have hr := log_le_log (mul_pos hc (h.kp _)) hb
  rw [log_mul hc.ne' (h.kp _).ne'] at hl hr
  unfold inc
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log c)], by linarith [neg_le_abs (log c)]⟩

theorem avg_sum (h : Good v) (hs : Summable p) (a : G) :
    HasSum (fun x => p x * inc v a x) (avg p v a) := by
  obtain ⟨C, _, he⟩ := h.inc_bound a
  refine (Summable.of_norm_bounded (hs.abs.mul_right C) (f := fun x => p x * inc v a x)
    (fun x => ?_)).hasSum
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)

theorem avg_approx (h : Good v) (hs : Summable p) (a b : G)
    {C : ℝ} (hc : ∀ x, |inc v b x| ≤ C) :
    |avg p v (a*b) - (avg p v a + avg p v b)| ≤ variation p a * C := by
  have he := (avg_sum h hs (a*b)).sub ((avg_sum h hs a).add
    ((Equiv.mulRight a).hasSum_iff.mpr (avg_sum h hs b)))
  have ht := (var_sum hs a).mul_right C
  have hl (x : G) :
      |p x * inc v (a*b) x - (p x * inc v a x + p (x*a) * inc v b (x*a))| ≤
        |p x - p (x*a)| * C := by
    have hi : inc v (a*b) x = inc v a x + inc v b (x*a) := by
      unfold inc; rw [mul_assoc]; ring
    rw [hi, mul_add, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)
  exact abs_le.mpr ⟨hasSum_le (fun x => (abs_le.mp (hl x)).1) ht.neg he,
    hasSum_le (fun x => (abs_le.mp (hl x)).2) he ht⟩

theorem Good.jensen (h : Good v) (hp : 0 ≤ p) (hs : HasSum p 1) :
    ∑ i, v i * exp (avg p v i.val⁻¹) ≤ 1 := by
  have ht (i : S) := (avg_sum h hs.summable i.val⁻¹).sub
    (hs.mul_right (avg p v i.val⁻¹))
  have hh := hasSum_sum (s := Finset.univ) (fun i : S => fun _ =>
    ((hs.add (ht i)).mul_left (v i * exp (avg p v i.val⁻¹))))
  simp only [mul_one, one_mul, sub_self, add_zero] at hh
  refine hasSum_le (fun x => ?_) hh hs
  have hx := hp x
  change 0 ≤ p x at hx
  calc
    _ ≤ ∑ i, (p x / K v x) * (v i * K v (x*i.val⁻¹)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (inc v i.val⁻¹ x - avg p v i.val⁻¹))
        (mul_nonneg (mul_nonneg (h.pos i).le (exp_pos (avg p v i.val⁻¹)).le) hx)
      rw [exp_sub, inc, exp_sub, exp_log (h.kp _), exp_log (h.kp _)] at hu
      unfold inc
      convert hu using 1 <;> first | rfl | ring1 | field_simp [(h.kp x).ne']
    _ ≤ _ := by
      rw [← Finset.mul_sum, h.right]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num))
        (div_nonneg hx (h.kn _))).trans_eq (div_mul_cancel₀ _ (h.kp x).ne')

def Gap (S : Finset G) := ∃ c : ℝ, 0 < c ∧ ∀ p : G → ℝ, 0 ≤ p → Summable p →
  0 < ∑' x, p x → ∃ i : S, c * (∑' x, p x) ≤ variation p i.val

theorem dichotomy (S : Finset G) : Gap S ∨ Tiltable S := by
  classical
  by_cases hgap : Gap S
  · exact Or.inl hgap
  right
  intro v h
  unfold Gap at hgap
  push Not at hgap
  have aux (n : ℕ) : ∃ p : G → ℝ, 0 ≤ p ∧ HasSum p 1 ∧
      ∀ i : S, variation p i.val ≤ 1/((n:ℝ)+1) := by
    obtain ⟨p,hp,hs,hm,he⟩ := hgap (1/((n:ℝ)+1)) (by positivity)
    let t := ∑' x, p x
    refine ⟨fun x => p x / t, fun x => div_nonneg (hp x) hm.le,
      by simpa [t, hm.ne'] using hs.hasSum.div_const t, fun i => ?_⟩
    simp only [variation, ← sub_div, abs_div, abs_of_pos (show 0 < t from hm), tsum_div_const]
    exact (div_le_iff₀ hm).mpr (he i).le
  choose u hp hu hv using aux
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl (a : G) : ∃ r, Tendsto (fun n => avg (u n) v a) (l : Filter ℕ) (𝓝 r) := by
    obtain ⟨C, _, he⟩ := h.inc_bound a
    refine ultra l _ (R := C) (Eventually.of_forall fun n => ?_)
    have hs := avg_sum h (hu n).summable a
    have ht := (hu n).mul_right C
    rw [one_mul] at ht
    have hm (x : G) : |u n x * inc v a x| ≤ u n x * C := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ u n x from hp n x)]
      exact mul_le_mul_of_nonneg_left (he _) (hp n _)
    exact abs_le.mpr ⟨hasSum_le (fun x => (abs_le.mp (hm x)).1) ht.neg hs,
      hasSum_le (fun x => (abs_le.mp (hm x)).2) hs ht⟩
  choose d hd using hl
  have hc : Char d := by
    intro a b
    obtain ⟨C, _, he⟩ := h.inc_bound b
    have ht := (var_lim h.gen (fun n => (hu n).summable) hv a).mul_const C
    rw [zero_mul] at ht
    have hm := le_of_tendsto_of_tendsto
      (((hd (a*b)).sub ((hd a).add (hd b))).abs)
      (ht.mono_left (Ultrafilter.of_le _))
      (Eventually.of_forall fun n => avg_approx h (hu n).summable a b he)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hm)
  refine ⟨fun x => -d x, fun x y => by simp only [hc x y]; ring, ?_⟩
  have ht := tendsto_finsetSum (Finset.univ : Finset S) (fun i _ =>
    (hd i.val⁻¹).rexp.const_mul (v i))
  simpa only [hc.inv, tilt] using le_of_tendsto ht
    (Eventually.of_forall fun n => h.jensen (hp n) (hu n))

end LoopGreen
end

end

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G}

theorem gap_cheeger (hg : Gap S) : ∃ C : ℝ, 0 < C ∧ ∀ f : G → ℝ,
    Summable (fun x => f x ^ 2) → (∑' x, f x ^ 2) ≤ C * E S f := by
  obtain ⟨c,hc,he⟩ := hg
  refine ⟨4/c^2, by positivity, fun f h => ?_⟩
  let p := fun x => f x ^ 2
  by_cases hm : 0 < ∑' x, p x
  swap
  · exact (le_of_not_gt hm).trans (mul_nonneg (by positivity) (E_nn _ _))
  obtain ⟨i,hi⟩ := he p (fun x => sq_nonneg _) h hm
  let a := i.val
  have ht := (Equiv.mulRight a).hasSum_iff.mpr h.hasSum
  have hh : HasSum (fun x => (f x - f (x*a)) ^ 2) (edge f a) := by
    refine (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
      ((h.hasSum.add ht).mul_left 2).summable).hasSum
    simp only [Function.comp_def, Equiv.coe_mulRight]
    nlinarith [sq_nonneg (f x + f (x*a))]
  have hs : 4*c * variation p a ≤ 8 * edge f a + c^2*((∑' x, p x) + ∑' x, p x) := by
    refine hasSum_le (fun x => ?_) ((var_sum h a).mul_left _)
      ((hh.mul_left 8).add ((h.hasSum.add ht).mul_left _))
    simp only [Function.comp_def, Equiv.coe_mulRight]
    rw [sq_sub_sq, abs_mul]
    linear_combination (sq_nonneg (4 * |f x - f (x*a)| - c * |f x + f (x*a)|)) / 2 +
      (sq_nonneg (c * (f x - f (x*a)))) / 2 + c^2/2 * sq_abs (f x + f (x*a)) +
      8 * sq_abs (f x - f (x*a))
  have hle : edge f a ≤ E S f :=
    Finset.single_le_sum (f := fun j : S => edge f j.val) (fun _ _ => edge_nn _ _)
      (Finset.mem_univ i)
  change (∑' x, p x) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hs,hle,mul_le_mul_of_nonneg_left hi hc.le]

end LoopGreen
end

end

/-!
Indicators identify total variation with the size of the symmetric
difference. Remove one positive level at a time to prove coarea for
finite support. Truncation above a positive threshold gives the
summable case.
-/

section

open Filter Topology Function

noncomputable section
namespace LoopGreen
open scoped Classical
variable {G : Type} [Group G] {S : Finset G}

def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
def boundary (A : Finset G) (s : G) := (symmDiff (A.map (Equiv.mulRight s).toEmbedding) A).card

omit [Group G] in
theorem ind_sum (A : Finset G) : HasSum (ind A) (A.card:ℝ) := by
  have hs : Summable (ind A) := summable_of_ne_finset_zero (s := A) (by simp [ind])
  rw [hs.hasSum_iff, tsum_eq_sum (s := A) (by simp [ind])]
  simp [ind]

theorem boundary_eq (A : Finset G) (s : G) :
    variation (ind A) s = (boundary A s : ℝ) := by
  unfold variation
  rw [← Equiv.tsum_eq (Equiv.mulRight s⁻¹)]
  refine Eq.trans (tsum_congr ?_) (ind_sum (symmDiff (A.map (Equiv.mulRight s).toEmbedding) A)).tsum_eq
  intro x
  have he : x ∈ A.map (Equiv.mulRight s).toEmbedding ↔ x*s⁻¹ ∈ A := by
    simp
  simp only [Equiv.coe_mulRight, inv_mul_cancel_right, ind, Finset.mem_symmDiff, he]
  by_cases ha : x*s⁻¹ ∈ A <;> by_cases hb : x ∈ A <;> simp [ha,hb]

def Folner (S : Finset G) := ∃ A : ℕ → Finset G, (∀ n, (A n).Nonempty) ∧ ∀ i : S,
  Tendsto (fun n => (boundary (A n) i.val : ℝ)/(A n).card) atTop (𝓝 0)

theorem Folner.tilt {S : Finset G} (h : Folner S) : Tiltable S := by
  rcases dichotomy S with hg|ha
  swap
  · exact ha
  obtain ⟨c,hc,he⟩ := hg
  obtain ⟨A,hn,ht⟩ := h
  obtain ⟨n,hh⟩ := (eventually_all.mpr (fun i => (ht i).eventually_lt_const hc)).exists
  have hp : 0 < ((A n).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hn n)
  obtain ⟨i, hi⟩ := he (ind (A n)) (fun x => by simp [ind]; split <;> norm_num) (ind_sum _).summable
    (by rwa [(ind_sum _).tsum_eq])
  rw [boundary_eq, (ind_sum _).tsum_eq] at hi
  exact (hi.not_gt ((div_lt_iff₀ hp).mp (hh i))).elim

theorem expansion (h : ¬ Folner S) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset G, c * A.card ≤ ∑ i : S, (boundary A i.val:ℝ) := by
  by_contra! hn
  choose A ha using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hn' (n : ℕ) : (A n).Nonempty := by
    by_contra he
    have hl := ha n
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero, mul_zero] at hl
    exact hl.not_ge (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine h ⟨A, hn', fun i => squeeze_zero (fun n => by positivity)
    (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hp : 0 < ((A n).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hn' n)
  exact (div_le_iff₀ hp).mpr ((Finset.single_le_sum (f := fun j : S => (boundary (A n) j.val:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (ha n).le)

theorem coarea_finite {c : ℝ}
    (he : ∀ A : Finset G, c * A.card ≤ ∑ i : S, (boundary A i.val:ℝ))
    (p : G → ℝ) (hp : 0 ≤ p) (hs : (support p).Finite) :
    c * (∑' x, p x) ≤ ∑ i : S, variation p i.val := by
  by_cases hn : hs.toFinset.Nonempty
  swap
  · have hz : p = 0 := by
      funext x
      by_contra hx
      exact hn ⟨x,hs.mem_toFinset.mpr hx⟩
    simp [hz,variation]
  obtain ⟨a,ha,hm⟩ := hs.toFinset.exists_min_image p hn
  let A := hs.toFinset
  let q := fun x => p x - p a * ind A x
  have hx : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm (hs.mem_toFinset.mp ha))
  have heq (x : G) : x ∈ A ↔ p x ≠ 0 := hs.mem_toFinset
  have hq : 0 ≤ q := by
    intro x
    change 0 ≤ p x - p a * ind A x
    unfold ind
    split
    · next h => rw [mul_one]; exact sub_nonneg.mpr (hm x h)
    · rw [mul_zero, sub_zero]; exact hp x
  have sub : support q ⊆ ↑(A.erase a) := by
    intro x hu
    simp only [Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun hx => ?_, ?_⟩
    · subst x
      exact hu (by simp [q,ind,show a ∈ A from ha])
    · by_contra hh
      exact hu (by simp [q,ind,hh,not_ne_iff.mp (mt (heq x).mpr hh)])
  have hs' := (A.erase a).finite_toSet.subset sub
  have hlt : hs'.toFinset.card < hs.toFinset.card := by
    exact lt_of_le_of_lt (Finset.card_le_card (show hs'.toFinset ⊆ A.erase a from
      fun _ hx => sub (hs'.mem_toFinset.mp hx))) (Finset.card_erase_lt_of_mem ha)
  have ih := coarea_finite he q hq hs'
  have hsp : Summable p := summable_of_hasFiniteSupport hs
  have hsq : Summable q := summable_of_hasFiniteSupport hs'
  have hm' : ∑' x, p x = (∑' x, q x) + p a * A.card :=
    ((hsq.hasSum.add ((ind_sum A).mul_left (p a))).congr_fun
      (g := p) (fun x => by unfold q; ring)).tsum_eq
  have hvar (s : G) : variation p s = variation q s + p a * (boundary A s:ℝ) := by
    rw [← boundary_eq]
    refine ((var_sum hsq s).add ((var_sum (ind_sum A).summable s).mul_left (p a))).unique
      ((var_sum hsp s).congr_fun fun x => ?_) |>.symm
    have ht (x y : G) : |q x - q y| + p a * |ind A x - ind A y| = |p x - p y| := by
      by_cases hx' : x ∈ A <;> by_cases hy : y ∈ A
      · simp [q,ind,hx',hy]
      · have hy' := not_ne_iff.mp (mt (heq y).mpr hy)
        simp [q,ind,hx',hy,hy',abs_of_nonneg (sub_nonneg.mpr (hm x hx')),
          abs_of_nonneg (show 0 ≤ p x from hp x)]
      · have hx'' := not_ne_iff.mp (mt (heq x).mpr hx')
        rw [abs_sub_comm, abs_sub_comm (ind A x), abs_sub_comm (p x)]
        simp [q,ind,hx',hy,hx'',abs_of_nonneg (sub_nonneg.mpr (hm y hy)),
          abs_of_nonneg (show 0 ≤ p y from hp y)]
      · simp [q,ind,hx',hy]
    exact ht _ _
  simp_rw [hvar]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm']
  linarith [mul_le_mul_of_nonneg_left (he A) hx.le]
termination_by hs.toFinset.card

theorem coarea {c : ℝ} (hc : 0 < c)
    (he : ∀ A : Finset G, c * A.card ≤ ∑ i : S, (boundary A i.val:ℝ))
    (p : G → ℝ) (hp : 0 ≤ p) (hs : Summable p) :
    c * (∑' x, p x) ≤ ∑ i : S, variation p i.val := by
  rw [← tsum_mul_left]
  refine (hs.mul_left c).tsum_le_of_sum_le fun A => ?_
  let q := fun (n : ℕ) x => max (p x - 1/((n:ℝ)+1)) 0
  have h₀ (n : ℕ) : 0 ≤ q n := fun _ => le_max_right _ _
  have h₁ (n : ℕ) : (support (q n)).Finite := by
    refine Set.Finite.subset (eventually_cofinite.mp
      (hs.tendsto_cofinite_zero.eventually_lt_const (by positivity : 0 < 1/((n:ℝ)+1)))) ?_
    intro x hx he
    exact hx (max_eq_right (sub_nonpos.mpr he.le))
  have h₂ (n : ℕ) : Summable (q n) := summable_of_hasFiniteSupport (h₁ n)
  have h₃ (x : G) : Tendsto (fun n => c * q n x) atTop (𝓝 (c * p x)) := by
    have hx : 0 ≤ p x := hp _
    simpa only [sub_zero, max_eq_left hx] using
      (((tendsto_const_nhds (x := p x)).sub tendsto_one_div_add_atTop_nhds_zero_nat).max
        (tendsto_const_nhds (x := (0:ℝ)))).const_mul c
  refine le_of_tendsto (tendsto_finsetSum A (fun x _ => h₃ x))
    (Eventually.of_forall fun n => ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((h₂ n).sum_le_tsum A (fun x _ => h₀ n x)) hc.le).trans
    ((coarea_finite he _ (h₀ n) (h₁ n)).trans (Finset.sum_le_sum fun i _ => ?_))
  refine hasSum_le (fun x => ?_) (var_sum (h₂ n) i.val) (var_sum hs _)
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem no_folner_gap (h : ¬ Folner S) : Gap S := by
  obtain ⟨c,hc,he⟩ := expansion h
  let k := (Fintype.card S : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨c/(k+1), by positivity, fun p hp hs ht => ?_⟩
  by_contra! hn
  have h₁ := (coarea hc he p hp hs).trans (Finset.sum_le_sum fun i _ => (hn i).le)
  rw [Finset.sum_const,nsmul_eq_mul, Finset.card_univ] at h₁
  change c * (∑' x, p x) ≤ k * (c/(k+1) * (∑' x, p x)) at h₁
  field_simp at h₁
  linarith

end LoopGreen
end

end

/-!
Apply the translated energy inequality to the kernel and its reverse.
The two costs have the same edge weight after shifting one endpoint.
Their product J compares the values of F at two points.
-/

section

open OMA.S_mo_335807

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

theorem Good.fp (h : Good v) (x : G) : 0 < F v x := mul_pos (h.kp _) (h.kp _)
theorem F_inv (v : S → ℝ) (x : G) : F v x⁻¹ = F v x := by simp [F, mul_comm]

def quotient (k : G → ℝ) (a x : G) := (k a / k 1 * k (a⁻¹ * x)) / k x

theorem Good.qrange (h : Good v) (a x : G) :
    quotient (K v) a x ∈ Set.Icc (0:ℝ) 1 := by
  unfold quotient
  refine ⟨div_nonneg (mul_nonneg (div_nonneg (h.kn _) (h.kn _)) (h.kn _))
    (h.kn _), (div_le_one (h.kp _)).mpr ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (h.kp _)]
  simpa only [mul_inv_cancel_left, mul_comm (K v 1)] using h.hit a (a⁻¹*x)

def revK (v : S → ℝ) (x : G) := K v x⁻¹

theorem Good.rrange (h : Good v) (a x : G) :
    quotient (revK v) a x ∈ Set.Icc (0:ℝ) 1 := by
  simp only [quotient, revK, inv_one]
  refine ⟨div_nonneg (mul_nonneg (div_nonneg (h.kn _) (h.kn _)) (h.kn _))
    (h.kn _), (div_le_one (h.kp _)).mpr ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (h.kp _), mul_comm (K v a⁻¹)]
  simpa only [← mul_inv_rev, mul_inv_cancel_left, mul_comm (K v 1)] using
    h.hit (a⁻¹*x)⁻¹ a⁻¹

def edgeW (v : S → ℝ) (i : S) (x : G) := K v (x*i.val)⁻¹ * (v i * K v x)

theorem Good.wp (h : Good v) (i : S) (x : G) : 0 < edgeW v i x :=
  mul_pos (h.kp _) (mul_pos (h.pos i) (h.kp _))

def J (v : S → ℝ) (a x : G) := quotient (K v) a x * quotient (revK v) a x

theorem Good.J_eq (h : Good v) (a x : G) :
    J v a x * K v 1 ^ 2 * F v x = F v a * F v (a⁻¹*x) := by
  simp only [J, quotient, F, revK, inv_one]
  field_simp [(h.kp _).ne']

theorem prod_diff {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) :
    (a*b-c*d)^2 ≤ 2*((a-c)^2 + (b-d)^2) := by
  have he := pow_le_one₀ ha.1 ha.2 (n := 2)
  have hf := pow_le_one₀ hd.1 hd.2 (n := 2)
  rw [show a*b-c*d = a*(b-d) + d*(a-c) by ring]
  nlinarith [sq_nonneg (a*(b-d)-d*(a-c)),
    mul_le_mul_of_nonneg_right he (sq_nonneg (b-d)),
    mul_le_mul_of_nonneg_right hf (sq_nonneg (a-c))]

def cost (v : S → ℝ) (i : S) (a x : G) :=
  edgeW v i x * (J v a (x*i.val) - J v a x)^2

theorem Good.cost_nn (h : Good v) (i : S) (a x : G) :
    0 ≤ cost v i a x := mul_nonneg (h.wp _ _).le (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem Good.cost_bound (h : Good v) (hs : Summable (F v)) (i : S) (a : G) :
    ∃ r, r ≤ 8 * K v 1 ∧ HasSum (cost v i a) r := by
  obtain ⟨r,hr,he⟩ := LoopEnergy.translate (fun j : S => j.val⁻¹) v (K v)
    (fun j => (h.pos j).le) h.kp h.right h.left h.hit hs a
  obtain ⟨s,ht,hf⟩ := LoopEnergy.translate (fun j : S => j.val) v (revK v)
    (fun j => (h.pos j).le) (fun _ => h.kp _) h.adjoint
    (fun x => by simpa only [revK, mul_inv_rev, inv_eq_one] using h.right x⁻¹)
    (fun x y => by simpa only [revK, inv_one, mul_inv_rev, mul_comm (K v y⁻¹) (K v x⁻¹)] using h.hit y⁻¹ x⁻¹)
    (by unfold F at hs; simpa only [revK, inv_inv, mul_comm] using hs) a
  simp only [revK, inv_one] at ht
  let P := quotient (K v) a
  let Q := quotient (revK v) a
  let U := fun x j => K v x⁻¹ * (v j * K v (x*j.val⁻¹)) * (P (x*j.val⁻¹) - P x)^2
  let V := fun x j => revK v x⁻¹ * (v j * revK v (x*j.val)) * (Q (x*j.val) - Q x)^2
  have hu : HasSum (fun x => ∑ j, U x j) r := he
  have hv : HasSum (fun x => ∑ j, V x j) s := hf
  have hm := (((Equiv.mulRight i.val).hasSum_iff.mpr hu).add hv).mul_left 2
  have hl (x : G) : cost v i a x ≤ 2 * ((∑ j, U (x*i.val) j) + ∑ j, V x j) := by
    have h₁ := Finset.single_le_sum (f := U (x*i.val)) (fun j _ =>
      mul_nonneg (mul_nonneg (h.kn _) (mul_nonneg (h.pos j).le (h.kn _))) (sq_nonneg _))
      (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := V x) (fun j _ =>
      mul_nonneg (mul_nonneg (h.kn _) (mul_nonneg (h.pos j).le (h.kn _))) (sq_nonneg _))
      (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
    have ha := mul_le_mul_of_nonneg_left
      (prod_diff (b := Q (x*i.val)) (c := P x) (h.qrange a (x*i.val)) (h.rrange a x))
      (h.wp i x).le
    change edgeW v i x * (P (x*i.val) * Q (x*i.val) - P x * Q x)^2 ≤ _
    refine ha.trans_eq ?_
    simp only [U, V, edgeW, mul_inv_cancel_right, revK, inv_inv, P, Q]
    ring
  have hh := Summable.of_nonneg_of_le (h.cost_nn i a) hl hm.summable
  exact ⟨_, (hasSum_le hl hh.hasSum hm).trans (by linarith), hh.hasSum⟩

end LoopGreen
end

end

/-!
Order x and y by F before bounding the fourth power of the cross
products. This lets us absorb the smaller factor into F evaluated
at the relative position. Summing both orders gives the fourth moment
bound in the next section.
-/

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen

set_option maxHeartbeats 800000 in
theorem fourth_power {a b k r z x u W t D c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (hr : 0 < r) (hz : 0 < z) (hx : 0 < x) (hu : 0 < u)
    (hw : 0 < W) (ht : 0 < t) (hc : 0 < c)
    (he : z * (a-b) = D * k * x * u) (hm : max a b ≤ r * z)
    (h₂ : x ≤ t) (h₃ : u^2 ≤ r^2*z) (h₄ : k ≤ t) (h₅ : x ≤ r * W) :
    |a^4 - b^4| ≤ c/4 * (a^4+b^4) + (16/c * (r^5 * t^3)) * z * (W * D^2) := by
  let m := max a b
  have hn : 0 ≤ m := ha.trans (le_max_left _ _)
  have hd : m * |a-b| ≤ r * (|D| * k * x * u) := by
    refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans_eq ?_
    have hl := congrArg abs he
    simp only [abs_mul, abs_of_pos hz, abs_of_pos hk, abs_of_pos hx, abs_of_pos hu] at hl
    rw [← hl]
    ring
  have hq : (m * |a-b|)^2 ≤ r^5 * t^3 * z * (W * D^2) := by
    refine (pow_le_pow_left₀ (by positivity) hd 2).trans ?_
    calc
      _ = r^2 * D^2 * (k^2 * x * x * u^2) := by simp only [mul_pow, sq_abs]; ring
      _ ≤ r^2 * D^2 * (t^2 * t * (r * W) * (r^2*z)) := by gcongr
      _ = _ := by ring
  have hm4 : m^4 ≤ a^4 + b^4 := by
    unfold m
    rcases le_total a b with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hl := abs_pow_sub_pow_le a b 4
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at hl
  norm_num at hl
  refine hl.trans ?_
  change |a-b| * 4 * m^3 ≤ _
  calc
    _ ≤ c/4 * m^4 + 16/c * (m * |a-b|)^2 := by
      field_simp
      nlinarith only [sq_nonneg (c * m^2 - 8 * m * |a-b|)]
    _ ≤ c/4 * (a^4+b^4) + 16/c * (r^5 * t^3 * z * (W * D^2)) := by gcongr
    _ = _ := by ring

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

theorem Good.step_bound (hw : Good w) (i : S) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : S → ℝ, Good v → w ≤ v → ∀ x,
      d * F v (x*i.val) ≤ F v x ∧ d * F v x ≤ edgeW v i x := by
  obtain ⟨b, hb, he⟩ := hw.ratios i.val
  refine ⟨min (b*b) (b*w i), lt_min (mul_pos hb hb) (mul_pos hb (hw.pos i)),
    fun v h hl x => ?_⟩
  have h₁ : b * K v (x*i.val)⁻¹ ≤ K v x⁻¹ := by
    simpa using (he _ h hl (x*i.val)⁻¹).2.2.1
  have h₂ := (he _ h hl x).2.1
  have h₃ : b * K v x⁻¹ ≤ K v (x*i.val)⁻¹ := by
    simpa using (he _ h hl (x*i.val)⁻¹).2.2.2
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (h.fp _).le).trans ?_
    unfold F
    rw [mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ (mul_nonneg hb.le (h.kn _)) (h.kn _)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (h.fp _).le).trans ?_
    unfold F edgeW
    rw [mul_mul_mul_comm]
    exact mul_le_mul h₃ (mul_le_mul_of_nonneg_right (hl _) (h.kn _))
      (mul_nonneg (hw.pos _).le (h.kn _)) (h.kn _)

def mass4 (v : S → ℝ) (x : G) := F v x ^ 4

theorem Good.pow_sum (h : Good v) (hs : Summable (F v)) (n : ℕ) :
    Summable (fun x => F v x ^ (n+1)) := by
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (h.fp x).le _) (fun x => ?_)
    (hs.mul_left ((K v 1 ^ 2)^n))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.fp x).le (h.F_le _) n) (h.fp _).le

theorem Good.cross (hw : Good w) (i : S) {c B : ℝ} (hc : 0 < c) (hb : 1 ≤ B) :
    ∃ T : ℝ, 0 < T ∧ ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B → ∀ x y : G, F v x ≤ F v y →
      |mass4 v x * mass4 v (y*i.val) - mass4 v (x*i.val) * mass4 v y| ≤
        c/4 * (mass4 v x * mass4 v (y*i.val) + mass4 v (x*i.val) * mass4 v y) +
          T * F v (x*y⁻¹) * cost v i (x*y⁻¹) x := by
  obtain ⟨d, hd, he⟩ := hw.step_bound i
  have hb' : 0 < B := lt_of_lt_of_le one_pos hb
  let r := B^2/d
  have hr : 0 < r := by unfold r; positivity
  refine ⟨16/c * (r^5 * (B^2)^3), by positivity, fun v h hl hk x y hle => ?_⟩
  let a := x*y⁻¹
  have hy : a⁻¹ * x = y := by simp [a, mul_assoc]
  have hm := h.J_eq a x
  have hn := h.J_eq a (x*i.val)
  rw [hy] at hm
  rw [← mul_assoc a⁻¹, hy] at hn
  have hu (u : G) := (h.F_le u).trans (pow_le_pow_left₀ (h.kn _) hk 2)
  have hxy : F v x * F v y ≤ B^2 * F v a := by
    have ht := h.F_mul x y⁻¹
    rw [F_inv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.kn _) hk _) (h.fp _).le)
  have h₁ := (he _ h hl x).1
  have h₂ := (he _ h hl y).1
  have h₃ := (he _ h hl x).2
  have h₄ : 1 ≤ B^2 := one_le_pow₀ hb
  have hu' : F v (x*i.val)^2 ≤ r^2 * F v a := by
    unfold r
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < d^2), mul_comm, ← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg hd.le (h.fp _).le) h₁ 2).trans ?_
    rw [sq]
    refine (mul_le_mul_of_nonneg_left hle (h.fp x).le).trans (hxy.trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (h.fp _).le
  simp only [mass4, ← mul_pow]
  refine fourth_power (mul_nonneg (h.fp _).le (h.fp _).le) (mul_nonneg (h.fp _).le (h.fp _).le)
    (pow_pos (h.kp 1) 2) hr (h.fp a) (h.fp x) (h.fp (x*i.val)) (h.wp i x)
    (by positivity) hc (D := J v a (x*i.val) - J v a x) ?_ ?_ (hu _) hu'
      (pow_le_pow_left₀ (h.kn _) hk _) ?_
  · linear_combination F v (x*i.val) * hm - F v x * hn
  · unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, max_mul_of_nonneg _ _ hd.le]
    exact max_le (by nlinarith [mul_le_mul_of_nonneg_left h₂ (h.fp x).le])
      (by nlinarith [mul_le_mul_of_nonneg_right h₁ (h.fp y).le])
  · unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right h₄ (h.wp i x).le]

end LoopGreen
end

end

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

theorem joint_bound {α β : Type} {f : α → β → ℝ} {g h : α → ℝ} {s : ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hg : ∀ a, HasSum (f a) (g a))
    (hh : ∀ a, g a ≤ h a) (hs : HasSum h s) :
    ∃ t, t ≤ s ∧ HasSum (fun p : α × β => f p.1 p.2) t := by
  have ht := Summable.of_nonneg_of_le (fun a => hasSum_le (fun i => hf a i)
    hasSum_zero (hg a)) hh hs.summable
  exact ⟨_, hasSum_le hh ht.hasSum hs, joint hf hg ht.hasSum⟩

theorem Good.cost_sum (h : Good v) (hs : Summable (F v)) (i : S) :
    ∃ t, t ≤ 8 * K v 1 * (∑' a, F v a) ∧
      HasSum (fun p : G × G => F v (p.1*p.2⁻¹) * cost v i (p.1*p.2⁻¹) p.1) t := by
  choose r hr he using h.cost_bound hs i
  obtain ⟨t,ht,hu⟩ := joint_bound (f := fun a x => F v a * cost v i a x)
    (fun a x => mul_nonneg (h.fp _).le (h.cost_nn _ _ _))
    (fun a => (he a).mul_left (F v a))
    (fun a => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hr a) (h.fp a).le)
    (hs.hasSum.mul_left (8 * K v 1))
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1*p.2⁻¹, p.1)
      invFun := fun p => (p.2, p.1⁻¹*p.2)
      left_inv := fun p => by simp [mul_assoc]
      right_inv := fun p => by simp [← mul_assoc] }
  exact ⟨t,ht,e.hasSum_iff.mpr hu⟩

theorem var_lower (p : G → ℝ) (hs : Summable p) (a : G) :
    variation p a * (∑' x, p x) ≤ ∑' x : G × G, |p x.1*p (x.2*a) - p (x.1*a)*p x.2| := by
  have ha := (Equiv.mulRight a).hasSum_iff.mpr hs.hasSum
  have ht := ((pairSum hs.hasSum ha).sub (pairSum ha hs.hasSum)).summable.abs
  let f := fun x y => |p x*p (y*a) - p (x*a)*p y|
  have he : Summable (fun z : G × G => f z.1 z.2) := ht
  rw [show (fun x : G × G => |p x.1*p (x.2*a) - p (x.1*a)*p x.2|) =
        (fun z => f z.1 z.2) from rfl, he.tsum_prod]
  refine hasSum_le (fun x => ?_) ((var_sum hs a).mul_right _)
    (he.prod.hasSum)
  have hu := (ha.mul_left (p x)).sub (hs.hasSum.mul_left (p (x*a)))
  have hb := norm_tsum_le_tsum_norm hu.summable.norm
  rw [hu.tsum_eq, ← sub_mul, Real.norm_eq_abs, abs_mul] at hb
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans ?_
  simpa only [Real.norm_eq_abs, f, Function.comp_def, Equiv.coe_mulRight] using hb

theorem fourth_bound (hg : Gap S) (hw : Good w) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B → Summable (F v) →
      (∑' x, mass4 v x)^2 ≤ C * ∑' x, F v x := by
  obtain ⟨c,hc,he⟩ := hg
  choose T ht hu using fun i => hw.cross i hc hb
  let R := ∑ i, T i
  have hr : 0 ≤ R := Finset.sum_nonneg fun i _ => (ht i).le
  refine ⟨1 + 32 * R * B / c, by positivity, fun v h hl hk hs => ?_⟩
  have hp : Summable (mass4 v) := h.pow_sum hs 3
  have hn : 0 ≤ mass4 v := fun x => pow_nonneg (h.fp x).le _
  have ha : 0 < ∑' x, mass4 v x := (pow_pos (h.fp 1) 4).trans_le
    (hp.le_tsum 1 (fun x _ => hn x))
  obtain ⟨i,hi⟩ := he _ hn hp ha
  obtain ⟨t,hb',hs'⟩ := h.cost_sum hs i
  let p := mass4 v
  let A := ∑' x, p x
  let M := ∑' x, F v x
  have hm : 0 ≤ M := tsum_nonneg fun _ => (h.fp _).le
  have hq := (Equiv.mulRight i.val).hasSum_iff.mpr hp.hasSum
  have hh := (((pairSum hp.hasSum hq).add (pairSum hq hp.hasSum)).mul_left (c/4)).add
    ((hs'.add ((Equiv.prodComm _ _).hasSum_iff.mpr hs')).mul_left (T i))
  have hf := ((pairSum hp.hasSum hq).sub (pairSum hq hp.hasSum)).summable.abs
  have h₁ : c * A * A ≤ c / 4 * (A*A + A*A) + T i * (t+t) := by
    refine (mul_le_mul_of_nonneg_right hi ha.le).trans
      ((var_lower _ hp _).trans (hasSum_le (fun z => ?_) hf.hasSum hh))
    simp only [Function.comp_def, Equiv.coe_mulRight, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_add]
    have hcost (x y : G) : 0 ≤ T i * (F v (x*y⁻¹) * cost v i (x*y⁻¹) x) :=
      mul_nonneg (ht _).le (mul_nonneg (h.fp _).le (h.cost_nn _ _ _))
    rcases le_total (F v z.1) (F v z.2) with hz|hz
    · have hb₁ := hu i v h hl hk z.1 z.2 hz
      linarith only [hb₁,hcost z.2 z.1]
    · have hb₁ := hu i v h hl hk z.2 z.1 hz
      rw [mul_comm (mass4 v z.2), mul_comm (mass4 v (z.2*i.val)), abs_sub_comm] at hb₁
      linarith only [hb₁,hcost z.1 z.2]
  have h₂ : T i * t ≤ R * (8 * B * M) := by
    have ht' : T i ≤ R := Finset.single_le_sum (f := T) (fun j _ => (ht j).le)
      (Finset.mem_univ i)
    refine (mul_le_mul_of_nonneg_left hb' (ht _).le).trans ?_
    change T i * (8 * K v 1 * M) ≤ _
    have hh0 := h.kn 1
    gcongr
  change A^2 ≤ (1 + 32 * R * B / c) * M
  field_simp
  nlinarith [mul_nonneg hc.le hm]

theorem between_powers (h : Good v) (hs : Summable (F v)) {z : ℝ} (hz : 0 < z) :
    (∑' x, F v x ^ 2) ≤ z * (∑' x, F v x) + (∑' x, mass4 v x) / z^2 := by
  have hp : Summable (mass4 v) := h.pow_sum hs 3
  refine hasSum_le (fun x => ?_) (h.pow_sum hs 1).hasSum
    ((hs.hasSum.mul_left z).add (hp.hasSum.div_const (z^2)))
  have hx := h.fp x
  change F v x ^ 2 ≤ _ + F v x ^ 4 / z^2
  rcases le_total (F v x) z with h₁|h₁
  · rw [sq]; exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h₁ hx.le) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ F v x ^ 2 * F v x ^ 2 := by gcongr
      _ = _ := by ring

end LoopGreen
end

end

/-!
A chord joins two equal prefix products. We count times before letters,
excluding the terminal time. X uses ordered endpoints. In a concatenation
the chords split into two internal terms and a term Y between the pieces.
Rotation invariance needs the total product to be the identity.
-/

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G}
open scoped Classical

def len {α : Type} (l : List α) : ℝ := l.length
def val (l : List S) : G := (l.map Subtype.val).prod
def weight (v : S → ℝ) (l : List S) := (l.map v).prod
def W (v : S → ℝ) (x : G) (l : List S) := if val l = x then weight v l else 0

theorem len_add {α : Type} (a b : List α) : len (a++b) = len a + len b := by simp [len]
theorem len_nn {α : Type} (a : List α) : 0 ≤ len a := Nat.cast_nonneg _
theorem val_add (a b : List S) : val (a++b) = val a * val b := by simp [val]
omit [Group G] in
theorem weight_add (v : S → ℝ) (a b : List S) : weight v (a++b) = weight v a * weight v b := by
  simp [weight]
omit [Group G] in
theorem wt_nn {v : S → ℝ} (h : 0 ≤ v) (l : List S) : 0 ≤ weight v l := by
  induction l with
  | nil => simp [weight]
  | cons x l ih => simpa only [weight, List.map_cons, List.prod_cons] using mul_nonneg (show 0 ≤ v x from h _) ih

theorem W_nn {v : S → ℝ} (h : 0 ≤ v) (x : G) (l : List S) : 0 ≤ W v x l := by
  unfold W
  split
  · exact wt_nn h _
  · exact le_rfl

def chord (l : List S) (z : ℝ) (i j : ℕ) : ℝ :=
  if val (l.take i) = val (l.take j) then
    |(j:ℝ)-i| * (len l + z - |(j:ℝ)-i|) else 0

def X (l : List S) (z : ℝ) :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range l.length, chord l z i j

def Y (a b : List S) :=
  ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length, chord (a++b) 0 i (a.length+j)

theorem chord_sym (l : List S) (z : ℝ) (i j : ℕ) : chord l z i j = chord l z j i := by
  unfold chord
  rw [abs_sub_comm, eq_comm (a := val (l.take i))]

theorem X_tri (l : List S) (z : ℝ) :
    X l z = ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range j, 2 * chord l z i j := by
  suffices ∀ n : ℕ, (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, chord l z i j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, 2 * chord l z i j from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j =>
      ∑ i ∈ Finset.range j, 2 * chord l z i j)]
    simp only [Finset.sum_range_succ (fun i => chord l z i _), Finset.sum_add_distrib, ih]
    have ht : ∑ i ∈ Finset.range n, chord l z n i = ∑ i ∈ Finset.range n, chord l z i n :=
      Finset.sum_congr rfl fun _ _ => chord_sym _ _ _ _
    rw [ht, ← Finset.mul_sum, show chord l z n n = 0 by simp [chord]]
    ring

theorem X_nn (l : List S) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ X l z := by
  rw [X_tri]
  refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i hi =>
    mul_nonneg (by norm_num) ?_
  unfold chord
  split
  · have hi' : (i:ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hj' : (j:ℝ) ≤ len l := by unfold len; exact_mod_cast (Finset.mem_range.mp hj).le
    rw [abs_of_nonneg (sub_nonneg.mpr hi')]
    exact mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · exact le_rfl

theorem take_right {α : Type} (a b : List α) (i : ℕ) :
    (a++b).take (a.length+i) = a ++ b.take i := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem X_append (a b : List S) :
    X (a++b) 0 = X a (len b) + X b (len a) + 2 * Y a b := by
  have h₁ : (∑ j ∈ Finset.range a.length, ∑ i ∈ Finset.range a.length, chord (a++b) 0 i j)
      = X a (len b) := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    simp only [chord, len_add, add_zero, List.take_append_of_le_length
      (Finset.mem_range.mp hi).le, List.take_append_of_le_length (Finset.mem_range.mp hj).le]
  have h₂ : (∑ j ∈ Finset.range b.length, ∑ i ∈ Finset.range b.length,
      chord (a++b) 0 (a.length+i) (a.length+j)) = X b (len a) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [chord, len_add, add_zero, take_right, val_add, mul_right_inj, Nat.cast_add,
      add_sub_add_left_eq_sub, add_comm (len a)]
  have h₃ : (∑ j ∈ Finset.range a.length, ∑ i ∈ Finset.range b.length,
      chord (a++b) 0 (a.length+i) j) = Y a b :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => chord_sym _ _ _ _
  have h₄ : (∑ j ∈ Finset.range b.length, ∑ i ∈ Finset.range a.length,
      chord (a++b) 0 i (a.length+j)) = Y a b := Finset.sum_comm
  unfold X
  simp only [List.length_append, Finset.sum_range_add, Finset.sum_add_distrib]
  rw [h₁,h₂,h₃,h₄]
  unfold X
  ring

theorem X_rotate (a b : List S) (hl : val (a++b) = 1) : X (a++b) 0 = X (b++a) 0 := by
  rw [val_add] at hl
  have hy : Y a b = Y b a := by
    unfold Y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i:ℝ) ≤ a.length := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hj' : (j:ℝ) ≤ b.length := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hc : val (a.take i) = val a * val (b.take j) ↔ val (b.take j) = val b * val (a.take i) := by
      conv_rhs => rw [← mul_right_inj (val a), ← mul_assoc, hl, one_mul, eq_comm]
    simp only [chord, take_right, val_add, List.take_append_of_le_length (Finset.mem_range.mp hi).le,
      List.take_append_of_le_length (Finset.mem_range.mp hj).le, hc, Nat.cast_add, List.length_append, len,
      abs_of_nonneg (show 0 ≤ (a.length:ℝ)+j-i by linarith [Nat.cast_nonneg (α:=ℝ) j]),
      abs_of_nonneg (show 0 ≤ (b.length:ℝ)+i-j by linarith [Nat.cast_nonneg (α:=ℝ) i])]
    split <;> ring
  rw [X_append,X_append,hy,add_comm (X a _)]

end LoopGreen
end

end

/-!
Reindex cuts by ordered pairs of lists. The terminal piece in X_cut is
nonempty, so after rotation a loop of length n has exactly n cuts.
This also handles periodic words.
-/

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {α β : Type} {G : Type} [Group G] {S : Finset G} {v : S → ℝ}
open scoped Classical

theorem group_sum {β : α → Type} [∀ a, Fintype (β a)] {f : (a : α) → β a → ℝ}
    {s : ℝ} (hn : ∀ a b, 0 ≤ f a b) :
    HasSum (fun p : Σ a, β a => f p.1 p.2) s ↔ HasSum (fun a => ∑ b, f a b) s := by
  constructor
  · exact fun h => h.sigma fun a => hasSum_fintype _
  · intro h
    refine h.sigma_of_hasSum (fun _ => hasSum_fintype _) ?_
    rw [summable_sigma_of_nonneg (fun x => hn _ _)]
    exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using h.summable⟩

theorem words (hv : 0 ≤ v) (x : G) (q : ℝ → ℝ) (hq : ∀ t, 0 ≤ t → 0 ≤ q t)
    {s : ℝ} (h : HasSum (fun n : ℕ => A v n x * q n) s) :
    HasSum (fun l => W v x l * q (len l)) s := by
  rw [← List.equivSigmaTuple.symm.hasSum_iff]
  change HasSum (fun p : Σ n, Fin n → S => W v x (List.ofFn p.2) * q (len (List.ofFn p.2))) s
  refine (group_sum (β := fun n => Fin n → S)
    (f := fun _ f => W v x (List.ofFn f) * q (len (List.ofFn f)))
    (fun _ _ => mul_nonneg (W_nn hv _ _) (hq _ (len_nn _)))).mpr ?_
  refine h.congr_fun fun n => ?_
  simp only [A, W, val, weight, List.map_ofFn, List.prod_ofFn, len, List.length_ofFn,
    Function.comp_def, Finset.sum_mul]

theorem Good.word_sum (h : Good v) (x : G) : HasSum (W v x) (K v x) := by
  simpa only [mul_one] using words h.nn x (fun _ => 1) (fun _ _ => one_pos.le)
    (s := K v x) (by simpa only [mul_one] using h.sum x)

def cut (f : List β → List β → ℝ) (l : List β) :=
  ∑ i ∈ Finset.range (l.length+1), f (l.take i) (l.drop i)

def cutEquiv (α β : Type) :
    (Σ p : α × List β, Fin (p.2.length+1)) ≃ α × List β × List β where
  toFun p := (p.1.1, p.1.2.take p.2, p.1.2.drop p.2)
  invFun p := ⟨(p.1, p.2.1 ++ p.2.2), ⟨p.2.1.length, by simp⟩⟩
  left_inv := by
    rintro ⟨⟨a,l⟩,⟨i,hi⟩⟩
    change i < l.length+1 at hi
    apply Sigma.ext
    · simp
    · apply (Fin.heq_ext_iff (by simp)).mpr
      simp [min_eq_left (show i ≤ l.length by omega)]
  right_inv := by rintro ⟨a,b,c⟩; simp

theorem cut_sum (f : α → List β → List β → ℝ) {s : ℝ}
    (hn : ∀ a b c, 0 ≤ f a b c) :
    HasSum (fun p : α × List β => cut (f p.1) p.2) s ↔
    HasSum (fun p : α × List β × List β => f p.1 p.2.1 p.2.2) s := by
  rw [← (cutEquiv α β).hasSum_iff]
  have he := group_sum (β := fun p : α × List β => Fin (p.2.length+1))
    (f := fun p i => f p.1 (p.2.take i) (p.2.drop i)) (s := s) (fun _ _ => hn _ _ _)
  have hu (a : α) (l : List β) : cut (f a) l =
      ∑ i : Fin (l.length+1), f a (l.take i) (l.drop i) :=
    (Fin.sum_univ_eq_sum_range (fun i => f a (l.take i) (l.drop i)) _).symm
  simp_rw [hu]
  exact he.symm

theorem cut_nn {f : List β → List β → ℝ} (h : ∀ a b, 0 ≤ f a b) (l : List β) :
    0 ≤ cut f l := Finset.sum_nonneg fun _ _ => h _ _

theorem cut_count (a : ℝ) (l : List β) :
    cut (fun c _ => if c = [] then 0 else a) l = len l * a := by
  unfold cut
  rw [Finset.sum_range_succ']
  simp only [List.take_zero, if_true, add_zero]
  calc
    _ = ∑ _i ∈ Finset.range l.length, a := by
      refine Finset.sum_congr rfl fun i hi => if_neg fun he => ?_
      have hh := congrArg List.length he
      simp only [List.length_take, List.length_nil] at hh
      have := Finset.mem_range.mp hi
      omega
    _ = _ := by simp [len]

def Rot (f : List S → ℝ) := ∀ a b, val (a++b) = 1 → f (a++b) = f (b++a)

def triple (v : S → ℝ) (z : ℝ) (f : List S → ℝ) (c a b : List S) :=
  if c = [] then 0 else W v 1 (c++a) * W v 1 b * (2 * len b * (len (c++a)+z)) * f (b++(c++a))

theorem X_cut (v : S → ℝ) (l : List S) (z : ℝ) (f : List S → ℝ) (hf : Rot f) :
    W v 1 l * X l z * f l =
      cut (fun d c => cut (triple v z f c) d) l := by
  unfold cut
  rw [X_tri, Finset.mul_sum, Finset.sum_mul, Finset.sum_range_succ]
  simp only [List.drop_length, triple, if_true, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [List.length_take, min_eq_left hj'.le, Finset.sum_range_succ]
  have he : (l.take j).drop j = [] := by simp
  simp only [he, len, List.length_nil, Nat.cast_zero, mul_zero, zero_mul, ite_self,
    add_zero, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  let a := (l.take j).take i
  let b := (l.take j).drop i
  let c := l.drop j
  have hc : c ≠ [] := by simp [c, hj']
  have hb : (b.length:ℝ) = (j:ℝ)-i := by simp [b, min_eq_left hj'.le, Nat.cast_sub hi'.le]
  have hl : l = a++b++c := by simp [a,b,c]
  have hlen : (l.length:ℝ) = a.length + (b.length:ℝ) + c.length := by
    simpa only [List.length_append, Nat.cast_add] using congrArg (fun u => (List.length u:ℝ)) hl
  have hd : |(j:ℝ)-i| = b.length := by rw [← hb, abs_of_nonneg (Nat.cast_nonneg _)]
  have hi'' : l.take i = a := by simp only [a, List.take_take, min_eq_left hi'.le]
  have hj'' : l.take j = a++b := by simp [a,b]
  unfold chord
  conv_lhs => rw [hi'',hj'',val_add, hd, len]
  rw [if_neg hc]
  change _ = W v 1 (c++a) * W v 1 b * (2 * (b.length:ℝ) * ((↑(c++a).length:ℝ)+z)) * f (b++(c++a))
  have hiff : val a = val a * val b ↔ val b = 1 := by simp
  rw [hiff]
  by_cases h : val b = 1
  · rw [if_pos h]
    have hv : val l = 1 ↔ val (c++a) = 1 := by
      rw [hl, val_add, val_add, val_add, h, mul_one, mul_eq_one_comm]
    unfold W
    rw [hv, if_pos h]
    split
    · next hca =>
        have hrot : f l = f (b++(c++a)) := by
          rw [hl, List.append_assoc]
          rw [hf a (b++c) (by rw [← List.append_assoc, ← hl]; exact hv.mpr hca), List.append_assoc]
        rw [hrot, hlen, List.length_append, Nat.cast_add, hl, weight_add, weight_add,
          weight_add]
        ring
    · ring
  · simp [h, W]

end LoopGreen
end

end

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v : S → ℝ}
open scoped Classical

theorem join_cuts {β : Type} {s : ℝ} (u : List β → List β → List β → ℝ)
    (ht : ∀ c a b, 0 ≤ u c a b)
    (h₁ : HasSum (fun p : List β × List β × List β => u p.2.1 p.2.2 p.1) s) :
    HasSum (fun l => cut (fun d c => cut (u c) d) l) s := by
  let e : List β × List β × List β ≃ List β × List β × List β :=
    ⟨fun p => (p.2.2,p.1,p.2.1),fun p => (p.2.1,p.2.2,p.1),fun _ => rfl,fun _ => rfl⟩
  have h₁' := e.hasSum_iff.mpr h₁
  simp only [Function.comp_def, e, Equiv.coe_fn_mk] at h₁'
  have h₂ := (cut_sum u ht).mpr h₁'
  let E : Unit × List β × List β ≃ List β × List β :=
    ⟨fun p => (p.2.2,p.2.1),fun p => ((),p.2,p.1),fun _ => rfl,fun _ => rfl⟩
  have h₂' := E.hasSum_iff.mpr h₂
  simp only [Function.comp_def, E, Equiv.coe_fn_mk] at h₂'
  have h₃ := (cut_sum (fun _ : Unit => fun d c => cut (u c) d)
    (fun _ _ _ => cut_nn (ht _) _)).mpr h₂'
  let e' : Unit × List β ≃ List β :=
    ⟨Prod.snd,fun p => ((),p),fun _ => rfl,fun _ => rfl⟩
  rw [← e'.hasSum_iff]
  simp only [Function.comp_def, e', Equiv.coe_fn_mk]
  exact h₃


theorem chord_sum (hv : 0 ≤ v) {z s : ℝ} (hz : 0 ≤ z) (f : List S → ℝ)
    (hf : Rot f) (hn : ∀ a, 0 ≤ f a)
    (hs : HasSum (fun p : List S × List S =>
      len p.2 * (W v 1 p.2 * W v 1 p.1 * (2 * len p.1 * (len p.2 + z)) * f (p.1++p.2))) s) :
    HasSum (fun l => W v 1 l * X l z * f l) s := by
  have ht (c a b : List S) : 0 ≤ triple v z f c a b := by
    unfold triple
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (W_nn hv _ _) (W_nn hv _ _))
        (mul_nonneg (mul_nonneg (by norm_num) (len_nn _)) (add_nonneg (len_nn _) hz))) (hn _)
  have h₁ : HasSum (fun p : List S × List S × List S => triple v z f p.2.1 p.2.2 p.1) s := by
    refine (cut_sum (fun b c a => triple v z f c a b) (fun _ _ _ => ht _ _ _)).mp
      (hs.congr_fun fun ⟨b,l⟩ => ?_)
    unfold cut
    simp only [triple, List.take_append_drop]
    exact cut_count (W v 1 l * W v 1 b * (2 * len b * (len l + z)) * f (b++l)) l
  exact (join_cuts _ ht h₁).congr_fun fun l => X_cut v l z f hf

def moment (v : S → ℝ) (k : ℕ) := ∑' n : ℕ, (n:ℝ)^k * convPowAtOne v n

def Moments (v : S → ℝ) := ∀ k : ℕ, Summable fun n : ℕ => (n:ℝ)^k * convPowAtOne v n

def mon (v : S → ℝ) (k : ℕ) (l : List S) := W v 1 l * len l ^ k

theorem Moments.mon_sum (hm : Moments v) (hv : 0 ≤ v) (k : ℕ) :
    HasSum (mon v k) (moment v k) := by
  refine words hv 1 (fun t => t^k) (fun _ ht => pow_nonneg ht _) ?_
  exact (hm k).hasSum.congr_fun fun n => mul_comm _ _

theorem Moments.pair (hm : Moments v) (hv : 0 ≤ v) (k j : ℕ) :
    HasSum (fun p : List S × List S => mon v k p.1 * mon v j p.2)
      (moment v k * moment v j) := pairSum (hm.mon_sum hv _) (hm.mon_sum hv _)

def root (v : S → ℝ) (l : List S) := W v 1 l / len l

theorem rooted (v : S → ℝ) (l : List S) (f : ℝ → ℝ) (h : f 0 = 0) :
    root v l * (len l * f (len l)) = W v 1 l * f (len l) := by
  unfold root
  by_cases hl : len l = 0
  · rw [hl,h]; ring
  · field_simp

theorem sym_sum {α : Type} {f g : α × α → ℝ} {s : ℝ}
    (hn : ∀ p, 0 ≤ f p) (he : ∀ p, f p + f p.swap = 2 * g p)
    (hs : HasSum g s) : HasSum f s := by
  have ht := Summable.of_nonneg_of_le (fun p => hn p) (fun p => by rw [← he p]; exact le_add_of_nonneg_right (hn _)) (hs.summable.mul_left 2)
  have hu := (ht.hasSum.add ((Equiv.prodComm _ _).hasSum_iff.mpr ht.hasSum)).unique
    ((hs.mul_left 2).congr_fun he)
  exact ht.hasSum_iff.mpr (by linarith)

theorem first (hv : 0 ≤ v) (k : ℕ) {s : ℝ}
    (hs : HasSum (fun p : List S × List S => mon v 1 p.1 * mon v 1 p.2 *
      (len p.1 + len p.2) ^ (k+1)) s) :
    HasSum (fun l => root v l * X l 0 * len l ^ (k+1)) s := by
  let f := fun l : List S => len l ^ k
  have hf : Rot f := fun a b _ => by simp only [f, len_add, add_comm]
  have h₁ := chord_sum hv le_rfl f hf (fun _ => pow_nonneg (len_nn _) _)
    (s := s) (by
      refine sym_sum (fun p => ?_) (fun ⟨a,b⟩ => ?_) hs
      · exact mul_nonneg (len_nn _) (mul_nonneg (mul_nonneg
          (mul_nonneg (W_nn hv _ _) (W_nn hv _ _))
          (mul_nonneg (mul_nonneg (by norm_num) (len_nn _)) (by simpa using len_nn p.2)))
            (pow_nonneg (len_nn _) _))
      · simp only [f, len_add, mon, Prod.swap_prod_mk, add_comm (len b) (len a), pow_succ]
        ring)
  refine h₁.congr_fun fun l => ?_
  unfold root f
  by_cases hl : len l = 0
  · have he : l.length = 0 := by simpa [len] using hl
    simp [X,he]
  · rw [pow_succ]; field_simp

theorem Moments.one (hm : Moments v) (hv : 0 ≤ v) :
    HasSum (fun l => root v l * X l 0 * len l ^ 1) (2 * moment v 1 * moment v 2) := by
  refine first hv 0 ?_
  convert (hm.pair hv 1 2).add (hm.pair hv 2 1) using 1
  · funext p; unfold mon; ring
  · ring

theorem Moments.two (hm : Moments v) (hv : 0 ≤ v) :
    HasSum (fun l => root v l * X l 0 * len l ^ 2)
      (2 * moment v 1 * moment v 3 + 2 * moment v 2 ^ 2) := by
  refine first hv 1 ?_
  convert ((hm.pair hv 1 3).add (hm.pair hv 3 1)).add ((hm.pair hv 2 2).mul_left 2) using 1
  · funext p; unfold mon; ring
  · ring

theorem Moments.three (hm : Moments v) (hv : 0 ≤ v) :
    HasSum (fun l => root v l * X l 0 * len l ^ 3)
      (2 * moment v 1 * moment v 4 + 6 * moment v 2 * moment v 3) := by
  refine first hv 2 ?_
  convert ((hm.pair hv 1 4).add (hm.pair hv 4 1)).add
    (((hm.pair hv 2 3).add (hm.pair hv 3 2)).mul_left 3) using 1
  · funext p; unfold mon; ring
  · ring

end LoopGreen
end

end

/-!
Cut at the first chord. A second chord either lies inside one of the
two loops or joins the two loops. The internal sums are polynomials
in the first three moments.
-/

section

open OMA.S_mo_335807
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v : S → ℝ}
open scoped Classical

theorem Moments.inner (hm : Moments v) (hv : 0 ≤ v) {z : ℝ} (hz : 0 ≤ z) :
    HasSum (fun l => mon v 1 l * X l z)
      (2 * (moment v 1 * moment v 3 + moment v 2 ^ 2 + 2*z*moment v 1*moment v 2)) := by
  have hs := chord_sum hv hz len (fun a b _ => by rw [len_add,len_add,add_comm]) len_nn
    (s := 2 * (moment v 1 * moment v 3 + moment v 2 ^ 2 + 2*z*moment v 1*moment v 2)) (by
      convert (((hm.pair hv 1 3).add (hm.pair hv 2 2)).add
        (((hm.pair hv 1 2).add (hm.pair hv 2 1)).mul_left z)).mul_left 2 using 1 <;> try rfl
      · funext p; rw [len_add]; unfold mon; ring
      · ring)
  exact hs.congr_fun fun l => by unfold mon; ring

def inside (v : S → ℝ) (a b : List S) := mon v 1 a * mon v 1 b * X b (len a)

theorem mon_nn (hv : 0 ≤ v) (k : ℕ) (l : List S) : 0 ≤ mon v k l :=
  mul_nonneg (W_nn hv _ _) (pow_nonneg (len_nn _) _)

theorem Moments.nested (hm : Moments v) (hv : 0 ≤ v) :
    HasSum (fun p : List S × List S => inside v p.1 p.2)
      (6 * moment v 1 * moment v 2 ^ 2 + 2 * moment v 1 ^ 2 * moment v 3) := by
  refine joint (f := inside v) (fun a b =>
    mul_nonneg (mul_nonneg (mon_nn hv _ _) (mon_nn hv _ _)) (X_nn _ (len_nn _)))
      (g := fun a => mon v 1 a * (2 * (moment v 1 * moment v 3 + moment v 2 ^ 2 +
        2*len a*moment v 1*moment v 2))) (fun a => ?_) ?_
  · exact ((hm.inner hv (len_nn a)).mul_left (mon v 1 a)).congr_fun fun b => mul_assoc _ _ _
  · convert ((hm.mon_sum hv 1).mul_right (2*(moment v 1 * moment v 3 + moment v 2 ^ 2))).add
      ((hm.mon_sum hv 2).mul_right (4*moment v 1*moment v 2)) using 1 <;> try rfl
    · funext a; unfold mon; ring
    · ring

theorem square (hv : 0 ≤ v) {s : ℝ}
    (hs : HasSum (fun p : List S × List S => mon v 1 p.1 * mon v 1 p.2 * X (p.1++p.2) 0) s) :
    HasSum (fun l => root v l * X l 0 ^ 2) s := by
  let f := fun l : List S => X l 0 / len l
  have hf : Rot f := fun a b h => by unfold f; rw [X_rotate a b h,len_add,len_add,add_comm (len a)]
  have h₁ := chord_sum hv le_rfl f hf (fun _ => div_nonneg (X_nn _ le_rfl) (len_nn _))
    (s := s) (by
      refine sym_sum (fun p => ?_) (fun ⟨a,b⟩ => ?_) hs
      · exact mul_nonneg (len_nn _) (mul_nonneg (mul_nonneg
          (mul_nonneg (W_nn hv _ _) (W_nn hv _ _))
          (mul_nonneg (mul_nonneg (by norm_num) (len_nn _)) (by simpa using len_nn p.2)))
            (div_nonneg (X_nn _ le_rfl) (len_nn _)))
      · simp only [f, len_add, mon, Prod.swap_prod_mk, add_comm (len b) (len a), pow_one]
        by_cases ha : val a = 1
        swap
        · simp [W,ha]
        by_cases hb : val b = 1
        swap
        · simp [W,hb]
        rw [← X_rotate a b (by rw [val_add,ha,hb,one_mul])]
        by_cases hz : len a + len b = 0
        · have he : len a = 0 := by linarith [len_nn a, len_nn b]
          simp [he]
        · field_simp; ring)
  exact h₁.congr_fun fun l => by unfold root f; ring

end LoopGreen
end

end

/-!
For a chord between two loops the corresponding prefixes have the
same product. Count visits to each product in both loops and sum over
products. Allowing the terminal time gives an upper bound.
-/

section

open OMA.S_mo_335807 Real
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

def visit (v : S → ℝ) (x : G) (l : List S) :=
  cut (fun a b => W v x a * W v x⁻¹ b) l

theorem visit_nn (hv : 0 ≤ v) (x : G) (l : List S) : 0 ≤ visit v x l :=
  cut_nn (fun _ _ => mul_nonneg (W_nn hv _ _) (W_nn hv _ _)) _

theorem Good.visit_sum (h : Good v) (x : G) : HasSum (visit v x) (F v x) := by
  let u := fun (_ : Unit) (a b : List S) => W v x a * W v x⁻¹ b
  have hh := pairSum (h.word_sum x) (h.word_sum x⁻¹)
  rw [mul_comm (K v x)] at hh
  have hu := (cut_sum u (fun _ _ _ => mul_nonneg (W_nn h.nn _ _) (W_nn h.nn _ _))).mpr
    ((Equiv.punitProd (List S × List S)).hasSum_iff.mpr hh)
  rw [← (Equiv.punitProd.{0,0} (List S)).hasSum_iff]
  exact hu

theorem visit_eq (v : S → ℝ) (x : G) (l : List S) :
    visit v x l = ∑ i ∈ Finset.range (l.length+1),
      if x = val (l.take i) then W v 1 l else 0 := by
  unfold visit cut
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := val_add (l.take i) (l.drop i)
  have hw := weight_add v (l.take i) (l.drop i)
  rw [List.take_append_drop] at hv hw
  by_cases hx : x = val (l.take i)
  · subst x
    simp only [W, hv, hw, mul_eq_one_iff_inv_eq, eq_comm (a := (val (l.take i))⁻¹), if_true,
      mul_ite, mul_zero]
  · simp [W,hx,Ne.symm hx]

def crossings (w : S → ℝ) (a b : List S) :=
  ∑ i ∈ Finset.range (a.length+1), ∑ j ∈ Finset.range (b.length+1),
    if val (a.take i) = val (b.take j) then W w 1 a * W w 1 b else 0

theorem Good.crossings_sum (h : Good w) (hs : Summable (F w)) :
    HasSum (fun p : List S × List S => crossings w p.1 p.2) (∑' x, F w x ^ 2) := by
  refine swapSum (f := fun x => fun p : List S × List S => visit w x p.1 * visit w x p.2)
    (fun _ _ => mul_nonneg (visit_nn h.nn _ _) (visit_nn h.nn _ _))
    (fun x => ?_) (h.pow_sum hs 1).hasSum (fun ⟨a,b⟩ => ?_)
  · rw [show 1+1 = 2 from rfl, sq]
    exact pairSum (h.visit_sum x) (h.visit_sum x)
  · have ht (i j : ℕ) : HasSum (fun x =>
        (if x = val (a.take i) then W w 1 a else 0) * (if x = val (b.take j) then W w 1 b else 0))
        (if val (a.take i) = val (b.take j) then W w 1 a * W w 1 b else 0) := by
      refine (hasSum_ite_eq (val (a.take i)) _).congr_fun fun x => ?_
      by_cases hx : x = val (a.take i) <;> simp [hx,mul_ite]
    have hh := hasSum_sum (s := Finset.range (a.length+1)) fun i _ =>
      hasSum_sum (s := Finset.range (b.length+1)) fun j _ => ht i j
    refine hh.congr_fun fun x => ?_
    rw [visit_eq, visit_eq, Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem wt_scale (v : S → ℝ) (t : ℝ) (l : List S) :
    W (exp (-t) • v) 1 l = exp (-t * len l) * W v 1 l := by
  have hw : weight (exp (-t) • v) l = exp (-t * len l) * weight v l := by
    induction l with
    | nil => simp [weight, len]
    | cons x l ih =>
      simp only [weight, len, List.length_cons, Nat.cast_add, Nat.cast_one,
        List.map_cons, List.prod_cons, Pi.smul_apply, smul_eq_mul] at ih ⊢
      rw [ih,mul_add,exp_add,mul_one]
      ring
  simp only [W,hw,mul_ite,mul_zero]

theorem fourth {n t : ℝ} (hn : 0 ≤ n) (ht : 0 < t) :
    exp (-t*n) * n^4 ≤ 24/t^4 := by
  have h := pow_div_factorial_le_exp (t*n) (by positivity) 4
  norm_num [Nat.factorial] at h
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  field_simp
  rw [mul_comm t n, mul_pow] at h
  linarith

end LoopGreen
end

end

section

open OMA.S_mo_335807 Real

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}
open scoped Classical

theorem cross_bound (h : Good w) {t : ℝ} (ht : 0 < t) (a b : List S) :
    let u := exp (-t) • w
    mon u 1 a * mon u 1 b * Y a b ≤ 24/t^4 * crossings w a b := by
  intro u
  let n := len a + len b
  have hn : 0 ≤ n := add_nonneg (len_nn _) (len_nn _)
  have h₁ := len_nn a
  have h₂ := len_nn b
  let f := fun (i j : ℕ) =>
    if val (a.take i) = val (b.take j) then W w 1 a * W w 1 b else 0
  have hf (i j : ℕ) : 0 ≤ f i j := by
    unfold f
    split
    · exact mul_nonneg (W_nn h.nn _ _) (W_nn h.nn _ _)
    · exact le_rfl
  have hc : ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length, f i j ≤ crossings w a b := by
    unfold crossings
    exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ b.length)) (fun j _ _ => hf i j))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ a.length))
          (fun i _ _ => Finset.sum_nonneg fun j _ => hf i j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  unfold Y
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hai : (i:ℝ) ≤ len a := by unfold len; exact_mod_cast hi'.le
  have hbj : (j:ℝ) ≤ len b := by unfold len; exact_mod_cast hj'.le
  let d := |(↑(a.length+j):ℝ)-i|
  have hd : d ≤ n := by
    unfold d n
    unfold len at hai hbj ⊢
    rw [Nat.cast_add]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) a.length,Nat.cast_nonneg (α:=ℝ) j], by linarith [Nat.cast_nonneg (α:=ℝ) i]⟩
  have hd' : 0 ≤ d := abs_nonneg _
  have hp : len a * len b * (d * (n-d)) ≤ n^4 := by
    calc
      _ ≤ n*n*(n*n) := by
        have : 0 ≤ n-d := by linarith
        gcongr <;> unfold n <;> linarith
      _ = _ := by ring
  simp only [mon, u, wt_scale, pow_one]
  by_cases ha : val a = 1
  swap
  · simp [W,ha,f]
  simp only [chord, List.take_append_of_le_length hi'.le, take_right, val_add, ha, one_mul,
    len_add, add_zero, f]
  split
  · calc
      _ = exp (-t*n) * (len a * len b * (d * (n-d))) * (W w 1 a * W w 1 b) := by
        unfold n d
        rw [mul_add (-t), exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans (fourth hn ht))
          (mul_nonneg (W_nn h.nn _ _) (W_nn h.nn _ _))
  · simp

theorem two_chords (h : Good w) (hs : Summable (F w)) {t : ℝ} (ht : 0 < t)
    (hu : Good v) (hm : Moments v) (he : v = exp (-t) • w) :
    ∃ b : ℝ, b ≤ 12 * moment v 1 * moment v 2 ^ 2 + 4 * moment v 1 ^ 2 * moment v 3 +
        2 * (24/t^4) * (∑' x, F w x ^ 2) ∧
      HasSum (fun l => root v l * X l 0 ^ 2) b := by
  have hn := hm.nested hu.nn
  have hh := (hn.add ((Equiv.prodComm _ _).hasSum_iff.mpr hn)).add
    ((h.crossings_sum hs).mul_left (2 * (24/t^4)))
  let f := fun p : List S × List S => mon v 1 p.1 * mon v 1 p.2 * X (p.1++p.2) 0
  have hl (p : List S × List S) : f p ≤ inside v p.1 p.2 + inside v p.2 p.1 +
      2 * (24/t^4) * crossings w p.1 p.2 := by
    have ha : mon v 1 p.1 * mon v 1 p.2 * Y p.1 p.2 ≤ 24/t^4 * crossings w p.1 p.2 := by
      rw [he]
      exact cross_bound h ht _ _
    unfold f inside
    rw [X_append]
    linarith
  have hf : Summable f := Summable.of_nonneg_of_le (fun p =>
    mul_nonneg (mul_nonneg (mon_nn hu.nn _ _) (mon_nn hu.nn _ _)) (X_nn _ le_rfl)) hl hh.summable
  exact ⟨_, (hasSum_le hl hf.hasSum hh).trans_eq (by ring), square hu.nn hf.hasSum⟩

end LoopGreen
end

end

/-!
Select a maximum of the rescaled first moment. Compare nearby scales
using the exponential tangent and a cubic lower bound. This gives the
moment constraints without differentiating a series.
-/

section

open OMA.S_mo_335807 Real Filter Topology LoopMoment

noncomputable section
namespace LoopGreen

theorem alpha_pos : 0 < alpha := by unfold alpha; norm_num
theorem alpha_lt : alpha < 1 := by unfold alpha; norm_num

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

def damp (v : S → ℝ) (t : ℝ) := exp (-t) • v
def m (v : S → ℝ) (k : ℕ) (t : ℝ) := moment (damp v t) k

omit [Group G] in
theorem damp_add (v : S → ℝ) (s t : ℝ) : damp (damp v s) t = damp v (s+t) := by
  simp only [damp, smul_smul, neg_add, exp_add, mul_comm]

omit [Group G] in
theorem damp_le (hv : 0 ≤ v) {s t : ℝ} (ht : s ≤ t) : damp v t ≤ damp v s :=
  smul_le_smul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ht)) hv

omit [Group G] in
theorem damp_zero (v : S → ℝ) : damp v 0 = v := by simp [damp]

theorem Good.atDamp (h : Good v) {t : ℝ} (ht : 0 ≤ t) : Good (LoopGreen.damp v t) :=
  h.scale (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem Good.mom (h : Good v) {t : ℝ} (ht : 0 < t) : Moments (damp v t) :=
  h.damped (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

theorem Good.K_le (h : Good v) {t : ℝ} (ht : 0 ≤ t) : K (damp v t) 1 ≤ K v 1 :=
  h.K_mono (h.atDamp ht) (by simpa only [damp_zero] using damp_le h.nn ht) _

theorem coef_damp (v : S → ℝ) (t : ℝ) (n : ℕ) :
    convPowAtOne (damp v t) n = exp (-t*n) * convPowAtOne v n := by
  rw [mul_comm (-t), exp_nat_mul]
  exact A_scale _ _ _ 1

theorem coef_shift (v : S → ℝ) (s t : ℝ) (n : ℕ) :
    convPowAtOne (damp v s) n = exp ((t-s)*n) * convPowAtOne (damp v t) n := by
  rw [coef_damp,coef_damp, ← mul_assoc, ← exp_add]
  ring_nf

theorem Good.ms (h : Good v) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n:ℝ)^k * convPowAtOne (damp v t) n) (m v k t) :=
  (h.mom ht k).hasSum

theorem m_nn (h : Good v) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ m v k t :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (coeff_nonneg (h.atDamp ht).nn _)

theorem Good.first_bound (h : Good v) {t : ℝ} (ht : 0 < t) :
    t * m v 1 t ≤ K v 1 := by
  refine hasSum_le (fun n => ?_) ((h.ms 1 ht).mul_left t) (h.sum 1)
  change t * ((n:ℝ)^1 * convPowAtOne (damp v t) n) ≤ convPowAtOne v n
  rw [coef_damp, pow_one, ← mul_assoc, ← mul_assoc]
  refine mul_le_of_le_one_left (coeff_nonneg h.nn _) ?_
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith [add_one_le_exp (t*n)]

def Peak (v : S → ℝ) (t : ℝ) :=
  ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → s ^ alpha * m v 1 s ≤ t ^ alpha * m v 1 t

theorem peak_exists (h : Good v) (hm : Moments v) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, Peak v t := by
  have hc : ContinuousOn (m v 1) (Set.Icc (0:ℝ) 1) := by
    refine continuousOn_tsum (f := fun n : ℕ => fun s : ℝ =>
      (n:ℝ)^1 * convPowAtOne (damp v s) n) (fun n => ?_) (hm 1) (fun n s hs => ?_)
    · simp_rw [coef_damp]
      fun_prop
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (coeff_nonneg (h.atDamp hs.1).nn _))]
      refine mul_le_mul_of_nonneg_left (coeff_mono (h.atDamp hs.1).nn ?_ _) (by positivity)
      simpa only [damp_zero] using damp_le h.nn hs.1
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    ((continuous_rpow_const alpha_pos.le).continuousOn.mul hc)

theorem Peak.upper {t : ℝ} (hp : Peak v t) (h : Good v) (ht : 0 < t)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    m v 1 s ≤ (alpha * (t/s) + (1-alpha)) * m v 1 t := by
  have he := geom_mean_le_arith_mean2_weighted alpha_pos.le (sub_nonneg.mpr alpha_lt.le)
    (div_nonneg ht.le hs.le) zero_le_one (by ring)
  rw [one_rpow, mul_one, mul_one, div_rpow ht.le hs.le] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (m_nn h _ ht.le))
  rw [div_mul_eq_mul_div, le_div_iff₀' (rpow_pos_of_pos hs _)]
  exact hp s ⟨hs.le, hs'⟩

theorem Peak.half {t : ℝ} (hp : Peak v t) (h : Good v) (ht : 0 < t) (ht' : t ≤ 1) :
    m v 1 (t/2) ≤ 2 * m v 1 t := by
  refine (hp.upper h ht (half_pos ht) (by linarith)).trans
    (mul_le_mul_of_nonneg_right ?_ (m_nn h _ ht.le))
  rw [show t / (t/2) = 2 by field_simp]
  linarith [alpha_lt]

theorem comparisons {m a b c : ℝ}
    (h₁ : ∀ u : ℝ, u ∈ Set.Ioo (-1:ℝ) 1 →
      m + u*a ≤ (alpha * (1/(1-u)) + (1-alpha)) * m)
    (h₂ : ∀ u : ℝ, u ∈ Set.Ioo (0:ℝ) 1 →
      m + u*a + u^2/2*b + u^3/6*c ≤ (alpha * (1/(1-u)) + (1-alpha)) * m)
    (hn : 0 ≤ m) (hc : 0 ≤ c) :
    a = alpha*m ∧ b ≤ 2*m ∧ m + alpha*m/10 + b/200 + c/6000 ≤ 10/9*m := by
  have he : a = alpha*m := by
    have hh : ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u*(alpha*m-a+u*a) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with u hu
      have hx := h₁ u hu
      have hpos : 0 < 1-u := by linarith [hu.2]
      field_simp at hx
      linarith
    have hm : IsLocalMin (fun u : ℝ => u*(alpha*m-a+u*a)) 0 :=
      hh.mono fun _ hu => by simpa only [zero_mul] using hu
    have hd := hm.hasDerivAt_eq_zero ((hasDerivAt_id' _).mul
      (((hasDerivAt_id' _).mul_const a).const_add (alpha*m-a)))
    linarith
  refine ⟨he, ?_, ?_⟩
  · by_contra! h
    have hb : 0 < b := by linarith
    obtain ⟨u,hu,hu'⟩ := exists_between (show 0 < min (1:ℝ) ((b-2*m)/b)
      from lt_min one_pos (div_pos (by linarith) hb))
    have hle := (lt_min_iff.mp hu').1
    have hx := h₂ u ⟨hu,hle⟩
    have hpos : 0 < 1-u := by linarith
    have hh : m + u*a + u^2/2*b ≤ (alpha * (1/(1-u)) + (1-alpha)) * m :=
      (le_add_of_nonneg_right (by positivity)).trans hx
    rw [he] at hh
    field_simp at hh
    have hi := (lt_div_iff₀ hb).mp (lt_min_iff.mp hu').2
    linarith [mul_lt_mul_of_pos_left hi (sq_pos_of_pos hu),
      mul_le_mul_of_nonneg_right alpha_lt.le (show 0 ≤ m*u^2 by positivity)]
  · have hx := h₂ (1/10) (by constructor <;> norm_num)
    linarith [mul_le_mul_of_nonneg_right alpha_lt.le hn]

end LoopGreen
end

end

section

open OMA.S_mo_335807 Real LoopMoment

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v : S → ℝ} {t : ℝ}

theorem Peak.compare (h : Good v) (hp : Peak v t) (ht : 0 < t) (ht' : t ≤ 1/2)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1:ℝ) 1) :
    0 < t*(1-u) ∧ m v 1 (t*(1-u)) ≤ (alpha*(1/(1-u)) + (1-alpha))*m v 1 t := by
  have hs := mul_pos ht (sub_pos.mpr hu.2)
  refine ⟨hs, ?_⟩
  simpa only [div_mul_eq_div_div, div_self ht.ne'] using
    hp.upper h ht hs (by nlinarith [hu.1])

theorem cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2/2 + x^3/6 ≤ exp x := by
  have hh := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith

theorem Peak.estimates (h : Good v) (hp : Peak v t) (ht : 0 < t) (ht' : t ≤ 1/2) :
    t*m v 2 t = alpha*m v 1 t ∧ t^2*m v 3 t ≤ 2*m v 1 t ∧
    m v 1 t + alpha*m v 1 t/10 + t^2*m v 3 t/200 + t^3*m v 4 t/6000 ≤ 10/9*m v 1 t := by
  refine comparisons ?_ ?_ (m_nn h _ ht.le)
    (mul_nonneg (pow_nonneg ht.le _) (m_nn h _ ht.le))
  · intro u hu
    obtain ⟨hs,hh⟩ := hp.compare h ht ht' hu
    refine le_trans ?_ hh
    refine hasSum_le (fun n => ?_)
      ((h.ms 1 ht).add (((h.ms 2 ht).mul_left t).mul_left u)) (h.ms 1 hs)
    rw [coef_shift v (t*(1-u)) t, show t - t * (1-u) = u*t by ring]
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (coeff_nonneg (h.atDamp ht.le).nn n)
    convert mul_le_mul_of_nonneg_right (add_one_le_exp (u*t*n)) hn using 1 <;> first | rfl | ring
  · intro u hu
    obtain ⟨hs,hh⟩ := hp.compare h ht ht' (show u ∈ Set.Ioo (-1:ℝ) 1 from
      ⟨by linarith [hu.1], hu.2⟩)
    refine le_trans ?_ hh
    refine hasSum_le (fun n => ?_)
      ((((h.ms 1 ht).add (((h.ms 2 ht).mul_left t).mul_left u)).add
        (((h.ms 3 ht).mul_left (t^2)).mul_left (u^2/2))).add
        (((h.ms 4 ht).mul_left (t^3)).mul_left (u^3/6))) (h.ms 1 hs)
    rw [coef_shift v (t*(1-u)) t, show t - t * (1-u) = u*t by ring]
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (coeff_nonneg (h.atDamp ht.le).nn n)
    have hu' := hu.1
    convert mul_le_mul_of_nonneg_right (cubic (show 0 ≤ u*t*n by positivity)) hn using 1 <;>
      first | rfl | ring

theorem Peak.fifth (h : Good v) (hp : Peak v t) (ht : 0 < t) (ht' : t ≤ 1) :
    t^4*m v 5 t ≤ 768*m v 1 t := by
  have hl : t^4*m v 5 t ≤ 384*m v 1 (t/2) := by
    refine hasSum_le (fun n => ?_) ((h.ms 5 ht).mul_left _) ((h.ms 1 (half_pos ht)).mul_left _)
    rw [coef_shift v (t/2) t, show t - t/2 = t/2 by ring]
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (coeff_nonneg (h.atDamp ht.le).nn n)
    have he := Real.pow_div_factorial_le_exp (t/2*n) (by positivity) 4
    norm_num [Nat.factorial] at he
    linarith only [mul_le_mul_of_nonneg_right he hn]
  linarith [hp.half h ht ht']

theorem Moments.root_sum (hm : Moments v) (hv : 0 ≤ v) (k : ℕ) :
    HasSum (fun l => root v l * len l ^ (k+2)) (moment v (k+1)) := by
  refine (hm.mon_sum hv (k+1)).congr_fun fun l => ?_
  unfold root mon
  by_cases hl : len l = 0
  · simp [hl]
  · rw [pow_succ]; field_simp

theorem variance_apply {α : Type} {p N X : α → ℝ} {t a b c d e f : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (h₂ : HasSum (fun i => p i * N i ^ 2) a)
    (h₃ : HasSum (fun i => p i * N i ^ 3) b)
    (h₄ : HasSum (fun i => p i * N i ^ 4) c)
    (h₅ : HasSum (fun i => p i * N i ^ 5) d)
    (h₆ : HasSum (fun i => p i * N i ^ 6) e)
    (hx₁ : HasSum (fun i => p i * X i * N i ^ 1) (2*a*b))
    (hx₂ : HasSum (fun i => p i * X i * N i ^ 2) (2*a*c + 2*b^2))
    (hx₃ : HasSum (fun i => p i * X i * N i ^ 3) (2*a*d + 6*b*c))
    (hb : HasSum (fun i => p i * X i ^ 2) f)
    (ht : 0 < t) (ha : 0 < a) (heq : t*b = alpha*a)
    (hy : t^2*c ≤ 2*a)
    (hz : a + alpha*a/10 + t^2*c/200 + t^3*d/6000 ≤ 10/9*a)
    (hv : t^4*e ≤ 768*a) :
    12*a*b^2 + 4*a^2*c + a^3/(1000*t^2) < f := by
  have ha' : alpha = t*b/a := by field_simp; linarith
  have he' := variance (fun i => p i / (t^2*a)) (fun i => t*N i) (fun i => t^2*X i/a)
    (t^2*c/a) (t^3*d/a) (t^4*e/a) (t^2*f/a^3)
    (fun i => div_nonneg (hp i) (by positivity))
    (by
      convert h₂.div_const a using 1 <;> first | rfl | funext i; field_simp | field_simp)
    (by
      rw [ha']
      refine ((h₃.mul_left t).div_const a).congr_fun fun i => ?_
      field_simp)
    (by exact ((h₄.mul_left (t^2)).div_const a).congr_fun fun i => by field_simp)
    (by exact ((h₅.mul_left (t^3)).div_const a).congr_fun fun i => by field_simp)
    (by exact ((h₆.mul_left (t^4)).div_const a).congr_fun fun i => by field_simp)
    (by
      rw [ha']
      convert hx₁.mul_left (t/a^2) using 1 <;> first | rfl | funext i; field_simp | field_simp)
    (by
      rw [ha']
      convert hx₂.mul_left (t^2/a^2) using 1 <;> first | rfl | funext i; field_simp | field_simp)
    (by
      rw [ha']
      convert hx₃.mul_left (t^3/a^2) using 1 <;> first | rfl | funext i; field_simp | field_simp)
    (by exact ((hb.mul_left (t^2)).div_const (a^3)).congr_fun fun i => by field_simp)
    ((div_le_iff₀ ha).mpr hy) (by field_simp; linarith) ((div_le_iff₀ ha).mpr hv)
  rw [ha'] at he'
  field_simp at he' ⊢
  linarith

end LoopGreen
end

end

/-!
At a large maximum, the variance inequality forces a large contribution
from chords between loops. The fourth moment bound rules this out.
Use the free parameter in between_powers to compare the powers directly.
-/

section

open OMA.S_mo_335807 Real LoopMoment

noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ} {t : ℝ}

theorem Good.fsum (h : Good v) {s : ℝ} (hs : 0 < s) :
    HasSum (F (damp v s)) (K (damp v s) 1 + m v 1 s) := by
  refine (h.atDamp hs.le).moment ?_
  refine (((h.atDamp hs.le).sum 1).add (h.ms 1 hs)).congr_fun fun n => ?_
  change ((n:ℝ)+1) * convPowAtOne (damp v s) n = convPowAtOne (damp v s) n + _
  ring

theorem Peak.lower (hp : Peak v t) (h : Good v) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hm : 0 < m v 1 t) :
    t^2 * m v 1 t ^ 3 < 768000 * ∑' x, F (damp v (t/2)) x ^ 2 := by
  have hs := half_pos ht
  have hu := h.atDamp ht.le
  have hmo := h.mom ht
  have hw := h.atDamp hs.le
  have he : damp v t = exp (-(t/2)) • damp v (t/2) := by
    change damp v t = damp (damp v (t/2)) (t/2)
    rw [damp_add, add_halves]
  obtain ⟨b,hb,hb'⟩ := two_chords hw (h.fsum hs).summable hs hu hmo he
  obtain ⟨h₁,h₂,h₃⟩ := hp.estimates h ht ht'
  have h₄ := hp.fifth h ht (by linarith)
  have hh := variance_apply (p := root (damp v t)) (N := len) (X := fun l => X l 0)
    (fun _ => div_nonneg (W_nn hu.nn _ _) (len_nn _))
    (hmo.root_sum hu.nn 0) (hmo.root_sum hu.nn 1) (hmo.root_sum hu.nn 2)
    (hmo.root_sum hu.nn 3) (hmo.root_sum hu.nn 4)
    (hmo.one hu.nn) (hmo.two hu.nn) (hmo.three hu.nn) hb' ht hm h₁ h₂ h₃ h₄
  have hh' : m v 1 t ^ 3 / (1000*t^2) <
      2 * (24/(t/2)^4) * (∑' x, F (damp v (t/2)) x ^ 2) := by
    unfold m
    linarith only [hh,hb]
  field_simp at hh'
  linarith

theorem power_control {z M L a B C : ℝ}
    (hz : 0 < z) (ha : 0 < a) (hb : 0 < B) (hc : 0 < C)
    (hm : M ≤ B*a) (hl : L^2 ≤ C*M) (h : 1 ≤ z^6*a) :
    z*M + L/z^2 ≤ z*a*(B + (C*B+1)) := by
  have huu : L ≤ z^3*a*(C*B+1) := by
    have h₁ : C*B ≤ (C*B+1)^2 := by nlinarith [sq_nonneg (C*B),mul_pos hc hb]
    have h₂ : L^2 ≤ (z^3*a*(C*B+1))^2 := by
      calc
        _ ≤ C * (B * a) := hl.trans (mul_le_mul_of_nonneg_left hm hc.le)
        _ = C*B*(1*a) := by ring
        _ ≤ (C*B+1)^2 * (z^6*a*a) := by gcongr
        _ = _ := by ring
    exact le_of_sq_le_sq h₂ (by positivity)
  rw [mul_add, show z*a*B = z*(B*a) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hz.le)
    ((div_le_iff₀ (by positivity)).mpr (huu.trans_eq (by ring)))

theorem peak_algebra {a t B C M L : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 0 < B) (hc : 0 < C) (hm : M ≤ B*a) (hl : L^2 ≤ C*M)
    (ha : 1 ≤ t^alpha*a)
    (h : ∀ z : ℝ, 0 < z → t^2*a^3 < 768000 * (z*M + L/z^2)) :
    t^alpha*a ≤ 768000 * (B + (C*B+1)) := by
  let z := t^(2-2*alpha)
  have hz : 0 < z := by unfold z; positivity
  have hap : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le ha) (by positivity)
  have hz' : 1 ≤ z^6*a := by
    refine ha.trans (mul_le_mul_of_nonneg_right ?_ hap.le)
    unfold z
    rw [← rpow_mul_natCast ht.le]
    exact rpow_le_rpow_of_exponent_ge ht ht' (by unfold alpha; norm_num)
  have he : z*a*(t^alpha*a)^2 = t^2*a^3 := by
    have hh : z * (t^alpha)^2 = t^2 := by
      unfold z
      rw [← rpow_mul_natCast ht.le, ← rpow_add ht, show 2-2*alpha+alpha*(↑(2:ℕ)) = (2:ℝ)
        by push_cast; ring, rpow_two]
    linear_combination a^3 * hh
  have hh := (h z hz).trans_le (mul_le_mul_of_nonneg_left
    (power_control hz hap hb hc hm hl hz') (by norm_num))
  rw [← he] at hh
  have hs : (t^alpha*a)^2 < 768000 * (B + (C*B+1)) := by
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hz.le hap.le)
    linarith only [hh]
  nlinarith

theorem gap_peaks (hg : Gap S) (hw : Good w) {B : ℝ} (hb : 1 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B → Moments v →
      ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → t ^ alpha * m v 1 t ≤ D := by
  obtain ⟨C,hc,he⟩ := fourth_bound hg (hw.atDamp zero_le_one) hb
  let R := 768000 * ((B+2) + (C*(B+2)+1))
  have hb' : 0 < B := one_pos.trans_le hb
  refine ⟨max (2*B) R, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun v h hl hk hm s hs => ?_⟩
  obtain ⟨t,ht,hp⟩ := peak_exists h hm
  refine (hp s hs).trans ?_
  have htp := rpow_le_one ht.1 ht.2 alpha_pos.le
  by_cases ha : t^alpha * m v 1 t ≤ 1
  · exact ha.trans ((show 1 ≤ 2*B by linarith).trans (le_max_left _ _))
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne fun e => ha ?_
    rw [← e,zero_rpow alpha_pos.ne',zero_mul]; norm_num
  have ha' := m_nn h 1 ht.1
  have hm' : 1 ≤ m v 1 t :=
    (le_of_not_ge ha).trans (mul_le_of_le_one_left ha' htp)
  by_cases hu : t ≤ 1/2
  swap
  · refine le_trans (mul_le_of_le_one_left ha' htp) (le_trans ?_ (le_max_left _ _))
    nlinarith [h.first_bound ht0]
  have ht2 := half_pos ht0
  let u := damp v (t/2)
  have hh : Good u := h.atDamp ht2.le
  have hlo : damp w 1 ≤ u := (damp_le hw.nn (show t/2 ≤ 1 by linarith)).trans
    (smul_le_smul_of_nonneg_left hl (exp_pos _).le)
  have h₁ : K u 1 ≤ B := (h.K_le ht2.le).trans hk
  have h₂ : (∑' x, F u x) ≤ (B+2) * m v 1 t := by
    rw [show (∑' x, F u x) = _ from (h.fsum ht2).tsum_eq]
    unfold u at h₁
    nlinarith [hp.half h ht0 ht.2]
  have h₃ := (h.fsum ht2).summable
  have h₄ := he u hh hlo h₁ h₃
  refine (peak_algebra ht0 ht.2 (by positivity) hc h₂ h₄ (le_of_not_ge ha) ?_).trans
    (le_max_right _ _)
  exact fun z hz => (hp.lower h ht0 hu (one_pos.trans_le hm')).trans_le
    (mul_le_mul_of_nonneg_left (between_powers hh h₃ hz) (by norm_num))

end LoopGreen
end

end

section

open Real
noncomputable section
namespace LoopGreen
variable {G : Type} [Group G] {S : Finset G} {w : S → ℝ}

theorem five_sixths (hg : Gap S) (hw : Good w) {B : ℝ} (hb : 1 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B → Summable (F v) →
      (∑' x, F v x ^ 2) ≤ R * (∑' x, F v x) ^ (5/6:ℝ) := by
  obtain ⟨C,hc,he⟩ := fourth_bound hg hw hb
  refine ⟨1 + (C*1+1), by positivity, fun v h hl hk hs => ?_⟩
  let M := ∑' x, F v x
  have hm : 0 < M := (h.fp 1).trans_le (hs.le_tsum 1 (fun x _ => (h.fp x).le))
  let z := M ^ (-1/6:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have ht : z^6 * M = 1 := by
    unfold z
    rw [← rpow_mul_natCast hm.le, show (-1/6:ℝ)*(↑(6:ℕ)) = -1 by norm_num, rpow_neg_one,
      inv_mul_cancel₀ hm.ne']
  have hu : z*M = M ^ (5/6:ℝ) := by
    unfold z
    rw [show (5/6:ℝ) = -1/6+1 by norm_num, rpow_add hm, rpow_one]
  have hh := power_control hz hm one_pos hc (show M ≤ 1*M by simp) (he _ h hl hk hs) ht.ge
  rw [mul_comm (z*M)] at hh
  exact ((between_powers h hs hz).trans hh).trans_eq (congrArg (fun x => (1 + (C*1+1))*x) hu)

end LoopGreen
end

end

/-!
Apply the uniform peak estimate after a further small damping. Sum
the resulting bounds over successive halvings and use radial continuity
at the endpoint. The capped radial estimate then gives continuity.
-/

open OMA.S_mo_335807 Real LoopMoment Filter Topology

noncomputable section
namespace LoopGreen

variable {G : Type} [Group G] {S : Finset G} {v w : S → ℝ}

theorem Good.diff (h : Good v) {s : ℝ} (hs : 0 < s) :
    K (damp v s) 1 - K (damp v (s+s)) 1 ≤ s * m v 1 s := by
  have hh := h.atDamp hs.le
  have hk := h.atDamp (add_pos hs hs).le
  refine hasSum_le (fun n => ?_) ((hh.sum 1).sub (hk.sum 1)) ((h.ms 1 hs).mul_left s)
  change convPowAtOne (damp v s) n - convPowAtOne (damp v (s+s)) n ≤ _
  rw [coef_shift v (s+s) s, show s-(s+s) = -s by ring, pow_one]
  linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-s*n)) (coeff_nonneg hh.nn n)]

def beta := 1-alpha
theorem beta_pos : 0 < beta := sub_pos.mpr alpha_lt

theorem uniform_diff (hg : Gap S) (hw : Good w) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        K (damp v (t/2)) 1 - K (damp v t) 1 ≤ C * t ^ beta := by
  obtain ⟨D, hd, he⟩ := gap_peaks hg (hw.atDamp zero_le_one) hb
  refine ⟨2*D, by positivity, fun v h hl hk t ht ht' => ?_⟩
  have ha : 0 < t/4 := by positivity
  have ha' : t/4 ≤ 1 := by linarith
  have hu := h.atDamp ha.le
  have hlo : damp w 1 ≤ damp v (t/4) := (damp_le hw.nn ha').trans
    (smul_le_smul_of_nonneg_left hl (exp_pos _).le)
  have hh := he _ hu hlo ((h.K_le ha.le).trans hk) (h.mom ha) _ ⟨ha.le,ha'⟩
  have heq : m (damp v (t/4)) 1 (t/4) = m v 1 (t/2) := by
    unfold m
    rw [damp_add, show t/4+t/4 = t/2 by ring]
  rw [heq] at hh
  have h₁ := h.diff (half_pos ht)
  rw [add_halves] at h₁
  refine h₁.trans ?_
  calc
    _ = 2 * ((t/4)^alpha * m v 1 (t/2)) * (t/4)^beta := by
      have hu' : (t/4)^alpha * (t/4)^beta = t/4 := by
        rw [← rpow_add ha, show alpha + beta = 1 by unfold beta; ring, rpow_one]
      linear_combination -2 * m v 1 (t/2) * hu'
    _ ≤ 2 * D * t^beta := by
      have h₂ := m_nn h 1 (half_pos ht).le
      have h₃ := rpow_le_rpow ha.le (show t/4 ≤ t by linarith) beta_pos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) h₃
        (rpow_pos_of_pos ha _).le (by positivity)

theorem Good.radial_limit (h : Good v) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (ht : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => K (damp v (r n)) 1) atTop (𝓝 (K v 1)) := by
  have hh : Tendsto (fun n => exp (-r n)) atTop (𝓝[Set.Icc (0:ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.neg.rexp, ?_⟩
    exact Eventually.of_forall fun n => ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (hr n))⟩
  have he := ((radial_cont h.nn h.fin) 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.comp hh
  rw [K_one h.nn]
  simp only [one_smul, Function.comp_def] at he
  exact he.congr' (Eventually.of_forall fun n => (K_one (h.atDamp (hr n)).nn).symm)

theorem uniform_radial (hg : Gap S) (hw : Good w) {B : ℝ} (hb : 1 ≤ B) :
    ∃ L : ℝ, ∀ v : S → ℝ, Good v → w ≤ v → K v 1 ≤ B → ∀ t : ℝ, 0 < t → t ≤ 1 →
      K v 1 ≤ K (damp v t) 1 + L * t^beta := by
  obtain ⟨C, _, hc⟩ := uniform_diff hg hw hb
  let q : ℝ := 1/2
  have hq : 0 < q := by unfold q; norm_num
  have hq' : q < 1 := by unfold q; norm_num
  let L := C / (1 - q^beta)
  have hL : L * (1 - q^beta) = C :=
    div_mul_cancel₀ _ (sub_pos.mpr (rpow_lt_one hq.le hq' beta_pos)).ne'
  refine ⟨L, fun v h hl hk t ht ht' => ?_⟩
  let r := fun n : ℕ => t * q^n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ 1 := mul_le_one₀ ht' (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq'.le)
  have hu : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul t
  have hm (n : ℕ) : K (damp v (r n)) 1 + L * (r n)^beta ≤ K (damp v t) 1 + L * t^beta := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have he : r (n+1) = r n * q := by simp [r,pow_succ,mul_assoc]
      rw [he, mul_rpow (hr n).le hq.le, show r n * q = r n / 2 by unfold q; ring]
      linarith only [ih, hc v h hl hk _ (hr n) (hr' n),
        congrArg (fun x => x * (r n)^beta) hL]
  have hd := (h.radial_limit (fun n => (hr n).le) hu).add
    ((((continuous_rpow_const beta_pos.le).tendsto 0).comp hu).const_mul L)
  simp only [zero_rpow beta_pos.ne', mul_zero, add_zero] at hd
  exact le_of_tendsto hd (Eventually.of_forall hm)

theorem of_gap (hg : Gap S) (h : Good w) :
    ContinuousWithinAt (fun u : S → ℝ => (green u).toReal)
      {u | (∀ s, 0 < u s) ∧ green u ≠ ⊤} w := by
  refine of_radial_estimate h.pos h.fin fun ε hε => ?_
  have hw := h.scale (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨L,he⟩ := uniform_radial hg hw
    (show 1 ≤ K w 1 + 1 by linarith [h.one])
  have ht : Tendsto (fun t : ℝ => L * t^beta) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow beta_pos.ne',mul_zero] using
      ((((continuous_rpow_const beta_pos.le).tendsto 0).const_mul L).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  obtain ⟨t,ht',ht₁,ht₂⟩ := ((ht.eventually_lt_const hε).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (eventually_lt_nhds zero_lt_one |>.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨exp (-t), (exp_pos _).le, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht₁),
    fun v hv hv' hb => ?_⟩
  have hu : Good v := ⟨h.gen, fun i => lt_of_lt_of_le (div_pos (h.pos i) (by norm_num)) (hv i).1, hv'⟩
  have hl : (1/4 : ℝ) • w ≤ v := by
    intro i
    change 1/4 * w i ≤ v i
    linarith [(hv i).1]
  rw [← K_one hu.nn, ← K_one h.nn] at hb
  have hh := he v hu hl hb t ht₁ ht₂.le
  rw [K_one hu.nn, K_one (hu.atDamp ht₁.le).nn] at hh
  exact hh.trans_lt (add_lt_add_right ht' _)

end LoopGreen
end


open OMA.S_mo_335807
namespace LoopGreen

theorem empty_green {G : Type} [Group G] {S : Finset G} [IsEmpty S] (w : S → ℝ) :
    green w = 1 := by
  classical
  unfold green
  rw [tsum_eq_single 0]
  · change ENNReal.ofReal (A w 0 1) = 1
    simp [A_zero]
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change ENNReal.ofReal (A w (n+1) 1) = 0
    simp [A_left]

end LoopGreen

theorem OMA.solution : type_of% @OMA.S_mo_335807.main := by
  intro G _ S gen w hw
  cases isEmpty_or_nonempty S with
  | inl _ =>
    have he : (fun v : S → ℝ => (green v).toReal) = fun _ => 1 := by
      funext v; simp [LoopGreen.empty_green]
    rw [he]
    exact continuousWithinAt_const
  | inr _ =>
    have h : LoopGreen.Good w := ⟨gen,hw.1,hw.2⟩
    by_cases ha : LoopGreen.Folner S
    · exact LoopGreen.of_tiltable ha.tilt h
    · exact LoopGreen.of_gap (LoopGreen.no_folner_gap ha) h
