import OMAStatements.S_mo_412026

/- The crux is the existence of a positive-area dust with an injective projection
after an increasing change of each coordinate.

∃ (C : Set ℝ) (u : ℝ ≃o ℝ),
  IsCompact C ∧ C ⊆ Icc 0 1 ∧ 0 < volume C ∧
  (∀ x : ℝ, x ∈ C → u x ∈ Icc 0 (5/4)) ∧
  ∀ p q : ℝ × ℝ, p ∈ C ×ˢ C → q ∈ C ×ˢ C →
    u p.1 + 2 * u p.2 = u q.1 + 2 * u q.2 → p = q
-/

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal Pointwise
noncomputable section
namespace OMA.Mo412026


private def ramp (c r x : ℝ) : ℝ := max 0 (min 1 ((x - (c-r))/(2*r)))

private lemma ramp_mem (c r x : ℝ) : ramp c r x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma ramp_mono (c : ℝ) {r : ℝ} (hr : 0 < r) : Monotone (ramp c r) := by
  intro x y hxy
  unfold ramp
  gcongr

private lemma ramp_lt (c : ℝ) {r x y : ℝ} (hr : 0 < r) (hx : x < c) (hy : c < y) :
    ramp c r x < ramp c r y := by
  have hpos : 0 < 2*r := by positivity
  have h₁ : (x - (c-r))/(2*r) < 1/2 := (div_lt_iff₀ hpos).2 (by linarith)
  have h₂ : 1/2 < (y - (c-r))/(2*r) := (lt_div_iff₀ hpos).2 (by linarith)
  unfold ramp
  exact (max_lt (by norm_num) ((min_le_right _ _).trans_lt h₁)).trans
    ((lt_min (by norm_num) h₂).trans_le (le_max_right _ _))

private lemma ramp_digit (c : ℝ) {r x : ℝ} (hr : 0 < r) (hx : x ∉ Ioo (c-r) (c+r)) :
    ramp c r x = 0 ∨ ramp c r x = 1 := by
  have hpos : 0 < 2*r := by positivity
  by_cases hl : x ≤ c-r
  · left
    have : (x - (c-r))/(2*r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    exact max_eq_left ((min_le_right _ _).trans this)
  · right
    have hu : c+r ≤ x := le_of_not_gt fun h => hx ⟨lt_of_not_ge hl, h⟩
    have : 1 ≤ (x - (c-r))/(2*r) := (le_div_iff₀ hpos).2 (by linarith)
    simp [ramp, min_eq_left this]

private def weight (n : ℕ) : ℝ := (1/5)^n

private lemma weight_sum : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma weighted_sum {a : ℕ → ℝ} {M : ℝ} (ha : ∀ i, ‖a i‖ ≤ M) :
    Summable (fun i => weight i * a i) := by
  apply Summable.of_norm_bounded (weight_sum.mul_right M)
  intro i
  rw [norm_mul, Real.norm_of_nonneg (by unfold weight; positivity)]
  exact mul_le_mul_of_nonneg_left (ha i) (by unfold weight; positivity)

-- The first differing digit outweighs the sum of all later differences.
private lemma digit_encoding {a b : ℕ → ℝ}
    (ha : ∀ i, a i = 0 ∨ a i = 1 ∨ a i = 2 ∨ a i = 3)
    (hb : ∀ i, b i = 0 ∨ b i = 1 ∨ b i = 2 ∨ b i = 3)
    (he : (∑' i, weight i * a i) = ∑' i, weight i * b i) : a = b := by
  classical
  by_contra h
  have hex : ∃ i, a i ≠ b i := Function.ne_iff.mp h
  let n := Nat.find hex
  have hne : a n ≠ b n := Nat.find_spec hex
  have hpre : ∀ i < n, a i = b i := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hab : Summable (fun i => weight i * (a i - b i)) := by
    apply weighted_sum (M := 3)
    intro i
    rcases ha i with h | h | h | h <;> rcases hb i with h' | h' | h' | h' <;> norm_num [h, h']
  have hsum : (∑' i, weight i * (a i - b i)) = 0 := by
    simp only [mul_sub]
    have sa : Summable (fun i => weight i * a i) := weighted_sum (M := 3) fun i => by
      rcases ha i with e | e | e | e <;> norm_num [e]
    have sb : Summable (fun i => weight i * b i) := weighted_sum (M := 3) fun i => by
      rcases hb i with e | e | e | e <;> norm_num [e]
    rw [sa.tsum_sub sb, he, sub_self]
  rw [← hab.sum_add_tsum_nat_add (n+1), Finset.sum_range_succ] at hsum
  have hp : ∑ i ∈ Finset.range n, weight i * (a i - b i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hpre i (Finset.mem_range.mp hi)]
  rw [hp, zero_add] at hsum
  have hunit : 1 ≤ |a n - b n| := by
    rcases ha n with e | e | e | e <;> rcases hb n with e' | e' | e' | e' <;>
      (norm_num [e, e'] at hne <;> norm_num [e, e'])
  have htail : |∑' i, weight (i+(n+1)) * (a (i+(n+1)) - b (i+(n+1)))| ≤
      (3/4) * weight n := by
    have hbound (i : ℕ) : ‖weight (i+(n+1)) * (a (i+(n+1)) - b (i+(n+1)))‖ ≤
        ((3/5) * weight n) * weight i := by
      rw [norm_mul, Real.norm_of_nonneg (by unfold weight; positivity)]
      have hd : ‖a (i+(n+1)) - b (i+(n+1))‖ ≤ 3 := by
        rcases ha (i+(n+1)) with e | e | e | e <;>
          rcases hb (i+(n+1)) with e' | e' | e' | e' <;> norm_num [e, e']
      refine (mul_le_mul_of_nonneg_left hd (by unfold weight; positivity)).trans_eq ?_
      simp only [weight, pow_add, pow_one]
      ring
    have hs := weight_sum.mul_left ((3/5) * weight n)
    have hs' := Summable.of_norm_bounded hs hbound
    calc
      _ ≤ ∑' i, ‖weight (i+(n+1)) * (a (i+(n+1)) - b (i+(n+1)))‖ :=
        norm_tsum_le_tsum_norm hs'.norm
      _ ≤ ∑' i, ((3/5) * weight n) * weight i := hs'.norm.tsum_le_tsum hbound hs
      _ = _ := by
        rw [tsum_mul_left]
        change (3/5 * weight n) * (∑' i : ℕ, ((1/5 : ℝ)^i)) = _
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
  have hw : 0 < weight n := by unfold weight; positivity
  have hmain : weight n ≤ |weight n * (a n - b n)| := by
    rw [abs_mul, abs_of_pos hw]
    simpa using mul_le_mul_of_nonneg_left hunit hw.le
  have hneg := eq_neg_of_add_eq_zero_left hsum
  rw [hneg, abs_neg] at hmain
  linarith

private lemma fatDust :
    ∃ (C : Set ℝ) (u : ℝ ≃o ℝ),
      IsCompact C ∧ C ⊆ Icc 0 1 ∧ 0 < volume C ∧
      (∀ x ∈ C, u x ∈ Icc 0 (5/4)) ∧
      Set.InjOn (fun p : ℝ × ℝ => u p.1 + 2 * u p.2) (C ×ˢ C) := by
  obtain ⟨seq, hseq⟩ := exists_surjective_nat ℚ
  let c (n : ℕ) : ℝ := (seq n : ℚ)
  let r (n : ℕ) : ℝ := (1/2)^n / 16
  let U := ⋃ n, Ioo (c n - r n) (c n + r n)
  let C := Icc (0 : ℝ) 1 \ U
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hC : IsCompact C := isCompact_Icc.diff hU
  have hc : DenseRange c := by
    unfold DenseRange
    rw [show range c = range (Rat.cast : ℚ → ℝ) from hseq.range_comp _]
    exact Rat.denseRange_cast
  have hvU : volume U ≤ ENNReal.ofReal (1/4 : ℝ) := by
    refine (measure_iUnion_le _).trans_eq ?_
    simp only [Real.volume_Ioo]
    have eq (n : ℕ) : c n + r n - (c n - r n) = (1/2 : ℝ)^n * (1/8) := by
      dsimp [r]
      ring
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_right _),
      tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hvC : 0 < volume C := by
    have hle : volume (Icc (0 : ℝ) 1) ≤ volume C + volume U := by
      apply le_trans (measure_mono (t := C ∪ U) ?_) (measure_union_le _ _)
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inr hu
      · exact Or.inl ⟨hx, hu⟩
    by_contra! hn
    have hz : volume C = 0 := le_antisymm hn bot_le
    rw [hz, zero_add, Real.volume_Icc] at hle
    have hbad := hle.trans hvU
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbad
    norm_num at hbad
  let d (x : ℝ) (n : ℕ) := ramp (c n) (r n) x
  -- On C every ramp is binary. The dense centers give strict monotonicity on ℝ.
  let f (x : ℝ) : ℝ := ∑' n, weight n * d x n
  have hd (x : ℝ) (n : ℕ) : d x n ∈ Icc (0 : ℝ) 1 := ramp_mem _ _ _
  have hn (x : ℝ) (n : ℕ) : ‖weight n * d x n‖ ≤ weight n := by
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold weight; positivity) (hd x n).1)]
    exact mul_le_of_le_one_right (by unfold weight; positivity) (hd x n).2
  have hs (x : ℝ) : Summable (fun n => weight n * d x n) := Summable.of_norm_bounded weight_sum (hn x)
  have hf : Continuous f := by
    apply continuous_tsum (u := weight) _ weight_sum (fun n x => hn x n)
    intro n
    dsimp [d, ramp]
    fun_prop
  have hfmem (x : ℝ) : f x ∈ Icc (0 : ℝ) (5/4) := by
    constructor
    · exact tsum_nonneg fun n => mul_nonneg (by unfold weight; positivity) (hd x n).1
    · calc
        f x ≤ ∑' n, weight n := (hs x).tsum_le_tsum
          (fun n => le_trans (le_abs_self _) (hn x n)) weight_sum
        _ = _ := by
          change (∑' i : ℕ, ((1/5 : ℝ)^i)) = _
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hfmono : StrictMono f := by
    intro x y hxy
    obtain ⟨n, hnmem⟩ := hc.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hxy)
    have hxn : x < c n := hnmem.1
    have hny : c n < y := hnmem.2
    apply (hs x).tsum_lt_tsum (i := n) _ _ (hs y)
    · exact fun i => mul_le_mul_of_nonneg_left (ramp_mono _ (hr i) hxy.le) (by unfold weight; positivity)
    · exact mul_lt_mul_of_pos_left (ramp_lt _ (hr n) hxn hny) (by unfold weight; positivity)
  let v (x : ℝ) := min x 0 + max (x-1) 0
  let F (x : ℝ) := f x + v x
  have hF : Continuous F := by dsimp [F, v]; fun_prop
  have hFmono : StrictMono F := hfmono.add_monotone (by
    intro a b hab
    dsimp [v]
    gcongr)
  have hFsurj : Function.Surjective F := by
    intro y
    let a : ℝ := min 0 (y-2)
    let b : ℝ := max 1 (y+1)
    have ha : a ≤ 0 := min_le_left _ _
    have hb : 1 ≤ b := le_max_left _ _
    have ha' : a ≤ y-2 := min_le_right _ _
    have hb' : y+1 ≤ b := le_max_right _ _
    have hm : y ∈ Icc (F a) (F b) := by
      constructor
      · have e : v a = a := by
          dsimp [v]
          rw [min_eq_left ha, max_eq_right (by linarith)]
          ring
        dsimp [F]
        linarith [(hfmem a).2]
      · have e : v b = b-1 := by
          dsimp [v]
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        dsimp [F]
        linarith [(hfmem b).1]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show a ≤ b by linarith) hF.continuousOn hm
    exact ⟨x, hx⟩
  let u := StrictMono.orderIsoOfSurjective F hFmono hFsurj
  have hu (x : ℝ) (hx : x ∈ C) : u x = f x := by
    have h₀ := hx.1.1
    have h₁ := hx.1.2
    change f x + (min x 0 + max (x-1) 0) = f x
    simp [min_eq_right h₀, max_eq_right (by linarith : x - 1 ≤ 0)]
  have hdigit (x : ℝ) (hx : x ∈ C) (n : ℕ) : d x n = 0 ∨ d x n = 1 := by
    apply ramp_digit _ (hr n)
    exact fun h => hx.2 (mem_iUnion.mpr ⟨n,h⟩)
  refine ⟨C, u, hC, diff_subset, hvC, fun x hx => by rw [hu x hx]; exact hfmem x, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,w⟩ ⟨hz,hw⟩ he
  change u x + 2 * u y = u z + 2 * u w at he
  simp only [hu _ hx, hu _ hy, hu _ hz, hu _ hw] at he
  have combine (a b : ℝ) : (∑' n, weight n * (d a n + 2 * d b n)) = f a + 2 * f b := by
    have eq (n : ℕ) : weight n * (d a n + 2 * d b n) =
        weight n * d a n + 2 * (weight n * d b n) := by ring
    simp_rw [eq]
    rw [(hs a).tsum_add ((hs b).mul_left 2), tsum_mul_left]
  have digits (a b : ℝ) (ha : a ∈ C) (hb : b ∈ C) (n : ℕ) :
      d a n + 2 * d b n = 0 ∨ d a n + 2 * d b n = 1 ∨
        d a n + 2 * d b n = 2 ∨ d a n + 2 * d b n = 3 := by
    rcases hdigit _ ha n with e | e <;> rcases hdigit _ hb n with e' | e' <;>
      norm_num [e, e']
  have hcode := digit_encoding (digits _ _ hx hy) (digits _ _ hz hw)
    (by rw [combine, combine]; exact he)
  have hxy (n : ℕ) : d x n = d z n ∧ d y n = d w n := by
    have eq := congrFun hcode n
    rcases hdigit _ hx n with e | e <;> rcases hdigit _ hy n with e' | e' <;>
      rcases hdigit _ hz n with e'' | e'' <;> rcases hdigit _ hw n with e''' | e''' <;>
      (norm_num [e, e', e'', e'''] at eq <;> norm_num [e, e', e'', e'''])
  exact Prod.ext (hfmono.injective (by unfold f; congr 1; funext n; rw [(hxy n).1]))
    (hfmono.injective (by unfold f; congr 1; funext n; rw [(hxy n).2]))


-- Lifting a contraction would give a continuous section of the quotient ℝ → Circle.
private lemma noCircleContraction (H : C(unitInterval × Circle, Circle)) (b : Circle)
    (h0 : ∀ z, H (0,z) = b) (h1 : ∀ z, H (1,z) = z) : False := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  letI : Fact (0 < T) := ⟨hT⟩
  let e := AddCircle.homeomorphCircle hT.ne'
  let q : ℝ → AddCircle T := fun x => x
  let F : C(unitInterval × Circle, AddCircle T) := ⟨e.symm ∘ H,
    e.symm.continuous.comp H.continuous⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e.symm b)
  have hf (z : Circle) : F (0,z) = q a := by
    change e.symm (H (0,z)) = _
    rw [h0]
    exact ha.symm
  let cov : IsCoveringMap q := AddCircle.isCoveringMap_coe T
  let L := cov.liftHomotopy F (ContinuousMap.const Circle a) hf
  let s (z : AddCircle T) : ℝ := L (1,e z)
  have hs : Continuous s := L.continuous.comp (continuous_const.prodMk e.continuous)
  have hsec (z : AddCircle T) : q (s z) = z := by
    have hh := congrFun (cov.liftHomotopy_lifts F (ContinuousMap.const Circle a) hf) (1,e z)
    change q (s z) = e.symm (H (1,e z)) at hh
    rw [h1, e.symm_apply_apply] at hh
    exact hh
  let g (x : ℝ) := x - s (q x)
  have hg : Continuous g := continuous_id.sub (hs.comp cov.continuous)
  have hqg (x : ℝ) : q (g x) = 0 := by
    change ((x - s (q x) : ℝ) : AddCircle T) = 0
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (hsec (q x)).symm
  have hq0 : q 0 = 0 := AddCircle.coe_zero T
  have hqT : q T = 0 := (AddCircle.coe_eq_zero_iff T).mpr ⟨1, one_zsmul _⟩
  have hgT : g T = T + g 0 := by dsimp [g]; rw [hqT, hq0]; ring
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hT.le hg.continuousOn
    (show g 0 + T/2 ∈ Icc (g 0) (g T) by rw [hgT]; constructor <;> linarith)
  have hp : ((T/2 : ℝ) : AddCircle T) = 0 := by
    have eq : T/2 = g x - g 0 := by linarith
    rw [eq, AddCircle.coe_sub]
    change q (g x) - q (g 0) = 0
    rw [hqg, hqg, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff T).mp hp
  rw [zsmul_eq_mul] at hm
  have hm₀ : (0 : ℝ) < m := by nlinarith
  have hm₁ : (m : ℝ) < 1 := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hT.le
    linarith
  exact (show ¬ (0 < m ∧ m < 1) by omega) ⟨by exact_mod_cast hm₀, by exact_mod_cast hm₁⟩

-- A puncture on the bottom edge allows a contraction toward the top edge.
private lemma interior_not_bottom {S : Set (ℝ × ℝ)}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    (e : S ≃ₜ Icc a b ×ˢ Icc c d) (p : S) (hp : (p : ℝ × ℝ) ∈ interior S) :
    (e p).val.2 ≠ c := by
  intro he
  let T : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  let w : T := ⟨(a,d), ⟨⟨le_rfl,hab⟩,⟨hcd.le,le_rfl⟩⟩⟩
  have hconv : Convex ℝ T := (convex_Icc _ _).prod (convex_Icc _ _)
  let P := ℝ × ℝ
  let L : ℂ ≃L[ℝ] P := Complex.equivRealProdCLM
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p : P) hp
  let δ : ℝ := ε / (‖L.toContinuousLinearMap‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let j (z : Circle) : S := ⟨p.val + δ • L (z : ℂ), interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have hh := L.toContinuousLinearMap.le_opNorm (z : ℂ)
    change ‖L (z : ℂ)‖ ≤ _ at hh
    rw [Circle.norm_coe, mul_one] at hh
    refine (mul_le_mul_of_nonneg_left hh hδ.le).trans_lt ?_
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith) )⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    fun_prop
  have hjp (z : Circle) : j z ≠ p := by
    intro h
    have h' := congrArg Subtype.val h
    change p.val + δ • L (z : ℂ) = p.val at h'
    have hz : δ • L (z : ℂ) = 0 := by
      exact add_left_cancel (h'.trans (add_zero _).symm)
    exact Circle.coe_ne_zero z (L.injective (by simpa [hδ.ne'] using hz))
  let k (q : unitInterval × Circle) : T :=
    ⟨(1 - (q.1 : ℝ)) • w.val + (q.1 : ℝ) • (e (j q.2)).val,
      hconv w.property (e (j q.2)).property (sub_nonneg.mpr q.1.property.2)
        q.1.property.1 (sub_add_cancel _ _)⟩
  have hk : Continuous k := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const |>.add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (e.continuous.comp (hj.comp continuous_snd))))
  have hkp (q : unitInterval × Circle) : k q ≠ e p := by
    intro h
    by_cases ht : q.1 = 1
    · have hh : k q = e (j q.2) := by apply Subtype.ext; simp [k, ht]
      exact hjp q.2 (e.injective (hh.symm.trans h))
    · have ht' : (q.1 : ℝ) < 1 := lt_of_le_of_ne q.1.property.2 (fun eq => ht (Subtype.ext eq))
      have hb := (e (j q.2)).property.2.1
      have hh := congrArg (fun x : T => x.val.2) h
      change (1 - (q.1 : ℝ)) * d + (q.1 : ℝ) * (e (j q.2)).val.2 = _ at hh
      rw [he] at hh
      have hm := mul_le_mul_of_nonneg_left hb q.1.property.1
      have hpos := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hcd)
      nlinarith
  let V (q : unitInterval × Circle) : ℂ := L.symm ((e.symm (k q)).val - p.val)
  have hV : Continuous V := L.symm.continuous.comp
    ((continuous_subtype_val.comp (e.symm.continuous.comp hk)).sub continuous_const)
  have hz (q : unitInterval × Circle) : V q ≠ 0 := by
    intro h
    have hh : (e.symm (k q)).val - p.val = 0 := L.symm.injective (h.trans (map_zero _).symm)
    apply hkp q
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Subtype.ext (sub_eq_zero.mp hh)
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun q => ⟨V q / (‖V q‖ : ℂ), by
      have hn : ‖V q / (‖V q‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr (hz q))
      simpa [Submonoid.unitSphere, mem_sphere, dist_zero_right] using hn⟩, by
      apply Continuous.subtype_mk
      exact hV.div (Complex.continuous_ofReal.comp hV.norm)
        (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz q)))⟩
  apply noCircleContraction H (H (0,1))
  · intro z
    have eq : k (0,z) = w := by apply Subtype.ext; simp [k]
    have eq' : k (0,1) = w := by apply Subtype.ext; simp [k]
    apply Subtype.ext
    change V (0,z) / _ = V (0,1) / _
    simp [V, eq, eq']
  · intro z
    have eq : k (1,z) = e (j z) := by apply Subtype.ext; simp [k]
    have hv : V (1,z) = δ • (z : ℂ) := by
      simp [V, eq, j]
    apply Subtype.ext
    change V (1,z) / (‖V (1,z)‖ : ℂ) = (z : ℂ)
    rw [hv, norm_smul, Real.norm_of_nonneg hδ.le, Circle.norm_coe, mul_one,
      Complex.real_smul, mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hδ.ne')]


private abbrev Plane := ℝ × ℝ

private def rect (a b c d : ℝ) : Set Plane := Icc a b ×ˢ Icc c d

private def template := rect (-1) 5 2 3

private lemma rect_volume (a b c d : ℝ) :
    volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private lemma rect_null (a b c d : ℝ) :
    volume (rect a b c d \ interior (rect a b c d)) = 0 := by
  let A : Set Plane := ({a} ×ˢ Icc c d) ∪ ({b} ×ˢ Icc c d)
  let B : Set Plane := (Icc a b ×ˢ {c}) ∪ (Icc a b ×ˢ {d})
  have hz (x : ℝ) : volume ({x} ×ˢ Icc c d : Set Plane) = 0 := by
    change (volume.prod volume) _ = 0
    simp [Measure.prod_prod]
  have hz' (x : ℝ) : volume (Icc a b ×ˢ {x} : Set Plane) = 0 := by
    change (volume.prod volume) _ = 0
    simp [Measure.prod_prod]
  apply measure_mono_null (t := A ∪ B) _ (measure_union_null
    (measure_union_null (hz _) (hz _)) (measure_union_null (hz' _) (hz' _)))
  rintro ⟨x,y⟩ ⟨⟨⟨hax,hxb⟩,⟨hcy,hyd⟩⟩,hn⟩
  have hni : ¬ (a < x ∧ x < b) ∨ ¬ (c < y ∧ y < d) := by
    apply not_and_or.mp
    rw [rect, interior_prod_eq, interior_Icc, interior_Icc] at hn
    exact hn
  rcases hni with h | h
  · left
    rcases not_and_or.mp h with h | h
    · exact Or.inl ⟨le_antisymm (le_of_not_gt h) hax, hcy, hyd⟩
    · exact Or.inr ⟨le_antisymm hxb (le_of_not_gt h), hcy, hyd⟩
  · right
    rcases not_and_or.mp h with h | h
    · exact Or.inl ⟨⟨hax,hxb⟩, le_antisymm (le_of_not_gt h) hcy⟩
    · exact Or.inr ⟨⟨hax,hxb⟩, le_antisymm hyd (le_of_not_gt h)⟩

private lemma graphOnDust (C : Set ℝ) (u : ℝ ≃o ℝ) (hC : IsCompact C)
    (hu : ∀ x ∈ C, u x ∈ Icc 0 (5/4))
    (hinj : InjOn (fun p : Plane => u p.1 + 2 * u p.2) (C ×ˢ C)) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ a, h a ∈ Icc 0 (5/4)) ∧
      ∀ p : Plane, p ∈ C ×ˢ C → h (u p.1 + 2 * u p.2) = u p.2 := by
  letI : CompactSpace ↑(C ×ˢ C) := isCompact_iff_compactSpace.mp (hC.prod hC)
  let e (p : ↑(C ×ˢ C)) := u p.val.1 + 2 * u p.val.2
  have huc : Continuous u := u.toHomeomorph.continuous
  have he : Continuous e := (huc.comp continuous_subtype_val.fst).add
    (continuous_const.mul (huc.comp continuous_subtype_val.snd))
  have hei : Function.Injective e := fun x y hh => Subtype.ext (hinj x.property y.property hh)
  let f : C(↑(C ×ˢ C), ℝ) := ⟨fun p => u p.val.2, huc.comp continuous_subtype_val.snd⟩
  obtain ⟨g, hg⟩ := f.exists_extension' (he.isClosedEmbedding hei)
  refine ⟨fun x => max 0 (min (5/4) (g x)), by fun_prop, ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro p hp
    have eq := congrFun hg ⟨p,hp⟩
    change g (u p.1 + 2 * u p.2) = u p.2 at eq
    change max 0 (min (5/4) (g (u p.1 + 2 * u p.2))) = u p.2
    rw [eq, min_eq_right (hu _ hp.2).2, max_eq_right (hu _ hp.2).1]

private def level (t : unitInterval) : ℝ := 2 - 3 * (t : ℝ)

private def low (h : ℝ → ℝ) (t : unitInterval) (x : ℝ) : ℝ := max (h x) (level t)

private def clipped (h : ℝ → ℝ) (t : unitInterval) : Set Plane :=
  {p | p.1 ∈ Icc (-1) 5 ∧ p.2 ∈ Icc (low h t p.1) 3}

private def parametrization (h : ℝ → ℝ) (q : template × unitInterval) : Plane :=
  (q.1.val.1, low h q.2 q.1.val.1 + (3-low h q.2 q.1.val.1) * (q.1.val.2-2))

private lemma low_bounds {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (5/4))
    (t : unitInterval) (x : ℝ) : low h t x ∈ Icc 0 2 := by
  refine ⟨(hh x).1.trans (le_max_left _ _), max_le ((hh x).2.trans (by norm_num)) ?_⟩
  unfold level
  linarith [t.property.1]

private lemma param_cont {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (parametrization h) := by
  unfold parametrization low level
  fun_prop

private lemma param_zero {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (5/4)) (p : template) :
    parametrization h (p,0) = p.val := by
  have hl : low h 0 p.val.1 = 2 := by
    change max (h p.val.1) (2 - 3 * 0) = 2
    rw [mul_zero, sub_zero]
    exact max_eq_right ((hh _).2.trans (by norm_num))
  apply Prod.ext
  · rfl
  · simp only [parametrization, hl]
    ring

private lemma param_range {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (5/4)) (t : unitInterval) :
    range (fun p : template => parametrization h (p,t)) = clipped h t := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p, hp⟩
    rcases p with ⟨⟨a,b⟩,⟨ha,hb⟩⟩
    simp only [parametrization, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    have hl := (low_bounds hh t a).2
    refine ⟨ha, ?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hb.1))
    · have hm := mul_le_mul_of_nonneg_left (show b - 2 ≤ 1 by linarith [hb.2])
        (show 0 ≤ 3 - low h t a by linarith)
      linarith
  · rintro ⟨hx,hy⟩
    have hl : 0 < 3 - low h t x := by linarith [(low_bounds hh t x).2]
    let b := 2 + (y - low h t x) / (3-low h t x)
    have hb : b ∈ Icc (2 : ℝ) 3 := by
      constructor
      · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hy.1) hl.le)
      · have := (div_le_iff₀ hl).2 (show y - low h t x ≤ 1 * (3-low h t x) by linarith [hy.2])
        dsimp [b]
        linarith
    refine ⟨⟨(x,b),hx,hb⟩, Prod.ext rfl ?_⟩
    change low h t x + (3-low h t x) * (b-2) = y
    dsimp [b]
    field_simp [hl.ne']
    ring

private lemma param_inj {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (5/4)) (t : unitInterval) :
    Function.Injective (fun p : template => parametrization h (p,t)) := by
  rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ eq
  have he := congrArg Prod.fst eq
  change a = c at he
  subst c
  apply Subtype.ext
  change (a,b) = (a,d)
  refine Prod.ext rfl ?_
  have hp := congrArg Prod.snd eq
  change low h t a + (3-low h t a) * (b-2) = low h t a + (3-low h t a) * (d-2) at hp
  have hl : 0 < 3 - low h t a := by linarith [(low_bounds hh t a).2]
  linarith [(mul_left_cancel₀ hl.ne' (add_left_cancel hp) : b - 2 = d - 2)]

private def warp (u : ℝ ≃o ℝ) : Plane ≃ₜ Plane where
  toFun p := (u.symm (p.1 - 2 * min p.2 2), u.symm p.2)
  invFun p := (u p.1 + 2 * min (u p.2) 2, u p.2)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv p := by
    apply Prod.ext <;> simp
  continuous_toFun := by
    have hc : Continuous u.symm := u.symm.toHomeomorph.continuous
    fun_prop
  continuous_invFun := by
    have hc : Continuous u := u.toHomeomorph.continuous
    fun_prop

private def shape (u : ℝ ≃o ℝ) (h : ℝ → ℝ) (t : unitInterval) : Set Plane :=
  warp u '' clipped h t

private lemma shape_compact {u : ℝ ≃o ℝ} {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ x, h x ∈ Icc 0 (5/4)) (t : unitInterval) : IsCompact (shape u h t) := by
  have ht : IsCompact template := isCompact_Icc.prod isCompact_Icc
  letI : CompactSpace template := isCompact_iff_compactSpace.mp ht
  rw [shape, ← param_range hh t, ← range_comp]
  apply isCompact_range
  exact (warp u).continuous.comp ((param_cont hc).comp (continuous_id.prodMk continuous_const))

private lemma initial_rect {u : ℝ ≃o ℝ} {h : ℝ → ℝ} (hh : ∀ x, h x ∈ Icc 0 (5/4)) :
    shape u h 0 = rect (u.symm (-5)) (u.symm 1) (u.symm 2) (u.symm 3) := by
  have hc : clipped h 0 = template := by
    rw [← param_range hh 0]
    simp only [param_zero hh, Subtype.range_coe]
  rw [shape, hc, (warp u).image_eq_preimage_symm]
  have left_iff (a b : ℝ) : u.symm a ≤ b ↔ a ≤ u b := by
    constructor
    · intro h
      simpa only [u.apply_symm_apply] using u.monotone h
    · intro h
      simpa only [u.symm_apply_apply] using u.symm.monotone h
  have right_iff (a b : ℝ) : a ≤ u.symm b ↔ u a ≤ b := by
    constructor
    · intro h
      simpa only [u.apply_symm_apply] using u.monotone h
    · intro h
      simpa only [u.symm_apply_apply] using u.symm.monotone h
  ext p
  change ((u p.1 + 2*min (u p.2) 2, u p.2) ∈ template) ↔ _
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    rw [min_eq_right hy] at hx hx'
    exact ⟨⟨(left_iff _ _).mpr (by linarith), (right_iff _ _).mpr (by linarith)⟩,
      ⟨(left_iff _ _).mpr hy, (right_iff _ _).mpr hy'⟩⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    have hy₀ := (left_iff _ _).mp hy
    have hy₁ := (right_iff _ _).mp hy'
    have hx₀ := (left_iff _ _).mp hx
    have hx₁ := (right_iff _ _).mp hx'
    refine ⟨⟨?_,?_⟩,hy₀,hy₁⟩
    all_goals simp only [min_eq_right hy₀]; linarith

private lemma shape_mono {u : ℝ ≃o ℝ} {h : ℝ → ℝ} :
    Monotone (shape u h) := by
  intro s t hst
  apply image_mono
  rintro p ⟨hp,hq⟩
  exact ⟨hp, (max_le_max_left _ (by
    unfold level
    have hs : (s : ℝ) ≤ (t : ℝ) := hst
    linarith)).trans hq.1, hq.2⟩

private lemma shape_xbound {u : ℝ ≃o ℝ} {h : ℝ → ℝ}
    (hh : ∀ x, h x ∈ Icc 0 (5/4)) {t : unitInterval} {p : Plane} (hp : p ∈ shape u h t) :
    p.1 ∈ Icc (u.symm (-5)) (u.symm 5) := by
  rcases hp with ⟨q,⟨hq,hq'⟩,rfl⟩
  change u.symm (q.1 - 2 * min q.2 2) ∈ _
  have hm₀ : 0 ≤ min q.2 2 :=
    le_min ((low_bounds hh t q.1).1.trans hq'.1) (by norm_num)
  have hm₁ : min q.2 2 ≤ 2 := min_le_right _ _
  exact ⟨u.symm.monotone (by linarith [hq.1]), u.symm.monotone (by linarith [hq.2])⟩

-- The difference of two nested slices is contained in a horizontal strip.
private lemma shape_volume_cont {u : ℝ ≃o ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ x, h x ∈ Icc 0 (5/4)) :
    Continuous (fun t => (volume (shape u h t)).toReal) := by
  let v (t : unitInterval) := u.symm (level t)
  let m (t : unitInterval) := (volume (shape u h t)).toReal
  let w := u.symm 5 - u.symm (-5)
  have hw : 0 ≤ w := sub_nonneg.mpr (u.symm.monotone (by norm_num))
  have hv : Continuous v := by
    unfold v level
    exact u.symm.toHomeomorph.continuous.comp (by fun_prop)
  have hvanti : Antitone v := by
    intro s t hst
    apply u.symm.monotone
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    dsimp [level]
    linarith
  have hf (t : unitInterval) : volume (shape u h t) ≠ ⊤ :=
    (shape_compact hc hh t).measure_lt_top.ne
  have dist_bound {s t : unitInterval} (hst : s ≤ t) : dist (m s) (m t) ≤ w * dist (v s) (v t) := by
    let strip := rect (u.symm (-5)) (u.symm 5) (v t) (v s)
    have hsub : shape u h t ⊆ shape u h s ∪ strip := by
      rintro p ⟨q,⟨hq,hq'⟩,rfl⟩
      have hq₀ := (le_max_right _ _).trans hq'.1
      have hqh := (le_max_left _ _).trans hq'.1
      by_cases hqs : level s ≤ q.2
      · exact Or.inl ⟨q, ⟨hq, max_le hqh hqs, hq'.2⟩, rfl⟩
      · refine Or.inr ⟨shape_xbound hh ⟨q, ⟨hq,hq'⟩, rfl⟩, ?_⟩
        exact ⟨u.symm.monotone hq₀, u.symm.monotone (le_of_not_ge hqs)⟩
    have hstrip : volume strip = ENNReal.ofReal w * ENNReal.ofReal (v s - v t) := rect_volume ..
    have hlt : volume (shape u h s) + volume strip ≠ ⊤ := by simp [hf s, hstrip, ENNReal.mul_ne_top]
    have hle := ENNReal.toReal_mono hlt ((measure_mono hsub).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add (hf s) (by simp [hstrip, ENNReal.mul_ne_top]), hstrip, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (sub_nonneg.mpr (hvanti hst))] at hle
    have hmono : m s ≤ m t := ENNReal.toReal_mono (hf t) (measure_mono (shape_mono hst))
    change m t ≤ m s + w * (v s - v t) at hle
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmono),
      abs_of_nonneg (sub_nonneg.mpr (hvanti hst))]
    linarith
  have hd (s t : unitInterval) : dist (m s) (m t) ≤ dist (w * v s) (w * v t) := by
    have eq : dist (w * v s) (w * v t) = w * dist (v s) (v t) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hw]
    rw [eq]
    rcases le_total s t with hst | hts
    · exact dist_bound hst
    · rw [dist_comm (m s), dist_comm (v s)]
      exact dist_bound hts
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp (continuous_const.mul hv) t ε hε
  exact ⟨δ,hδ,fun s hs => (hd s t).trans_lt (h s hs)⟩

private lemma dust_endpoint {u : ℝ ≃o ℝ} {h : ℝ → ℝ} {C : Set ℝ}
    (hu : ∀ x ∈ C, u x ∈ Icc 0 (5/4))
    (hg : ∀ p : Plane, p ∈ C ×ˢ C → h (u p.1 + 2 * u p.2) = u p.2)
    (p : Plane) (hp : p ∈ C ×ˢ C) :
    ∃ z : template, z.val.2 = 2 ∧ warp u (parametrization h (z,1)) = p := by
  let x := u p.1 + 2 * u p.2
  have hx : x ∈ Icc (-1 : ℝ) 5 := by
    have h₁ := hu _ hp.1
    have h₂ := hu _ hp.2
    exact ⟨by dsimp [x]; linarith [h₁.1,h₂.1], by dsimp [x]; linarith [h₁.2,h₂.2]⟩
  have hm : low h 1 x = u p.2 := by
    change max (h (u p.1 + 2 * u p.2)) (2 - 3 * 1) = u p.2
    rw [hg p hp]
    exact max_eq_left (by linarith [(hu _ hp.2).1])
  refine ⟨⟨(x,2),hx,by norm_num⟩,rfl,?_⟩
  have hh : min (u p.2) 2 = u p.2 := min_eq_left ((hu _ hp.2).2.trans (by norm_num))
  change (u.symm (x - 2 * min (low h 1 x + (3-low h 1 x)*(2-2)) 2),
    u.symm (low h 1 x + (3-low h 1 x)*(2-2))) = p
  simp only [sub_self, mul_zero, add_zero, hm, hh]
  apply Prod.ext
  · change u.symm (u p.1 + 2 * u p.2 - 2 * u p.2) = p.1
    rw [add_sub_cancel_right, OrderIso.symm_apply_apply]
  · exact u.symm_apply_apply _


private abbrev E := EuclideanSpace ℝ (Fin 2)

private def planeEquiv : Plane ≃ₜ E :=
  (Homeomorph.finTwoArrow (X := ℝ)).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toHomeomorph

private lemma planeEquiv_preserves : MeasurePreserving planeEquiv := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((measurePreserving_finTwoArrow (volume : Measure ℝ)).symm MeasurableEquiv.finTwoArrow)

private lemma plane_volume (s : Set Plane) : volume (planeEquiv '' s) = volume s := by
  rw [← planeEquiv_preserves.map_eq, planeEquiv.measurableEmbedding.map_apply,
    planeEquiv.injective.preimage_image]

private lemma plane_convex {s : Set Plane} (hs : Convex ℝ s) : Convex ℝ (planeEquiv '' s) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hs hx hy ha hb hab, ?_⟩
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private def dilation (r : ℝ) (hr : r ≠ 0) : E ≃ₜ E :=
  Homeomorph.smulOfNeZero r hr

private lemma dilation_volume (r : ℝ) (hr : 0 < r) (s : Set E) :
    volume (dilation r hr.ne' '' s) = ENNReal.ofReal (r^2) * volume s := by
  change volume (r • s) = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin]

private def shapeHomeo (u : ℝ ≃o ℝ) (h : ℝ → ℝ) (hc : Continuous h)
    (hh : ∀ x, h x ∈ Icc 0 (5/4)) (t : unitInterval) : template ≃ₜ shape u h t := by
  have ht : IsCompact template := isCompact_Icc.prod isCompact_Icc
  letI : CompactSpace template := isCompact_iff_compactSpace.mp ht
  have he := ((param_cont hc).comp (continuous_id.prodMk (continuous_const (y := t)))).isClosedEmbedding
    (param_inj hh t)
  exact (he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (param_range hh t))).trans
    ((warp u).image _)

end OMA.Mo412026

open OMA.Mo412026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412026.main) := by
  intro H
  obtain ⟨C,u,hC,_,hvol,hu,hinj⟩ := fatDust
  obtain ⟨h,hc,hh,hgraph⟩ := graphOnDust C u hC hu hinj
  let X := shape u h
  let B : Set E := planeEquiv '' X 0
  have hBc : IsCompact B := (shape_compact hc hh 0).image planeEquiv.continuous
  let a := u.symm (-5)
  let b := u.symm 1
  let c := u.symm 2
  let d := u.symm 3
  have hab : a < b := u.symm.strictMono (by norm_num)
  have hcd : c < d := u.symm.strictMono (by norm_num)
  have hrect : X 0 = rect a b c d := initial_rect hh
  have hconv : Convex ℝ B := plane_convex (by
    rw [hrect]
    exact (convex_Icc _ _).prod (convex_Icc _ _))
  have hXi : (interior (X 0)).Nonempty := by
    rw [hrect, rect, interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd)
  have hBi : (interior B).Nonempty := by
    change (interior (planeEquiv '' X 0)).Nonempty
    rw [← planeEquiv.image_interior]
    exact hXi.image _
  obtain ⟨ballMap,_,hball,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hBi hBc.isBounded
  rw [hBc.isClosed.closure_eq] at hball
  have hBball : Nonempty (B ≃ₜ closedBall (0 : E) 1) :=
    ⟨(ballMap.image B).trans (Homeomorph.setCongr hball)⟩
  let m (t : unitInterval) := (volume (X t)).toReal
  have hm : Continuous m := shape_volume_cont hc hh
  have hfin (t : unitInterval) : volume (X t) ≠ ⊤ := (shape_compact hc hh t).measure_lt_top.ne
  have hmpos (t : unitInterval) : 0 < m t := by
    apply ENNReal.toReal_pos _ (hfin t)
    have hv₀ : 0 < volume (X 0) := by
      rw [hrect, rect_volume]
      exact pos_iff_ne_zero.mpr (mul_ne_zero
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne')
    exact (hv₀.trans_le (measure_mono (shape_mono (show (0 : unitInterval) ≤ t from t.property.1)))).ne'
  let k (t : unitInterval) := Real.sqrt (m 0 / m t)
  have hk : Continuous k := Real.continuous_sqrt.comp
    (continuous_const.div hm fun t => (hmpos t).ne')
  have hkpos (t : unitInterval) : 0 < k t := Real.sqrt_pos.2 (div_pos (hmpos 0) (hmpos t))
  have hk0 : k 0 = 1 := by simp [k, (hmpos 0).ne']
  let Y (t : unitInterval) : Set E := dilation (k t) (hkpos t).ne' '' (planeEquiv '' X t)
  let T (t : unitInterval) : template ≃ₜ Y t :=
    ((shapeHomeo u h hc hh t).trans (planeEquiv.image _)).trans ((dilation (k t) (hkpos t).ne').image _)
  let base : template ≃ₜ B := (shapeHomeo u h hc hh 0).trans (planeEquiv.image _)
  let Γ (q : B × unitInterval) : E :=
    k q.2 • planeEquiv (warp u (parametrization h (base.symm q.1,q.2)))
  have hΓ : Continuous Γ := hk.comp continuous_snd |>.smul (planeEquiv.continuous.comp
    ((warp u).continuous.comp ((param_cont hc).comp
      ((base.symm.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hT (t : unitInterval) (z : template) :
      (T t z).val = k t • planeEquiv (warp u (parametrization h (z,t))) := rfl
  have hΓ0 (x : B) : Γ (x,0) = x := by
    change k 0 • (base (base.symm x)).val = _
    rw [hk0, base.apply_symm_apply, one_smul]
  have hΓeq (t : unitInterval) : (fun x : B => Γ (x,t)) = Subtype.val ∘ T t ∘ base.symm := rfl
  have hΓemb (t : unitInterval) : IsEmbedding (fun x : B => Γ (x,t)) := by
    rw [hΓeq]
    exact IsEmbedding.subtypeVal.comp ((T t).isEmbedding.comp base.symm.isEmbedding)
  have hΓrange (t : unitInterval) : range (fun x : B => Γ (x,t)) = Y t := by
    rw [hΓeq]
    change range ((Subtype.val ∘ T t) ∘ base.symm) = Y t
    rw [base.symm.surjective.range_comp, (T t).surjective.range_comp, Subtype.range_coe]
  have hΓvol (t : unitInterval) : volume (range fun x : B => Γ (x,t)) = volume B := by
    rw [hΓrange]
    change volume (dilation (k t) (hkpos t).ne' '' (planeEquiv '' X t)) = _
    rw [dilation_volume _ (hkpos t), plane_volume]
    change ENNReal.ofReal (Real.sqrt (m 0 / m t) ^ 2) * volume (X t) = volume (planeEquiv '' X 0)
    rw [Real.sq_sqrt (div_nonneg (hmpos 0).le (hmpos t).le)]
    rw [plane_volume, ← ENNReal.ofReal_toReal (hfin t), ← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (m 0 / m t * m t) = volume (X 0)
    rw [div_mul_cancel₀ _ (hmpos t).ne', ENNReal.ofReal_toReal (hfin 0)]
  obtain ⟨Φ,_,_,hΦemb,hΦrange,hpres⟩ := H 2 B hBball Γ hΓ hΓ0 hΓemb hΓvol
  let Z := B \ interior B
  have hZmeas : MeasurableSet Z := hBc.isClosed.measurableSet.diff isOpen_interior.measurableSet
  have hZvol : volume Z = 0 := by
    change volume ((planeEquiv '' X 0) \ interior (planeEquiv '' X 0)) = 0
    rw [← planeEquiv.image_interior, ← Set.image_diff planeEquiv.injective, plane_volume, hrect, rect_null]
  have hΦnull := hpres 1 Z diff_subset hZmeas
  rw [hZvol] at hΦnull
  have hΦrange' : range (fun x : B => Φ (x,1)) = Y 1 := (hΦrange 1).trans (hΓrange 1)
  let eΦ : B ≃ₜ Y 1 := (hΦemb 1).toHomeomorph.trans (Homeomorph.setCongr hΦrange')
  let F : X 0 ≃ₜ template := ((planeEquiv.image _).trans eΦ).trans (T 1).symm
  let Dust := dilation (k 1) (hkpos 1).ne' '' (planeEquiv '' (C ×ˢ C))
  have hDust : 0 < volume Dust := by
    change 0 < volume (dilation (k 1) (hkpos 1).ne' '' (planeEquiv '' (C ×ˢ C)))
    rw [dilation_volume _ (hkpos 1), plane_volume]
    change 0 < ENNReal.ofReal (k 1 ^ 2) * (volume.prod volume) (C ×ˢ C)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos (hkpos 1) 2)).ne'
      (mul_ne_zero hvol.ne' hvol.ne'))
  have hcontain : Dust ⊆ (fun x : B => Φ (x,1)) '' {x : B | (x : E) ∈ Z} := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨z,hz,hzp⟩ := dust_endpoint hu hgraph p hp
    let x : B := eΦ.symm (T 1 z)
    let y : X 0 := (planeEquiv.image (X 0)).symm x
    have hxy : planeEquiv y.val = x.val := by
      exact congrArg Subtype.val ((planeEquiv.image (X 0)).apply_symm_apply x)
    have hF : F y = z := by
      change (T 1).symm (eΦ ((planeEquiv.image (X 0)) y)) = z
      simp [x,y]
    have hy : y.val ∉ interior (X 0) := by
      intro hy
      exact interior_not_bottom (by norm_num : (-1 : ℝ) ≤ 5)
        (by norm_num : (2 : ℝ) < 3) F y hy ((congrArg (fun q : template => q.val.2) hF).trans hz)
    refine ⟨x,⟨x.property,?_⟩,?_⟩
    · rw [← hxy]
      change planeEquiv y.val ∉ interior (planeEquiv '' X 0)
      rw [← planeEquiv.image_interior]
      exact fun ⟨w,hw,heq⟩ => hy (planeEquiv.injective heq ▸ hw)
    · change (eΦ x).val = k 1 • planeEquiv p
      rw [show eΦ x = T 1 z from eΦ.apply_symm_apply _, hT, hzp]
  exact hDust.ne' (measure_mono_null hcontain hΦnull)
