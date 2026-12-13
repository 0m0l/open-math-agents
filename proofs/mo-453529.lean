import OMAStatements.S_mo_453529

namespace OMA.X_mo_453529

noncomputable section

open OMA.S_mo_453529 Filter Topology
open scoped BigOperators NNReal ENNReal

abbrev Index := ℕ × ℕ × ℕ

abbrev Sequences := lp (fun _ : Index => ℝ) 1

def nextCoord (i : Index) : Index :=
  (i.1 + 1, i.2.1, i.2.2)

def mass (i : Index) : ℕ := i.1 + i.2.1 + i.2.2

noncomputable def dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

noncomputable def weight (p : ℕ) (i : Index) : ℝ := (2 : ℝ) ^ (p * mass i)

theorem dyadic_nonneg (n : ℕ) : 0 ≤ dyadic n := by
  unfold dyadic
  positivity

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

theorem dyadic_le_one (n : ℕ) : dyadic n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem weight_pos (p : ℕ) (i : Index) : 0 < weight p i := by
  unfold weight
  positivity

theorem summable_dyadic : Summable dyadic := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem summable_mass : Summable fun i : Index => dyadic (mass i) := by
  have h₁ := summable_dyadic.mul_of_nonneg summable_dyadic dyadic_nonneg dyadic_nonneg
  have h₂ := summable_dyadic.mul_of_nonneg h₁ dyadic_nonneg
    (fun p => mul_nonneg (dyadic_nonneg p.1) (dyadic_nonneg p.2))
  convert h₂ using 1
  funext i
  simp [mass, dyadic, pow_add, mul_assoc]

noncomputable def unitVector (i : Index) : Sequences :=
  lp.single 1 i 1

noncomputable def coordinate (i : Index) : Sequences →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Index => ℝ) 1 i

/-- The bonding maps are diagonal except when a block first changes to difference coordinates. -/
noncomputable def rowMap (p : ℕ) (i : Index) : Sequences →L[ℝ] ℝ :=
  dyadic (mass i) •
    if i.2.2 = p + 1 then
      dyadic (i.2.1 + 1) • coordinate i - dyadic (p + 1) • coordinate (nextCoord i)
    else coordinate i

theorem coordinate_apply (i : Index) (x : Sequences) : coordinate i x = x i := rfl

theorem rowMap_apply (p : ℕ) (i : Index) (x : Sequences) :
    rowMap p i x = dyadic (mass i) *
      if i.2.2 = p + 1 then dyadic (i.2.1 + 1) * x i - dyadic (p + 1) * x (nextCoord i)
      else x i := by
  unfold rowMap
  by_cases h : i.2.2 = p + 1 <;> simp [h, coordinate_apply, smul_eq_mul]

theorem rowMap_norm (p : ℕ) (i : Index) : ‖rowMap p i‖ ≤ 2 * dyadic (mass i) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [dyadic_nonneg (mass i)])
  intro x
  rw [rowMap_apply, norm_mul, Real.norm_of_nonneg (dyadic_nonneg _)]
  have h₁ := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) x i
  have h₂ := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) x (nextCoord i)
  have hdy (n : ℕ) (y : ℝ) : ‖dyadic n * y‖ ≤ ‖y‖ := by
    rw [norm_mul, Real.norm_of_nonneg (dyadic_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (dyadic_le_one _)
  rw [show 2 * dyadic (mass i) * ‖x‖ = dyadic (mass i) * (2 * ‖x‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (dyadic_nonneg _)
  split
  · calc
      _ ≤ ‖dyadic (i.2.1 + 1) * x i‖ + ‖dyadic (p + 1) * x (nextCoord i)‖ :=
        norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add ((hdy _ _).trans h₁) ((hdy _ _).trans h₂)
      _ = 2 * ‖x‖ := by ring
  · linarith [norm_nonneg x]

noncomputable def link (p : ℕ) : Sequences →L[ℝ] Sequences :=
  ∑' i : Index, (rowMap p i).smulRight (unitVector i)

theorem unitVector_norm (i : Index) : ‖unitVector i‖ = 1 := by
  simp [unitVector, lp.norm_single]

theorem summable_product_norm (p : ℕ) :
    Summable fun i : Index => ‖rowMap p i‖ * ‖unitVector i‖ := by
  simp only [unitVector_norm, mul_one]
  exact (summable_mass.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (rowMap_norm p)

theorem summable_rankOne (p : ℕ) :
    Summable fun i : Index => (rowMap p i).smulRight (unitVector i) := by
  apply Summable.of_norm
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using summable_product_norm p

set_option maxHeartbeats 800000 in
theorem link_hasSum (p : ℕ) (x : Sequences) :
    HasSum (fun i : Index => rowMap p i x • unitVector i) (link p x) := by
  have h := (ContinuousLinearMap.apply ℝ Sequences x).hasSum (summable_rankOne p).hasSum
  simpa only [link, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply] using! h

theorem link_nuclear (p : ℕ) : NuclearMap (link p) :=
  ⟨Index, inferInstance, rowMap p, unitVector, summable_product_norm p, link_hasSum p⟩

theorem link_apply (p : ℕ) (x : Sequences) (i : Index) :
    link p x i = rowMap p i x := by
  classical
  have hs := (coordinate i).hasSum (link_hasSum p x)
  change coordinate i (link p x) = rowMap p i x
  rw [← hs.tsum_eq]
  rw [tsum_eq_single i]
  · simp [coordinate_apply, unitVector]
  · intro j hj
    simp [coordinate_apply, unitVector, Pi.single_eq_of_ne hj.symm]

abbrev Space := ProjectiveLimit (𝕜 := ℝ) (X := fun _ => Sequences) link

def atLevel (p : ℕ) : Space →L[ℝ] Sequences where
  toFun x := x.val p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply p).comp continuous_subtype_val

theorem compatibility (x : Space) (p : ℕ) : link p (atLevel (p + 1) x) = atLevel p x :=
  x.property p

theorem closed_space : IsClosed (ProjectiveLimit (𝕜 := ℝ) (X := fun _ => Sequences) link :
    Set (ℕ → Sequences)) := by
  change IsClosed {x : ℕ → Sequences | ∀ p, link p (x (p + 1)) = x p}
  rw [show {x : ℕ → Sequences | ∀ p, link p (x (p + 1)) = x p}
    = ⋂ p, {x : ℕ → Sequences | link p (x (p + 1)) = x p} by
      ext x
      simp]
  exact isClosed_iInter fun p =>
    isClosed_eq ((link p).continuous.comp (continuous_apply (p + 1))) (continuous_apply p)

instance : CompleteSpace Space := closed_space.completeSpace_coe
theorem dyadic_add (m n : ℕ) : dyadic (m + n) = dyadic m * dyadic n :=
  pow_add _ _ _

theorem dyadic_times_power (n : ℕ) : dyadic n * (2 : ℝ) ^ n = 1 := by
  unfold dyadic
  rw [← mul_pow]
  norm_num

theorem mass_next (i : Index) : mass (nextCoord i) = mass i + 1 := by
  simp only [mass, nextCoord]
  omega

theorem weight_link (p : ℕ) (i : Index) :
    dyadic (mass i) * weight (p + 1) i = weight p i := by
  unfold weight
  rw [Nat.add_mul, one_mul, pow_add, mul_left_comm, dyadic_times_power, mul_one]

theorem weight_next (p : ℕ) (i : Index) :
    dyadic p * weight p (nextCoord i) = weight p i := by
  unfold weight
  rw [mass_next, Nat.mul_add, Nat.mul_one, pow_add, mul_left_comm, dyadic_times_power, mul_one]

theorem rowMap_weight (p : ℕ) (i : Index) (x : Sequences) (a b : ℝ)
    (ha : x i = weight (p + 1) i * a)
    (hb : x (nextCoord i) = weight (p + 1) (nextCoord i) * b) :
    rowMap p i x = weight p i *
      if i.2.2 = p + 1 then dyadic (i.2.1 + 1) * a - b else a := by
  rw [rowMap_apply, ha, hb]
  split_ifs
  · calc
      _ = (dyadic (mass i) * weight (p + 1) i) * (dyadic (i.2.1 + 1) * a) -
          dyadic (mass i) * (dyadic (p + 1) * weight (p + 1) (nextCoord i)) * b := by ring
      _ = _ := by rw [weight_next, weight_link]; ring
  · rw [← mul_assoc, weight_link]

noncomputable def normalized (x : Space) (p : ℕ) (i : Index) : ℝ :=
  atLevel p x i / weight p i

/-- A coordinate read at the first level where its block uses the original values. -/
def raw (x : Space) (i : Index) : ℝ := normalized x i.2.2 i

theorem weighted_normalized (x : Space) (p : ℕ) (i : Index) :
    weight p i * normalized x p i = atLevel p x i := by
  unfold normalized
  field_simp [(weight_pos p i).ne']

theorem normalized_step (x : Space) (p : ℕ) (i : Index) :
    normalized x p i =
      if i.2.2 = p + 1 then
        dyadic (i.2.1 + 1) * normalized x (p + 1) i - normalized x (p + 1) (nextCoord i)
      else normalized x (p + 1) i := by
  change atLevel p x i / weight p i = _
  rw [← compatibility, link_apply, rowMap_weight p i (atLevel (p + 1) x)
    (normalized x (p + 1) i) (normalized x (p + 1) (nextCoord i))
    (weighted_normalized _ _ _).symm (weighted_normalized _ _ _).symm]
  exact mul_div_cancel_left₀ _ (weight_pos p i).ne'

theorem normalized_high (x : Space) (i : Index) (p : ℕ) (hp : i.2.2 ≤ p) :
    normalized x p i = raw x i := by
  induction p with
  | zero =>
    have h : i.2.2 = 0 := by omega
    rw [raw, h]
  | succ p ih =>
    by_cases he : i.2.2 = p + 1
    · rw [raw, he]
    · have hn := normalized_step x p i
      rw [if_neg he] at hn
      exact hn.symm.trans (ih (by omega))

theorem normalized_low (x : Space) (i : Index) (p : ℕ) (hp : p < i.2.2) :
    normalized x p i = dyadic (i.2.1 + 1) * raw x i - raw x (nextCoord i) := by
  have aux (gap p : ℕ) (h : p + gap + 1 = i.2.2) :
      normalized x p i = dyadic (i.2.1 + 1) * raw x i - raw x (nextCoord i) := by
    induction gap generalizing p with
    | zero =>
      have he : i.2.2 = p + 1 := by omega
      rw [normalized_step, if_pos he, normalized_high x i _ (by omega),
        normalized_high x (nextCoord i) _ (by simp [nextCoord, he])]
    | succ gap ih =>
      rw [normalized_step, if_neg (by omega : i.2.2 ≠ p + 1)]
      exact ih (p + 1) (by omega)
  exact aux (i.2.2 - p - 1) p (by omega)

theorem level_as_raw (x : Space) (p : ℕ) (i : Index) :
    atLevel p x i = weight p i *
      if i.2.2 ≤ p then raw x i else dyadic (i.2.1 + 1) * raw x i - raw x (nextCoord i) := by
  rw [← weighted_normalized x p i]
  split
  · rw [normalized_high x i p (by assumption)]
  · rw [normalized_low x i p (by omega)]

theorem weight_offsets_decay (q μ ν n : ℕ) (hq : μ + 1 ≤ q) :
    1 ≤ weight q (n, μ, ν) * dyadic (μ + 1) ^ n := by
  have he : (μ + 1) * n ≤ q * mass (n, μ, ν) := calc
    _ ≤ q * n := Nat.mul_le_mul_right _ hq
    _ ≤ _ := Nat.mul_le_mul_left _ (by simp only [mass]; omega)
  calc
    1 = (2 : ℝ) ^ ((μ + 1) * n) * dyadic (μ + 1) ^ n := by
      rw [pow_mul, ← mul_pow, mul_comm ((2 : ℝ) ^ (μ + 1)), dyadic_times_power, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) (by positivity [dyadic_nonneg (μ + 1)])

/-- A null first-level block would have to be geometric, which the higher levels prohibit. -/
theorem raw_zero_of_level_zero (x : Space) (h : atLevel 0 x = 0) :
    ∀ i, raw x i = 0 := by
  rintro ⟨n, μ, ν⟩
  by_cases hν : ν = 0
  · subst ν
    simp [raw, normalized, h]
  · have hpos : 0 < ν := by omega
    have recurrence (k : ℕ) :
        raw x (k + 1, μ, ν) = dyadic (μ + 1) * raw x (k, μ, ν) := by
      have hz : normalized x 0 (k, μ, ν) = 0 := by simp [normalized, h]
      rw [normalized_low x _ 0 hpos] at hz
      change dyadic (μ + 1) * raw x (k, μ, ν) - raw x (k + 1, μ, ν) = 0 at hz
      linarith
    have explicit (k : ℕ) : raw x (k, μ, ν) = dyadic (μ + 1) ^ k * raw x (0, μ, ν) := by
      induction k with
      | zero => simp
      | succ k ih => rw [recurrence, ih, pow_succ]; ring
    let q := max ν (μ + 1)
    have hsum : Summable fun k : ℕ => ‖atLevel q x (k, μ, ν)‖ := by
      have hs := (lp.memℓp (atLevel q x)).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
      simpa [Function.comp_def] using! hs.comp_injective (i := fun k : ℕ => (k, μ, ν))
        (fun _ _ e => congrArg Prod.fst e)
    have bound (k : ℕ) : ‖raw x (0, μ, ν)‖ ≤ ‖atLevel q x (k, μ, ν)‖ := by
      rw [level_as_raw, if_pos (le_max_left ν (μ + 1)), explicit k,
        ← mul_assoc, norm_mul, Real.norm_of_nonneg (zero_le_one.trans
          (weight_offsets_decay q μ ν k (le_max_right ν (μ + 1))))]
      exact le_mul_of_one_le_left (norm_nonneg _) (weight_offsets_decay q μ ν k (le_max_right _ _))
    have hlimit := le_of_tendsto_of_tendsto tendsto_const_nhds hsum.tendsto_atTop_zero
      (Filter.Eventually.of_forall bound)
    rw [explicit n, norm_le_zero_iff.mp hlimit, mul_zero]

theorem level_zero_injective : Function.Injective (atLevel 0) := by
  intro x y h
  have hz : atLevel 0 (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hraw := raw_zero_of_level_zero (x - y) hz
  have ht : x - y = 0 := by
    apply Subtype.ext
    funext p
    ext i
    change atLevel p (x - y) i = 0
    rw [level_as_raw]
    simp [hraw]
  exact sub_eq_zero.mp ht
theorem nextCoord_injective : Function.Injective nextCoord := by
  rintro ⟨a, b, c⟩ ⟨r, s, t⟩ h
  simpa [nextCoord] using h

def weightedValues (x : Index → ℝ) (p : ℕ) (i : Index) : ℝ :=
  weight p i *
    if i.2.2 ≤ p then x i else dyadic (i.2.1 + 1) * x i - x (nextCoord i)

theorem weighted_memℓp (x : Index → ℝ) (hx : x.support.Finite) (p : ℕ) :
    Memℓp (weightedValues x p) 1 := by
  apply (memℓp_zero_iff.mpr ?_).of_exponent_ge (by simp)
  refine (hx.union (hx.preimage nextCoord_injective.injOn)).subset ?_
  intro i hi
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at h
  have hz : weightedValues x p i = 0 := by simp [weightedValues, h.1, h.2]
  exact hi hz

/-- Every finitely supported array gives a compatible family. -/
def fromFinite (x : Index → ℝ) (hx : x.support.Finite) : Space :=
  ⟨fun p => ⟨weightedValues x p, weighted_memℓp x hx p⟩, fun p => by
    ext i
    change link p (⟨weightedValues x (p + 1), _⟩ : Sequences) i = weightedValues x p i
    rw [link_apply]
    by_cases hc : i.2.2 = p + 1
    · rw [rowMap_weight p i _ (x i) (x (nextCoord i))]
      · simp [weightedValues, hc]
      · simp [weightedValues, hc]
      · simp [weightedValues, nextCoord, hc]
    · rw [rowMap_weight p i _ _
        (if (nextCoord i).2.2 ≤ p + 1 then x (nextCoord i)
          else dyadic ((nextCoord i).2.1 + 1) * x (nextCoord i) - x (nextCoord (nextCoord i)))
        rfl rfl, if_neg hc]
      have h : i.2.2 ≤ p + 1 ↔ i.2.2 ≤ p := by omega
      simp [weightedValues, h]⟩

def truncatedRaw (μ ν m : ℕ) (i : Index) : ℝ :=
  if i.2 = (μ, ν) ∧ i.1 ≤ m then dyadic (μ + 1) ^ i.1 else 0

theorem truncated_finite (μ ν m : ℕ) : (truncatedRaw μ ν m).support.Finite := by
  refine ((Finset.range (m + 1)).finite_toSet.image (fun k : ℕ => (k, μ, ν))).subset ?_
  rintro ⟨k, a, b⟩ h
  have hh : (a, b) = (μ, ν) ∧ k ≤ m := by
    by_contra hn
    exact h (if_neg hn)
  refine ⟨k, by simpa using hh.2, ?_⟩
  simp [hh.1]

def truncated (μ ν m : ℕ) : Space :=
  fromFinite (truncatedRaw μ ν m) (truncated_finite μ ν m)

theorem truncated_apply (p μ ν m : ℕ) (i : Index) :
    atLevel p (truncated μ ν m) i = weightedValues (truncatedRaw μ ν m) p i := rfl

/-- In a difference norm, a truncated geometric sequence leaves only its final boundary term. -/
theorem truncation_low (p μ ν m : ℕ) (hp : p < ν) :
    atLevel p (truncated μ ν m) =
      lp.single 1 (m, μ, ν) (weight p (m, μ, ν) * dyadic (μ + 1) ^ (m + 1)) := by
  classical
  ext i
  rcases i with ⟨k, a, b⟩
  simp only [truncated_apply, weightedValues, lp.coeFn_single]
  by_cases hi : (a, b) = (μ, ν)
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hi
    change a = μ at ha
    change b = ν at hb
    subst a
    subst b
    rw [if_neg (by omega : ¬ ν ≤ p)]
    rcases lt_trichotomy k m with h | rfl | h
    · have hk : (k, μ, ν) ≠ (m, μ, ν) := fun e => (ne_of_lt h) (congrArg Prod.fst e)
      simp [truncatedRaw, nextCoord, h.le, show k + 1 ≤ m by omega,
        Pi.single_eq_of_ne hk, pow_succ, mul_comm]
    · simp [truncatedRaw, nextCoord, pow_succ, mul_comm, mul_assoc]
    · have hk : (k, μ, ν) ≠ (m, μ, ν) := fun e => (ne_of_gt h) (congrArg Prod.fst e)
      simp [truncatedRaw, nextCoord, show ¬ k ≤ m by omega,
        show ¬ k + 1 ≤ m by omega, Pi.single_eq_of_ne hk]
  · simp [truncatedRaw, nextCoord, hi]

theorem truncation_high (p μ ν m : ℕ) (hp : ν ≤ p) :
    atLevel p (truncated μ ν m) =
      ∑ k ∈ Finset.range (m + 1),
        lp.single 1 (k, μ, ν) (weight p (k, μ, ν) * dyadic (μ + 1) ^ k) := by
  classical
  ext i
  rcases i with ⟨k, a, b⟩
  rw [truncated_apply]
  have sumCoord :
      (∑ j ∈ Finset.range (m + 1),
        lp.single 1 (j, μ, ν) (weight p (j, μ, ν) * dyadic (μ + 1) ^ j) : Sequences) (k, a, b) =
      ∑ j ∈ Finset.range (m + 1),
        (lp.single 1 (j, μ, ν) (weight p (j, μ, ν) * dyadic (μ + 1) ^ j) : Sequences) (k, a, b) := by
    exact map_sum (coordinate (k, a, b)) _ _
  rw [sumCoord]
  by_cases hi : (a, b) = (μ, ν)
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hi
    change a = μ at ha
    change b = ν at hb
    subst a
    subst b
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))]
      · simp [weightedValues, truncatedRaw, hp, hk]
      · intro j _ hjk
        have hne : (k, μ, ν) ≠ (j, μ, ν) := fun e => hjk (congrArg Prod.fst e).symm
        simp [Pi.single_eq_of_ne hne]
    · rw [Finset.sum_eq_zero]
      · simp [weightedValues, truncatedRaw, hp, hk]
      · intro j hj
        have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : (k, μ, ν) ≠ (j, μ, ν) := by
          intro e
          have hkj : k = j := congrArg Prod.fst e
          exact hk (hkj.symm ▸ hjm)
        simp [Pi.single_eq_of_ne hne]
  · rw [Finset.sum_eq_zero]
    · simp [weightedValues, truncatedRaw, nextCoord, hi]
    · intro j _
      have hne : (k, a, b) ≠ (j, μ, ν) := fun e => hi (congrArg Prod.snd e)
      simp [Pi.single_eq_of_ne hne]

def blockRatio (p μ : ℕ) : ℝ := (2 : ℝ) ^ p * dyadic (μ + 1)

theorem blockRatio_lt_one (p μ : ℕ) (h : p ≤ μ) : blockRatio p μ < 1 := by
  unfold blockRatio
  have hh : (2 : ℝ) ^ p ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) h
  calc
    _ ≤ (2 : ℝ) ^ μ * dyadic (μ + 1) := mul_le_mul_of_nonneg_right hh (dyadic_nonneg _)
    _ = (1 / 2 : ℝ) := by rw [dyadic_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ μ),
        dyadic_times_power, one_mul]; norm_num [dyadic]
    _ < 1 := by norm_num

theorem weight_geometric (p μ ν k : ℕ) :
    weight p (k, μ, ν) * dyadic (μ + 1) ^ k =
      weight p (0, μ, ν) * blockRatio p μ ^ k := by
  simp only [weight, mass, zero_add, blockRatio, mul_pow]
  rw [show p * (k + μ + ν) = p * (μ + ν) + p * k by ring, pow_add, pow_mul]
  ring

theorem truncations_low_tendsto (p μ ν : ℕ) (hp : p < ν) (hμ : p ≤ μ) :
    Tendsto (fun m => ‖atLevel p (truncated μ ν m)‖) atTop (𝓝 0) := by
  have hr := blockRatio_lt_one p μ hμ
  have hn : 0 ≤ blockRatio p μ := by unfold blockRatio; positivity [dyadic_nonneg (μ + 1)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hn hr).const_mul
    (weight p (0, μ, ν) * dyadic (μ + 1))
  rw [mul_zero] at ht
  refine ht.congr fun m => ?_
  rw [truncation_low p μ ν m hp, lp.norm_single (by simp : (0 : ℝ≥0∞) < 1),
    Real.norm_of_nonneg (by positivity [weight_pos p (m, μ, ν), dyadic_pos (μ + 1)]),
    pow_succ, ← mul_assoc, weight_geometric]
  ring

theorem truncations_high_cauchy (q μ ν : ℕ) (hq : ν ≤ q) (hμ : q ≤ μ) :
    CauchySeq (fun m => atLevel q (truncated μ ν m)) := by
  have hn : 0 ≤ blockRatio q μ := by unfold blockRatio; positivity [dyadic_nonneg (μ + 1)]
  have hr := blockRatio_lt_one q μ hμ
  let term (k : ℕ) : Sequences :=
    lp.single 1 (k, μ, ν) (weight q (k, μ, ν) * dyadic (μ + 1) ^ k)
  have hs : Summable term := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hn hr).mul_left (weight q (0, μ, ν)))
    intro k
    simp only [term]
    rw [lp.norm_single (by simp : (0 : ℝ≥0∞) < 1),
      Real.norm_of_nonneg (by positivity [weight_pos q (k, μ, ν), dyadic_pos (μ + 1)]),
      weight_geometric]
  have hc := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ft : (fun m => atLevel q (truncated μ ν m)) =
      fun m => ∑ k ∈ Finset.range (m + 1), term k :=
    funext fun m => truncation_high q μ ν m hq
  rw [ft]
  exact hc.cauchySeq

theorem truncation_positive (p μ ν m : ℕ) (hp : ν ≤ p) :
    weight p (0, μ, ν) ≤ ‖atLevel p (truncated μ ν m)‖ := by
  have h := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0)
    (atLevel p (truncated μ ν m)) (0, μ, ν)
  rw [truncated_apply] at h
  simpa [weightedValues, truncatedRaw, hp, Real.norm_of_nonneg (weight_pos p (0, μ, ν)).le] using h
abbrev LevelIndex := Σ _ : ℕ, Fin 1

instance : IsUniformAddGroup Space :=
  IsUniformInducing.isUniformAddGroup
    (ProjectiveLimit (𝕜 := ℝ) (X := fun _ => Sequences) link).subtype.toAddMonoidHom
    isUniformEmbedding_subtype_val.isUniformInducing

instance : TopologicalSpace.IsCompletelyPseudoMetrizableSpace Space :=
  closed_space.isCompletelyPseudoMetrizableSpace

def levelNorm (p : LevelIndex) : Seminorm ℝ Space :=
  (normSeminorm ℝ Sequences).comp (atLevel p.1).toLinearMap

theorem levelNorm_apply (p : LevelIndex) (x : Space) :
    levelNorm p x = ‖atLevel p.1 x‖ := rfl

theorem with_levels : WithSeminorms levelNorm := by
  have h := withSeminorms_pi (ι := ℕ) (fun _ => norm_withSeminorms ℝ Sequences)
  exact Topology.IsInducing.withSeminorms (f := (ProjectiveLimit link).subtype) h
    Topology.IsInducing.subtypeVal

theorem dominates (p q : ℕ) (hpq : p ≤ q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ x : Space, ‖atLevel p x‖ ≤ (C : ℝ) * ‖atLevel q x‖ := by
  induction q with
  | zero =>
    have he : p = 0 := by omega
    subst p
    exact ⟨1, le_rfl, fun x => by simp⟩
  | succ q ih =>
    by_cases he : p = q + 1
    · subst p
      exact ⟨1, le_rfl, fun x => by simp⟩
    · obtain ⟨C, hC, h⟩ := ih (by omega)
      refine ⟨C * max 1 ‖link q‖₊, ?_, fun x => ?_⟩
      · exact one_le_mul_of_one_le_of_one_le hC (le_max_left _ _)
      · calc
          _ ≤ (C : ℝ) * ‖atLevel q x‖ := h x
          _ ≤ (C : ℝ) * ((max 1 ‖link q‖₊ : ℝ≥0) : ℝ) * ‖atLevel (q + 1) x‖ := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
            rw [← compatibility x q]
            exact ((link q).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast le_max_right (1 : ℝ≥0) ‖link q‖₊) (norm_nonneg _))

/-- Pointwise convergence of projections bounds every output level by one input level. -/
theorem uniform_bounds (P : ℕ → Space →L[ℝ] Space)
    (hP : ∀ x, Tendsto (fun m => P m x) atTop (𝓝 x)) (p : ℕ) :
    ∃ q ≥ p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ m x, ‖atLevel p (P m x)‖ ≤ C * ‖atLevel q x‖ := by
  classical
  have hpointwise (i : LevelIndex) (x : Space) :
      BddAbove (Set.range (fun m => levelNorm i (P m x))) :=
    (((with_levels.continuous_seminorm i).tendsto x).comp (hP x)).bddAbove_range
  have he := with_levels.banach_steinhaus (𝓕 := P) hpointwise
  obtain ⟨r, hr, hle⟩ := (WithSeminorms.uniformEquicontinuous_iff_exists_continuous_seminorm
    with_levels (fun m => (P m).toLinearMap)).mp he ⟨p, 0⟩
  obtain ⟨s, K, _, hs⟩ := Seminorm.bound_of_continuous with_levels r hr
  let q := max p (s.sup Sigma.fst)
  have hq (z : LevelIndex) (hz : z ∈ s) : z.1 ≤ q :=
    (Finset.le_sup (f := Sigma.fst) hz).trans (le_max_right _ _)
  let C (z : LevelIndex) : ℝ≥0 :=
    if hz : z ∈ s then (dominates z.1 q (hq z hz)).choose else 0
  have hC (z : LevelIndex) (hz : z ∈ s) (x : Space) :
      levelNorm z x ≤ (C z : ℝ) * levelNorm ⟨q, 0⟩ x := by
    simpa only [C, dif_pos hz, levelNorm_apply] using
      (dominates z.1 q (hq z hz)).choose_spec.2 x
  have hsup : s.sup levelNorm ≤ s.sup C • levelNorm ⟨q, 0⟩ := by
    apply Finset.sup_le
    intro z hz x
    have hCC : C z ≤ s.sup C := Finset.le_sup hz
    rw [smul_apply]
    exact (hC z hz x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCC) (apply_nonneg _ _))
  let D : ℝ≥0 := s.sup C
  refine ⟨q, le_max_left _ _, (K : ℝ) * (D : ℝ), by positivity, fun m x => ?_⟩
  have h₁ : ‖atLevel p (P m x)‖ ≤ r x := hle m x
  have h₂ : r x ≤ (K : ℝ) * (s.sup levelNorm) x := by
    simpa only [smul_apply, NNReal.smul_def, smul_eq_mul] using hs x
  have h₃ : (s.sup levelNorm) x ≤ (D : ℝ) * ‖atLevel q x‖ := by
    simpa only [D, smul_apply, NNReal.smul_def, smul_eq_mul, levelNorm_apply] using hsup x
  exact (h₁.trans h₂).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)

def partialProjection (basis : ℕ → Space) (coord : ℕ → Space →L[ℝ] ℝ) (m : ℕ) :
    Space →L[ℝ] Space :=
  ∑ i ∈ Finset.range m, (coord i).smulRight (basis i)

theorem partialProjection_apply (basis : ℕ → Space) (coord : ℕ → Space →L[ℝ] ℝ)
    (m : ℕ) (x : Space) :
    partialProjection basis coord m x = ∑ i ∈ Finset.range m, coord i x • basis i := by
  simp [partialProjection]

theorem projectionDifference (basis : ℕ → Space) (coord : ℕ → Space →L[ℝ] ℝ) (i : ℕ)
    (x : Space) :
    partialProjection basis coord (i + 1) x - partialProjection basis coord i x =
      coord i x • basis i := by
  simp [partialProjection_apply, Finset.sum_range_succ]

theorem fixed_projection_zero (basis : ℕ → Space) (coord : ℕ → Space →L[ℝ] ℝ)
    (p₀ : ℕ) (C : ℝ) (hs : ∀ m x, ‖atLevel 0 (partialProjection basis coord m x)‖ ≤
      C * ‖atLevel p₀ x‖) (u : ℕ → Space)
    (hu : Tendsto (fun m => ‖atLevel p₀ (u m)‖) atTop (𝓝 0)) (p N : ℕ) :
    Tendsto (fun m => ‖atLevel p (partialProjection basis coord N (u m))‖) atTop (𝓝 0) := by
  have hterm (i : ℕ) :
      Tendsto (fun m => atLevel p (coord i (u m) • basis i)) atTop (𝓝 0) := by
    by_cases hi : basis i = 0
    · simp [hi]
    · have hpos : 0 < ‖atLevel 0 (basis i)‖ := by
        apply norm_pos_iff.mpr
        intro hzero
        exact hi (level_zero_injective (by simpa using hzero))
      have hdiff (m : ℕ) :
          ‖coord i (u m)‖ * ‖atLevel 0 (basis i)‖ ≤ (2 * C) * ‖atLevel p₀ (u m)‖ := by
        rw [← norm_smul, ← map_smul, ← projectionDifference basis coord i,
          map_sub]
        calc
          _ ≤ ‖atLevel 0 (partialProjection basis coord (i + 1) (u m))‖ +
            ‖atLevel 0 (partialProjection basis coord i (u m))‖ := norm_sub_le _ _
          _ ≤ _ := by linarith [hs (i + 1) (u m), hs i (u m)]
      have hcoeff (m : ℕ) :
          ‖coord i (u m)‖ ≤ ((2 * C) / ‖atLevel 0 (basis i)‖) * ‖atLevel p₀ (u m)‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact hdiff m
      have hlim := hu.const_mul ((2 * C) / ‖atLevel 0 (basis i)‖)
      rw [mul_zero] at hlim
      have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m => norm_nonneg (coord i (u m))) hcoeff
      have hc' : Tendsto (fun m => coord i (u m)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hc
      have hz := hc'.smul (tendsto_const_nhds (x := basis i))
      simpa only [Function.comp_def, zero_smul, map_zero] using!
        (atLevel p).continuous.continuousAt.tendsto.comp hz
  have hf := tendsto_finsetSum (Finset.range N) (fun i _ => hterm i)
  have he : Tendsto (fun m => atLevel p (partialProjection basis coord N (u m))) atTop (𝓝 0) := by
    simpa only [partialProjection_apply, map_sum, Finset.sum_const_zero] using hf
  simpa only [norm_zero] using he.norm

theorem schauder_impossible : ¬ HasSchauderBasis ℝ Space := by
  rintro ⟨_, basis, coord, _, _, converge⟩
  let P := partialProjection basis coord
  have hP (x : Space) : Tendsto (fun m => P m x) atTop (𝓝 x) := by
    simpa only [P, partialProjection_apply] using converge x
  obtain ⟨p₀, _, C₀, _, h₀⟩ := uniform_bounds P hP 0
  let p := p₀ + 1
  obtain ⟨q, hpq, C, hC, hproj⟩ := uniform_bounds P hP p
  obtain ⟨A, hA, hlevel⟩ := dominates p q hpq
  let u : ℕ → Space := truncated q p
  have hpos₀ : p₀ < p := by omega
  have hle₀ : p₀ ≤ q := by omega
  have hu := truncations_low_tendsto p₀ q p hpos₀ hle₀
  have hcauchy := truncations_high_cauchy q q p hpq le_rfl
  let threshold := weight p (0, q, p)
  have hthreshold : 0 < threshold := weight_pos _ _
  let δ := threshold / (4 * ((A : ℝ) + C + 1))
  have hd : 0 < δ := by
    have ha : 0 ≤ (A : ℝ) := A.coe_nonneg
    dsimp [δ]
    positivity
  obtain ⟨m₀, hm₀⟩ := Metric.cauchySeq_iff'.mp hcauchy δ hd
  have approximation : Tendsto (fun k => atLevel p (P k (u m₀))) atTop
      (𝓝 (atLevel p (u m₀))) := ((atLevel p).continuous.tendsto _).comp (hP _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp approximation δ hd).exists
  have hfixed := fixed_projection_zero basis coord p₀ C₀ h₀ u hu p N
  have hev : ∀ᶠ m in atTop, ‖atLevel p (P N (u m))‖ < δ :=
    (tendsto_order.mp hfixed).2 _ hd
  obtain ⟨m, hm, hsmall⟩ := (eventually_ge_atTop m₀ |>.and hev).exists
  have hqdiff : ‖atLevel q (u m - u m₀)‖ ≤ δ := by
    have ht := (hm₀ m hm).le
    rwa [dist_eq_norm, ← map_sub] at ht
  have hpdiff : ‖atLevel p (u m₀ - P N (u m₀))‖ ≤ δ := by
    have hh := hN.le
    rwa [dist_comm, dist_eq_norm, ← map_sub] at hh
  have hsum :
      atLevel p (u m) =
        atLevel p (u m - u m₀) + atLevel p (u m₀ - P N (u m₀)) +
          atLevel p (P N (u m₀ - u m)) + atLevel p (P N (u m)) := by
    simp only [map_sub]
    abel
  have hb := truncation_positive p q p m le_rfl
  have hbound :
      ‖atLevel p (u m)‖ ≤ (A : ℝ) * δ + δ + C * δ + δ := by
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add ?_ hsmall.le)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add
        ((hlevel _).trans (mul_le_mul_of_nonneg_left hqdiff A.coe_nonneg)) hpdiff)
    · apply (hproj N _).trans (mul_le_mul_of_nonneg_left _ hC)
      rwa [← neg_sub, map_neg, norm_neg]
  have hmult : δ * (4 * ((A : ℝ) + C + 1)) = threshold := by
    exact div_mul_cancel₀ _ (by have := A.coe_nonneg; positivity)
  have hcδ : 0 ≤ C * δ := mul_nonneg hC hd.le
  have haδ : 0 ≤ (A : ℝ) * δ := mul_nonneg A.coe_nonneg hd.le
  change threshold ≤ ‖atLevel p (u m)‖ at hb
  linarith [hb.trans hbound]
end
end OMA.X_mo_453529

open OMA.S_mo_453529 OMA.X_mo_453529 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453529.main) := by
  intro h
  exact schauder_impossible (h ℝ (fun _ => Sequences) link link_nuclear)
