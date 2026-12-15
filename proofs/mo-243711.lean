import OMAStatements.S_mo_243711

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

noncomputable section

open scoped ENNReal InnerProductSpace lp ComplexConjugate ComplexOrder
open Filter Topology



/-
The Hilbert space has one copy of ℓ²(ℕ, ℂ) for each binary sequence.
The time of the jump in layer n records the nth bit, and an initial
operator links consecutive layers. The commutant of any approximating
algebra preserves each fiber line in its first rounded layer, forcing
uncountably many orthogonal projections in the approximating algebra.
-/
namespace MO243711
open Classical

private abbrev Bits := ℕ → Bool
private abbrev Index := Bits × ℕ
private abbrev H := ℓ²(Index, ℂ)
private abbrev Op := H →L[ℂ] H

private lemma exp_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def weighted (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) (v : H) : H :=
  ⟨fun i => d i * v i, (lp.memℓp v).mono' fun i => by
    calc
      ‖d i * v i‖ = ‖d i‖ * ‖v i‖ := norm_mul _ _
      _ ≤ ‖v i‖ := mul_le_of_le_one_left (norm_nonneg _) (hd i)⟩

private def diag (d : Index → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) : Op :=
  (show H →ₗ[ℂ] H from
    { toFun := weighted d hd
      map_add' := fun v w => by
        apply lp.ext
        funext i
        exact mul_add _ _ _
      map_smul' := fun c v => by
        apply lp.ext
        funext i
        change d i * (c * v i) = c * (d i * v i)
        ring }).mkContinuous 1 fun v => by
      change ‖weighted d hd v‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using
        (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x := weighted d hd v) (y := v)
          fun i => by
            change ‖d i * v i‖ ≤ ‖v i‖
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hd i))

@[simp] private lemma diag_apply (d : Index → ℂ) (hd) (v : H) (i : Index) :
    diag d hd v i = d i * v i := rfl

private lemma diag_norm (d : Index → ℂ) (hd) : ‖diag d hd‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def next (i : Index) : Index := (i.1, i.2 + 1)

private lemma next_inj : Function.Injective next := by
  intro i j h
  change (i.1, i.2 + 1) = (j.1, j.2 + 1) at h
  have h' := Prod.mk.inj h
  exact Prod.ext h'.1 (Nat.succ.inj h'.2)

private def shiftVec (v : H) : H :=
  ⟨fun i => v (next i), memℓp_gen ((lp.memℓp v).summable exp_pos |>.comp_injective next_inj)⟩

private def back : Op :=
  (show H →ₗ[ℂ] H from
    { toFun := shiftVec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun v => by
    rw [one_mul]
    apply lp.norm_le_of_tsum_le exp_pos (norm_nonneg v)
    rw [lp.norm_rpow_eq_tsum exp_pos v]
    exact tsum_comp_le_tsum_of_inj ((lp.memℓp v).summable exp_pos)
      (fun i => Real.rpow_nonneg (norm_nonneg (v i)) _) next_inj

@[simp] private lemma back_apply (v : H) (i : Index) :
    back v i = v (next i) := rfl

private lemma back_norm : ‖back‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def e (i : Index) : H := lp.single 2 i 1

private lemma e_norm (i : Index) : ‖e i‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private def realDiag (d : Index → ℝ) (hd : ∀ i, |d i| ≤ 1) : Op :=
  diag (fun i => (d i : ℂ)) (fun i => by simpa using hd i)

@[simp] private lemma realDiag_apply (d : Index → ℝ) (hd) (v : H) (i : Index) :
    realDiag d hd v i = (d i : ℂ) * v i := rfl

private def mask (s : Index → Prop) : Op :=
  realDiag (fun i => if s i then 1 else 0) (fun i => by split <;> norm_num)

@[simp] private lemma mask_apply (s : Index → Prop) (v : H) (i : Index) :
    mask s v i = if s i then v i else 0 := by
  rw [mask, realDiag_apply]
  split <;> simp_all

private def block (b : Bits) : Op := mask (fun i => i.1 = b)

@[simp] private lemma block_apply (b : Bits) (v : H) (i : Index) :
    block b v i = if i.1 = b then v i else 0 := mask_apply _ _ _

private lemma diag_commute (d : Index → ℂ) (hd) (b : Bits) :
    Commute (block b) (diag d hd) := by
  change block b * diag d hd = diag d hd * block b
  ext v : 1
  apply lp.ext
  funext i
  simp only [ContinuousLinearMap.mul_apply, diag_apply, block_apply]
  split <;> simp_all

private lemma back_commute (b : Bits) : Commute (block b) back := by
  change block b * back = back * block b
  ext v : 1
  apply lp.ext
  funext i
  simp [next]

private lemma diag_selfadjoint (d : Index → ℝ) (hd : ∀ i, |d i| ≤ 1) :
    IsSelfAdjoint (realDiag d hd) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [lp.inner_eq_tsum, realDiag_apply]
  congr 1
  funext i
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma block_proj (b : Bits) : IsStarProjection (block b) := by
  constructor
  · change block b * block b = block b
    ext v : 1
    apply lp.ext
    funext i
    by_cases h : i.1 = b <;> simp [h]
  · exact diag_selfadjoint _ (fun i => by split <;> norm_num)

private def blockAlgebra : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range block)
  centralizer_centralizer' := by simp

private lemma mem_blockAlgebra (a : Op) :
    a ∈ blockAlgebra ↔ ∀ b, Commute (block b) a := by
  change a ∈ StarSubalgebra.centralizer ℂ (Set.range block) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h b
    exact (h _ ⟨b, rfl⟩).1
  · rintro h _ ⟨b, rfl⟩
    exact ⟨h b, by rw [(block_proj b).isSelfAdjoint.star_eq]; exact h b⟩


private lemma diagReal_nonneg (d : Index → ℝ) (hd : ∀ i, |d i| ≤ 1) (h0 : ∀ i, 0 ≤ d i) :
    0 ≤ realDiag d hd := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨diag_selfadjoint d hd, fun v => ?_⟩
  rw [lp.inner_eq_tsum]
  apply tsum_nonneg
  intro i
  simp only [realDiag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  rw [mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.zero_le_real]
  exact mul_nonneg (h0 i) (Complex.normSq_nonneg _)

private lemma mask_nonneg (s : Index → Prop) : 0 ≤ mask s :=
  diagReal_nonneg _ _ (fun i => by split <;> norm_num)

private lemma real_smul_mem (N : VonNeumannAlgebra H) (r : ℝ) {a : Op} (ha : a ∈ N) :
    r • a ∈ N := by
  change ((r : ℂ) • a) ∈ N.toStarSubalgebra
  exact N.toStarSubalgebra.smul_mem ha _

private lemma real_smul_nonneg (r : ℝ) (hr : 0 ≤ r) {a : Op} (ha : 0 ≤ a) :
    0 ≤ r • a := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at ha ⊢
  exact ha.smul_of_nonneg (Complex.zero_le_real.mpr hr)

private lemma real_smul_le (r : ℝ) (hr : 0 ≤ r) {a b : Op} (h : a ≤ b) :
    r • a ≤ r • b := by
  have hh := real_smul_nonneg r hr (sub_nonneg.mpr h)
  rwa [smul_sub, sub_nonneg] at hh

private lemma mask_mono {s t : Index → Prop} (h : ∀ i, s i → t i) :
    mask s ≤ mask t := by
  have he : mask t - mask s = mask (fun i => t i ∧ ¬ s i) := by
    ext v : 1
    apply lp.ext
    funext i
    change (mask t v i - mask s v i) = _
    by_cases hs : s i
    · simp [hs, h i hs]
    · by_cases ht : t i <;> simp [hs, ht]
  rw [← sub_nonneg, he]
  exact mask_nonneg _

private def included (k : ℕ) (i : Index) : Prop :=
  2 * i.2 + 2 ≤ k ∨ (i.1 i.2 = true ∧ 2 * i.2 + 1 ≤ k)

private def tail (k : ℕ) : Op := (1 / 2 : ℝ) • (1 + mask (included k))

private def link : Op := (1 / 8 : ℝ) • (back + star back)

private def first : Op := (1 / 4 : ℝ) • (1 : Op) + link

private def seq : ℕ → Op
  | 0 => first
  | k + 1 => tail k

private lemma real_smul_star (r : ℝ) (a : Op) : star (r • a) = r • star a := by
  change star ((r : ℂ) • a) = (r : ℂ) • star a
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

private lemma link_sa : IsSelfAdjoint link := by
  unfold IsSelfAdjoint link
  rw [real_smul_star, star_add, star_star, add_comm]

private lemma op_norm_star (a : Op) : ‖star a‖ = ‖a‖ :=
  norm_star (E := Op) a

private lemma link_norm : ‖link‖ ≤ 1 / 4 := by
  rw [link, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have h := norm_add_le back (star back)
  rw [op_norm_star] at h
  linarith [back_norm]

set_option maxHeartbeats 450000 in
private lemma first_bounds : 0 ≤ first ∧ first ≤ (1 / 2 : ℝ) • (1 : Op) := by
  have h₁ := link_sa.neg_algebraMap_norm_le_self
  have h₂ := link_sa.le_algebraMap_norm_self
  simp only [Algebra.algebraMap_eq_smul_one, neg_smul] at h₁ h₂
  have hc : ‖link‖ • (1 : Op) ≤ (1 / 4 : ℝ) • (1 : Op) :=
    by
      rw [← sub_nonneg, ← sub_smul]
      exact real_smul_nonneg _ (sub_nonneg.mpr link_norm) (zero_le_one : (0 : Op) ≤ 1)
  constructor
  · rw [first, ← neg_le_iff_add_nonneg']
    exact (neg_le_neg hc).trans h₁
  · calc
      first ≤ (1 / 4 : ℝ) • (1 : Op) + (1 / 4 : ℝ) • (1 : Op) :=
        add_le_add_right (h₂.trans hc) _
      _ = _ := by rw [← add_smul]; norm_num

private lemma seq_mem (n : ℕ) : seq n ∈ blockAlgebra := by
  have hmask (k : ℕ) : mask (included k) ∈ blockAlgebra :=
    (mem_blockAlgebra _).2 (diag_commute _ _)
  have hb : back ∈ blockAlgebra := (mem_blockAlgebra _).2 back_commute
  cases n with
  | zero =>
    exact add_mem (real_smul_mem _ _ (one_mem _))
      (real_smul_mem _ _ (add_mem hb (star_mem hb)))
  | succ k => exact real_smul_mem _ _ (add_mem (one_mem _) (hmask k))

set_option maxHeartbeats 450000 in
private lemma seq_mono : Monotone seq := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero =>
    change first ≤ tail 0
    apply first_bounds.2.trans
    unfold tail
    apply real_smul_le _ (by norm_num)
    exact le_add_of_nonneg_right (mask_nonneg _)
  | succ n =>
    change tail n ≤ tail (n + 1)
    unfold tail
    apply real_smul_le _ (by norm_num)
    apply add_le_add_right
    apply mask_mono
    intro i hi
    rcases hi with h | ⟨hb, h⟩
    · exact Or.inl (h.trans (Nat.le_succ _))
    · exact Or.inr ⟨hb, h.trans (Nat.le_succ _)⟩

set_option maxHeartbeats 450000 in
private lemma seq_nonneg (n : ℕ) : 0 ≤ seq n := by
  have h0 : (0 : Op) ≤ seq 0 := first_bounds.1
  have hle : seq 0 ≤ seq n := seq_mono (Nat.zero_le n)
  exact le_trans h0 hle

@[simp] private lemma tail_apply (k : ℕ) (v : H) (i : Index) :
    tail k v i = if included k i then v i else (1 / 2 : ℂ) * v i := by
  change (↑(1 / 2 : ℝ) : ℂ) * (v i + mask (included k) v i) = _
  rw [mask_apply]
  by_cases h : included k i <;> simp [h] <;> ring

set_option maxHeartbeats 450000 in
private lemma seq_tendsto (v w : H) :
    Tendsto (fun n => inner ℂ (seq n v) w) atTop (𝓝 (inner ℂ v w)) := by
  apply (tendsto_add_atTop_iff_nat (f := fun n => inner ℂ (seq n v) w) 1).1
  change Tendsto (fun n => inner ℂ (tail n v) w) atTop (𝓝 (inner ℂ v w))
  simp only [lp.inner_eq_tsum]
  have hsum : Summable (fun i : Index => ‖inner ℂ (v i) (w i)‖) :=
    (lp.summable_inner (𝕜 := ℂ) v w).norm
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n i => inner ℂ (tail n v i) (w i))
    (g := fun i => inner ℂ (v i) (w i)) hsum (fun i => ?_) ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 * i.2 + 2)] with k hk
    simp [included, hk]
  · filter_upwards with k i
    rw [tail_apply]
    split
    · exact le_rfl
    · have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
      calc
        ‖inner ℂ ((1 / 2 : ℂ) * v i) (w i)‖
            = ‖w i‖ * (‖(1 / 2 : ℂ)‖ * ‖v i‖) := by
              simp [RCLike.inner_apply, norm_mul]
        _ ≤ ‖w i‖ * ‖v i‖ := by
          gcongr
          exact mul_le_of_le_one_left (norm_nonneg _) hhalf
        _ = _ := by simp [RCLike.inner_apply, norm_mul]

private def cutoff (t : ℝ) : ℝ := min 1 (max 0 (2 * t - 1 / 2))

private lemma cutoff_cont : Continuous cutoff := by
  unfold cutoff
  fun_prop

private lemma cutoff_estimate {t : ℝ} (ht : |t * t - t| ≤ 1 / 2500) :
    cutoff t * cutoff t = cutoff t ∧ |cutoff t - t| ≤ 1 / 1250 := by
  have hh : |t| * |t - 1| ≤ 1 / 2500 := by
    rw [← abs_mul]
    convert ht using 1 <;> ring
  by_cases h : t ≤ 1 / 2
  · have h₁ : 1 / 2 ≤ |t - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h₂ : |t| ≤ 1 / 1250 := by
      nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h₁)]
    have hc : cutoff t = 0 := by
      unfold cutoff
      rw [max_eq_left (by linarith [(abs_le.mp h₂).2]), min_eq_right zero_le_one]
    rw [hc, zero_mul, zero_sub, abs_neg]
    exact ⟨rfl, h₂⟩
  · have h₁ : 1 / 2 ≤ |t| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have h₂ : |t - 1| ≤ 1 / 1250 := by
      nlinarith [mul_nonneg (abs_nonneg (t - 1)) (sub_nonneg.mpr h₁)]
    have hc : cutoff t = 1 := by
      unfold cutoff
      apply min_eq_left
      exact le_trans (by linarith [(abs_le.mp h₂).1]) (le_max_right _ _)
    rw [hc, one_mul, abs_sub_comm]
    exact ⟨rfl, h₂⟩

local instance : ContinuousFunctionalCalculus ℂ Op IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus (A := Op)

set_option maxHeartbeats 450000 in
local instance : ContinuousFunctionalCalculus ℝ Op IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := Op)

local instance : IsometricContinuousFunctionalCalculus ℝ Op IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := Op)

set_option maxHeartbeats 450000 in
private lemma round_projection {N : VonNeumannAlgebra H} {z q : Op}
    (hz : z ∈ N) (hzsa : IsSelfAdjoint z) (hq : IsStarProjection q)
    (hnear : ‖z - q‖ ≤ 1 / 10000) :
    ∃ p ∈ N, IsStarProjection p ∧ ‖p - q‖ ≤ 1 / 100 := by
  have hzn : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ = ‖z - q + q‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hq.norm_le]
  have hid : z * z - z = (z - q) * z + q * (z - q) - (z - q) := by
    simp only [sub_mul, mul_sub, hq.isIdempotentElem.eq]
    abel
  have hdef : ‖z * z - z‖ ≤ 1 / 2500 := by
    rw [hid]
    calc
      _ ≤ ‖(z - q) * z + q * (z - q)‖ + ‖z - q‖ := norm_sub_le _ _
      _ ≤ ‖(z - q) * z‖ + ‖q * (z - q)‖ + ‖z - q‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ ‖z - q‖ * ‖z‖ + ‖q‖ * ‖z - q‖ + ‖z - q‖ := by
        gcongr <;> apply norm_mul_le
      _ ≤ (1 / 10000 : ℝ) * 2 + 1 * (1 / 10000) + 1 / 10000 := by
        gcongr
        exact hq.norm_le
      _ = _ := by norm_num
  have aux (t : ℝ) (ht : t ∈ spectrum ℝ z) : |t * t - t| ≤ 1 / 2500 := by
    have hf : Continuous (fun x : ℝ => x * x - x) := by fun_prop
    have hh := norm_apply_le_norm_cfc (fun x : ℝ => x * x - x) z ht hf.continuousOn hzsa
    have hform : cfc (fun x : ℝ => x * x - x) z = z * z - z := by
      rw [cfc_sub (fun x : ℝ => x * x) (fun x => x) z
        (continuous_id.mul continuous_id).continuousOn continuous_id.continuousOn,
        cfc_mul (fun x : ℝ => x) (fun x => x) z
          continuous_id.continuousOn continuous_id.continuousOn, cfc_id' ℝ z hzsa]
    erw [hform] at hh
    exact hh.trans hdef
  let p := cfc cutoff z
  have hpN : p ∈ N := by
    rw [← VonNeumannAlgebra.commutant_commutant N]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro w hw
    have hzw : Commute z w := (VonNeumannAlgebra.mem_commutant_iff.mp hw) _ hz
    exact (hzw.cfc_real cutoff).symm
  have hp : IsStarProjection p := by
    refine ⟨?_, cfc_predicate cutoff z⟩
    change cfc cutoff z * cfc cutoff z = cfc cutoff z
    rw [← cfc_mul cutoff cutoff z cutoff_cont.continuousOn cutoff_cont.continuousOn]
    exact cfc_congr fun t ht => (cutoff_estimate (aux t ht)).1
  refine ⟨p, hpN, hp, ?_⟩
  have hpz : ‖p - z‖ ≤ 1 / 1250 := by
    change ‖cfc cutoff z - z‖ ≤ _
    have he : cfc (fun x => cutoff x - x) z = cfc cutoff z - z := by
      rw [cfc_sub cutoff (fun x => x) z cutoff_cont.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ z hzsa]
    rw [← he]
    exact norm_cfc_le (by norm_num) fun t ht => (cutoff_estimate (aux t ht)).2
  calc
    ‖p - q‖ = ‖(p - z) + (z - q)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p - z‖ + ‖z - q‖ := norm_add_le _ _
    _ ≤ 1 / 100 := by linarith

private def layer (n : ℕ) : Op := mask (fun i => i.2 = n)

private def bitLayer (n : ℕ) : Op := mask (fun i => i.2 = n ∧ i.1 n = true)

private lemma mask_norm (s : Index → Prop) : ‖mask s‖ ≤ 1 :=
  diag_norm _ _

private lemma mask_proj (s : Index → Prop) : IsStarProjection (mask s) := by
  refine ⟨?_, diag_selfadjoint _ (fun i => by split <;> norm_num)⟩
  change mask s * mask s = mask s
  ext v : 1
  apply lp.ext
  funext i
  by_cases h : s i <;> simp [h]

private lemma tail_increment (n : ℕ) :
    (2 : ℝ) • (seq (2 * n + 3) - seq (2 * n + 1)) = layer n := by
  ext v : 1
  apply lp.ext
  funext i
  change (2 : ℂ) * (tail (2 * n + 2) v i - tail (2 * n) v i) = _
  rw [tail_apply, tail_apply, layer, mask_apply]
  by_cases h : i.2 = n
  · have h₁ : included (2 * n + 2) i := Or.inl (by omega)
    have h₀ : ¬ included (2 * n) i := by unfold included; omega
    simp [h, h₁, h₀]
    ring
  · have hiff : included (2 * n + 2) i ↔ included (2 * n) i := by
      unfold included
      omega
    rw [if_neg h, hiff, sub_self, mul_zero]

private lemma bit_increment (n : ℕ) :
    (2 : ℝ) • (seq (2 * n + 2) - seq (2 * n + 1)) = bitLayer n := by
  ext v : 1
  apply lp.ext
  funext i
  change (2 : ℂ) * (tail (2 * n + 1) v i - tail (2 * n) v i) = _
  rw [tail_apply, tail_apply, bitLayer, mask_apply]
  by_cases h : i.2 = n ∧ i.1 n = true
  · have h₁ : included (2 * n + 1) i := by
      obtain ⟨he, hb⟩ := h
      exact Or.inr ⟨by simpa [he] using hb, by omega⟩
    have h₀ : ¬ included (2 * n) i := by unfold included; omega
    simp [h, h₁, h₀]
    ring
  · have hiff : included (2 * n + 1) i ↔ included (2 * n) i := by
      unfold included
      by_cases he : i.2 = n
      · have hb : i.1 i.2 ≠ true := by
          intro hb
          exact h ⟨he, he ▸ hb⟩
        constructor
        · rintro (hh | ⟨hb', _⟩)
          · omega
          · exact (hb hb').elim
        · rintro (hh | ⟨hb', _⟩)
          · omega
          · exact (hb hb').elim
      · omega
    rw [if_neg h, hiff, sub_self, mul_zero]

private def sa (a : Op) : Op := (1 / 2 : ℝ) • (a + star a)

private lemma sa_selfadjoint (a : Op) : IsSelfAdjoint (sa a) := by
  unfold IsSelfAdjoint sa
  rw [real_smul_star, star_add, star_star, add_comm]

private lemma sa_mem {N : VonNeumannAlgebra H} {a : Op} (ha : a ∈ N) : sa a ∈ N :=
  real_smul_mem _ _ (add_mem ha (star_mem ha))

private lemma sa_le {a t : Op} (ht : IsSelfAdjoint t) :
    ‖sa a - t‖ ≤ ‖a - t‖ := by
  have he : sa a - t = (1 / 2 : ℝ) • ((a - t) + star (a - t)) := by
    rw [star_sub, ht.star_eq, show (a - t) + (star a - t) = (a + star a) - (t + t) by abel,
      smul_sub, ← two_smul ℝ t, smul_smul]
    norm_num [sa]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have ha := norm_add_le (a - t) (star (a - t))
  rw [op_norm_star] at ha
  linarith

private lemma approx_increment {y : ℕ → Op}
    (hy : ∀ n, ‖seq n - y n‖ ≤ 1 / 1000000) (i j : ℕ) :
    ‖(2 : ℝ) • (y j - y i) - (2 : ℝ) • (seq j - seq i)‖ ≤ 1 / 10000 := by
  rw [← smul_sub, show y j - y i - (seq j - seq i) = (seq i - y i) - (seq j - y j) by abel,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith [norm_sub_le (seq i - y i) (seq j - y j), hy i, hy j]

set_option maxHeartbeats 450000 in
private lemma approx_data {N : VonNeumannAlgebra H} {y : ℕ → Op}
    (hymem : ∀ n, y n ∈ N) (hy : ∀ n, ‖seq n - y n‖ ≤ 1 / 1000000) :
    (∃ p : ℕ → Op, (∀ n, p n ∈ N) ∧ (∀ n, IsStarProjection (p n)) ∧
        ∀ n, ‖p n - layer n‖ ≤ 1 / 100) ∧
    (∃ d : ℕ → Op, (∀ n, d n ∈ N) ∧ ∀ n, ‖d n - bitLayer n‖ ≤ 1 / 10000) ∧
    (∃ K ∈ N, ‖K - link‖ ≤ 1 / 10000) := by
  constructor
  · have h (n : ℕ) : ∃ p ∈ N, IsStarProjection p ∧ ‖p - layer n‖ ≤ 1 / 100 := by
      let z := (2 : ℝ) • (y (2 * n + 3) - y (2 * n + 1))
      have hz : z ∈ N := real_smul_mem _ _ (sub_mem (hymem _) (hymem _))
      have hn : ‖z - layer n‖ ≤ 1 / 10000 := by
        rw [← tail_increment]
        exact approx_increment hy _ _
      exact round_projection (sa_mem hz) (sa_selfadjoint z) (mask_proj _)
        ((sa_le (mask_proj _).isSelfAdjoint).trans hn)
    choose p hpm hpp hpn using h
    exact ⟨p, hpm, hpp, hpn⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨fun n => (2 : ℝ) • (y (2 * n + 2) - y (2 * n + 1)), fun n =>
        real_smul_mem _ _ (sub_mem (hymem _) (hymem _)), fun n => ?_⟩
      rw [← bit_increment]
      exact approx_increment hy _ _
    · refine ⟨y 0 - (1 / 4 : ℝ) • (1 : Op),
        sub_mem (hymem 0) (real_smul_mem _ _ (one_mem _)), ?_⟩
      rw [norm_sub_rev]
      change ‖link - (y 0 - (1 / 4 : ℝ) • (1 : Op))‖ ≤ _
      have he : link - (y 0 - (1 / 4 : ℝ) • (1 : Op)) = seq 0 - y 0 := by
        change _ = (1 / 4 : ℝ) • (1 : Op) + link - y 0
        abel
      rw [he]
      exact (hy 0).trans (by norm_num)

@[simp] private lemma e_apply (i j : Index) : e i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [e]
  · simp [e, lp.single_apply_ne _ _ _ h, h]

private lemma equal_on_vec {a b : Op} (h : a = b) (v : H) : a v = b v :=
  congrArg (fun a : Op => a v) h

private lemma commute_vec {a b : Op} (h : Commute a b) (v : H) :
    a (b v) = b (a v) := equal_on_vec h.eq v

private lemma proj_vec {p : Op} (hp : IsStarProjection p) (v : H) :
    p (p v) = p v := equal_on_vec hp.isIdempotentElem.eq v

private lemma vec_error {a b : Op} {c : ℝ} (h : ‖a - b‖ ≤ c) (v : H) :
    ‖a v - b v‖ ≤ c * ‖v‖ :=
  ((a - b).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

private lemma e_error {a b : Op} {c : ℝ} (h : ‖a - b‖ ≤ c) (i : Index) :
    ‖a (e i) - b (e i)‖ ≤ c := by simpa [e_norm] using vec_error h (e i)

private lemma coord_error {v w : H} {c : ℝ} (h : ‖v - w‖ ≤ c) (i : Index) :
    ‖v i - w i‖ ≤ c :=
  (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (v - w) i).trans h

private lemma layer_e (n : ℕ) (b : Bits) : layer n (e (b, n)) = e (b, n) := by
  apply lp.ext
  funext i
  by_cases hi : i = (b, n) <;> simp [layer, hi]

private lemma block_e (b : Bits) (n : ℕ) : block b (e (b, n)) = e (b, n) := by
  apply lp.ext
  funext i
  by_cases hi : i = (b, n) <;> simp [hi]

private lemma block_layer {b : Bits} {n : ℕ} {v : H} (hv : block b v = v) :
    layer n v = v (b, n) • e (b, n) := by
  apply lp.ext
  funext i
  change layer n v i = v (b, n) * e (b, n) i
  by_cases hi : i = (b, n)
  · simp [layer, hi]
  · rw [e_apply, if_neg hi, mul_zero, layer, mask_apply]
    by_cases hn : i.2 = n
    · have hb : i.1 ≠ b := fun he => hi (Prod.ext he hn)
      have hh := congrArg (fun w : H => w i) hv
      simpa [hb, hn] using hh.symm
    · simp [hn]

private lemma line_aux {p : Op} {n : ℕ} {b : Bits} {v : H}
    (hn : ‖p - layer n‖ ≤ 1 / 100) (hv : p v = v) (hb : block b v = v)
    (hzero : v (b, n) = 0) : v = 0 := by
  have hq : layer n v = 0 := by rw [block_layer hb, hzero, zero_smul]
  have h := vec_error hn v
  rw [hv, hq, sub_zero] at h
  exact norm_eq_zero.mp (by linarith [norm_nonneg v])

private lemma vec_close {p : Op} {n : ℕ} (hn : ‖p - layer n‖ ≤ 1 / 100) (b : Bits) :
    ‖p (e (b, n)) - e (b, n)‖ ≤ 1 / 100 := by
  simpa only [layer_e] using e_error hn (b, n)

private lemma vec_coord_nonzero {p : Op} {n : ℕ} (hn : ‖p - layer n‖ ≤ 1 / 100) (b : Bits) :
    p (e (b, n)) (b, n) ≠ 0 := by
  have hc := coord_error (vec_close hn b) (b, n)
  have hei : e (b, n) (b, n) = 1 := by simp
  rw [hei] at hc
  intro hz
  rw [hz, zero_sub, norm_neg, norm_one] at hc
  norm_num at hc

private lemma vec_nonzero {p : Op} {n : ℕ} (hn : ‖p - layer n‖ ≤ 1 / 100) (b : Bits) :
    p (e (b, n)) ≠ 0 := by
  intro h
  exact vec_coord_nonzero hn b (congrArg (fun w : H => w (b, n)) h)

private lemma vec_norm_bounds {p : Op} {n : ℕ} (hp : IsStarProjection p)
    (hn : ‖p - layer n‖ ≤ 1 / 100) (b : Bits) :
    99 / 100 ≤ ‖p (e (b, n))‖ ∧ ‖p (e (b, n))‖ ≤ 1 := by
  constructor
  · have hh := norm_add_le (e (b, n) - p (e (b, n))) (p (e (b, n)))
    rw [sub_add_cancel, norm_sub_rev (e (b, n)), e_norm] at hh
    linarith [vec_close hn b]
  · have hh := p.le_opNorm (e (b, n))
    rw [e_norm, mul_one] at hh
    exact hh.trans hp.norm_le

private lemma line_span {p : Op} {n : ℕ} {b : Bits} {w : H}
    (hp : IsStarProjection p) (hn : ‖p - layer n‖ ≤ 1 / 100)
    (hc : Commute (block b) p) (hw : p w = w) (hb : block b w = w) :
    ∃ c : ℂ, w = c • p (e (b, n)) := by
  let v := p (e (b, n))
  let c := w (b, n) / v (b, n)
  have he : block b v = v := by rw [show block b v = p (block b (e (b, n))) from commute_vec hc _, block_e]
  have hfix : p v = v := proj_vec hp _
  refine ⟨c, sub_eq_zero.mp (line_aux (b := b) hn ?_ ?_ ?_)⟩
  · rw [map_sub, map_smul, hw, hfix]
  · rw [map_sub, map_smul, hb, he]
  · change w (b, n) - c * v (b, n) = 0
    rw [div_mul_cancel₀ _ (vec_coord_nonzero hn b), sub_self]

set_option maxHeartbeats 450000 in
private lemma compress_error {p q P Q a A : Op}
    (hp : ‖p - P‖ ≤ 1 / 100) (hq : ‖q - Q‖ ≤ 1 / 100)
    (hP : ‖P‖ ≤ 1) (hq' : ‖q‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (ha : ‖a - A‖ ≤ 1 / 10000) : ‖p * a * q - P * A * Q‖ ≤ 1 / 25 := by
  have han : ‖a‖ ≤ 2 := by
    have hh := norm_add_le (a - A) A
    rw [sub_add_cancel] at hh
    linarith
  have he : p * a * q - P * A * Q =
      (p - P) * a * q + P * (a - A) * q + P * A * (q - Q) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  have h₁ : ‖(p - P) * a * q‖ ≤ (1 / 100 : ℝ) * 2 * 1 := by
    calc
      _ ≤ ‖(p - P) * a‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ ‖p - P‖ * ‖a‖ * ‖q‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by gcongr
  have h₂ : ‖P * (a - A) * q‖ ≤ (1 : ℝ) * (1 / 10000) * 1 := by
    calc
      _ ≤ ‖P * (a - A)‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ ‖P‖ * ‖a - A‖ * ‖q‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by gcongr
  have h₃ : ‖P * A * (q - Q)‖ ≤ (1 : ℝ) * 1 * (1 / 100) := by
    calc
      _ ≤ ‖P * A‖ * ‖q - Q‖ := norm_mul_le _ _
      _ ≤ ‖P‖ * ‖A‖ * ‖q - Q‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by gcongr
  linarith [norm_add_le ((p - P) * a * q + P * (a - A) * q) (P * A * (q - Q)),
    norm_add_le ((p - P) * a * q) (P * (a - A) * q)]

private lemma bit_exact (b : Bits) (n : ℕ) :
    (layer n * bitLayer n * layer n) (e (b, n)) =
      if b n = true then e (b, n) else 0 := by
  apply lp.ext
  funext i
  by_cases hi : i = (b, n) <;> by_cases hb : b n = true <;>
    simp [layer, bitLayer, hi, hb]

private lemma link_coord (b : Bits) (n : ℕ) :
    link (e (b, n + 1)) (b, n) = (1 / 8 : ℂ) := by
  have hstar : star back (e (b, n + 1)) (b, n) = 0 := by
    have h := ContinuousLinearMap.adjoint_inner_right back (e (b, n)) (e (b, n + 1))
    rw [← ContinuousLinearMap.star_eq_adjoint] at h
    have hne : (b, n + 1 + 1) ≠ (b, n) := by
      intro he
      have hh := (Prod.mk.inj he).2
      omega
    simpa [e, lp.inner_single_left, lp.inner_single_right, next, Pi.single_eq_of_ne hne] using h
  change (↑(1 / 8 : ℝ) : ℂ) *
    (back (e (b, n + 1)) (b, n) + star back (e (b, n + 1)) (b, n)) = _
  simp [hstar, next]

private lemma backward_nonzero {p q K : Op} {n : ℕ}
    (hp : ‖p - layer n‖ ≤ 1 / 100) (hq : ‖q - layer (n + 1)‖ ≤ 1 / 100)
    (hpp : IsStarProjection q) (hK : ‖K - link‖ ≤ 1 / 10000) (b : Bits) :
    (p * K * q) (e (b, n + 1)) ≠ 0 := by
  have hc := compress_error hp hq (mask_norm _) hpp.norm_le (link_norm.trans (by norm_num)) hK
  have hh := coord_error (e_error hc (b, n + 1)) (b, n)
  have he : (layer n * link * layer (n + 1)) (e (b, n + 1)) (b, n) = (1 / 8 : ℂ) := by
    change layer n (link (layer (n + 1) (e (b, n + 1)))) (b, n) = _
    rw [layer_e]
    simpa [layer] using link_coord b n
  intro hz
  rw [hz, he] at hh
  norm_num at hh

private lemma scalar_bit {p d : Op} {n : ℕ}
    (hp : IsStarProjection p) (hpn : ‖p - layer n‖ ≤ 1 / 100)
    (hd : ‖d - bitLayer n‖ ≤ 1 / 10000) {b : Bits} {c : ℂ}
    (he : (p * d * p) (e (b, n)) = c • p (e (b, n))) :
    (b n = false → ‖c‖ ≤ 1 / 10) ∧ (b n = true → 9 / 10 ≤ ‖c‖) := by
  have h := e_error (compress_error hpn hpn (mask_norm _) hp.norm_le (mask_norm _) hd) (b, n)
  change ‖(p * d * p) (e (b, n)) - (layer n * bitLayer n * layer n) (e (b, n))‖ ≤ _ at h
  rw [he, bit_exact b n] at h
  obtain ⟨hlo, hhi⟩ := vec_norm_bounds hp hpn b
  constructor
  · intro hb
    simp [hb, norm_smul] at h
    nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hlo)]
  · intro hb
    simp only [hb, if_true] at h
    have hh := norm_add_le (e (b, n) - c • p (e (b, n))) (c • p (e (b, n)))
    rw [sub_add_cancel, norm_sub_rev (e (b, n)), e_norm, norm_smul] at hh
    nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hhi)]

private lemma compressed_span {N : VonNeumannAlgebra H} (hN : N ≤ blockAlgebra)
    {p a q : Op} {n : ℕ} (hpm : p ∈ N) (ham : a ∈ N) (hqm : q ∈ N)
    (hpp : IsStarProjection p) (hpn : ‖p - layer n‖ ≤ 1 / 100) {b : Bits} {v : H}
    (hb : block b v = v) :
    ∃ c : ℂ, (p * a * q) v = c • p (e (b, n)) := by
  apply line_span hpp hpn ((mem_blockAlgebra p).mp (hN hpm) b)
  · change p (p (a (q v))) = p (a (q v))
    exact proj_vec hpp _
  · rw [commute_vec ((mem_blockAlgebra _).mp (hN (mul_mem (mul_mem hpm ham) hqm)) b), hb]

set_option maxHeartbeats 450000 in
private lemma offBlock_zero {N : VonNeumannAlgebra H} (hN : N ≤ blockAlgebra)
    {p d : ℕ → Op} (hpm : ∀ n, p n ∈ N) (hdm : ∀ n, d n ∈ N)
    (hpp : ∀ n, IsStarProjection (p n)) (hpn : ∀ n, ‖p n - layer n‖ ≤ 1 / 100)
    (hdn : ∀ n, ‖d n - bitLayer n‖ ≤ 1 / 10000)
    {K : Op} (hKm : K ∈ N) (hKn : ‖K - link‖ ≤ 1 / 10000)
    {u : Op} (hu : u ∈ N.commutant) {b c : Bits} (hbc : b ≠ c) :
    block c (u (p 0 (e (b, 0)))) = 0 := by
  have hcU (a : Op) (ha : a ∈ N) : Commute a u := VonNeumannAlgebra.mem_commutant_iff.mp hu a ha
  have hcB (a : Op) (ha : a ∈ N) (x : Bits) : Commute (block x) a :=
    (mem_blockAlgebra _).mp (hN ha) x
  let v (b : Bits) (n : ℕ) := p n (e (b, n))
  let w (n : ℕ) := block c (u (v b n))
  have hs : ∃ n, b n ≠ c n := by
    by_contra! h
    exact hbc (funext h)
  obtain ⟨n, hn⟩ := hs
  have hzero : w n = 0 := by
    let D := p n * d n * p n
    have hDm : D ∈ N := mul_mem (mul_mem (hpm _) (hdm _)) (hpm _)
    obtain ⟨scalarB, hScalarB⟩ := compressed_span hN (hpm n) (hdm n) (hpm n) (hpp n) (hpn n) (block_e b n)
    obtain ⟨μ, hμ⟩ := compressed_span hN (hpm n) (hdm n) (hpm n) (hpp n) (hpn n) (block_e c n)
    have hD (x : Bits) : D (v x n) = D (e (x, n)) := by
      change p n (d n (p n (p n (e (x, n))))) = p n (d n (p n (e (x, n))))
      rw [proj_vec (hpp n)]
    have hScalarBV : D (v b n) = scalarB • v b n := (hD b).trans hScalarB
    have hμv : D (v c n) = μ • v c n := (hD c).trans hμ
    have hdiff : scalarB ≠ μ := by
      have hl := scalar_bit (hpp n) (hpn n) (hdn n) hScalarB
      have hm := scalar_bit (hpp n) (hpn n) (hdn n) hμ
      intro he
      subst μ
      cases hb : b n <;> cases hc : c n
      · exact hn (hb.trans hc.symm)
      · linarith [hl.1 hb, hm.2 hc]
      · linarith [hl.2 hb, hm.1 hc]
      · exact hn (hb.trans hc.symm)
    have hwfix : p n (w n) = w n := by
      change p n (block c (u (v b n))) = _
      rw [← commute_vec (hcB _ (hpm _) c), commute_vec (hcU _ (hpm _)), proj_vec (hpp n)]
    have hwblock : block c (w n) = w n := proj_vec (block_proj c) _
    obtain ⟨r, hr⟩ := line_span (hpp n) (hpn n) (hcB _ (hpm _) c) hwfix hwblock
    have hD₁ : D (w n) = scalarB • w n := by
      change D (block c (u (v b n))) = _
      rw [← commute_vec (hcB _ hDm c), commute_vec (hcU _ hDm), hScalarBV, map_smul, map_smul]
    have hD₂ : D (w n) = μ • w n := by
      have hr' : w n = r • v c n := hr
      rw [hr', map_smul, hμv, smul_comm r μ]
    have hsmul : (scalarB - μ) • w n = 0 := by
      rw [sub_smul, ← hD₁, ← hD₂, sub_self]
    exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hdiff)
  have down (m : ℕ) (hz : w (m + 1) = 0) : w m = 0 := by
    let A := p m * K * p (m + 1)
    have hAm : A ∈ N := mul_mem (mul_mem (hpm _) hKm) (hpm _)
    obtain ⟨a, ha⟩ := compressed_span hN (hpm m) hKm (hpm (m + 1)) (hpp m) (hpn m) (block_e b (m + 1))
    have hA : A (v b (m + 1)) = A (e (b, m + 1)) := by
      change p m (K (p (m + 1) (p (m + 1) (e (b, m + 1))))) =
        p m (K (p (m + 1) (e (b, m + 1))))
      rw [proj_vec (hpp (m + 1))]
    have ha' : A (v b (m + 1)) = a • v b m := hA.trans ha
    have hane : a ≠ 0 := by
      intro he
      exact backward_nonzero (hpn m) (hpn (m + 1)) (hpp (m + 1)) hKn b (by simpa [he] using ha)
    have hsmul : a • w m = 0 := by
      calc
        a • w m = block c (u (A (v b (m + 1)))) := by rw [ha', map_smul, map_smul]
        _ = A (w (m + 1)) := by rw [← commute_vec (hcU _ hAm), commute_vec (hcB _ hAm c)]
        _ = 0 := by rw [hz, map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hane
  have back_to_zero (m : ℕ) : w m = 0 → w 0 = 0 := by
    induction m with
    | zero => exact id
    | succ m ih => exact fun hm => ih (down m hm)
  exact back_to_zero n hzero

private lemma block_orth {b c : Bits} (h : b ≠ c) : block b * block c = 0 := by
  ext v : 1
  apply lp.ext
  funext i
  change block b (block c v) i = 0
  by_cases hb : i.1 = b
  · have hc : i.1 ≠ c := hb ▸ h
    simp [hb, h]
  · simp [hb]

set_option maxHeartbeats 450000 in
private lemma no_countable {N : VonNeumannAlgebra H} (hN : N ≤ blockAlgebra)
    (hc : OMA.S_mo_243711.CountablyDecomposable N)
    {y : ℕ → Op} (hymem : ∀ n, y n ∈ N) (hy : ∀ n, ‖seq n - y n‖ ≤ 1 / 1000000) :
    False := by
  obtain ⟨⟨p, hpm, hpp, hpn⟩, ⟨d, hdm, hdn⟩, K, hKm, hKn⟩ := approx_data hymem hy
  let q (b : Bits) := block b * p 0
  have hcomm (b : Bits) : Commute (block b) (p 0) := (mem_blockAlgebra _).mp (hN (hpm 0)) b
  have hqproj (b : Bits) : IsStarProjection (q b) := (block_proj b).mul (hpp 0) (hcomm b)
  have hvb (b : Bits) : block b (p 0 (e (b, 0))) = p 0 (e (b, 0)) := by
    rw [commute_vec (hcomm b), block_e]
  have hqne (b : Bits) : q b ≠ 0 := by
    intro he
    have hh := equal_on_vec he (e (b, 0))
    change block b (p 0 (e (b, 0))) = 0 at hh
    exact vec_nonzero (hpn 0) b ((hvb b).symm.trans hh)
  have hqmem (b : Bits) : q b ∈ N := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff (hqproj b) N).2
    intro u hu
    apply (Module.End.mem_invtSubmodule _).2
    rintro _ ⟨z, rfl⟩
    change u (block b (p 0 z)) ∈ (q b).range
    have hp : p 0 (block b (p 0 z)) = block b (p 0 z) := by
      rw [← commute_vec (hcomm b), proj_vec (hpp 0)]
    have hb : block b (block b (p 0 z)) = block b (p 0 z) := proj_vec (block_proj b) _
    obtain ⟨r, hr⟩ := line_span (hpp 0) (hpn 0) (hcomm b) hp hb
    let v := p 0 (e (b, 0))
    have hp' : p 0 (u v) = u v := by
      have hh : Commute (p 0) u := VonNeumannAlgebra.mem_commutant_iff.mp hu _ (hpm 0)
      rw [commute_vec hh, show p 0 v = v from proj_vec (hpp 0) _]
    have hb' : block b (u v) = u v := by
      apply lp.ext
      funext i
      rw [block_apply]
      by_cases hi : i.1 = b
      · rw [if_pos hi]
      · rw [if_neg hi]
        have hz : block i.1 (u v) = 0 :=
          offBlock_zero hN hpm hdm hpp hpn hdn hKm hKn hu (fun h => hi h.symm)
        have hzi := congrArg (fun w : H => w i) hz
        simpa using hzi.symm
    refine ⟨u (block b (p 0 z)), ?_⟩
    change block b (p 0 (u (block b (p 0 z)))) = u (block b (p 0 z))
    rw [hr, map_smul, map_smul, map_smul, hp', hb']
  have horth (b c : Bits) (h : b ≠ c) : q b * q c = 0 := by
    change (block b * p 0) * (block c * p 0) = 0
    rw [mul_assoc, ← mul_assoc (p 0), (hcomm c).symm.eq, mul_assoc (block c),
      ← mul_assoc (block b), block_orth h, zero_mul]
  have hinj : Function.Injective q := by
    intro b c he
    by_contra h
    have hh := horth b c h
    rw [← he, (hqproj b).isIdempotentElem.eq] at hh
    exact hqne b hh
  have hcount : (Set.range q).Countable := hc (Set.range q) (by
    rintro _ ⟨b, rfl⟩
    exact ⟨hqmem b, hqproj b, hqne b⟩) (by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    exact horth b c (fun he => h (congrArg q he)))
  haveI : Uncountable Bits := uncountable_iff_forall_not_surjective.mpr (by
    intro f hf
    obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
    have he := congrFun hn n
    change f n n = !(f n n) at he
    exact (show ∀ x : Bool, x ≠ !x by decide) _ he)
  letI : Countable (Set.range q) := hcount.to_subtype
  exact not_countable (α := Bits)
    ((show Function.Injective (fun b => (⟨q b, ⟨b, rfl⟩⟩ : Set.range q)) from
      fun _ _ h => hinj (congrArg Subtype.val h)).countable)

end MO243711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243711.main) := by
  intro h
  obtain ⟨N, hN, hcount, y, hymem, hy⟩ :=
    h MO243711.H MO243711.blockAlgebra MO243711.seq MO243711.seq_mem MO243711.seq_nonneg
      MO243711.seq_mono MO243711.seq_tendsto (1 / 1000000) (by norm_num)
  exact MO243711.no_countable hN hcount hymem hy
