import OMAStatements.S_mo_328252

open Filter
open scoped TensorProduct Topology

namespace OMA.S_mo_328252

section TensorEstimates

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {α : NNReal}

@[simp] private theorem tensorPair_tmul
    (l : LittleSpace α X →ₗ[ℝ] ℝ) (m : LittleSpace α Y →ₗ[ℝ] ℝ)
    (f : LittleSpace α X) (g : LittleSpace α Y) :
    TensorPair l m (f ⊗ₜ g) = l f * m g := by
  simp [TensorPair]

private theorem little_holder_bound [CompactSpace X] (f : LittleSpace α X) :
    ∃ C : NNReal, HolderWith C α f.1 ∧ ∀ x, |f.1 x| ≤ C := by
  have h : Little α f.1 := f.2
  have hc : Continuous f.1 := continuous_iff_continuousAt.mpr <| fun x => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hv⟩ := h (ε / 2) (by linarith)
    refine ⟨min δ 1, lt_min hδ one_pos, fun y hy => ?_⟩
    have hr : dist y x ^ (α : ℝ) ≤ 1 := by
      rw [← Real.one_rpow (α : ℝ)]
      exact Real.rpow_le_rpow dist_nonneg (hy.le.trans (min_le_right δ 1)) α.coe_nonneg
    rw [Real.dist_eq]
    exact (hv y x (hy.trans_le (min_le_left δ 1))).trans_lt
      ((mul_le_of_le_one_right (by linarith) hr).trans_lt (by linarith))
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hc.abs.continuousOn
  have hsup (x : X) : |f.1 x| ≤ B := hB ⟨x, Set.mem_univ x, rfl⟩
  obtain ⟨δ, hδ, hv⟩ := h 1 one_pos
  let C : NNReal := ⟨max 1 (max B (2 * B / δ ^ (α : ℝ))), le_max_of_le_left zero_le_one⟩
  have hC1 : 1 ≤ (C : ℝ) := le_max_left _ _
  have hCB : B ≤ (C : ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hCD : 2 * B / δ ^ (α : ℝ) ≤ (C : ℝ) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hδ' : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
  refine ⟨C, ?_, fun x => (hsup x).trans hCB⟩
  have hl (x y : X) : dist (f.1 x) (f.1 y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
    rw [Real.dist_eq]
    by_cases hxy : dist x y < δ
    · exact (hv x y hxy).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
    · have hr := Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) α.coe_nonneg
      calc
        _ ≤ |f.1 x| + |f.1 y| := abs_sub _ _
        _ ≤ 2 * B := by linarith [hsup x, hsup y]
        _ ≤ (C : ℝ) * δ ^ (α : ℝ) := (div_le_iff₀ hδ').mp hCD
        _ ≤ _ := mul_le_mul_of_nonneg_left hr C.coe_nonneg
  intro x y
  simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact_mod_cast hl x y

private theorem epsBound_exists [CompactSpace X] [CompactSpace Y] (z : AlgebraicTensor α X Y) :
    ∃ B : ℝ, 0 ≤ B ∧ EpsBound B z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, le_rfl, fun l m _ _ => by simp⟩
  | tmul f g =>
    obtain ⟨C, hf, hfs⟩ := little_holder_bound f
    obtain ⟨D, hg, hgs⟩ := little_holder_bound g
    refine ⟨C * D, by positivity, fun l m hl hm => ?_⟩
    rw [tensorPair_tmul, abs_mul]
    exact mul_le_mul (hl f C hf hfs) (hm g D hg hgs) (abs_nonneg _) C.coe_nonneg
  | add z w hz hw =>
    obtain ⟨A, hA, hza⟩ := hz
    obtain ⟨B, hB, hwb⟩ := hw
    refine ⟨A + B, add_nonneg hA hB, fun l m hl hm => ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hza l m hl hm) (hwb l m hl hm))

private theorem epsCauchy_tailBound [CompactSpace X] [CompactSpace Y]
    {z : ℕ → AlgebraicTensor α X Y} (hz : EpsCauchy z) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ k ≥ N, EpsBound B (z k) := by
  obtain ⟨N, hN⟩ := hz 1 one_pos
  obtain ⟨B, hB, hbound⟩ := epsBound_exists (z N)
  refine ⟨1 + B, N, by positivity, fun k hk l m hl hm => ?_⟩
  have h := hN k hk N le_rfl l m hl hm
  rw [map_sub] at h
  calc
    |TensorPair l m (z k)| ≤
        |TensorPair l m (z k) - TensorPair l m (z N)| + |TensorPair l m (z N)| := by
      simpa using abs_sub_le (TensorPair l m (z k)) (TensorPair l m (z N)) 0
    _ ≤ 1 + B := add_le_add h (hbound l m hl hm)

private noncomputable def increment (x₀ x₁ : X) : LittleSpace α X →ₗ[ℝ] ℝ :=
  (dist x₁ x₀ ^ (α : ℝ))⁻¹ • (evalAt x₁ - evalAt x₀)

private theorem increment_dualUnit (x₀ x₁ : X) (hd : 0 < dist x₁ x₀) :
    DualUnit (increment (α := α) x₀ x₁) := by
  intro f C hf _
  have hp : 0 < dist x₁ x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  have h := hf.dist_le x₁ x₀
  rw [Real.dist_eq] at h
  change |(dist x₁ x₀ ^ (α : ℝ))⁻¹ * (f.1 x₁ - f.1 x₀)| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul, div_le_iff₀ hp]
  exact h

private def mixed (F : X × Y → ℝ) (x₀ x₁ : X) (y₀ y₁ : Y) : ℝ :=
  F (x₁, y₁) - F (x₁, y₀) - F (x₀, y₁) + F (x₀, y₀)

private theorem mixed_tensorPair (z : AlgebraicTensor α X Y)
    (x₀ x₁ : X) (y₀ y₁ : Y) :
    TensorPair (increment x₀ x₁) (increment y₀ y₁) z =
      ((dist x₁ x₀ ^ (α : ℝ))⁻¹ * (dist y₁ y₀ ^ (α : ℝ))⁻¹) *
        mixed (fun p => TensorPair (evalAt p.1) (evalAt p.2) z) x₀ x₁ y₀ y₁ := by
  induction z using TensorProduct.induction_on with
  | zero => simp [mixed]
  | tmul f g =>
    simp only [tensorPair_tmul, mixed, increment]
    change (_ * (f.1 x₁ - f.1 x₀)) * (_ * (g.1 y₁ - g.1 y₀)) =
      _ * (f.1 x₁ * g.1 y₁ - f.1 x₁ * g.1 y₀ - f.1 x₀ * g.1 y₁ + f.1 x₀ * g.1 y₀)
    ring
  | add z w hz hw =>
    simp only [map_add, hz, hw, mixed]
    ring

private theorem mixed_limit_bound {F : X × Y → ℝ} {z : ℕ → AlgebraicTensor α X Y}
    {M h : ℝ} {N : ℕ} (bound : ∀ k ≥ N, EpsBound M (z k))
    (pointwise : ∀ x y, Tendsto (fun k => TensorPair (evalAt x) (evalAt y) (z k)) atTop
      (𝓝 (F (x, y))))
    {x₀ x₁ : X} {y₀ y₁ : Y} (hx : dist x₁ x₀ = h) (hy : dist y₁ y₀ = h) (hh : 0 < h) :
    |mixed F x₀ x₁ y₀ y₁| ≤ M * h ^ (2 * (α : ℝ)) := by
  have hi := increment_dualUnit (α := α) x₀ x₁ (hx.symm ▸ hh)
  have hj := increment_dualUnit (α := α) y₀ y₁ (hy.symm ▸ hh)
  have hpower : h ^ (α : ℝ) * h ^ (α : ℝ) = h ^ (2 * (α : ℝ)) := by
    rw [← Real.rpow_add_of_nonneg hh.le α.coe_nonneg α.coe_nonneg, two_mul]
  have eventuallyBound : ∀ᶠ k in atTop,
      |mixed (fun p => TensorPair (evalAt p.1) (evalAt p.2) (z k)) x₀ x₁ y₀ y₁| ≤
        M * h ^ (2 * (α : ℝ)) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    have hb := bound k hk _ _ hi hj
    rw [mixed_tensorPair, hx, hy, ← mul_inv, hpower, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (h ^ (2 * (α : ℝ)))⁻¹),
      ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hh _)] at hb
    exact hb
  have hlim : Tendsto
      (fun k => mixed (fun p => TensorPair (evalAt p.1) (evalAt p.2) (z k)) x₀ x₁ y₀ y₁)
      atTop (𝓝 (mixed F x₀ x₁ y₀ y₁)) :=
    (((pointwise x₁ y₁).sub (pointwise x₁ y₀)).sub
      (pointwise x₀ y₁)).add (pointwise x₀ y₀)
  exact le_of_tendsto hlim.abs eventuallyBound

end TensorEstimates

section Counterexample

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private noncomputable def radial (β : ℝ) (x₀ : X) (y₀ : Y) (p : X × Y) : ℝ :=
  |dist p.1 x₀ - dist p.2 y₀| ^ β

private theorem abs_rpow_sub_le {β u v : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |u ^ β - v ^ β| ≤ |u - v| ^ β := by
  have upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ β - b ^ β ≤ |a - b| ^ β := by
    have hab : a ≤ |a - b| + b := by linarith [le_abs_self (a - b)]
    have hp := Real.rpow_le_rpow ha hab hβ
    have hs := Real.rpow_add_le_add_rpow (abs_nonneg (a - b)) hb hβ hβ1
    linarith
  rw [abs_le]
  refine ⟨?_, upper u v hu hv⟩
  have h := upper v u hv hu
  rw [abs_sub_comm v u] at h
  linarith

private theorem radial_little {α : NNReal} {β : ℝ} (hαβ : (α : ℝ) < β) (hβ : β ≤ 1)
    (x₀ : X) (y₀ : Y) : Little α (radial β x₀ y₀) := by
  have hβ0 : 0 ≤ β := α.coe_nonneg.trans hαβ.le
  have hgap : 0 < β - (α : ℝ) := sub_pos.mpr hαβ
  intro ε hε
  let scale := ε / 2 ^ β
  have hscale : 0 < scale := by dsimp [scale]; positivity
  refine ⟨scale ^ (β - (α : ℝ))⁻¹, Real.rpow_pos_of_pos hscale _, fun p q hpq => ?_⟩
  have hradial :
      abs (|dist p.1 x₀ - dist p.2 y₀| - |dist q.1 x₀ - dist q.2 y₀|) ≤
        2 * dist p q := by
    calc
      _ ≤ |(dist p.1 x₀ - dist p.2 y₀) - (dist q.1 x₀ - dist q.2 y₀)| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ = |(dist p.1 x₀ - dist q.1 x₀) - (dist p.2 y₀ - dist q.2 y₀)| := by ring_nf
      _ ≤ |dist p.1 x₀ - dist q.1 x₀| + |dist p.2 y₀ - dist q.2 y₀| := abs_sub _ _
      _ ≤ dist p.1 q.1 + dist p.2 q.2 := add_le_add (abs_dist_sub_le ..) (abs_dist_sub_le ..)
      _ ≤ 2 * dist p q := by
        rw [Prod.dist_eq, two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hsmall : dist p q ^ (β - (α : ℝ)) ≤ scale := by
    have h := Real.rpow_le_rpow dist_nonneg hpq.le hgap.le
    rwa [Real.rpow_inv_rpow hscale.le hgap.ne'] at h
  have hsplit : dist p q ^ β =
      dist p q ^ (β - (α : ℝ)) * dist p q ^ (α : ℝ) := by
    rw [← Real.rpow_add_of_nonneg dist_nonneg hgap.le α.coe_nonneg, sub_add_cancel]
  calc
    _ ≤ abs (|dist p.1 x₀ - dist p.2 y₀| - |dist q.1 x₀ - dist q.2 y₀|) ^ β :=
      abs_rpow_sub_le hβ0 hβ (abs_nonneg _) (abs_nonneg _)
    _ ≤ (2 * dist p q) ^ β := Real.rpow_le_rpow (abs_nonneg _) hradial hβ0
    _ = 2 ^ β * (dist p q ^ (β - (α : ℝ)) * dist p q ^ (α : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, hsplit]
    _ ≤ 2 ^ β * (scale * dist p q ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (by positivity))
        (by positivity)
    _ = _ := by
      dsimp [scale]
      field_simp

private theorem radial_mixed {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    {x₀ x₁ : X} {y₀ y₁ : Y} (hx : dist x₁ x₀ = h) (hy : dist y₁ y₀ = h) :
    |mixed (radial β x₀ y₀) x₀ x₁ y₀ y₁| = 2 * h ^ β := by
  simp only [mixed, radial, hx, hy, dist_self, sub_self, abs_zero, Real.zero_rpow hβ.ne',
    sub_zero, zero_sub, abs_neg, abs_of_nonneg hh.le, add_zero]
  rw [abs_of_nonpos (by linarith [Real.rpow_nonneg hh.le β] : -(h ^ β) - h ^ β ≤ 0)]
  ring

private theorem has_nearby_point {m : ℕ} (hm : 0 < m) {U : Set (Euclidean m)}
    {a : Euclidean m} (ha : a ∈ U) {r h : ℝ} (hr : Metric.ball a r ⊆ U)
    (hh : 0 < h) (hhr : h < r) :
    ∃ x : closure U, dist x (⟨a, subset_closure ha⟩ : closure U) = h := by
  let v : Euclidean m := EuclideanSpace.single (⟨0, hm⟩ : Fin m) 1
  let b := a + h • v
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single]
  have hb : dist b a = h := by
    simp [b, dist_eq_norm, norm_smul, hv, abs_of_pos hh]
  have hbU : b ∈ U := hr (show dist b a < r from hb.trans_lt hhr)
  exact ⟨⟨b, subset_closure hbU⟩, hb⟩

private theorem radial_not_in_completion {α : NNReal} {β : ℝ}
    (hβ : 0 < β) (hgap : β < 2 * (α : ℝ))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {U : Set (Euclidean m)} {V : Set (Euclidean n)}
    (hU : IsOpen U) (hV : IsOpen V) (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {a : Euclidean m} {b : Euclidean n} (ha : a ∈ U) (hb : b ∈ V) :
    ¬ InInjectiveCompletion α
        (radial β (⟨a, subset_closure ha⟩ : closure U) (⟨b, subset_closure hb⟩ : closure V)) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hUb.isCompact_closure
  have : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hVb.isCompact_closure
  rintro ⟨z, hz, hpoint⟩
  obtain ⟨M, N, hM, hbound⟩ := epsCauchy_tailBound hz
  obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨s, hs, hballV⟩ := Metric.isOpen_iff.mp hV b hb
  let gap := 2 * (α : ℝ) - β
  have hg : 0 < gap := sub_pos.mpr hgap
  have hscale : 0 < (M + 1)⁻¹ := by positivity
  let h := min (min (r / 2) (s / 2)) ((M + 1)⁻¹ ^ gap⁻¹)
  have hh : 0 < h := lt_min (lt_min (by positivity) (by positivity))
    (Real.rpow_pos_of_pos hscale _)
  have hhr : h < r := (min_le_left ..).trans_lt
    ((min_le_left ..).trans_lt (by linarith))
  have hhs : h < s := (min_le_left ..).trans_lt
    ((min_le_right ..).trans_lt (by linarith))
  obtain ⟨x, hx⟩ := has_nearby_point hm ha hballU hh hhr
  obtain ⟨y, hy⟩ := has_nearby_point hn hb hballV hh hhs
  have hmix := mixed_limit_bound hbound hpoint hx hy hh
  rw [radial_mixed hβ hh hx hy] at hmix
  have hsplit : h ^ (2 * (α : ℝ)) = h ^ gap * h ^ β := by
    rw [← Real.rpow_add_of_nonneg hh.le hg.le hβ.le]
    congr 1
    exact (sub_add_cancel _ _).symm
  rw [hsplit, ← mul_assoc, mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hh _)] at hmix
  have hpower : h ^ gap ≤ (M + 1)⁻¹ := by
    have hle := Real.rpow_le_rpow hh.le (min_le_right .. : h ≤ (M + 1)⁻¹ ^ gap⁻¹) hg.le
    rwa [Real.rpow_inv_rpow hscale.le hg.ne'] at hle
  have hlt : M * (M + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity : 0 < M + 1)]
    linarith
  exact (not_lt_of_ge hmix) ((mul_le_mul_of_nonneg_left hpower hM).trans_lt (hlt.trans (by norm_num)))

private theorem counterexample_exists {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {U : Set (Euclidean m)} {V : Set (Euclidean n)}
    (hU : IsOpen U) (hV : IsOpen V) (hneU : U.Nonempty) (hneV : V.Nonempty)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {α : NNReal} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ F : (closure U) × (closure V) → ℝ, Little α F ∧ ¬ InInjectiveCompletion α F := by
  obtain ⟨a, ha⟩ := hneU
  obtain ⟨b, hb⟩ := hneV
  have hpos : 0 < (α : ℝ) := by exact_mod_cast hα0
  have hlt : (α : ℝ) < 1 := by exact_mod_cast hα1
  let β := ((α : ℝ) + min (2 * (α : ℝ)) 1) / 2
  have hαβ : (α : ℝ) < β := by
    have hmin : (α : ℝ) < min (2 * (α : ℝ)) 1 := lt_min (by linarith) hlt
    dsimp [β]
    linarith
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    linarith [min_le_right (2 * (α : ℝ)) (1 : ℝ)]
  have hβ2 : β < 2 * (α : ℝ) := by
    dsimp [β]
    linarith [min_le_left (2 * (α : ℝ)) (1 : ℝ)]
  exact ⟨radial β ⟨a, subset_closure ha⟩ ⟨b, subset_closure hb⟩,
    radial_little hαβ hβ1 _ _,
    radial_not_in_completion (hpos.trans hαβ) hβ2 hm hn hU hV hUb hVb ha hb⟩

end Counterexample

end OMA.S_mo_328252

open OMA.S_mo_328252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328252.main) := by
  intro h
  let U : Set (Euclidean 1) := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball
  have h0 : (0 : Euclidean 1) ∈ U := Metric.mem_ball_self one_pos
  let α : NNReal := 3 / 4
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  obtain ⟨F, hF, hnot⟩ :=
    counterexample_exists (by omega) (by omega) hU hU ⟨0, h0⟩ ⟨0, h0⟩ hUb hUb hα0 hα1
  exact hnot (h 1 1 (by omega) (by omega) U U hU hU ⟨0, h0⟩ ⟨0, h0⟩ hUb hUb α hα0 hα1 F hF)
