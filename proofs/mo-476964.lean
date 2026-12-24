import OMAStatements.S_mo_476964

open OMA.S_mo_476964
open Filter Topology Metric

namespace OMA.P_mo_476964

variable {p : ℕ} [Fact p.Prime]

noncomputable def finiteMap (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℚ_[p]) : Tate p where
  toFun t := if t ∈ s then f t else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    exact tendsto_const_nhds.congr' (s.eventually_cofinite_notMem.mono fun t ht => by simp [ht])

theorem finiteMap_apply (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℚ_[p]) (t : ℕ × ℕ) :
    finiteMap s f t = if t ∈ s then f t else 0 := rfl

theorem norm_eval_le (x : Tate p) (t : ℕ × ℕ) : ‖x t‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF t

theorem norm_bound (x : Tate p) {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖x t‖ ≤ C) :
    ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr h

theorem weight_bound (m : ℕ) : ‖(p : ℚ_[p]) ^ m‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

noncomputable def weighted (k : ℕ) (x : Tate p) : Tate p where
  toFun t := (p : ℚ_[p]) ^ (k * t.1) * x t
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε => (Metric.tendsto_nhds.mp (zero_at_infty x) ε hε).mono ?_
    intro t ht
    simp only [dist_zero_right] at ht ⊢
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound _)).trans_lt ht

theorem weighted_apply (k : ℕ) (x : Tate p) (t : ℕ × ℕ) :
    weighted k x t = (p : ℚ_[p]) ^ (k * t.1) * x t := rfl

noncomputable def restriction (k : ℕ) : Tate p →L[ℚ_[p]] Tate p :=
  LinearMap.mkContinuous
    { toFun := weighted k
      map_add' := by
        intro x y
        apply ZeroAtInftyContinuousMap.ext
        intro t
        simp [weighted_apply, mul_add, ZeroAtInftyContinuousMap.add_apply]
      map_smul' := by
        intro a x
        apply ZeroAtInftyContinuousMap.ext
        intro t
        simp [weighted_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mul_left_comm] }
    1 (by
      intro x
      rw [one_mul]
      apply norm_bound _ (norm_nonneg _)
      intro t
      change ‖weighted k x t‖ ≤ ‖x‖
      rw [weighted_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound _)).trans (norm_eval_le x t))

theorem restriction_apply (k : ℕ) (x : Tate p) (t : ℕ × ℕ) :
    restriction k x t = (p : ℚ_[p]) ^ (k * t.1) * x t := rfl

theorem restriction_dense (k : ℕ) : DenseRange (restriction (p := p) k) := by
  classical
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply Metric.dense_iff.mpr
  intro x ε hε
  have he := Metric.tendsto_nhds.mp (zero_at_infty x) (ε / 2) (half_pos hε)
  rw [cocompact_eq_cofinite, eventually_cofinite] at he
  let s := he.toFinset
  let y : Tate p := finiteMap s (fun t => ((p : ℚ_[p]) ^ (k * t.1))⁻¹ * x t)
  refine ⟨restriction k y, ?_, ⟨y, rfl⟩⟩
  rw [mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt (norm_bound _ (half_pos hε).le ?_) (half_lt_self hε)
  intro t
  rw [ZeroAtInftyContinuousMap.sub_apply, restriction_apply, finiteMap_apply]
  by_cases ht : t ∈ s
  · simp [ht, ← mul_assoc, hp, (half_pos hε).le]
  · have hh : dist (x t) 0 < ε / 2 := by
      by_contra! h
      exact ht (he.mem_toFinset.mpr (show t ∈ {a | ¬ dist (x a) 0 < ε / 2} from not_lt.mpr h))
    simpa [ht, dist_zero_right] using hh.le

theorem restriction_noncompact (k : ℕ) : ¬ IsCompactOperator (restriction (p := p) k) := by
  classical
  intro hc
  obtain ⟨K, hK, hsub⟩ := hc.image_closedBall_subset_compact (f := (restriction (p := p) k).toLinearMap) 1
  let e (n : ℕ) : Tate p := finiteMap {(0,n)} (fun _ => 1)
  have he (n : ℕ) : e n ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right]
    apply norm_bound _ zero_le_one
    intro t
    by_cases ht : t ∈ ({(0,n)} : Finset (ℕ × ℕ)) <;>
      simp [e, finiteMap_apply, ht]
  obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq
    (x := fun n => restriction k (e n)) (fun n => hsub ⟨e n, he n, rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hz.cauchySeq) 1 zero_lt_one
  have hlt := hN N le_rfl (N+1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N+1) := (hφ (Nat.lt_succ_self N)).ne
  have hle := norm_eval_le (restriction k (e (φ N)) - restriction k (e (φ (N+1)))) (0, φ N)
  simp [e, finiteMap_apply, restriction_apply, ZeroAtInftyContinuousMap.sub_apply, hne] at hle
  exact (not_lt_of_ge hle) (by simpa [Function.comp_apply, dist_eq_norm] using hlt)

end OMA.P_mo_476964

open OMA.P_mo_476964

theorem OMA.solution : type_of% @OMA.S_mo_476964.main := by
  intro p hp
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have stages (L : Type _) [NormedField L] : Monotone (fun n => stage p n L) :=
    fun _ _ h _ hz => ⟨hz.1.trans (pow_right_mono₀ hp₁.le h), hz.2⟩
  refine ⟨?_, ?_, restriction, fun k x i j => restriction_apply k x (i,j), ?_, restriction_dense, ?_⟩
  · intro L _
    refine ⟨stages L, ?_, ?_⟩
    · ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hz⟩
        exact hz.2
      · intro hz
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z.1‖ hp₁
        exact ⟨n, hn.le, hz⟩
    · rintro U hU ⟨C, hC⟩
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hp₁
      exact ⟨n, fun z hz => ⟨(hC z hz).trans hn.le, hU hz⟩⟩
  · intro s hs
    let n := s.sup id
    let z : ℚ_[p] × ℚ_[p] := (((p : ℚ_[p])⁻¹) ^ (n+1), 0)
    have hz : z ∈ space ℚ_[p] := by simp [z, space]
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hs hz)
    obtain ⟨hms, hzm⟩ := Set.mem_iUnion.mp hm
    have hmn : m ≤ n := Finset.le_sup (f := id) hms
    have hzn := hzm.1.trans (pow_right_mono₀ hp₁.le hmn)
    dsimp [z] at hzn
    rw [norm_pow, norm_inv, Padic.norm_p, inv_inv] at hzn
    exact (not_le_of_gt (pow_right_strictMono₀ hp₁ (Nat.lt_succ_self n))) hzn
  · intro k l x
    apply ZeroAtInftyContinuousMap.ext
    intro t
    simp [restriction_apply, add_mul, pow_add, mul_assoc]
  · rintro k ⟨V, W, v, w, vs, ws, a, b, c, hb, hr⟩
    exact restriction_noncompact k (show IsCompactOperator (restriction k) from
      (funext hr : (restriction k : Tate p → Tate p) = c ∘ (b ∘ a)) ▸ (hb.comp_clm a).clm_comp c)
