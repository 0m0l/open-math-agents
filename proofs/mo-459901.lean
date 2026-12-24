import OMAStatements.S_mo_459901
import Mathlib
-- Credit: @pankajarm

/-!
Disproof of the formalized claim for MathOverflow 459901: there is an (incomplete) normed space `X`
of uncountable dimension whose continuous dual carries a metric having exactly the pointwise
convergent sequences.

`X` is the subspace of bounded real sequences dominated by some geometric sequence `C r^n`, `r < 1`,
with the sup norm. It is the increasing union of the ranges of the maps `J k`, multiplication by
`(r_k^n)`, `r_k = 1 - 1/(k+2)`, on the Banach space of bounded sequences. The metric on the dual is
pulled back from a countable product along `φ ↦ (φ ∘ J k)`. By Banach-Steinhaus, and since
`(r_k / r_{k+1})^n → 0`, pointwise convergence on `X` gives norm convergence of each `φ ∘ J k`.
-/

open Filter
open scoped Topology BoundedContinuousFunction

namespace X420

abbrev E := ℕ →ᵇ ℝ

/-- ratio -/
noncomputable def rr (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

lemma rr_pos (k : ℕ) : 0 < rr k := by
  unfold rr
  have : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  linarith

lemma rr_lt_one (k : ℕ) : rr k < 1 := by
  unfold rr
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  linarith

lemma rr_lt {j k : ℕ} (h : j < k) : rr j < rr k := by
  unfold rr
  have h' : (j : ℝ) < k := by exact_mod_cast h
  have : 1 / ((k : ℝ) + 2) < 1 / ((j : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- geometric sequence as a bounded function -/
noncomputable def geo (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun n => t ^ n) continuous_of_discreteTopology 1
    (fun n => by
      rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 h1)

@[simp] lemma geo_apply (t : ℝ) (h0 h1) (n : ℕ) : geo t h0 h1 n = t ^ n := rfl

noncomputable def T (k : ℕ) : E →L[ℝ] E :=
  ContinuousLinearMap.mul ℝ E (geo (rr k) (rr_pos k).le (rr_lt_one k).le)

lemma T_apply (k : ℕ) (z : E) (n : ℕ) : T k z n = rr k ^ n * z n := rfl

noncomputable def bb (j k : ℕ) (h : j ≤ k) : E :=
  geo (rr j / rr k) (div_nonneg (rr_pos j).le (rr_pos k).le) (by
    rw [div_le_one (rr_pos k)]
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (rr_lt h).le)

lemma T_fac (j k : ℕ) (h : j ≤ k) (z : E) : T j z = T k (bb j k h * z) := by
  ext n
  have hk : rr k ≠ 0 := (rr_pos k).ne'
  simp only [T_apply, bb, BoundedContinuousFunction.coe_mul, Pi.mul_apply, geo_apply, div_pow]
  field_simp

/-- the space X : sequences dominated by a geometric sequence of ratio below 1 -/
noncomputable def XX : Submodule ℝ E where
  carrier := {x | ∃ k z, T k z = x}
  zero_mem' := ⟨0, 0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨j, z, rfl⟩ ⟨k, w, rfl⟩
    refine ⟨max j k, bb j (max j k) (le_max_left _ _) * z + bb k (max j k) (le_max_right _ _) * w, ?_⟩
    rw [map_add, ← T_fac, ← T_fac]
  smul_mem' := by
    rintro c _ ⟨j, z, rfl⟩
    exact ⟨j, c • z, map_smul _ _ _⟩

noncomputable def J (k : ℕ) : E →L[ℝ] XX := (T k).codRestrict XX (fun z => ⟨k, z, rfl⟩)

lemma J_fac (j k : ℕ) (h : j ≤ k) (z : E) : J j z = J k (bb j k h * z) :=
  Subtype.ext (T_fac j k h z)

lemma J_surj (x : XX) : ∃ k z, J k z = x := by
  obtain ⟨_, k, z, rfl⟩ := x
  exact ⟨k, z, rfl⟩

/-! ### the dimension -/

noncomputable def shift : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pow_li : LinearIndependent ℝ (fun t : Set.Ioo (0 : ℝ) 1 => (fun n : ℕ => (t : ℝ) ^ n)) := by
  refine Module.End.eigenvectors_linearIndependent' shift (fun t : Set.Ioo (0 : ℝ) 1 => (t : ℝ))
    Subtype.val_injective _ (fun t => ?_)
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
  · funext n
    simp [shift, pow_succ, mul_comm]
  · intro h
    have := congrFun h 0
    simp at this

lemma exists_rr (t : ℝ) (h : t < 1) : ∃ k, t < rr k := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  refine ⟨k, ?_⟩
  unfold rr
  have : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma geo_mem (t : Set.Ioo (0 : ℝ) 1) : geo t t.2.1.le t.2.2.le ∈ XX := by
  obtain ⟨k, hk⟩ := exists_rr t t.2.2
  refine ⟨k, geo (t / rr k) (div_nonneg t.2.1.le (rr_pos k).le)
    ((div_le_one (rr_pos k)).2 hk.le), ?_⟩
  ext n
  have hk : rr k ≠ 0 := (rr_pos k).ne'
  simp only [T_apply, geo_apply, div_pow]
  field_simp

noncomputable def coeLin : XX →ₗ[ℝ] (ℕ → ℝ) where
  toFun x := fun n => (x : E) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rank_XX : Cardinal.aleph0 < Module.rank ℝ XX := by
  have h : LinearIndependent ℝ
      (fun t : Set.Ioo (0 : ℝ) 1 => (⟨geo t t.2.1.le t.2.2.le, geo_mem t⟩ : XX)) :=
    LinearIndependent.of_comp coeLin pow_li
  have h2 := h.cardinal_le_rank
  rw [Cardinal.mk_Ioo_real one_pos] at h2
  exact Cardinal.aleph0_lt_continuum.trans_le h2

/-! ### convergence -/

/-- unit vectors -/
noncomputable def ee (n : ℕ) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun m => if m = n then (1 : ℝ) else 0)
    continuous_of_discreteTopology 1 (fun m => by split_ifs <;> simp)

lemma ee_apply (n m : ℕ) : ee n m = if m = n then (1 : ℝ) else 0 := rfl

lemma tail_bound (b z : E) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hN : ∀ n, N ≤ n → |b n| ≤ ε) :
    ‖b * z - ∑ n ∈ Finset.range N, (b n * z n) • ee n‖ ≤ ε * ‖z‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro m
  have : (b * z - ∑ n ∈ Finset.range N, (b n * z n) • ee n) m
      = if m < N then 0 else b m * z m := by
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_mul,
      Pi.sub_apply, Pi.mul_apply, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
      BoundedContinuousFunction.coe_smul, ee_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> simp
  rw [this]
  split_ifs with h
  · simp; positivity
  · rw [norm_mul]
    exact mul_le_mul (hN m (not_lt.1 h)) (z.norm_coe_le_norm m) (norm_nonneg _) hε

/-- pointwise null sequences of functionals on E, composed with multiplication by a null sequence,
are norm null. -/
lemma key (θ : ℕ → (E →L[ℝ] ℝ)) (hθ : ∀ z, Tendsto (fun m => θ m z) atTop (𝓝 0)) (b : E)
    (hb : Tendsto (fun n => b n) atTop (𝓝 0)) :
    Tendsto (fun m => ‖(θ m).comp (ContinuousLinearMap.mul ℝ E b)‖) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ m, ‖θ m‖ ≤ M := by
    refine banach_steinhaus (fun z => ?_)
    obtain ⟨C, hC⟩ := (hθ z).norm.bddAbove_range
    exact ⟨C, fun m => hC ⟨m, rfl⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg (θ 0)).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb δ hδ0
  have hN' : ∀ n, N ≤ n → |b n| ≤ δ := fun n hn => by
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hs : Tendsto (fun m => ∑ n ∈ Finset.range N, |b n| * |θ m (ee n)|) atTop (𝓝 0) := by
    have : Tendsto (fun m => ∑ n ∈ Finset.range N, |b n| * |θ m (ee n)|) atTop
        (𝓝 (∑ n ∈ Finset.range N, |b n| * |(0 : ℝ)|)) :=
      tendsto_finsetSum _ (fun n _ => ((hθ (ee n)).abs).const_mul _)
    simpa using this
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.1 hs (ε / 2) (by positivity)
  refine ⟨m0, fun m hm => ?_⟩
  have h1 := hm0 m hm
  rw [Real.dist_eq, sub_zero] at h1
  have h1' := (le_abs_self _).trans_lt h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h2 : M * δ < ε / 2 := by
    rw [hδ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (M := (∑ n ∈ Finset.range N, |b n| * |θ m (ee n)|) + M * δ) ?_ (fun z => ?_)) (by linarith)
  · positivity
  · have hdec : (θ m).comp (ContinuousLinearMap.mul ℝ E b) z
        = (∑ n ∈ Finset.range N, (b n * z n) * θ m (ee n))
          + θ m (b * z - ∑ n ∈ Finset.range N, (b n * z n) • ee n) := by
      simp [map_sub, map_sum]
    rw [hdec, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [norm_mul, norm_mul]
      have := z.norm_coe_le_norm n
      calc ‖b n‖ * ‖z n‖ * ‖θ m (ee n)‖ ≤ ‖b n‖ * ‖z‖ * ‖θ m (ee n)‖ := by gcongr
        _ = |b n| * |θ m (ee n)| * ‖z‖ := by simp only [Real.norm_eq_abs]; ring
    · refine ((θ m).le_opNorm _).trans ?_
      calc _ ≤ M * (δ * ‖z‖) :=
            mul_le_mul (hM m) (tail_bound b z N δ hδ0.le hN') (norm_nonneg _) hM0
        _ = _ := by ring

lemma bb_tendsto (k : ℕ) : Tendsto (fun n => bb k (k + 1) k.le_succ n) atTop (𝓝 0) := by
  simp only [bb, geo_apply]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (rr_pos _).le (rr_pos _).le)
    ((div_lt_one (rr_pos _)).2 (rr_lt k.lt_succ_self))

/-- Abstract metric: `X` is the union of the ranges of `J k : F → X`, and restriction along `J k`
turns pointwise null sequences of functionals into norm null ones. -/
theorem exists_metric {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (J : ℕ → F →L[ℝ] X) (hJ : ∀ x, ∃ k z, J k z = x)
    (hnull : ∀ θ : ℕ → (X →L[ℝ] ℝ), (∀ x, Tendsto (fun m => θ m x) atTop (𝓝 0)) →
      ∀ k, Tendsto (fun m => ‖(θ m).comp (J k)‖) atTop (𝓝 0)) :
    ∃ d : MetricSpace (X →L[ℝ] ℝ), ∀ (φ : ℕ → (X →L[ℝ] ℝ)) (ψ : X →L[ℝ] ℝ),
      Tendsto (fun n => @dist (X →L[ℝ] ℝ) d.toDist (φ n) ψ) atTop (𝓝 0) ↔
        ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x)) := by
  let res : (X →L[ℝ] ℝ) → ℕ → (F →L[ℝ] ℝ) := fun φ k => φ.comp (J k)
  have res_inj : Function.Injective res := by
    intro φ ψ h
    ext x
    obtain ⟨k, z, rfl⟩ := hJ x
    exact congrArg (fun f : F →L[ℝ] ℝ => f z) (congrFun h k)
  have res_tendsto : ∀ (φ : ℕ → (X →L[ℝ] ℝ)) (ψ : X →L[ℝ] ℝ),
      Tendsto (fun n => res (φ n)) atTop (𝓝 (res ψ)) ↔
        ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x)) := by
    intro φ ψ
    rw [tendsto_pi_nhds]
    constructor
    · intro h x
      obtain ⟨k, z, rfl⟩ := hJ x
      exact ((ContinuousLinearMap.apply ℝ ℝ z).continuous.tendsto _).comp (h k)
    · intro h k
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine (hnull (fun n => φ n - ψ) (fun x => ?_) k).congr (fun n => ?_)
      · simpa using (h x).sub_const (ψ x)
      · simp [res, ContinuousLinearMap.sub_comp]
  let m : MetricSpace (ℕ → (F →L[ℝ] ℝ)) := TopologicalSpace.metrizableSpaceMetric _
  refine ⟨MetricSpace.induced res res_inj m, fun φ ψ => ?_⟩
  rw [← res_tendsto]
  exact (tendsto_iff_dist_tendsto_zero (f := fun n => res (φ n)) (a := res ψ)).symm

lemma J_null (θ : ℕ → (XX →L[ℝ] ℝ)) (h : ∀ x, Tendsto (fun m => θ m x) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => ‖(θ m).comp (J k)‖) atTop (𝓝 0) := by
  refine (key (fun n => (θ n).comp (J (k + 1))) (fun z => h (J (k + 1) z))
    (bb k (k + 1) k.le_succ) (bb_tendsto k)).congr (fun n => ?_)
  congr 1
  ext z
  simp [J_fac k (k + 1) k.le_succ z]

end X420

theorem OMA.solution_aux : ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    Cardinal.aleph0 < Module.rank ℝ X →
    ¬ ∃ d : MetricSpace (OMA.S_mo_459901.Dual X),
      OMA.S_mo_459901.MatchesPointwiseConvergence X d) := fun h =>
  h X420.XX X420.rank_XX (X420.exists_metric X420.J X420.J_surj X420.J_null)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459901.main) := OMA.solution_aux
