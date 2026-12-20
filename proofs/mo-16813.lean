import OMAStatements.S_mo_16813
import Mathlib
-- Credit: @pankajarm

namespace OMA.X16813
open OMA.S_mo_16813 InnerProductSpace ContinuousLinearMap

noncomputable abbrev r1 (x y : H) : Operator := InnerProductSpace.rankOne ℂ x y

lemma r1_mem (x y : H) : r1 x y ∈ finiteRank := Submodule.subset_span ⟨x, y, rfl⟩

lemma mul_r1 (a : Operator) (x y : H) : a * r1 x y = r1 (a x) y := by
  rw [mul_def, comp_rankOne]

lemma r1_mul_r1 (x y u v : H) : r1 x y * r1 u v = (inner ℂ y u) • r1 x v := by
  rw [mul_def, rankOne_comp_rankOne]

lemma left_mem (a b : Operator) (hb : b ∈ finiteRank) : a * b ∈ finiteRank := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    rw [mul_r1]; exact r1_mem _ _
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma star_mem' (a : Operator) (ha : a ∈ finiteRank) : star a ∈ finiteRank := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    rw [star_eq_adjoint, adjoint_rankOne]; exact r1_mem _ _
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

noncomputable def SM : NonUnitalStarSubalgebra ℂ Operator where
  carrier := finiteRank
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem _
  mul_mem' := fun {a b} _ hb => left_mem a b hb
  smul_mem' := fun c _ hx => Submodule.smul_mem _ c hx
  star_mem' := fun {a} ha => star_mem' a ha

noncomputable abbrev AA : NonUnitalStarSubalgebra ℂ Operator := SM.topologicalClosure

noncomputable abbrev e (n : ℕ) : H := lp.single 2 n (1 : ℂ)

lemma e_orth : Orthonormal ℂ e := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h, Ne.symm h]

lemma inner_e (n : ℕ) : inner ℂ (e n) (e n) = 1 := by
  have := e_orth.1 n
  rw [inner_self_eq_norm_sq_to_K, this]; simp

lemma r1_e (x : H) : r1 x (e 0) (e 0) = x := by
  simp [rankOne_apply]

lemma sm_le : ∀ a ∈ SM, a ∈ AA := fun a ha => SM.le_topologicalClosure ha

lemma compact_r1 (x y : H) : IsCompactOperator (r1 x y) := by
  rw [show r1 x y = (toSpanSingleton ℂ x).comp (innerSL ℂ y) from rankOne_def' x y]
  exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ x)).comp_clm _

lemma compact_fr (a : Operator) (ha : a ∈ finiteRank) : IsCompactOperator a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    exact compact_r1 u v
  | zero => exact isCompactOperator_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

lemma compact_A (a : Operator) (ha : a ∈ AA) : IsCompactOperator a := by
  have : (AA : Set Operator) ⊆ {f : Operator | IsCompactOperator f} :=
    closure_minimal (fun b hb => compact_fr b hb) isClosed_setOfPred_isCompactOperator
  exact this ha

lemma not_fd : ¬ FiniteDimensional ℂ H := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite e e_orth.linearIndependent

lemma no_unit : ¬ ∃ u ∈ AA, ∀ a ∈ AA, u * a = a := by
  rintro ⟨u, hu, h⟩
  have hid : ∀ x, u x = x := by
    intro x
    have := DFunLike.congr_fun (h (r1 x (e 0)) (sm_le _ (r1_mem _ _))) (e 0)
    rwa [ContinuousLinearMap.mul_apply, r1_e] at this
  have : u = 1 := ContinuousLinearMap.ext hid
  apply not_fd
  apply FiniteDimensional.of_isCompactOperator_id
  have hc := compact_A u hu
  rw [this] at hc
  exact hc

noncomputable def RA (x y : H) : AA := ⟨r1 x y, sm_le _ (r1_mem x y)⟩

lemma RA_mul (x y u v : H) : RA x y * RA u v = (inner ℂ y u) • RA x v :=
  Subtype.ext (r1_mul_r1 x y u v)

lemma S_norm (N : ℕ) : ‖∑ n ∈ Finset.range N, r1 (e n) (e n)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, sum_apply]
  simp only [rankOne_apply]
  have h2 : ‖∑ n ∈ Finset.range N, inner ℂ (e n) x • e n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, e_orth.inner_sum]
    have : ∀ n ∈ Finset.range N, (starRingEnd ℂ) (inner ℂ (e n) x) * inner ℂ (e n) x
        = ((‖inner ℂ (e n) x‖ ^ 2 : ℝ) : ℂ) := by
      intro n _
      rw [RCLike.conj_mul]; push_cast; rfl
    rw [Finset.sum_congr rfl this, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
    exact e_orth.sum_inner_products_le x
  exact le_of_sq_le_sq (by simpa using h2) (norm_nonneg _) |> fun h => by
    nlinarith [norm_nonneg (∑ n ∈ Finset.range N, inner ℂ (e n) x • e n), norm_nonneg x]

set_option maxHeartbeats 3000000 in
lemma trace_zero (τ : AA →L[ℂ] ℂ) (hτ : ∀ a b : AA, τ (a * b) = τ (b * a)) : τ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = τ (RA (e 0) (e 0)) := ⟨_, rfl⟩
  have hall : ∀ x y : H, τ (RA x y) = inner ℂ y x * c := by
    intro x y
    have : RA x y = RA x (e 0) * RA (e 0) y := by
      rw [RA_mul, inner_e, one_smul]
    rw [this, hτ, RA_mul, map_smul, smul_eq_mul, ← hc]
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ b : AA, ‖(b : Operator)‖ < ε → ‖τ b‖ < 1 := by
    have h1 : τ ⁻¹' Metric.ball 0 1 ∈ nhds (0 : AA) := by
      apply τ.continuous.continuousAt.preimage_mem_nhds
      rw [map_zero]; exact Metric.ball_mem_nhds 0 one_pos
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at h1
    obtain ⟨t, ht, hts⟩ := h1
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨ε, hε, fun b hb => ?_⟩
    have : b ∈ τ ⁻¹' Metric.ball 0 1 := hts (hεt (by simpa using hb))
    simpa using this
  have hc0 : c = 0 := by
    by_contra hne
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε / ‖c‖)
    obtain ⟨r, hr⟩ : ∃ r : ℂ, r = ((ε / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
    obtain ⟨S, hSdef⟩ : ∃ S : AA, S = ∑ n ∈ Finset.range N, RA (r • e n) (e n) := ⟨_, rfl⟩
    have hS : τ S = N * (r * c) := by
      rw [hSdef]
      simp only [map_sum, hall, inner_smul_right, inner_e, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hSn : ‖(S : Operator)‖ ≤ ε / 2 := by
      have : (S : Operator) = r • ∑ n ∈ Finset.range N, r1 (e n) (e n) := by
        rw [hSdef, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        show (rankOne ℂ (r • e n)) (e n) = r • (rankOne ℂ (e n)) (e n)
        rw [map_smul, ContinuousLinearMap.smul_apply]
      rw [this, norm_smul, hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (S_norm N)
    have h1 := hεb S (by linarith)
    rw [hS, norm_mul, norm_mul, hr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), Complex.norm_natCast] at h1
    rw [div_lt_iff₀ hcpos, div_lt_iff₀ hε] at hN
    have : (N : ℝ) * (ε / 2 * ‖c‖) = N * ‖c‖ * ε / 2 := by ring
    linarith
  -- τ vanishes on smooth elements
  have hsm : ∀ a ∈ finiteRank, ∀ h : a ∈ AA, τ ⟨a, h⟩ = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, rfl⟩ := hx
      intro h
      have := hall u v
      rw [hc0, mul_zero] at this
      exact this
    | zero =>
      intro h
      have : (⟨0, h⟩ : AA) = RA 0 0 := Subtype.ext (by
        show (0 : Operator) = rankOne ℂ (0 : H) (0 : H)
        rw [map_zero])
      rw [this, hall, hc0, mul_zero]
    | add x y hx' hy' hx hy =>
      intro h
      have : (⟨x + y, h⟩ : AA) = ⟨x, sm_le _ hx'⟩ + ⟨y, sm_le _ hy'⟩ :=
        Subtype.ext (by rw [AddMemClass.coe_add])
      rw [this, map_add, hx, hy, add_zero]
    | smul a x hx' hx =>
      intro h
      have : (⟨a • x, h⟩ : AA) = a • ⟨x, sm_le _ hx'⟩ :=
        Subtype.ext (by rw [SetLike.val_smul])
      rw [this, map_smul, hx, smul_zero]
  ext b
  simp only [ContinuousLinearMap.zero_apply]
  have hZ : IsClosed {b : AA | τ b = 0} := isClosed_eq τ.continuous continuous_const
  have hsub : {b : AA | (b : Operator) ∈ finiteRank} ⊆ {b : AA | τ b = 0} := by
    intro b hb
    exact hsm b hb b.2
  have hdense : b ∈ closure {b : AA | (b : Operator) ∈ finiteRank} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    show (b : Operator) ∈ closure _
    have hsub2 : (SM : Set Operator) ⊆ Subtype.val '' {b : AA | (b : Operator) ∈ finiteRank} :=
      fun T hT => ⟨⟨T, sm_le _ hT⟩, hT, rfl⟩
    exact closure_mono hsub2 b.2
  exact hZ.closure_subset_iff.mpr hsub hdense

theorem solves :
    ∃ (smooth A : NonUnitalStarSubalgebra ℂ Operator) (D : Operator),
      A = smooth.topologicalClosure ∧
      (∀ x : H, ∃ a ∈ smooth, ∃ y : H, a y = x) ∧
      (¬ ∃ e ∈ A, ∀ a ∈ A, e * a = a) ∧
      IsSelfAdjoint D ∧
      (∀ z : ℂ, z.im ≠ 0 → ∃ R : Operator,
        (D - z • 1) * R = 1 ∧ R * (D - z • 1) = 1 ∧
        (∀ a ∈ A, IsCompactOperator (⇑(a * R))) ∧
        (∀ a ∈ smooth, a * R ∈ finiteRank)) ∧
      (∀ τ : A →L[ℂ] ℂ, (∀ a b : A, τ (a * b) = τ (b * a)) → τ = 0) := by
  refine ⟨SM, AA, 0, rfl, ?_, no_unit, IsSelfAdjoint.zero _, ?_, trace_zero⟩
  · intro x
    exact ⟨r1 x (e 0), r1_mem _ _, e 0, r1_e x⟩
  · intro z hz
    have hz0 : z ≠ 0 := fun h => hz (by rw [h]; simp)
    refine ⟨(-z⁻¹) • 1, ?_, ?_, ?_, ?_⟩
    · ext x
      simp [smul_smul, hz0]
    · ext x
      simp [smul_smul, hz0]
    · intro a ha
      rw [mul_smul_comm, mul_one, ContinuousLinearMap.coe_smul']
      exact (compact_A a ha).smul _
    · intro a ha
      rw [mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ ha

end OMA.X16813

theorem OMA.solution : type_of% @OMA.S_mo_16813.main := OMA.X16813.solves
