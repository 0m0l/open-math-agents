import OMAStatements.S_mo_405281
import Mathlib.Tactic

open OMA.S_mo_405281
open scoped TensorProduct

namespace OMA_mo_405281

-- ============================================================================
-- Section 1: Part 1 — Projective Tensor Universal Property
-- ============================================================================

private lemma part1 (G V₁ V₂ W : Type) [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (R₁ : SmoothGroupRep G V₁) (R₂ : SmoothGroupRep G V₂) (R₃ : NormedGroupRep G W) :
    (∀ B, IsSmoothBilinearHom R₁ R₂ R₃ B ↔
      IsProjTensorHom R₁ R₂ R₃ (TensorProduct.lift B)) ∧
    (∀ L, IsProjTensorHom R₁ R₂ R₃ L →
      ∃! B, IsSmoothBilinearHom R₁ R₂ R₃ B ∧ TensorProduct.lift B = L) := by
  have hiff : ∀ B, IsSmoothBilinearHom R₁ R₂ R₃ B ↔
      IsProjTensorHom R₁ R₂ R₃ (TensorProduct.lift B) := by
    intro B
    constructor
    · rintro ⟨heq, k₁, k₂, C, hC, hbd⟩
      refine ⟨fun g v₁ v₂ => by simpa using heq g v₁ v₂, k₁, k₂, C, hC, ?_⟩
      intro t n u v ht
      rw [ht, map_sum]
      calc ‖∑ i : Fin n, TensorProduct.lift B (u i ⊗ₜ[ℂ] v i)‖
          ≤ ∑ i : Fin n, ‖TensorProduct.lift B (u i ⊗ₜ[ℂ] v i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖B (u i) (v i)‖ := by simp
        _ ≤ ∑ i : Fin n, C * R₁.seminorms.p k₁ (u i) * R₂.seminorms.p k₂ (v i) :=
            Finset.sum_le_sum fun i _ => hbd (u i) (v i)
        _ = C * ∑ i : Fin n, R₁.seminorms.p k₁ (u i) * R₂.seminorms.p k₂ (v i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨heq, k₁, k₂, C, hC, hbd⟩
      refine ⟨fun g v₁ v₂ => by simpa using heq g v₁ v₂, k₁, k₂, C, hC, ?_⟩
      intro v₁ v₂
      have h1 := hbd (v₁ ⊗ₜ[ℂ] v₂) 1 (fun _ => v₁) (fun _ => v₂) (by simp)
      simpa [mul_assoc] using h1
  refine ⟨hiff, fun L hL => ?_⟩
  let B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] W := TensorProduct.curry L
  have hBL : TensorProduct.lift B = L := TensorProduct.ext' fun v₁ v₂ => by simp [B]
  refine ⟨B, ⟨(hiff B).mpr (hBL.symm ▸ hL), hBL⟩, ?_⟩
  rintro B' ⟨_, hB'L⟩
  ext v₁ v₂
  have h1 := congrArg (fun f : (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] W => f (v₁ ⊗ₜ[ℂ] v₂)) (hB'L.trans hBL.symm)
  simpa using h1

-- ============================================================================
-- Section 2: Part 2 — Hilbert-Tensor Boundedness ⇒ Smooth Joint Continuity
-- ============================================================================

private lemma rapidSeminorm_nonneg (m : ℕ) (v : RapidSeq) : 0 ≤ rapidSeminorm m v :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (norm_nonneg _)

private lemma rapidSeminorm_zero_eq (v : RapidSeq) : rapidSeminorm 0 v = ∑' n : ℕ, ‖v.1 n‖ := by
  unfold rapidSeminorm; simp

private lemma summable_norm_rapid (v : RapidSeq) : Summable (fun n : ℕ => ‖v.1 n‖) := by
  simpa using v.2 0

private lemma summable_norm_sq_rapid (v : RapidSeq) : Summable (fun n : ℕ => ‖v.1 n‖ ^ 2) := by
  have hv := summable_norm_rapid v
  have hle : ∀ n, ‖v.1 n‖ ≤ ∑' k, ‖v.1 k‖ := fun n =>
    hv.le_tsum n (fun _ _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (hv.mul_right (∑' k, ‖v.1 k‖))
  rw [sq]; exact mul_le_mul_of_nonneg_left (hle n) (norm_nonneg _)

private lemma l2NormSq_le_rapidSeminorm_zero_sq (v : RapidSeq) :
    l2NormSq v ≤ (rapidSeminorm 0 v) ^ 2 := by
  rw [l2NormSq, rapidSeminorm_zero_eq]
  have hv := summable_norm_rapid v
  have hle : ∀ n, ‖v.1 n‖ ≤ ∑' k, ‖v.1 k‖ := fun n =>
    hv.le_tsum n (fun _ _ => norm_nonneg _)
  calc ∑' n : ℕ, ‖v.1 n‖ ^ 2
      ≤ ∑' n : ℕ, ‖v.1 n‖ * (∑' k, ‖v.1 k‖) := by
        refine (summable_norm_sq_rapid v).tsum_le_tsum (fun n => ?_) (hv.mul_right _)
        rw [sq]; exact mul_le_mul_of_nonneg_left (hle n) (norm_nonneg _)
    _ = (∑' n : ℕ, ‖v.1 n‖) * (∑' k, ‖v.1 k‖) := tsum_mul_right
    _ = (∑' n : ℕ, ‖v.1 n‖) ^ 2 := (sq _).symm

private lemma hilbTensorNormSq_tmul (v w : RapidSeq) :
    hilbTensorNormSq (v ⊗ₜ[ℂ] w) = l2NormSq v * l2NormSq w := by
  unfold hilbTensorNormSq l2NormSq
  have hmat : ∀ a b, ‖tensorMatrix (v ⊗ₜ[ℂ] w) a b‖ ^ 2 = ‖v.1 a‖ ^ 2 * ‖w.1 b‖ ^ 2 := by
    intro a b
    change ‖v.1 a * w.1 b‖ ^ 2 = ‖v.1 a‖ ^ 2 * ‖w.1 b‖ ^ 2
    rw [norm_mul, mul_pow]
  simp_rw [hmat, tsum_mul_left, tsum_mul_right]

private lemma part2_l2 (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (hB : IsRapidToL2HilbTensorBounded B) : IsRapidToL2Cont B := by
  rcases hB with ⟨C, hC, hbd⟩
  refine ⟨0, 0, C, hC, fun v w => ?_⟩
  have h1 := hbd (v ⊗ₜ[ℂ] w)
  simp only [TensorProduct.lift.tmul, hilbTensorNormSq_tmul] at h1
  have hv := l2NormSq_le_rapidSeminorm_zero_sq v
  have hw := l2NormSq_le_rapidSeminorm_zero_sq w
  have hv0 : 0 ≤ l2NormSq v := tsum_nonneg fun _ => sq_nonneg _
  have hw0 : 0 ≤ l2NormSq w := tsum_nonneg fun _ => sq_nonneg _
  calc l2NormSq (B v w)
      ≤ C ^ 2 * (l2NormSq v * l2NormSq w) := h1
    _ ≤ C ^ 2 * ((rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2) := by gcongr
    _ = (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by ring

private lemma part2_complex (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (hB : IsRapidToComplexHilbTensorBounded B) : IsRapidToComplexCont B := by
  rcases hB with ⟨C, hC, hbd⟩
  refine ⟨0, 0, C, hC, fun v w => ?_⟩
  have h1 := hbd (v ⊗ₜ[ℂ] w)
  simp only [TensorProduct.lift.tmul, hilbTensorNormSq_tmul] at h1
  have hv := l2NormSq_le_rapidSeminorm_zero_sq v
  have hw := l2NormSq_le_rapidSeminorm_zero_sq w
  have hv0 : 0 ≤ l2NormSq v := tsum_nonneg fun _ => sq_nonneg _
  have hw0 : 0 ≤ l2NormSq w := tsum_nonneg fun _ => sq_nonneg _
  have hsq : ‖B v w‖ ^ 2 ≤ (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by
    calc ‖B v w‖ ^ 2
        ≤ C ^ 2 * (l2NormSq v * l2NormSq w) := h1
      _ ≤ C ^ 2 * ((rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2) := by gcongr
      _ = (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by ring
  have hnonneg : 0 ≤ C * rapidSeminorm 0 v * rapidSeminorm 0 w :=
    mul_nonneg (mul_nonneg hC (rapidSeminorm_nonneg 0 v)) (rapidSeminorm_nonneg 0 w)
  nlinarith [norm_nonneg (B v w)]

-- ============================================================================
-- Section 3: Part 3a — sl₂(ℝ) Commutation Relations
-- ============================================================================

private lemma part3a_holo (k : ℕ) : IsSl2Rep (holoDiscreteRep k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply Subtype.ext; funext n
    change ((k + 2 * n : ℕ) : ℂ) * (if n = 0 then 0 else _) -
        (if n = 0 then 0 else _ * (((k + 2 * (n - 1) : ℕ) : ℂ) * v.1 (n - 1))) =
        (2 : ℂ) * (if n = 0 then 0 else _)
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
  · intro v
    apply Subtype.ext; funext n
    change ((k + 2 * n : ℕ) : ℂ) * (_ * v.1 (n + 1)) -
        _ * (((k + 2 * (n + 1) : ℕ) : ℂ) * v.1 (n + 1)) =
        (-2 : ℂ) * (_ * v.1 (n + 1))
    push_cast; ring
  · intro v
    apply Subtype.ext; funext n
    change (if n = 0 then 0 else ((Real.sqrt ((n : ℝ) * ((k + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (((n - 1 + 1 : ℕ) : ℝ) * ((k + (n - 1) : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n - 1 + 1))) -
        ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) *
          (if n + 1 = 0 then 0 else ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + (n + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1 - 1)) =
        -(((k + 2 * n : ℕ) : ℂ) * v.1 n)
    cases n with
    | zero =>
      simp only [↓reduceIte, one_ne_zero, Nat.add_sub_cancel,
        zero_sub, zero_add, add_zero, Nat.cast_one, one_mul, mul_zero]
      have hsq : ((Real.sqrt (k : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg k)
      calc -(((Real.sqrt (k : ℝ) : ℝ) : ℂ) * (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * v.1 0))
          = -((((Real.sqrt (k : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k : ℝ) : ℝ) : ℂ)) * v.1 0) := by ring
        _ = -((k : ℂ) * v.1 0) := by rw [hsq]
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hkn : k + (n + 1) - 1 = k + n := by omega
      have hkn1 : k + (n + 1 + 1) - 1 = k + (n + 1) := by omega
      rw [hkn, hkn1]
      have hsq1 : ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) =
          (((n + 1 : ℕ) : ℂ) * ((k + n : ℕ) : ℂ)) := by
        exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))
      have hsq2 : ((Real.sqrt (((n + 1 + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (((n + 1 + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) =
          (((n + 1 + 1 : ℕ) : ℂ) * ((k + (n + 1) : ℕ) : ℂ)) := by
        exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ))
      have h1 : ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) =
          (((n + 1 : ℕ) : ℂ) * ((k + n : ℕ) : ℂ)) * v.1 (n + 1) := by
        rw [← mul_assoc, hsq1]
      have h2 : ((Real.sqrt (((n + 1 + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (((n + 1 + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) =
          (((n + 1 + 1 : ℕ) : ℂ) * ((k + (n + 1) : ℕ) : ℂ)) * v.1 (n + 1) := by
        rw [← mul_assoc, hsq2]
      rw [h1, h2]
      push_cast; ring

private lemma part3a_anti (k : ℕ) : IsSl2Rep (antiHoloDiscreteRep k) := by
  rcases part3a_holo k with ⟨hHE, hHF, hEF⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [antiHoloDiscreteRep, LinearMap.neg_apply, map_neg, neg_neg]
    have h := hHF v
    rw [sub_eq_iff_eq_add] at h ⊢
    rw [h]; module
  · intro v
    simp only [antiHoloDiscreteRep, LinearMap.neg_apply, map_neg, neg_neg]
    have h := hHE v
    rw [sub_eq_iff_eq_add] at h ⊢
    rw [h]; module
  · intro v
    simp only [antiHoloDiscreteRep, LinearMap.neg_apply, map_neg, neg_neg]
    have h := hEF v
    rw [← neg_sub, h, neg_neg]

-- ============================================================================
-- Section 4: Density of Finite Sums of `basisVec` in `RapidSeq`
-- ============================================================================

private def truncSeq (N : ℕ) (v : RapidSeq) : RapidSeq :=
  ∑ a ∈ Finset.range N, v.1 a • basisVec a

private lemma truncSeq_apply (N : ℕ) (v : RapidSeq) (n : ℕ) :
    (truncSeq N v).1 n = if n < N then v.1 n else 0 := by
  unfold truncSeq
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    change (∑ a ∈ Finset.range N, v.1 a • basisVec a).1 n + (v.1 N • basisVec N).1 n = _
    rw [ih]
    change (if n < N then v.1 n else 0) + v.1 N * (if n = N then 1 else 0) = _
    split_ifs <;> first | omega | (try subst_vars; simp)

private lemma rapidSeminorm_sub_trunc_tendsto (m : ℕ) (v : RapidSeq) :
    Filter.Tendsto (fun N : ℕ => rapidSeminorm m (v - truncSeq N v)) Filter.atTop (nhds 0) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ m) * ‖v.1 n‖) := v.2 m
  have htail := hsum.hasSum.tendsto_sum_nat
  -- rapidSeminorm m (v - truncSeq N v) = (∑' n, f n) - ∑ n ∈ range N, f n
  have heq : ∀ N : ℕ, rapidSeminorm m (v - truncSeq N v) =
      (∑' n : ℕ, ((n + 1 : ℝ) ^ m) * ‖v.1 n‖) -
      ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ m) * ‖v.1 n‖ := by
    intro N
    unfold rapidSeminorm
    have hpt : ∀ n : ℕ, ((n + 1 : ℝ) ^ m) * ‖(v - truncSeq N v).1 n‖ =
        if n < N then 0 else ((n + 1 : ℝ) ^ m) * ‖v.1 n‖ := by
      intro n
      change ((n + 1 : ℝ) ^ m) * ‖v.1 n - (truncSeq N v).1 n‖ = _
      rw [truncSeq_apply]
      split_ifs <;> simp
    simp_rw [hpt]
    have hsplit := hsum.sum_add_tsum_nat_add N
    have h2 : ∑' n : ℕ, (if n < N then (0 : ℝ) else ((n + 1 : ℝ) ^ m) * ‖v.1 n‖) =
        ∑' n : ℕ, (((n + N + 1 : ℝ) ^ m) * ‖v.1 (n + N)‖) := by
      have hsumm : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ((n + 1 : ℝ) ^ m) * ‖v.1 n‖) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [positivity; exact le_rfl]) hsum
      rw [← hsumm.sum_add_tsum_nat_add N]
      have hzero : ∑ i ∈ Finset.range N, (if i < N then (0 : ℝ) else ((i + 1 : ℝ) ^ m) * ‖v.1 i‖) = 0 :=
        Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [hzero, zero_add]
      refine tsum_congr fun n => ?_
      have hnot : ¬ (n + N < N) := by omega
      simp [hnot, Nat.cast_add, add_assoc]
    rw [h2]
    have hsplit' : ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖ +
        ∑' n : ℕ, ((n + N + 1 : ℝ) ^ m) * ‖v.1 (n + N)‖ =
        ∑' n : ℕ, ((n + 1 : ℝ) ^ m) * ‖v.1 n‖ := by
      simpa [Nat.cast_add, add_assoc] using hsplit
    linarith
  simp_rw [heq]
  have := (tendsto_const_nhds (x := ∑' n : ℕ, ((n + 1 : ℝ) ^ m) * ‖v.1 n‖)).sub htail
  simpa using this

private lemma l2NormSq_eq_zero_iff (v : RapidSeq) : l2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply Subtype.ext; funext n
    have hle : ‖v.1 n‖ ^ 2 ≤ l2NormSq v :=
      (summable_norm_sq_rapid v).le_tsum n (fun _ _ => sq_nonneg _)
    have h0 : ‖v.1 n‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    unfold l2NormSq; simp

private lemma rapidToL2_eq_zero_of_basis (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (hcont : IsRapidToL2Cont B) (hbasis : ∀ a b, B (basisVec a) (basisVec b) = 0) : B = 0 := by
  rcases hcont with ⟨k₁, k₂, C, hC, hbd⟩
  have htrunc : ∀ N M v w, B (truncSeq N v) (truncSeq M w) = 0 := by
    intro N M v w
    unfold truncSeq
    simp [map_sum, LinearMap.sum_apply, hbasis]
  ext v w n
  have hzero : B v w = 0 := by
    rw [← l2NormSq_eq_zero_iff]
    refine le_antisymm ?_ (tsum_nonneg fun _ => sq_nonneg _)
    -- For every N, B v w = B (v - truncSeq N v) w + B (truncSeq N v) (w - truncSeq N w)
    have hbound : ∀ N : ℕ, l2NormSq (B v w) ≤
        2 * (C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w) ^ 2 +
        2 * (C * rapidSeminorm k₁ (truncSeq N v) * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2 := by
      intro N
      have hdecomp : B v w = B (v - truncSeq N v) w + B (truncSeq N v) (w - truncSeq N w) := by
        simp [map_sub, htrunc]
      have htri : l2NormSq (B v w) ≤
          2 * l2NormSq (B (v - truncSeq N v) w) + 2 * l2NormSq (B (truncSeq N v) (w - truncSeq N w)) := by
        rw [hdecomp]
        unfold l2NormSq
        have h1 := (summable_norm_sq_rapid (B (v - truncSeq N v) w)).mul_left 2
        have h2 := (summable_norm_sq_rapid (B (truncSeq N v) (w - truncSeq N w))).mul_left 2
        calc ∑' m : ℕ, ‖(B (v - truncSeq N v) w + B (truncSeq N v) (w - truncSeq N w)).1 m‖ ^ 2
            ≤ ∑' m : ℕ, (2 * ‖(B (v - truncSeq N v) w).1 m‖ ^ 2 +
                2 * ‖(B (truncSeq N v) (w - truncSeq N w)).1 m‖ ^ 2) := by
              refine (summable_norm_sq_rapid _).tsum_le_tsum (fun m => ?_) (h1.add h2)
              change ‖(B (v - truncSeq N v) w).1 m + (B (truncSeq N v) (w - truncSeq N w)).1 m‖ ^ 2 ≤ _
              have hna := norm_add_le ((B (v - truncSeq N v) w).1 m) ((B (truncSeq N v) (w - truncSeq N w)).1 m)
              nlinarith [sq_nonneg (‖(B (v - truncSeq N v) w).1 m‖ - ‖(B (truncSeq N v) (w - truncSeq N w)).1 m‖),
                norm_nonneg ((B (v - truncSeq N v) w).1 m),
                norm_nonneg ((B (truncSeq N v) (w - truncSeq N w)).1 m),
                norm_nonneg ((B (v - truncSeq N v) w).1 m + (B (truncSeq N v) (w - truncSeq N w)).1 m)]
          _ = 2 * ∑' m, ‖(B (v - truncSeq N v) w).1 m‖ ^ 2 +
              2 * ∑' m, ‖(B (truncSeq N v) (w - truncSeq N w)).1 m‖ ^ 2 := by
              rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left]
      have hle1 := hbd (v - truncSeq N v) w
      have hle2 := hbd (truncSeq N v) (w - truncSeq N w)
      linarith
    have htrunc_le : ∀ N, rapidSeminorm k₁ (truncSeq N v) ≤ rapidSeminorm k₁ v := by
      intro N
      unfold rapidSeminorm
      refine ((truncSeq N v).2 k₁).tsum_le_tsum (fun n => ?_) (v.2 k₁)
      rw [truncSeq_apply]
      split_ifs
      · exact le_rfl
      · simp; positivity
    have hbound' : ∀ N : ℕ, l2NormSq (B v w) ≤
        2 * (C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w) ^ 2 +
        2 * (C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2 := by
      intro N
      have h1 := hbound N
      have h2 : C * rapidSeminorm k₁ (truncSeq N v) * rapidSeminorm k₂ (w - truncSeq N w) ≤
          C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w) := by
        have := htrunc_le N
        have h01 := rapidSeminorm_nonneg k₁ (truncSeq N v)
        have h02 := rapidSeminorm_nonneg k₂ (w - truncSeq N w)
        gcongr
      have hsq : (C * rapidSeminorm k₁ (truncSeq N v) * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2 ≤
          (C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2 := by
        have h0 : 0 ≤ C * rapidSeminorm k₁ (truncSeq N v) * rapidSeminorm k₂ (w - truncSeq N w) :=
          mul_nonneg (mul_nonneg hC (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
        nlinarith
      linarith
    have htend : Filter.Tendsto (fun N : ℕ =>
        2 * (C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w) ^ 2 +
        2 * (C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2)
        Filter.atTop (nhds 0) := by
      have ht1 := rapidSeminorm_sub_trunc_tendsto k₁ v
      have ht2 := rapidSeminorm_sub_trunc_tendsto k₂ w
      have hA : Filter.Tendsto (fun N => 2 * (C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w) ^ 2)
          Filter.atTop (nhds 0) := by
        have := (((ht1.const_mul C).mul_const (rapidSeminorm k₂ w)).pow 2).const_mul 2
        simpa using this
      have hB : Filter.Tendsto (fun N => 2 * (C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w)) ^ 2)
          Filter.atTop (nhds 0) := by
        have := ((ht2.const_mul (C * rapidSeminorm k₁ v)).pow 2).const_mul 2
        simpa [mul_assoc] using this
      simpa using hA.add hB
    exact ge_of_tendsto' htend hbound'
  simp [hzero]

private lemma rapidToComplex_eq_zero_of_basis (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (hcont : IsRapidToComplexCont B) (hbasis : ∀ a b, B (basisVec a) (basisVec b) = 0) : B = 0 := by
  rcases hcont with ⟨k₁, k₂, C, hC, hbd⟩
  have htrunc : ∀ N M v w, B (truncSeq N v) (truncSeq M w) = 0 := by
    intro N M v w
    unfold truncSeq
    simp [map_sum, LinearMap.sum_apply, hbasis]
  ext v w
  have hzero : ‖B v w‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htrunc_le : ∀ N, rapidSeminorm k₁ (truncSeq N v) ≤ rapidSeminorm k₁ v := by
      intro N
      unfold rapidSeminorm
      refine ((truncSeq N v).2 k₁).tsum_le_tsum (fun n => ?_) (v.2 k₁)
      rw [truncSeq_apply]
      split_ifs
      · exact le_rfl
      · simp; positivity
    have hbound : ∀ N : ℕ, ‖B v w‖ ≤
        C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w +
        C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w) := by
      intro N
      have hdecomp : B v w = B (v - truncSeq N v) w + B (truncSeq N v) (w - truncSeq N w) := by
        simp [map_sub, htrunc]
      rw [hdecomp]
      have h1 := hbd (v - truncSeq N v) w
      have h2 := hbd (truncSeq N v) (w - truncSeq N w)
      have h3 : C * rapidSeminorm k₁ (truncSeq N v) * rapidSeminorm k₂ (w - truncSeq N w) ≤
          C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w) := by
        have := htrunc_le N
        have h02 := rapidSeminorm_nonneg k₂ (w - truncSeq N w)
        gcongr
      calc ‖B (v - truncSeq N v) w + B (truncSeq N v) (w - truncSeq N w)‖
          ≤ ‖B (v - truncSeq N v) w‖ + ‖B (truncSeq N v) (w - truncSeq N w)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have htend : Filter.Tendsto (fun N : ℕ =>
        C * rapidSeminorm k₁ (v - truncSeq N v) * rapidSeminorm k₂ w +
        C * rapidSeminorm k₁ v * rapidSeminorm k₂ (w - truncSeq N w))
        Filter.atTop (nhds 0) := by
      have ht1 := ((rapidSeminorm_sub_trunc_tendsto k₁ v).const_mul C).mul_const (rapidSeminorm k₂ w)
      have ht2 := (rapidSeminorm_sub_trunc_tendsto k₂ w).const_mul (C * rapidSeminorm k₁ v)
      simpa [mul_assoc] using ht1.add ht2
    exact ge_of_tendsto' htend hbound
  exact norm_eq_zero.mp hzero

-- ============================================================================
-- Section 5: Part 3b — D₂ × D₂ → D₄
-- ============================================================================

private lemma sum_prod_range (c : ℕ) :
    ∑ a ∈ Finset.range (c + 1), ((a + 1 : ℝ) * ((c - a : ℕ) + 1 : ℝ)) =
      ((c + 1 : ℝ) * (c + 2 : ℝ) * (c + 3 : ℝ)) / 6 := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hsub : ∀ a ∈ Finset.range (c + 1),
        (a + 1 : ℝ) * (((c + 1 - a : ℕ) : ℝ) + 1) =
        (a + 1 : ℝ) * (((c - a : ℕ) : ℝ) + 1) + (a + 1 : ℝ) := by
      intro a ha
      have hale : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have : c + 1 - a = (c - a) + 1 := by omega
      rw [this]; push_cast; ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ih]
    have hlin : ∑ a ∈ Finset.range (c + 1), ((a : ℝ) + 1) = ((c + 1 : ℝ) * (c + 2 : ℝ)) / 2 := by
      clear ih hsub
      induction c with
      | zero => norm_num
      | succ c ihc =>
        rw [Finset.sum_range_succ, ihc]; push_cast; ring
    rw [hlin]
    simp only [Nat.sub_self, Nat.cast_zero, zero_add, mul_one]
    push_cast; ring

private lemma sum_d2d2ToD4Coeff_sq (c : ℕ) :
    ∑ a ∈ Finset.range (c + 1), (d2d2ToD4Coeff a (c - a)) ^ 2 = 1 := by
  have hterm : ∀ a ∈ Finset.range (c + 1),
      (d2d2ToD4Coeff a (c - a)) ^ 2 =
        6 * ((a + 1 : ℝ) * ((c - a : ℕ) + 1 : ℝ)) / ((c + 1 : ℝ) * (c + 2 : ℝ) * (c + 3 : ℝ)) := by
    intro a ha
    have hale : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    unfold d2d2ToD4Coeff
    rw [Real.sq_sqrt (by positivity)]
    have hsum : (a : ℝ) + ((c - a : ℕ) : ℝ) = (c : ℝ) := by rw [Nat.cast_sub hale]; ring
    rw [hsum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, sum_prod_range]
  have hpos : (c + 1 : ℝ) * (c + 2 : ℝ) * (c + 3 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma tensorMatrix_summable_sq (t : RapidSeq ⊗[ℂ] RapidSeq) :
    Summable (fun p : ℕ × ℕ => ‖tensorMatrix t p.1 p.2‖ ^ 2) := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro u v
    have h1 : (fun p : ℕ × ℕ => ‖tensorMatrix (u ⊗ₜ[ℂ] v) p.1 p.2‖ ^ 2) =
        fun p => ‖u.1 p.1‖ ^ 2 * ‖v.1 p.2‖ ^ 2 := by
      funext p; change ‖u.1 p.1 * v.1 p.2‖ ^ 2 = _; rw [norm_mul, mul_pow]
    rw [h1]
    exact (summable_norm_sq_rapid u).mul_of_nonneg (summable_norm_sq_rapid v)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  · intro t₁ t₂ ht₁ ht₂
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
      ((ht₁.mul_left 2).add (ht₂.mul_left 2))
    rw [map_add]
    change ‖tensorMatrix t₁ p.1 p.2 + tensorMatrix t₂ p.1 p.2‖ ^ 2 ≤ _
    have hna := norm_add_le (tensorMatrix t₁ p.1 p.2) (tensorMatrix t₂ p.1 p.2)
    nlinarith [sq_nonneg (‖tensorMatrix t₁ p.1 p.2‖ - ‖tensorMatrix t₂ p.1 p.2‖),
      norm_nonneg (tensorMatrix t₁ p.1 p.2), norm_nonneg (tensorMatrix t₂ p.1 p.2),
      norm_nonneg (tensorMatrix t₁ p.1 p.2 + tensorMatrix t₂ p.1 p.2)]

private lemma d2d2ToD4Map_lift_apply (t : RapidSeq ⊗[ℂ] RapidSeq) (c : ℕ) :
    (TensorProduct.lift d2d2ToD4Map t).1 c =
      ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a) := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro u v
    simp only [TensorProduct.lift.tmul]
    change ∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * u.1 a * v.1 (c - a) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (u.1 a * v.1 (c - a))
    ring
  · intro t₁ t₂ ht₁ ht₂
    simp only [map_add]
    change (TensorProduct.lift d2d2ToD4Map t₁).1 c + (TensorProduct.lift d2d2ToD4Map t₂).1 c = _
    rw [ht₁, ht₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (tensorMatrix t₁ a (c - a) + tensorMatrix t₂ a (c - a))
    ring

private lemma d2d2ToD4Map_hilbBounded : IsRapidToL2HilbTensorBounded d2d2ToD4Map := by
  refine ⟨1, by norm_num, fun t => ?_⟩
  rw [one_pow, one_mul]
  unfold l2NormSq hilbTensorNormSq
  have hprod := tensorMatrix_summable_sq t
  -- Bound each term ‖(lift M t).1 c‖² ≤ ∑_{a ≤ c} ‖tensorMatrix t a (c - a)‖² by Cauchy-Schwarz
  have hcs : ∀ c : ℕ, ‖(TensorProduct.lift d2d2ToD4Map t).1 c‖ ^ 2 ≤
      ∑ a ∈ Finset.range (c + 1), ‖tensorMatrix t a (c - a)‖ ^ 2 := by
    intro c
    rw [d2d2ToD4Map_lift_apply]
    have h1 : ‖∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a)‖ ≤
        ∑ a ∈ Finset.range (c + 1), d2d2ToD4Coeff a (c - a) * ‖tensorMatrix t a (c - a)‖ := by
      calc ‖∑ a ∈ Finset.range (c + 1), _‖
          ≤ ∑ a ∈ Finset.range (c + 1), ‖((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a)‖ :=
            norm_sum_le _ _
        _ = ∑ a ∈ Finset.range (c + 1), d2d2ToD4Coeff a (c - a) * ‖tensorMatrix t a (c - a)‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ d2d2ToD4Coeff a (c - a) from Real.sqrt_nonneg _)]
    have h2 : (∑ a ∈ Finset.range (c + 1), d2d2ToD4Coeff a (c - a) * ‖tensorMatrix t a (c - a)‖) ^ 2 ≤
        (∑ a ∈ Finset.range (c + 1), (d2d2ToD4Coeff a (c - a)) ^ 2) *
        (∑ a ∈ Finset.range (c + 1), ‖tensorMatrix t a (c - a)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [sum_d2d2ToD4Coeff_sq, one_mul] at h2
    have h0 : 0 ≤ ‖∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a)‖ := norm_nonneg _
    nlinarith
  -- Show ∑' c, ∑ a ∈ range (c+1), ‖M a (c-a)‖² ≤ ∑' a, ∑' b, ‖M a b‖²
  have htsum_eq : ∑' a : ℕ, ∑' b : ℕ, ‖tensorMatrix t a b‖ ^ 2 =
      ∑' p : ℕ × ℕ, ‖tensorMatrix t p.1 p.2‖ ^ 2 := (hprod.tsum_prod).symm
  rw [htsum_eq]
  refine (summable_norm_sq_rapid _).tsum_le_of_sum_range_le (fun N => ?_)
  calc ∑ c ∈ Finset.range N, ‖(TensorProduct.lift d2d2ToD4Map t).1 c‖ ^ 2
      ≤ ∑ c ∈ Finset.range N, ∑ a ∈ Finset.range (c + 1), ‖tensorMatrix t a (c - a)‖ ^ 2 :=
        Finset.sum_le_sum fun c _ => hcs c
    _ = ∑ x ∈ (Finset.range N).sigma (fun c => Finset.range (c + 1)),
          ‖tensorMatrix t x.2 (x.1 - x.2)‖ ^ 2 :=
        (Finset.sum_sigma (Finset.range N) (fun c => Finset.range (c + 1))
          (fun x : (c : ℕ) × ℕ => ‖tensorMatrix t x.2 (x.1 - x.2)‖ ^ 2)).symm
    _ = ∑ p ∈ ((Finset.range N).sigma (fun c => Finset.range (c + 1))).image
          (fun x : (c : ℕ) × ℕ => (x.2, x.1 - x.2)), ‖tensorMatrix t p.1 p.2‖ ^ 2 := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        rcases Finset.mem_sigma.mp hx with ⟨_, ha1⟩
        rcases Finset.mem_sigma.mp hy with ⟨_, ha2⟩
        have h1 : x.2 = y.2 := congrArg Prod.fst hxy
        have h2 : x.1 - x.2 = y.1 - y.2 := congrArg Prod.snd hxy
        have hx_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have hy_le : y.2 ≤ y.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
        exact Sigma.ext (by omega) (heq_of_eq h1)
    _ ≤ ∑' p : ℕ × ℕ, ‖tensorMatrix t p.1 p.2‖ ^ 2 :=
        hprod.sum_le_tsum _ (fun _ _ => sq_nonneg _)

private lemma d2d2ToD4Map_ne_zero : d2d2ToD4Map ≠ 0 := by
  intro h
  have h0 : (d2d2ToD4Map (basisVec 0) (basisVec 0)).1 0 = 0 := by rw [h]; rfl
  change ∑ a ∈ Finset.range 1, ((d2d2ToD4Coeff a (0 - a) : ℝ) : ℂ) * (basisVec 0).1 a * (basisVec 0).1 (0 - a) = 0 at h0
  simp only [Finset.sum_range_one, Nat.sub_zero, basisVec, ↓reduceIte, mul_one] at h0
  have hcoeff : d2d2ToD4Coeff 0 0 = 1 := by
    unfold d2d2ToD4Coeff; norm_num
  rw [hcoeff] at h0
  norm_num at h0

private lemma d2d2ToD4Map_equiv :
    IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) d2d2ToD4Map := by
  refine ⟨?_, ?_, ?_⟩
  · -- H-equivariance
    intro v w
    apply Subtype.ext; funext c
    change (∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (((2 + 2 * a : ℕ) : ℂ) * v.1 a) * w.1 (c - a)) +
        (∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * (((2 + 2 * (c - a) : ℕ) : ℂ) * w.1 (c - a))) =
        ((4 + 2 * c : ℕ) : ℂ) * ∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hale : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsum : (a : ℂ) + ((c - a : ℕ) : ℂ) = (c : ℂ) := by rw [Nat.cast_sub hale]; ring
    push_cast
    linear_combination ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a) * (2 * hsum)
  · -- E-equivariance
    intro v w
    apply Subtype.ext; funext c
    cases c with
    | zero =>
      change (∑ a ∈ Finset.range 1, ((d2d2ToD4Coeff a (0 - a) : ℝ) : ℂ) * (if a = 0 then 0 else _) * w.1 (0 - a)) +
          (∑ a ∈ Finset.range 1, ((d2d2ToD4Coeff a (0 - a) : ℝ) : ℂ) * v.1 a * (if 0 - a = 0 then 0 else _)) = 0
      simp
    | succ c =>
      change (∑ a ∈ Finset.range (c + 2), ((d2d2ToD4Coeff a (c + 1 - a) : ℝ) : ℂ) *
            (if a = 0 then 0 else ((Real.sqrt ((a : ℝ) * ((2 + a - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a - 1)) * w.1 (c + 1 - a)) +
          (∑ a ∈ Finset.range (c + 2), ((d2d2ToD4Coeff a (c + 1 - a) : ℝ) : ℂ) * v.1 a *
            (if c + 1 - a = 0 then 0 else ((Real.sqrt (((c + 1 - a : ℕ) : ℝ) * ((2 + (c + 1 - a) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (c + 1 - a - 1))) =
          ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + (c + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)
      -- First sum: drop a = 0 and shift a = b + 1
      have hS1 : ∑ a ∈ Finset.range (c + 2), ((d2d2ToD4Coeff a (c + 1 - a) : ℝ) : ℂ) *
            (if a = 0 then 0 else ((Real.sqrt ((a : ℝ) * ((2 + a - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a - 1)) * w.1 (c + 1 - a) =
          ∑ b ∈ Finset.range (c + 1),
            ((d2d2ToD4Coeff (b + 1) (c - b) * Real.sqrt (((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 b * w.1 (c - b) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have h1 : 2 + (b + 1) - 1 = b + 2 := by omega
        have h2 : c + 1 - (b + 1) = c - b := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h1, h2]
        push_cast; ring
      -- Second sum: drop a = c + 1
      have hS2 : ∑ a ∈ Finset.range (c + 2), ((d2d2ToD4Coeff a (c + 1 - a) : ℝ) : ℂ) * v.1 a *
            (if c + 1 - a = 0 then 0 else ((Real.sqrt (((c + 1 - a : ℕ) : ℝ) * ((2 + (c + 1 - a) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (c + 1 - a - 1)) =
          ∑ b ∈ Finset.range (c + 1),
            ((d2d2ToD4Coeff b (c - b + 1) * Real.sqrt (((c - b + 1 : ℕ) : ℝ) * ((c - b + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 b * w.1 (c - b) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hble : b ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have h1 : c + 1 - b = c - b + 1 := by omega
        have h2 : 2 + (c - b + 1) - 1 = c - b + 2 := by omega
        simp only [h1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h2]
        push_cast; ring
      rw [hS1, hS2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hble : b ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hreal : d2d2ToD4Coeff (b + 1) (c - b) * Real.sqrt (((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ)) +
          d2d2ToD4Coeff b (c - b + 1) * Real.sqrt (((c - b + 1 : ℕ) : ℝ) * ((c - b + 2 : ℕ) : ℝ)) =
          Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + (c + 1) - 1 : ℕ) : ℝ)) * d2d2ToD4Coeff b (c - b) := by
        unfold d2d2ToD4Coeff
        have h4 : 4 + (c + 1) - 1 = c + 4 := by omega
        rw [h4]
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        have hsum : (b : ℝ) + ((c - b : ℕ) : ℝ) = (c : ℝ) := by rw [Nat.cast_sub hble]; ring
        have h1 : 6 * ((((b + 1 : ℕ) : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1)) /
            ((((b + 1 : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + 1) * (((b + 1 : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + 2) *
              (((b + 1 : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + 3)) * (((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ)) =
            ((b + 2 : ℝ) ^ 2) * (6 * ((b : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1) /
              (((c : ℝ) + 2) * ((c : ℝ) + 3) * ((c : ℝ) + 4))) := by
          push_cast; rw [show (b : ℝ) + 1 + ((c - b : ℕ) : ℝ) = (c : ℝ) + 1 by linarith]; ring
        have h2 : 6 * (((b : ℝ) + 1) * (((c - b + 1 : ℕ) : ℝ) + 1)) /
            (((b : ℝ) + ((c - b + 1 : ℕ) : ℝ) + 1) * ((b : ℝ) + ((c - b + 1 : ℕ) : ℝ) + 2) *
              ((b : ℝ) + ((c - b + 1 : ℕ) : ℝ) + 3)) * (((c - b + 1 : ℕ) : ℝ) * ((c - b + 2 : ℕ) : ℝ)) =
            ((((c - b : ℕ) : ℝ) + 2) ^ 2) * (6 * ((b : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1) /
              (((c : ℝ) + 2) * ((c : ℝ) + 3) * ((c : ℝ) + 4))) := by
          push_cast; rw [show (b : ℝ) + (((c - b : ℕ) : ℝ) + 1) = (c : ℝ) + 1 by linarith]; ring
        have h3 : (((c + 1 : ℕ) : ℝ) * ((c + 4 : ℕ) : ℝ)) *
            (6 * (((b : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1)) /
              (((b : ℝ) + ((c - b : ℕ) : ℝ) + 1) * ((b : ℝ) + ((c - b : ℕ) : ℝ) + 2) *
                ((b : ℝ) + ((c - b : ℕ) : ℝ) + 3))) =
            (((c : ℝ) + 4) ^ 2) * (6 * ((b : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1) /
              (((c : ℝ) + 2) * ((c : ℝ) + 3) * ((c : ℝ) + 4))) := by
          push_cast; rw [hsum]
          have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
          have hc4 : (c : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hc1, hc4]
        rw [h1, h2, h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
        have hadd : ((b : ℝ) + 2) + (((c - b : ℕ) : ℝ) + 2) = (c : ℝ) + 4 := by linarith
        rw [← add_mul, hadd]
      have hC : ((d2d2ToD4Coeff (b + 1) (c - b) * Real.sqrt (((b + 1 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ)) : ℝ) : ℂ) +
          ((d2d2ToD4Coeff b (c - b + 1) * Real.sqrt (((c - b + 1 : ℕ) : ℝ) * ((c - b + 2 : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + (c + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ((d2d2ToD4Coeff b (c - b) : ℝ) : ℂ) := by
        exact_mod_cast hreal
      linear_combination v.1 b * w.1 (c - b) * hC
  · -- F-equivariance
    intro v w
    apply Subtype.ext; funext c
    change (∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) *
          (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a + 1)) * w.1 (c - a)) +
        (∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a *
          (((Real.sqrt (((c - a + 1 : ℕ) : ℝ) * ((2 + (c - a) : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (c - a + 1))) =
        ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ Finset.range (c + 2), ((d2d2ToD4Coeff a (c + 1 - a) : ℝ) : ℂ) * v.1 a * w.1 (c + 1 - a)
    -- Shift first sum: b = a + 1 (ranges over 1..c+1)
    have hS1 : ∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) *
          (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a + 1)) * w.1 (c - a) =
        ∑ b ∈ Finset.range (c + 2),
          (if b = 0 then 0 else
            ((d2d2ToD4Coeff (b - 1) (c + 1 - b) * Real.sqrt ((b : ℝ) * ((b + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 b * w.1 (c + 1 - b)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 : c + 1 - (a + 1) = c - a := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h1]
      have h3 : (2 + a : ℕ) = a + 1 + 1 := by omega
      rw [h3]; push_cast; ring
    -- Extend second sum to range (c + 2) with 0 at b = c + 1
    have hS2 : ∑ a ∈ Finset.range (c + 1), ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a *
          (((Real.sqrt (((c - a + 1 : ℕ) : ℝ) * ((2 + (c - a) : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (c - a + 1)) =
        ∑ b ∈ Finset.range (c + 2),
          (if b = c + 1 then 0 else
            ((d2d2ToD4Coeff b (c - b) * Real.sqrt (((c + 1 - b : ℕ) : ℝ) * ((c + 1 - b + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 b * w.1 (c + 1 - b)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hale : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hne : a ≠ c + 1 := by omega
      have h1 : c + 1 - a = c - a + 1 := by omega
      have h2 : 2 + (c - a) = c - a + 1 + 1 := by omega
      simp only [hne, ↓reduceIte, h1, h2]
      push_cast; ring
    rw [hS1, hS2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hble : b ≤ c + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    by_cases hb0 : b = 0
    · subst hb0
      have hne0 : (0 : ℕ) ≠ c + 1 := by omega
      simp only [hne0, ↓reduceIte, zero_add, Nat.sub_zero]
      have hreal : d2d2ToD4Coeff 0 c * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((c + 1 + 1 : ℕ) : ℝ)) =
          Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) * d2d2ToD4Coeff 0 (c + 1) := by
        unfold d2d2ToD4Coeff
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; push_cast
        have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
        have hc2 : (c : ℝ) + 2 ≠ 0 := by positivity
        have hc3 : (c : ℝ) + 3 ≠ 0 := by positivity
        have hc4 : (c : ℝ) + 4 ≠ 0 := by positivity
        field_simp [hc1, hc2, hc3, hc4]; ring
      have hC : ((d2d2ToD4Coeff 0 c * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((c + 1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) * ((d2d2ToD4Coeff 0 (c + 1) : ℝ) : ℂ) := by
        exact_mod_cast hreal
      linear_combination v.1 0 * w.1 (c + 1) * hC
    · by_cases hbc : b = c + 1
      · subst hbc
        simp only [hb0, ↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.sub_self]
        have hreal : d2d2ToD4Coeff c 0 * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((c + 1 + 1 : ℕ) : ℝ)) =
            Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) * d2d2ToD4Coeff (c + 1) 0 := by
          unfold d2d2ToD4Coeff
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; push_cast
          have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
          have hc2 : (c : ℝ) + 2 ≠ 0 := by positivity
          have hc3 : (c : ℝ) + 3 ≠ 0 := by positivity
          have hc4 : (c : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hc1, hc2, hc3, hc4]; ring
        have hC : ((d2d2ToD4Coeff c 0 * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((c + 1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) * ((d2d2ToD4Coeff (c + 1) 0 : ℝ) : ℂ) := by
          exact_mod_cast hreal
        linear_combination v.1 (c + 1) * w.1 0 * hC
      · simp only [hb0, hbc, ↓reduceIte]
        have hreal : d2d2ToD4Coeff (b - 1) (c + 1 - b) * Real.sqrt ((b : ℝ) * ((b + 1 : ℕ) : ℝ)) +
            d2d2ToD4Coeff b (c - b) * Real.sqrt (((c + 1 - b : ℕ) : ℝ) * ((c + 1 - b + 1 : ℕ) : ℝ)) =
            Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) * d2d2ToD4Coeff b (c + 1 - b) := by
          unfold d2d2ToD4Coeff
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
          have hbc' : b ≤ c := by omega
          have hsub1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1, Nat.cast_one]
          have hsub2 : ((c - b : ℕ) : ℝ) = (c : ℝ) - (b : ℝ) := Nat.cast_sub hbc'
          have hsub3 : ((c + 1 - b : ℕ) : ℝ) = (c : ℝ) + 1 - (b : ℝ) := by
            rw [Nat.cast_sub hble]; push_cast; ring
          have h1 : 6 * ((((b - 1 : ℕ) : ℝ) + 1) * (((c + 1 - b : ℕ) : ℝ) + 1)) /
              ((((b - 1 : ℕ) : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 1) * (((b - 1 : ℕ) : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 2) *
                (((b - 1 : ℕ) : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 3)) * ((b : ℝ) * ((b + 1 : ℕ) : ℝ)) =
              ((b : ℝ) ^ 2) * (6 * ((b : ℝ) + 1) * ((c : ℝ) + 2 - (b : ℝ)) /
                (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) := by
            rw [hsub1, hsub3]; push_cast; ring
          have h2 : 6 * (((b : ℝ) + 1) * (((c - b : ℕ) : ℝ) + 1)) /
              (((b : ℝ) + ((c - b : ℕ) : ℝ) + 1) * ((b : ℝ) + ((c - b : ℕ) : ℝ) + 2) *
                ((b : ℝ) + ((c - b : ℕ) : ℝ) + 3)) * (((c + 1 - b : ℕ) : ℝ) * ((c + 1 - b + 1 : ℕ) : ℝ)) =
              (((c : ℝ) + 1 - (b : ℝ)) ^ 2) * (6 * ((b : ℝ) + 1) * ((c : ℝ) + 2 - (b : ℝ)) /
                (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) := by
            push_cast; rw [hsub2, hsub3]; ring
          have h3 : (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) *
              (6 * (((b : ℝ) + 1) * (((c + 1 - b : ℕ) : ℝ) + 1)) /
                (((b : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 1) * ((b : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 2) *
                  ((b : ℝ) + ((c + 1 - b : ℕ) : ℝ) + 3))) =
              (((c : ℝ) + 1) ^ 2) * (6 * ((b : ℝ) + 1) * ((c : ℝ) + 2 - (b : ℝ)) /
                (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((c : ℝ) + 3))) := by
            push_cast; rw [hsub3]
            rw [show (b : ℝ) + ((c : ℝ) + 1 - (b : ℝ)) + 1 = (c : ℝ) + 2 by ring,
                show (b : ℝ) + ((c : ℝ) + 1 - (b : ℝ)) + 2 = (c : ℝ) + 3 by ring,
                show (b : ℝ) + ((c : ℝ) + 1 - (b : ℝ)) + 3 = (c : ℝ) + 4 by ring]
            have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
            have hc2 : (c : ℝ) + 2 ≠ 0 := by positivity
            have hc3 : (c : ℝ) + 3 ≠ 0 := by positivity
            have hc4 : (c : ℝ) + 4 ≠ 0 := by positivity
            field_simp [hc1, hc2, hc3, hc4]; ring
          have hnonneg : 0 ≤ (c : ℝ) + 1 - (b : ℝ) := by
            have : (b : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hbc'
            linarith
          rw [h1, h2, h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (Nat.cast_nonneg b), Real.sqrt_sq hnonneg, Real.sqrt_sq (by positivity)]
          have hadd : (b : ℝ) + ((c : ℝ) + 1 - (b : ℝ)) = (c : ℝ) + 1 := by ring
          rw [← add_mul, hadd]
        have hC : ((d2d2ToD4Coeff (b - 1) (c + 1 - b) * Real.sqrt ((b : ℝ) * ((b + 1 : ℕ) : ℝ)) : ℝ) : ℂ) +
            ((d2d2ToD4Coeff b (c - b) * Real.sqrt (((c + 1 - b : ℕ) : ℝ) * ((c + 1 - b + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) * ((d2d2ToD4Coeff b (c + 1 - b) : ℝ) : ℂ) := by
          exact_mod_cast hreal
        linear_combination v.1 b * w.1 (c + 1 - b) * hC

-- ============================================================================
-- Section 6: Basis action lemmas for `holoDiscreteRep` and `antiHoloDiscreteRep`
-- ============================================================================

private lemma holo_opH_basis (k a : ℕ) :
    (holoDiscreteRep k).opH (basisVec a) = ((k + 2 * a : ℕ) : ℂ) • basisVec a := by
  apply Subtype.ext; funext n
  change ((k + 2 * n : ℕ) : ℂ) * (if n = a then 1 else 0) = ((k + 2 * a : ℕ) : ℂ) * (if n = a then 1 else 0)
  split_ifs with h
  · subst h; rfl
  · simp

private lemma holo_opE_basis (k a : ℕ) :
    (holoDiscreteRep k).opE (basisVec a) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) • basisVec (a + 1) := by
  apply Subtype.ext; funext n
  change (if n = 0 then 0 else ((Real.sqrt ((n : ℝ) * ((k + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (if n - 1 = a then 1 else 0)) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) * (if n = a + 1 then 1 else 0)
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : n = a
    · subst h
      have hkn : k + (n + 1) - 1 = k + n := by omega
      simp [hkn]
    · simp [h]

private lemma holo_opF_basis_zero (k : ℕ) :
    (holoDiscreteRep k).opF (basisVec 0) = 0 := by
  apply Subtype.ext; funext n
  change _ * (if n + 1 = 0 then 1 else 0) = 0
  simp

private lemma holo_opF_basis_succ (k a : ℕ) :
    (holoDiscreteRep k).opF (basisVec (a + 1)) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) • basisVec a := by
  apply Subtype.ext; funext n
  change ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) * (if n + 1 = a + 1 then 1 else 0) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) * (if n = a then 1 else 0)
  by_cases h : n = a
  · subst h; simp
  · simp [h]

private lemma d2d2ToD4_unique (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) B)
    (hcont : IsRapidToL2Cont B) : ∃ c : ℂ, B = c • d2d2ToD4Map := by
  let c : ℂ := (B (basisVec 0) (basisVec 0)).1 0
  refine ⟨c, ?_⟩
  let D : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq := B + (-c) • d2d2ToD4Map
  have hD_equiv : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) D := by
    rcases heq with ⟨hH1, hE1, hF1⟩
    rcases d2d2ToD4Map_equiv with ⟨hH2, hE2, hF2⟩
    refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
    · simp only [D, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [← hH1, ← hH2]; module
    · simp only [D, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [← hE1, ← hE2]; module
    · simp only [D, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [← hF1, ← hF2]; module
  -- Show D (basisVec a) (basisVec b) = 0 for all a, b by strong induction on a + b
  have hD_diag : ∀ a b n, n ≠ a + b → (D (basisVec a) (basisVec b)).1 n = 0 := by
    intro a b n hne
    have hH := congrArg (fun v : RapidSeq => v.1 n) (hD_equiv.1 (basisVec a) (basisVec b))
    rw [holo_opH_basis, holo_opH_basis, map_smul, LinearMap.smul_apply, map_smul] at hH
    change ((2 + 2 * a : ℕ) : ℂ) * (D (basisVec a) (basisVec b)).1 n +
        ((2 + 2 * b : ℕ) : ℂ) * (D (basisVec a) (basisVec b)).1 n =
        ((4 + 2 * n : ℕ) : ℂ) * (D (basisVec a) (basisVec b)).1 n at hH
    have hdiff : (((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * b : ℕ) : ℂ) - ((4 + 2 * n : ℕ) : ℂ)) *
        (D (basisVec a) (basisVec b)).1 n = 0 := by linear_combination hH
    have hne0 : (((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * b : ℕ) : ℂ) - ((4 + 2 * n : ℕ) : ℂ)) ≠ 0 := by
      intro h0
      have h1 : (2 * (a + b) : ℂ) = (2 * n : ℂ) := by push_cast at h0 ⊢; linear_combination h0
      have h2 : a + b = n := by exact_mod_cast (mul_left_cancel₀ (two_ne_zero' ℂ) h1)
      exact hne h2.symm
    exact (mul_eq_zero.mp hdiff).resolve_left hne0
  have hD_zero : ∀ s a b, a + b = s → D (basisVec a) (basisVec b) = 0 := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      apply Subtype.ext; funext n
      by_cases hn : n = 0
      · subst hn
        change (B (basisVec 0) (basisVec 0)).1 0 + (-c) * (d2d2ToD4Map (basisVec 0) (basisVec 0)).1 0 = 0
        have hM0 : (d2d2ToD4Map (basisVec 0) (basisVec 0)).1 0 = 1 := by
          change ∑ a ∈ Finset.range 1, ((d2d2ToD4Coeff a (0 - a) : ℝ) : ℂ) * (basisVec 0).1 a * (basisVec 0).1 (0 - a) = 1
          simp only [Finset.sum_range_one, Nat.sub_zero, basisVec, ↓reduceIte, mul_one]
          have : d2d2ToD4Coeff 0 0 = 1 := by unfold d2d2ToD4Coeff; norm_num
          rw [this]; norm_num
        rw [hM0]; simp [c]
      · exact hD_diag 0 0 n hn
    | succ s ih =>
      intro a b hab
      apply Subtype.ext; funext n
      by_cases hn : n = a + b
      · subst hn
        -- Use F-equivariance on (basisVec a, basisVec b) at coordinate s:
        -- (holoDiscreteRep 4).opF (D e_a e_b) s = √((s+1)(4+s)) * (D e_a e_b)_{s+1}
        -- = D (F e_a) e_b + D e_a (F e_b) = 0 by IH!
        have hF := congrArg (fun v : RapidSeq => v.1 s) (hD_equiv.2.2 (basisVec a) (basisVec b))
        have hL1 : D ((holoDiscreteRep 2).opF (basisVec a)) (basisVec b) = 0 := by
          cases a with
          | zero => rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply]
          | succ a =>
            rw [holo_opF_basis_succ, map_smul, LinearMap.smul_apply, ih a b (by omega), smul_zero]
        have hL2 : D (basisVec a) ((holoDiscreteRep 2).opF (basisVec b)) = 0 := by
          cases b with
          | zero => rw [holo_opF_basis_zero, map_zero]
          | succ b =>
            rw [holo_opF_basis_succ, map_smul, ih a b (by omega), smul_zero]
        rw [hL1, hL2, add_zero] at hF
        change 0 = ((Real.sqrt (((s + 1 : ℕ) : ℝ) * ((4 + s : ℕ) : ℝ)) : ℝ) : ℂ) *
            (D (basisVec a) (basisVec b)).1 (s + 1) at hF
        rw [← hab] at hF
        have hsqne : ((Real.sqrt (((a + b : ℕ) : ℝ) * ((4 + s : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          have habpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by rw [hab]; positivity
          exact (Real.sqrt_pos.mpr (mul_pos habpos (by positivity))).ne'
        exact (mul_eq_zero.mp hF.symm).resolve_left hsqne
      · exact hD_diag a b n hn
  have hD_cont : IsRapidToL2Cont D := by
    rcases hcont with ⟨k₁, k₂, C₁, hC₁, hbd1⟩
    rcases part2_l2 d2d2ToD4Map d2d2ToD4Map_hilbBounded with ⟨m₁, m₂, C₂, hC₂, hbd2⟩
    refine ⟨max k₁ m₁, max k₂ m₂, 2 * (C₁ + ‖c‖ * C₂), by positivity, fun v w => ?_⟩
    have hmono : ∀ a b (u : RapidSeq), a ≤ b → rapidSeminorm a u ≤ rapidSeminorm b u := by
      intro a b u hab
      unfold rapidSeminorm
      refine (u.2 a).tsum_le_tsum (fun n => ?_) (u.2 b)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hab) (norm_nonneg _)
    have htri : l2NormSq (D v w) ≤ 2 * l2NormSq (B v w) + 2 * (‖c‖ ^ 2 * l2NormSq (d2d2ToD4Map v w)) := by
      unfold l2NormSq
      have h1 := (summable_norm_sq_rapid (B v w)).mul_left 2
      have h2 := ((summable_norm_sq_rapid (d2d2ToD4Map v w)).mul_left (‖c‖ ^ 2)).mul_left 2
      calc ∑' n : ℕ, ‖(D v w).1 n‖ ^ 2
          ≤ ∑' n : ℕ, (2 * ‖(B v w).1 n‖ ^ 2 + 2 * (‖c‖ ^ 2 * ‖(d2d2ToD4Map v w).1 n‖ ^ 2)) := by
            refine (summable_norm_sq_rapid _).tsum_le_tsum (fun n => ?_) (h1.add h2)
            change ‖(B v w).1 n + (-c) * (d2d2ToD4Map v w).1 n‖ ^ 2 ≤ _
            have hna := norm_add_le ((B v w).1 n) ((-c) * (d2d2ToD4Map v w).1 n)
            rw [norm_mul, norm_neg] at hna
            nlinarith [sq_nonneg (‖(B v w).1 n‖ - ‖c‖ * ‖(d2d2ToD4Map v w).1 n‖),
              norm_nonneg ((B v w).1 n), norm_nonneg c, norm_nonneg ((d2d2ToD4Map v w).1 n),
              norm_nonneg ((B v w).1 n + (-c) * (d2d2ToD4Map v w).1 n)]
        _ = _ := by rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have hA := hbd1 v w
    have hB := hbd2 v w
    have hv1 := hmono k₁ (max k₁ m₁) v (le_max_left _ _)
    have hw1 := hmono k₂ (max k₂ m₂) w (le_max_left _ _)
    have hv2 := hmono m₁ (max k₁ m₁) v (le_max_right _ _)
    have hw2 := hmono m₂ (max k₂ m₂) w (le_max_right _ _)
    have h0v := rapidSeminorm_nonneg (max k₁ m₁) v
    have h0w := rapidSeminorm_nonneg (max k₂ m₂) w
    have hA' : l2NormSq (B v w) ≤ (C₁ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w) ^ 2 := by
      have := rapidSeminorm_nonneg k₂ w
      have : C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w ≤
          C₁ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w := by gcongr
      have h0 : 0 ≤ C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w :=
        mul_nonneg (mul_nonneg hC₁ (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
      nlinarith
    have hB' : ‖c‖ ^ 2 * l2NormSq (d2d2ToD4Map v w) ≤
        (‖c‖ * C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w) ^ 2 := by
      have := rapidSeminorm_nonneg m₂ w
      have : C₂ * rapidSeminorm m₁ v * rapidSeminorm m₂ w ≤
          C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w := by gcongr
      have h0 : 0 ≤ C₂ * rapidSeminorm m₁ v * rapidSeminorm m₂ w :=
        mul_nonneg (mul_nonneg hC₂ (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
      have hsq : l2NormSq (d2d2ToD4Map v w) ≤
          (C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w) ^ 2 := by nlinarith
      calc ‖c‖ ^ 2 * l2NormSq (d2d2ToD4Map v w)
          ≤ ‖c‖ ^ 2 * (C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w) ^ 2 := by gcongr
        _ = _ := by ring
    have hnonneg1 : 0 ≤ C₁ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w := by positivity
    have hnonneg2 : 0 ≤ ‖c‖ * C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w := by positivity
    nlinarith
  have hD0 : D = 0 := rapidToL2_eq_zero_of_basis D hD_cont (fun a b => hD_zero (a + b) a b rfl)
  ext v w n
  have h0 : (B v w).1 n + (-c) * (d2d2ToD4Map v w).1 n = 0 := congrArg (fun M => (M v w).1 n) hD0
  change (B v w).1 n = c * (d2d2ToD4Map v w).1 n
  linear_combination h0

-- ============================================================================
-- Section 7: Part 3c — Exact Vanishing Hom_{sl₂}(D₂^∞ × D₂^∞, D₂) = {0}
-- ============================================================================

private lemma part3c (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 2) B)
    (hcont : IsRapidToL2Cont B) : B = 0 := by
  have hB_diag : ∀ a b n, n ≠ a + b + 1 → (B (basisVec a) (basisVec b)).1 n = 0 := by
    intro a b n hne
    have hH := congrArg (fun v : RapidSeq => v.1 n) (heq.1 (basisVec a) (basisVec b))
    rw [holo_opH_basis, holo_opH_basis, map_smul, LinearMap.smul_apply, map_smul] at hH
    change ((2 + 2 * a : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n +
        ((2 + 2 * b : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n =
        ((2 + 2 * n : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n at hH
    have hdiff : (((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * b : ℕ) : ℂ) - ((2 + 2 * n : ℕ) : ℂ)) *
        (B (basisVec a) (basisVec b)).1 n = 0 := by linear_combination hH
    have hne0 : (((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * b : ℕ) : ℂ) - ((2 + 2 * n : ℕ) : ℂ)) ≠ 0 := by
      intro h0
      have h1 : (2 * (a + b + 1) : ℂ) = (2 * n : ℂ) := by push_cast at h0 ⊢; linear_combination h0
      have h2 : a + b + 1 = n := by exact_mod_cast (mul_left_cancel₀ (two_ne_zero' ℂ) h1)
      exact hne h2.symm
    exact (mul_eq_zero.mp hdiff).resolve_left hne0
  have hB_zero : ∀ s a b, a + b = s → B (basisVec a) (basisVec b) = 0 := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      apply Subtype.ext; funext n
      by_cases hn : n = 1
      · subst hn
        have hF := congrArg (fun v : RapidSeq => v.1 0) (heq.2.2 (basisVec 0) (basisVec 0))
        rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hF
        change 0 = ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (B (basisVec 0) (basisVec 0)).1 1 at hF
        have hsqne : ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ))).ne'
        exact (mul_eq_zero.mp hF.symm).resolve_left hsqne
      · exact hB_diag 0 0 n hn
    | succ s ih =>
      intro a b hab
      apply Subtype.ext; funext n
      by_cases hn : n = a + b + 1
      · subst hn
        have hF := congrArg (fun v : RapidSeq => v.1 (s + 1)) (heq.2.2 (basisVec a) (basisVec b))
        have hL1 : B ((holoDiscreteRep 2).opF (basisVec a)) (basisVec b) = 0 := by
          cases a with
          | zero => rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply]
          | succ a =>
            rw [holo_opF_basis_succ, map_smul, LinearMap.smul_apply, ih a b (by omega), smul_zero]
        have hL2 : B (basisVec a) ((holoDiscreteRep 2).opF (basisVec b)) = 0 := by
          cases b with
          | zero => rw [holo_opF_basis_zero, map_zero]
          | succ b =>
            rw [holo_opF_basis_succ, map_smul, ih a b (by omega), smul_zero]
        rw [hL1, hL2, add_zero] at hF
        change 0 = ((Real.sqrt (((s + 1 + 1 : ℕ) : ℝ) * ((2 + (s + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
            (B (basisVec a) (basisVec b)).1 (s + 1 + 1) at hF
        rw [← hab] at hF
        have hsqne : ((Real.sqrt (((a + b + 1 : ℕ) : ℝ) * ((2 + (a + b) : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((a + b + 1 : ℕ) : ℝ) * ((2 + (a + b) : ℕ) : ℝ))).ne'
        exact (mul_eq_zero.mp hF.symm).resolve_left hsqne
      · exact hB_diag a b n hn
  exact rapidToL2_eq_zero_of_basis B hcont (fun a b => hB_zero (a + b) a b rfl)

-- ============================================================================
-- Section 8: Part 3d — Strict Separation on D₂ × D₂* → ℂ
-- ============================================================================

private lemma canonicalPairing_basis (a b : ℕ) :
    canonicalPairing (basisVec a) (basisVec b) = if a = b then 1 else 0 := by
  change ∑' n : ℕ, (if n = a then (1 : ℂ) else 0) * (if n = b then (1 : ℂ) else 0) = _
  rw [tsum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro n hn; simp [hn]

private lemma canonicalPairing_equiv :
    IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep canonicalPairing := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    change (∑' n : ℕ, (((2 + 2 * n : ℕ) : ℂ) * v.1 n) * w.1 n) +
        (∑' n : ℕ, v.1 n * (-(((2 + 2 * n : ℕ) : ℂ) * w.1 n))) = 0
    have h1 : ∀ n, v.1 n * (-(((2 + 2 * n : ℕ) : ℂ) * w.1 n)) =
        -((((2 + 2 * n : ℕ) : ℂ) * v.1 n) * w.1 n) := fun n => by ring
    simp_rw [h1, tsum_neg, add_neg_cancel]
  · intro v w
    change (∑' n : ℕ, (if n = 0 then (0 : ℂ) else ((Real.sqrt ((n : ℝ) * ((2 + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n - 1)) * w.1 n) +
        (∑' n : ℕ, v.1 n * (-(((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n + 1)))) = 0
    have hsum1 : Summable (fun n : ℕ =>
        (if n = 0 then (0 : ℂ) else ((Real.sqrt ((n : ℝ) * ((2 + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n - 1)) * w.1 n) := by
      have hv := summable_norm_rapid ((holoDiscreteRep 2).opE v)
      have hw := summable_norm_rapid w
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hv.mul_right (∑' k, ‖w.1 k‖)))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hw.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)
    rw [← hsum1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, zero_add]
    have hshift : (fun n : ℕ =>
        (if n + 1 = 0 then (0 : ℂ) else ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + (n + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1 - 1)) * w.1 (n + 1)) =
        fun n : ℕ => -(v.1 n * (-(((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n + 1)))) := by
      funext n
      have h2 : 2 + (n + 1) - 1 = 2 + n := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h2]
      ring
    rw [hshift, tsum_neg, neg_add_cancel]
  · intro v w
    change (∑' n : ℕ, (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) * w.1 n) +
        (∑' n : ℕ, v.1 n * (-(if n = 0 then (0 : ℂ) else ((Real.sqrt ((n : ℝ) * ((2 + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n - 1)))) = 0
    have hsum2 : Summable (fun n : ℕ =>
        v.1 n * (-(if n = 0 then (0 : ℂ) else ((Real.sqrt ((n : ℝ) * ((2 + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n - 1)))) := by
      have hv := summable_norm_rapid v
      have hw := summable_norm_rapid ((holoDiscreteRep 2).opE w)
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hv.mul_right (∑' k, ‖((holoDiscreteRep 2).opE w).1 k‖)))
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hw.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)
    rw [← hsum2.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, ↓reduceIte, neg_zero, mul_zero, zero_add]
    have hshift : (fun n : ℕ =>
        v.1 (n + 1) * (-(if n + 1 = 0 then (0 : ℂ) else ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + (n + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n + 1 - 1)))) =
        fun n : ℕ => -((((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) * w.1 n) := by
      funext n
      have h2 : 2 + (n + 1) - 1 = 2 + n := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, h2]
      ring
    rw [hshift, tsum_neg, add_neg_cancel]

private lemma canonicalPairing_cont : IsRapidToComplexCont canonicalPairing := by
  refine ⟨0, 0, 1, by norm_num, fun v w => ?_⟩
  rw [one_mul, rapidSeminorm_zero_eq, rapidSeminorm_zero_eq]
  have hv := summable_norm_rapid v
  have hw := summable_norm_rapid w
  have hsum : Summable (fun n : ℕ => ‖v.1 n‖ * ‖w.1 n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (hw.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _))
      (hv.mul_right (∑' k, ‖w.1 k‖))
  calc ‖∑' n : ℕ, v.1 n * w.1 n‖
      ≤ ∑' n : ℕ, ‖v.1 n * w.1 n‖ := norm_tsum_le_tsum_norm (by simpa [norm_mul] using hsum)
    _ = ∑' n : ℕ, ‖v.1 n‖ * ‖w.1 n‖ := by simp_rw [norm_mul]
    _ ≤ ∑' n : ℕ, ‖v.1 n‖ * (∑' k, ‖w.1 k‖) :=
        hsum.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hw.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _))
          (hv.mul_right _)
    _ = (∑' n : ℕ, ‖v.1 n‖) * (∑' k, ‖w.1 k‖) := tsum_mul_right

private lemma canonicalPairing_unique (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B)
    (hcont : IsRapidToComplexCont B) : ∃ c : ℂ, B = c • canonicalPairing := by
  let c : ℂ := B (basisVec 0) (basisVec 0)
  refine ⟨c, ?_⟩
  let D : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ := B - c • canonicalPairing
  have hD_equiv : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep D := by
    rcases heq with ⟨hH1, hE1, hF1⟩
    rcases canonicalPairing_equiv with ⟨hH2, hE2, hF2⟩
    refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
    · simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at *
      linear_combination hH1 v w - c * hH2 v w
    · simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at *
      linear_combination hE1 v w - c * hE2 v w
    · simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at *
      linear_combination hF1 v w - c * hF2 v w
  have hD_off : ∀ a b, a ≠ b → D (basisVec a) (basisVec b) = 0 := by
    intro a b hne
    have hH := hD_equiv.1 (basisVec a) (basisVec b)
    simp only [antiHoloDiscreteRep, LinearMap.neg_apply, holo_opH_basis, map_neg, map_smul,
      LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at hH
    have hdiff : (((2 + 2 * a : ℕ) : ℂ) - ((2 + 2 * b : ℕ) : ℂ)) * D (basisVec a) (basisVec b) = 0 := by
      linear_combination hH
    have hne0 : (((2 + 2 * a : ℕ) : ℂ) - ((2 + 2 * b : ℕ) : ℂ)) ≠ 0 := by
      intro h0
      have h1 : (2 * a : ℂ) = (2 * b : ℂ) := by push_cast at h0 ⊢; linear_combination h0
      have h2 : a = b := by exact_mod_cast (mul_left_cancel₀ (two_ne_zero' ℂ) h1)
      exact hne h2
    exact (mul_eq_zero.mp hdiff).resolve_left hne0
  have hD_diag : ∀ n, D (basisVec n) (basisVec n) = 0 := by
    intro n
    induction n with
    | zero =>
      simp [D, canonicalPairing_basis, c]
    | succ n ih =>
      have hE := hD_equiv.2.1 (basisVec n) (basisVec (n + 1))
      simp only [antiHoloDiscreteRep, LinearMap.neg_apply, holo_opE_basis, holo_opF_basis_succ,
        map_neg, map_smul, LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at hE
      rw [ih, mul_zero, neg_zero, add_zero] at hE
      have hsqne : ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ))).ne'
      exact (mul_eq_zero.mp hE).resolve_left hsqne
  have hD_basis : ∀ a b, D (basisVec a) (basisVec b) = 0 := fun a b => by
    by_cases h : a = b
    · subst h; exact hD_diag a
    · exact hD_off a b h
  have hD_cont : IsRapidToComplexCont D := by
    rcases hcont with ⟨k₁, k₂, C₁, hC₁, hbd1⟩
    rcases canonicalPairing_cont with ⟨m₁, m₂, C₂, hC₂, hbd2⟩
    refine ⟨max k₁ m₁, max k₂ m₂, C₁ + ‖c‖ * C₂, by positivity, fun v w => ?_⟩
    have hmono : ∀ a b (u : RapidSeq), a ≤ b → rapidSeminorm a u ≤ rapidSeminorm b u := by
      intro a b u hab
      unfold rapidSeminorm
      refine (u.2 a).tsum_le_tsum (fun n => ?_) (u.2 b)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hab) (norm_nonneg _)
    have hv1 := hmono k₁ (max k₁ m₁) v (le_max_left _ _)
    have hw1 := hmono k₂ (max k₂ m₂) w (le_max_left _ _)
    have hv2 := hmono m₁ (max k₁ m₁) v (le_max_right _ _)
    have hw2 := hmono m₂ (max k₂ m₂) w (le_max_right _ _)
    have hA := hbd1 v w
    have hB := hbd2 v w
    calc ‖D v w‖ = ‖B v w - c * canonicalPairing v w‖ := rfl
      _ ≤ ‖B v w‖ + ‖c * canonicalPairing v w‖ := norm_sub_le _ _
      _ = ‖B v w‖ + ‖c‖ * ‖canonicalPairing v w‖ := by rw [norm_mul]
      _ ≤ C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w +
          ‖c‖ * (C₂ * rapidSeminorm m₁ v * rapidSeminorm m₂ w) := by gcongr
      _ ≤ C₁ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w +
          ‖c‖ * (C₂ * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w) := by
          have := rapidSeminorm_nonneg k₁ v; have := rapidSeminorm_nonneg m₁ v
          have := rapidSeminorm_nonneg k₂ w; have := rapidSeminorm_nonneg m₂ w
          have := rapidSeminorm_nonneg (max k₁ m₁) v; have := rapidSeminorm_nonneg (max k₂ m₂) w
          gcongr
      _ = (C₁ + ‖c‖ * C₂) * rapidSeminorm (max k₁ m₁) v * rapidSeminorm (max k₂ m₂) w := by ring
  exact sub_eq_zero.mp (rapidToComplex_eq_zero_of_basis D hD_cont hD_basis)

private lemma canonicalPairing_no_hilb (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B)
    (hhilb : IsRapidToComplexHilbTensorBounded B) : B = 0 := by
  rcases canonicalPairing_unique B heq (part2_complex B hhilb) with ⟨c, rfl⟩
  rcases hhilb with ⟨C, hC, hbd⟩
  have hc0 : c = 0 := by
    by_contra hne
    have hcn : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / ‖c‖ ^ 2)
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
    let tN : RapidSeq ⊗[ℂ] RapidSeq := ∑ n ∈ Finset.range N, basisVec n ⊗ₜ[ℂ] basisVec n
    have hval : TensorProduct.lift (c • canonicalPairing) tN = c * (N : ℂ) := by
      simp [tN, map_sum, canonicalPairing_basis, mul_comm]
    have hnorm : hilbTensorNormSq tN = (N : ℝ) := by
      unfold hilbTensorNormSq
      have hmat : ∀ a b, ‖tensorMatrix tN a b‖ ^ 2 = if a < N ∧ a = b then 1 else 0 := by
        intro a b
        have hm : tensorMatrix tN a b = if a < N ∧ a = b then (1 : ℂ) else 0 := by
          simp only [tN, map_sum, Finset.sum_apply]
          change ∑ n ∈ Finset.range N, (if a = n then (1 : ℂ) else 0) * (if b = n then (1 : ℂ) else 0) = _
          by_cases ha : a < N
          · rw [Finset.sum_eq_single a]
            · by_cases hab : a = b
              · subst hab; simp [ha]
              · simp [ha, hab, Ne.symm hab]
            · intro n _ hna; simp [Ne.symm hna]
            · intro hna; exact absurd (Finset.mem_range.mpr ha) hna
          · have hzero : ∀ n ∈ Finset.range N, (if a = n then (1 : ℂ) else 0) * (if b = n then (1 : ℂ) else 0) = 0 := by
              intro n hn; have : a ≠ n := by have := Finset.mem_range.mp hn; omega
              simp [this]
            rw [Finset.sum_eq_zero hzero]; simp [ha]
        rw [hm]; split_ifs <;> simp
      simp_rw [hmat]
      have hinner : ∀ a : ℕ, ∑' b : ℕ, (if a < N ∧ a = b then (1 : ℝ) else 0) = if a < N then 1 else 0 := by
        intro a
        rw [tsum_eq_single a]
        · by_cases ha : a < N <;> simp [ha]
        · intro b hb; simp [Ne.symm hb]
      simp_rw [hinner]
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_range.mp ha)]; simp
      · intro a ha; simp [Finset.mem_range.not.mp ha]
    have h1 := hbd tN
    rw [hval, hnorm, norm_mul, mul_pow, Complex.norm_natCast] at h1
    have h2 : C ^ 2 < ‖c‖ ^ 2 * (N : ℝ) := by
      have := (div_lt_iff₀ hcn).mp hN
      linarith
    nlinarith
  rw [hc0, zero_smul]

end OMA_mo_405281

theorem OMA.solution : type_of% @OMA.S_mo_405281.main := by
  refine ⟨OMA_mo_405281.part1,
          ⟨OMA_mo_405281.part2_l2, OMA_mo_405281.part2_complex⟩,
          ⟨OMA_mo_405281.part3a_holo, OMA_mo_405281.part3a_anti 2⟩,
          ⟨OMA_mo_405281.d2d2ToD4Map_ne_zero,
           OMA_mo_405281.d2d2ToD4Map_equiv,
           OMA_mo_405281.part2_l2 d2d2ToD4Map OMA_mo_405281.d2d2ToD4Map_hilbBounded,
           OMA_mo_405281.d2d2ToD4Map_hilbBounded,
           OMA_mo_405281.d2d2ToD4_unique⟩,
          OMA_mo_405281.part3c,
          ⟨by simp [OMA_mo_405281.canonicalPairing_basis],
           OMA_mo_405281.canonicalPairing_equiv,
           OMA_mo_405281.canonicalPairing_cont,
           OMA_mo_405281.canonicalPairing_unique,
           OMA_mo_405281.canonicalPairing_no_hilb⟩⟩
