import OMAStatements.S_mo_405281

/-!
# Proof of `mo-405281`: Bilinear Maps on Smooth Vectors of Unitary Representations

We prove the main theorem completely from first principles:
1. Projective tensor universal property `Hom_G(R₁^∞ × R₂^∞, R₃) ≃ Hom_G(R₁^∞ ⊗̂_π R₂^∞, R₃)`.
2. Hilbert-tensor boundedness implies Fréchet smooth continuity on `RapidSeq`.
3. `sl₂(ℝ)` commutation relations on `holoDiscreteRep k` and `antiHoloDiscreteRep 2`.
4. Explicit `D₂ × D₂ → D₄` direct-summand intertwiner: nonzero, `sl₂(ℝ)`-equivariant,
   Hilbert-tensor-bounded (`C = 1`), jointly continuous, and multiplicity-1 uniqueness.
5. Exact vanishing `Hom_{sl₂}(D₂^∞ × D₂^∞, D₂) = {0}`.
6. Strict separation on `D₂ × D₂* → ℂ`: 1-dimensional smooth intertwiner space spanned by
   `canonicalPairing`, whereas the Hilbert-tensor-bounded intertwiner space is `{0}`.
-/

namespace OMA

open scoped TensorProduct
open OMA.S_mo_405281

/-! ## Part 1: Universal Property via the Projective Tensor Product -/

private theorem part1_universal_property
    (G V₁ V₂ W : Type) [Group G]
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
    · rintro ⟨heq, k₁, k₂, C, hC, hbound⟩
      refine ⟨fun g v₁ v₂ => by simpa [TensorProduct.lift.tmul] using heq g v₁ v₂,
        k₁, k₂, C, hC, fun t n u v ht => ?_⟩
      rw [ht, map_sum]
      calc ‖∑ i : Fin n, (TensorProduct.lift B) (u i ⊗ₜ[ℂ] v i)‖
          ≤ ∑ i : Fin n, ‖(TensorProduct.lift B) (u i ⊗ₜ[ℂ] v i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖B (u i) (v i)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.lift.tmul]
        _ ≤ ∑ i : Fin n, C * R₁.seminorms.p k₁ (u i) * R₂.seminorms.p k₂ (v i) :=
            Finset.sum_le_sum fun i _ => hbound (u i) (v i)
        _ = C * ∑ i : Fin n, R₁.seminorms.p k₁ (u i) * R₂.seminorms.p k₂ (v i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨heq, k₁, k₂, C, hC, hbound⟩
      refine ⟨fun g v₁ v₂ => by simpa [TensorProduct.lift.tmul] using heq g v₁ v₂,
        k₁, k₂, C, hC, fun v₁ v₂ => ?_⟩
      have h1 := hbound (v₁ ⊗ₜ[ℂ] v₂) 1 (fun _ => v₁) (fun _ => v₂) (by simp)
      simpa [TensorProduct.lift.tmul, mul_assoc] using h1
  refine ⟨hiff, fun L hL => ?_⟩
  let B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] W :=
    { toFun := fun v₁ =>
        { toFun := fun v₂ => L (v₁ ⊗ₜ[ℂ] v₂)
          map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c x => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
      map_add' := fun x y => LinearMap.ext fun v₂ => by
        change L ((x + y) ⊗ₜ[ℂ] v₂) = L (x ⊗ₜ[ℂ] v₂) + L (y ⊗ₜ[ℂ] v₂)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c x => LinearMap.ext fun v₂ => by
        change L ((c • x) ⊗ₜ[ℂ] v₂) = c • L (x ⊗ₜ[ℂ] v₂)
        rw [← TensorProduct.smul_tmul', map_smul] }
  have hlift : TensorProduct.lift B = L := TensorProduct.ext' fun v₁ v₂ => rfl
  refine ⟨B, ⟨(hiff B).mpr (by rwa [hlift]), hlift⟩, ?_⟩
  intro B' ⟨_, hB'⟩
  refine LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => ?_
  have hpt := congrArg (fun f => f (v₁ ⊗ₜ[ℂ] v₂)) hB'
  simpa [B, TensorProduct.lift.tmul] using hpt

/-! ## Part 2: `RapidSeq`, `ℓ²` Norms, Truncation, and Hilbert-Tensor Inclusion -/

private lemma rapidSeminorm_nonneg (m : ℕ) (v : RapidSeq) : 0 ≤ rapidSeminorm m v :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _)

private lemma rapidSeminorm_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (v : RapidSeq) :
    rapidSeminorm m₁ v ≤ rapidSeminorm m₂ v := by
  refine (v.2 m₁).tsum_le_tsum (fun n => ?_) (v.2 m₂)
  have hbase : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase h) (norm_nonneg _)

private lemma rapidSeminorm_zero_eq (v : RapidSeq) :
    rapidSeminorm 0 v = ∑' n : ℕ, ‖v.1 n‖ := by
  simp [rapidSeminorm]

private lemma summable_norm_zero (v : RapidSeq) : Summable (fun n : ℕ => ‖v.1 n‖) := by
  simpa using v.2 0

private lemma norm_le_rapidSeminorm_zero (v : RapidSeq) (n : ℕ) :
    ‖v.1 n‖ ≤ rapidSeminorm 0 v := by
  rw [rapidSeminorm_zero_eq]
  exact Summable.le_tsum (summable_norm_zero v) n (fun _ _ => norm_nonneg _)

private lemma summable_l2 (v : RapidSeq) : Summable (fun n : ℕ => ‖v.1 n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((summable_norm_zero v).mul_left (rapidSeminorm 0 v))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (norm_le_rapidSeminorm_zero v n) (norm_nonneg _)

private lemma l2NormSq_nonneg (v : RapidSeq) : 0 ≤ l2NormSq v :=
  tsum_nonneg fun _ => sq_nonneg _

private lemma l2NormSq_le_rapidSeminorm_zero_sq (v : RapidSeq) :
    l2NormSq v ≤ (rapidSeminorm 0 v) ^ 2 := by
  calc l2NormSq v
      = ∑' n : ℕ, ‖v.1 n‖ ^ 2 := rfl
    _ ≤ ∑' n : ℕ, rapidSeminorm 0 v * ‖v.1 n‖ := by
        refine (summable_l2 v).tsum_le_tsum (fun n => ?_)
          ((summable_norm_zero v).mul_left (rapidSeminorm 0 v))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (norm_le_rapidSeminorm_zero v n) (norm_nonneg _)
    _ = rapidSeminorm 0 v * ∑' n : ℕ, ‖v.1 n‖ := tsum_mul_left
    _ = (rapidSeminorm 0 v) ^ 2 := by rw [← rapidSeminorm_zero_eq, sq]

private lemma eq_zero_of_l2NormSq_le_zero (v : RapidSeq) (h : l2NormSq v ≤ 0) : v = 0 := by
  apply Subtype.ext
  funext n
  have hle : ‖v.1 n‖ ^ 2 ≤ l2NormSq v :=
    Summable.le_tsum (summable_l2 v) n (fun _ _ => sq_nonneg _)
  have hsq : ‖v.1 n‖ ^ 2 = 0 := le_antisymm (hle.trans h) (sq_nonneg _)
  have hn : ‖v.1 n‖ = 0 := by nlinarith [norm_nonneg (v.1 n)]
  exact norm_eq_zero.mp hn

private lemma l2NormSq_add_le (v w : RapidSeq) :
    l2NormSq (v + w) ≤ 2 * l2NormSq v + 2 * l2NormSq w := by
  have hsum : Summable (fun n : ℕ => 2 * ‖v.1 n‖ ^ 2 + 2 * ‖w.1 n‖ ^ 2) :=
    ((summable_l2 v).mul_left 2).add ((summable_l2 w).mul_left 2)
  calc l2NormSq (v + w)
      ≤ ∑' n : ℕ, (2 * ‖v.1 n‖ ^ 2 + 2 * ‖w.1 n‖ ^ 2) := by
        refine (summable_l2 (v + w)).tsum_le_tsum (fun n => ?_) hsum
        have htri : ‖v.1 n + w.1 n‖ ≤ ‖v.1 n‖ + ‖w.1 n‖ := norm_add_le _ _
        have h1 : ‖v.1 n + w.1 n‖ ^ 2 ≤ (‖v.1 n‖ + ‖w.1 n‖) ^ 2 := by
          gcongr
        have h2 : (‖v.1 n‖ + ‖w.1 n‖) ^ 2 ≤ 2 * ‖v.1 n‖ ^ 2 + 2 * ‖w.1 n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖v.1 n‖ - ‖w.1 n‖)]
        exact h1.trans h2
    _ = (∑' n : ℕ, 2 * ‖v.1 n‖ ^ 2) + (∑' n : ℕ, 2 * ‖w.1 n‖ ^ 2) :=
        ((summable_l2 v).mul_left 2).tsum_add ((summable_l2 w).mul_left 2)
    _ = 2 * l2NormSq v + 2 * l2NormSq w := by rw [tsum_mul_left, tsum_mul_left]; rfl

private lemma l2NormSq_smul (c : ℂ) (v : RapidSeq) :
    l2NormSq (c • v) = ‖c‖ ^ 2 * l2NormSq v := by
  change ∑' n : ℕ, ‖c * v.1 n‖ ^ 2 = ‖c‖ ^ 2 * ∑' n : ℕ, ‖v.1 n‖ ^ 2
  rw [← tsum_mul_left]
  congr 1; funext n; rw [norm_mul, mul_pow]

private lemma l2NormSq_neg (v : RapidSeq) : l2NormSq (-v) = l2NormSq v := by
  change ∑' n : ℕ, ‖-(v.1 n)‖ ^ 2 = ∑' n : ℕ, ‖v.1 n‖ ^ 2
  congr 1; funext n; rw [norm_neg]

private lemma isRapidToL2Cont_smul (c : ℂ) {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq}
    (hB : IsRapidToL2Cont B) : IsRapidToL2Cont (c • B) := by
  rcases hB with ⟨k₁, k₂, C, hC, hbound⟩
  refine ⟨k₁, k₂, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun v w => ?_⟩
  change l2NormSq (c • B v w) ≤ (‖c‖ * C * rapidSeminorm k₁ v * rapidSeminorm k₂ w) ^ 2
  rw [l2NormSq_smul]
  calc ‖c‖ ^ 2 * l2NormSq (B v w)
      ≤ ‖c‖ ^ 2 * (C * rapidSeminorm k₁ v * rapidSeminorm k₂ w) ^ 2 :=
        mul_le_mul_of_nonneg_left (hbound v w) (sq_nonneg _)
    _ = (‖c‖ * C * rapidSeminorm k₁ v * rapidSeminorm k₂ w) ^ 2 := by ring

private lemma isRapidToL2Cont_sub {B₁ B₂ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq}
    (h₁ : IsRapidToL2Cont B₁) (h₂ : IsRapidToL2Cont B₂) :
    IsRapidToL2Cont (B₁ + (-1 : ℂ) • B₂) := by
  rcases h₁ with ⟨k₁, k₂, C₁, hC₁, hb₁⟩
  rcases h₂ with ⟨l₁, l₂, C₂, hC₂, hb₂⟩
  refine ⟨max k₁ l₁, max k₂ l₂, 2 * (C₁ + C₂), by linarith, fun v w => ?_⟩
  have hsub : (B₁ + (-1 : ℂ) • B₂) v w = B₁ v w + -(B₂ v w) := by
    simp [LinearMap.add_apply, LinearMap.smul_apply]
  rw [hsub]
  have hp1 : rapidSeminorm k₁ v ≤ rapidSeminorm (max k₁ l₁) v :=
    rapidSeminorm_mono (le_max_left _ _) v
  have hp2 : rapidSeminorm k₂ w ≤ rapidSeminorm (max k₂ l₂) w :=
    rapidSeminorm_mono (le_max_left _ _) w
  have hq1 : rapidSeminorm l₁ v ≤ rapidSeminorm (max k₁ l₁) v :=
    rapidSeminorm_mono (le_max_right _ _) v
  have hq2 : rapidSeminorm l₂ w ≤ rapidSeminorm (max k₂ l₂) w :=
    rapidSeminorm_mono (le_max_right _ _) w
  have hM1 : 0 ≤ rapidSeminorm (max k₁ l₁) v := rapidSeminorm_nonneg _ _
  have hM2 : 0 ≤ rapidSeminorm (max k₂ l₂) w := rapidSeminorm_nonneg _ _
  have h1 : l2NormSq (B₁ v w) ≤ (C₁ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 := by
    refine (hb₁ v w).trans ?_
    have hmul : C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w ≤
        C₁ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w := by
      have h0 : 0 ≤ rapidSeminorm k₁ v := rapidSeminorm_nonneg _ _
      have h0' : 0 ≤ rapidSeminorm k₂ w := rapidSeminorm_nonneg _ _
      gcongr
    have hnn : 0 ≤ C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w :=
      mul_nonneg (mul_nonneg hC₁ (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
    gcongr
  have h2 : l2NormSq (B₂ v w) ≤ (C₂ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 := by
    refine (hb₂ v w).trans ?_
    have hmul : C₂ * rapidSeminorm l₁ v * rapidSeminorm l₂ w ≤
        C₂ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w := by
      have h0 : 0 ≤ rapidSeminorm l₁ v := rapidSeminorm_nonneg _ _
      have h0' : 0 ≤ rapidSeminorm l₂ w := rapidSeminorm_nonneg _ _
      gcongr
    have hnn : 0 ≤ C₂ * rapidSeminorm l₁ v * rapidSeminorm l₂ w :=
      mul_nonneg (mul_nonneg hC₂ (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
    gcongr
  calc l2NormSq (B₁ v w + -(B₂ v w))
      ≤ 2 * l2NormSq (B₁ v w) + 2 * l2NormSq (-(B₂ v w)) := l2NormSq_add_le _ _
    _ = 2 * l2NormSq (B₁ v w) + 2 * l2NormSq (B₂ v w) := by rw [l2NormSq_neg]
    _ ≤ 2 * (C₁ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 +
        2 * (C₂ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 := by linarith
    _ ≤ (2 * (C₁ + C₂) * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 := by
        have hP : 0 ≤ (rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w) ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg hC₁ hC₂]

private lemma isRapidToComplexCont_smul (c : ℂ) {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ}
    (hB : IsRapidToComplexCont B) : IsRapidToComplexCont (c • B) := by
  rcases hB with ⟨k₁, k₂, C, hC, hbound⟩
  refine ⟨k₁, k₂, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun v w => ?_⟩
  change ‖c * B v w‖ ≤ ‖c‖ * C * rapidSeminorm k₁ v * rapidSeminorm k₂ w
  rw [norm_mul]
  calc ‖c‖ * ‖B v w‖
      ≤ ‖c‖ * (C * rapidSeminorm k₁ v * rapidSeminorm k₂ w) :=
        mul_le_mul_of_nonneg_left (hbound v w) (norm_nonneg c)
    _ = ‖c‖ * C * rapidSeminorm k₁ v * rapidSeminorm k₂ w := by ring

private lemma isRapidToComplexCont_sub {B₁ B₂ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ}
    (h₁ : IsRapidToComplexCont B₁) (h₂ : IsRapidToComplexCont B₂) :
    IsRapidToComplexCont (B₁ - B₂) := by
  rcases h₁ with ⟨k₁, k₂, C₁, hC₁, hb₁⟩
  rcases h₂ with ⟨l₁, l₂, C₂, hC₂, hb₂⟩
  refine ⟨max k₁ l₁, max k₂ l₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun v w => ?_⟩
  have hp1 : rapidSeminorm k₁ v ≤ rapidSeminorm (max k₁ l₁) v :=
    rapidSeminorm_mono (le_max_left _ _) v
  have hp2 : rapidSeminorm k₂ w ≤ rapidSeminorm (max k₂ l₂) w :=
    rapidSeminorm_mono (le_max_left _ _) w
  have hq1 : rapidSeminorm l₁ v ≤ rapidSeminorm (max k₁ l₁) v :=
    rapidSeminorm_mono (le_max_right _ _) v
  have hq2 : rapidSeminorm l₂ w ≤ rapidSeminorm (max k₂ l₂) w :=
    rapidSeminorm_mono (le_max_right _ _) w
  have h0_1 : 0 ≤ rapidSeminorm k₁ v := rapidSeminorm_nonneg _ _
  have h0_2 : 0 ≤ rapidSeminorm k₂ w := rapidSeminorm_nonneg _ _
  have h0_3 : 0 ≤ rapidSeminorm l₁ v := rapidSeminorm_nonneg _ _
  have h0_4 : 0 ≤ rapidSeminorm l₂ w := rapidSeminorm_nonneg _ _
  change ‖B₁ v w - B₂ v w‖ ≤ (C₁ + C₂) * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w
  calc ‖B₁ v w - B₂ v w‖
      ≤ ‖B₁ v w‖ + ‖B₂ v w‖ := norm_sub_le _ _
    _ ≤ C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w +
        C₂ * rapidSeminorm l₁ v * rapidSeminorm l₂ w := add_le_add (hb₁ v w) (hb₂ v w)
    _ ≤ C₁ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w +
        C₂ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w := by
        have hM1 : 0 ≤ rapidSeminorm (max k₁ l₁) v := rapidSeminorm_nonneg _ _
        have ha : C₁ * rapidSeminorm k₁ v * rapidSeminorm k₂ w ≤
            C₁ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1 hC₁) hp2 h0_2 (mul_nonneg hC₁ hM1)
        have hb : C₂ * rapidSeminorm l₁ v * rapidSeminorm l₂ w ≤
            C₂ * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq1 hC₂) hq2 h0_4 (mul_nonneg hC₂ hM1)
        exact add_le_add ha hb
    _ = (C₁ + C₂) * rapidSeminorm (max k₁ l₁) v * rapidSeminorm (max k₂ l₂) w := by ring

private lemma tensorMatrix_tmul (u v : RapidSeq) (a b : ℕ) :
    tensorMatrix (u ⊗ₜ[ℂ] v) a b = u.1 a * v.1 b := rfl

private lemma hilbTensorNormSq_tmul (u v : RapidSeq) :
    hilbTensorNormSq (u ⊗ₜ[ℂ] v) = l2NormSq u * l2NormSq v := by
  unfold hilbTensorNormSq l2NormSq
  calc ∑' a : ℕ, ∑' b : ℕ, ‖tensorMatrix (u ⊗ₜ[ℂ] v) a b‖ ^ 2
      = ∑' a : ℕ, ∑' b : ℕ, ‖u.1 a‖ ^ 2 * ‖v.1 b‖ ^ 2 := by
        congr 1; funext a; congr 1; funext b
        rw [tensorMatrix_tmul, norm_mul, mul_pow]
    _ = ∑' a : ℕ, ‖u.1 a‖ ^ 2 * ∑' b : ℕ, ‖v.1 b‖ ^ 2 := by
        congr 1; funext a; rw [tsum_mul_left]
    _ = (∑' a : ℕ, ‖u.1 a‖ ^ 2) * (∑' b : ℕ, ‖v.1 b‖ ^ 2) := tsum_mul_right

private theorem part2_hilb_implies_cont :
    (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq,
        IsRapidToL2HilbTensorBounded B → IsRapidToL2Cont B) ∧
    (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ,
        IsRapidToComplexHilbTensorBounded B → IsRapidToComplexCont B) := by
  constructor
  · intro B ⟨C, hC, hbound⟩
    refine ⟨0, 0, C, hC, fun v w => ?_⟩
    have h1 := hbound (v ⊗ₜ[ℂ] w)
    rw [TensorProduct.lift.tmul, hilbTensorNormSq_tmul] at h1
    have hv := l2NormSq_le_rapidSeminorm_zero_sq v
    have hw := l2NormSq_le_rapidSeminorm_zero_sq w
    have hprod : l2NormSq v * l2NormSq w ≤ (rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2 :=
      mul_le_mul hv hw (l2NormSq_nonneg w) (sq_nonneg _)
    calc l2NormSq (B v w)
        ≤ C ^ 2 * (l2NormSq v * l2NormSq w) := h1
      _ ≤ C ^ 2 * ((rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg C)
      _ = (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by ring
  · intro B ⟨C, hC, hbound⟩
    refine ⟨0, 0, C, hC, fun v w => ?_⟩
    have h1 := hbound (v ⊗ₜ[ℂ] w)
    rw [TensorProduct.lift.tmul, hilbTensorNormSq_tmul] at h1
    have hv := l2NormSq_le_rapidSeminorm_zero_sq v
    have hw := l2NormSq_le_rapidSeminorm_zero_sq w
    have hprod : l2NormSq v * l2NormSq w ≤ (rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2 :=
      mul_le_mul hv hw (l2NormSq_nonneg w) (sq_nonneg _)
    have hsq : ‖B v w‖ ^ 2 ≤ (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by
      calc ‖B v w‖ ^ 2
          ≤ C ^ 2 * (l2NormSq v * l2NormSq w) := h1
        _ ≤ C ^ 2 * ((rapidSeminorm 0 v) ^ 2 * (rapidSeminorm 0 w) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg C)
        _ = (C * rapidSeminorm 0 v * rapidSeminorm 0 w) ^ 2 := by ring
    have hrhs : 0 ≤ C * rapidSeminorm 0 v * rapidSeminorm 0 w :=
      mul_nonneg (mul_nonneg hC (rapidSeminorm_nonneg 0 v)) (rapidSeminorm_nonneg 0 w)
    nlinarith [norm_nonneg (B v w)]

private def tailSeq (N : ℕ) (v : RapidSeq) : RapidSeq :=
  ⟨fun n => if n < N then 0 else v.1 n, fun m => by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (norm_nonneg _))
      (fun n => ?_) (v.2 m)
    by_cases h : n < N
    · simp [h]; positivity
    · simp [h]⟩

private lemma eq_finset_sum_add_tail (N : ℕ) (v : RapidSeq) :
    v = (∑ i ∈ Finset.range N, v.1 i • basisVec i) + tailSeq N v := by
  apply Subtype.ext
  funext n
  have hsum : (∑ i ∈ Finset.range N, v.1 i • basisVec i).1 n =
      ∑ i ∈ Finset.range N, (v.1 i • basisVec i).1 n := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ i ∈ Finset.range k, v.1 i • basisVec i).1 n + (v.1 k • basisVec k).1 n = _
      rw [ih]
  change v.1 n = (∑ i ∈ Finset.range N, v.1 i • basisVec i).1 n + (tailSeq N v).1 n
  rw [hsum]
  by_cases hn : n < N
  · have hsingle : ∑ i ∈ Finset.range N, (v.1 i • basisVec i).1 n = v.1 n := by
      rw [Finset.sum_eq_single n]
      · simp [basisVec]
      · intro b _ hbn
        simp [basisVec, Ne.symm hbn]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hn))
    rw [hsingle]
    simp [tailSeq, hn]
  · have hzero : ∑ i ∈ Finset.range N, (v.1 i • basisVec i).1 n = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hne : n ≠ i := by omega
      simp [basisVec, hne]
    rw [hzero]
    simp [tailSeq, hn]

private lemma rapidSeminorm_tail_eq_sub (m N : ℕ) (v : RapidSeq) :
    rapidSeminorm m (tailSeq N v) =
      rapidSeminorm m v - ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖ := by
  have h1 := ((tailSeq N v).2 m).sum_add_tsum_nat_add N
  have h2 := (v.2 m).sum_add_tsum_nat_add N
  have hzero : ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖(tailSeq N v).1 i‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiN : i < N := Finset.mem_range.mp hi
    simp [tailSeq, hiN]
  have hshift : (∑' i : ℕ, (((i + N : ℕ) + 1 : ℝ) ^ m) * ‖(tailSeq N v).1 (i + N)‖) =
      ∑' i : ℕ, (((i + N : ℕ) + 1 : ℝ) ^ m) * ‖v.1 (i + N)‖ := by
    congr 1; funext i
    have hnot : ¬ (i + N < N) := by omega
    simp [tailSeq, hnot]
  unfold rapidSeminorm
  linarith

private lemma exists_tail_rapidSeminorm_lt (m : ℕ) (v : RapidSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, rapidSeminorm m (tailSeq N v) < ε := by
  have htend := (v.2 m).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hdist := hN N le_rfl
  rw [Real.dist_eq] at hdist
  have hsub := rapidSeminorm_tail_eq_sub m N v
  have hnn : 0 ≤ rapidSeminorm m (tailSeq N v) := rapidSeminorm_nonneg m (tailSeq N v)
  have habs : |∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖ - rapidSeminorm m v| =
      rapidSeminorm m (tailSeq N v) := by
    rw [hsub]
    have hneg : ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖ - rapidSeminorm m v =
        -(rapidSeminorm m v - ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖) := by ring
    rw [hneg, abs_neg, abs_of_nonneg (by linarith)]
  have hdist' : |∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ m) * ‖v.1 i‖ - rapidSeminorm m v| < ε := hdist
  linarith

private lemma eq_zero_of_cont_l2_of_basis_zero
    {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq}
    (hcont : IsRapidToL2Cont B)
    (hbasis : ∀ a b : ℕ, B (basisVec a) (basisVec b) = 0) : B = 0 := by
  rcases hcont with ⟨k₁, k₂, C, hC, hbound⟩
  have hleft : ∀ (a : ℕ) (w : RapidSeq), B (basisVec a) w = 0 := by
    intro a w
    refine eq_zero_of_l2NormSq_le_zero _ ?_
    by_contra hpos
    push Not at hpos
    set M : ℝ := C * rapidSeminorm k₁ (basisVec a) + 1
    have hMpos : 0 < M := by
      have : 0 ≤ C * rapidSeminorm k₁ (basisVec a) := mul_nonneg hC (rapidSeminorm_nonneg _ _)
      linarith
    have hε : 0 < Real.sqrt (l2NormSq (B (basisVec a) w)) / (2 * M) := by
      positivity
    rcases exists_tail_rapidSeminorm_lt k₂ w hε with ⟨N, hN⟩
    have hEq : B (basisVec a) w = B (basisVec a) (tailSeq N w) := by
      conv_lhs => rw [eq_finset_sum_add_tail N w]
      rw [map_add, map_sum]
      have hsum0 : ∑ i ∈ Finset.range N, (B (basisVec a)) (w.1 i • basisVec i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hbasis a i, smul_zero]
      rw [hsum0, zero_add]
    have hle := hbound (basisVec a) (tailSeq N w)
    rw [← hEq] at hle
    have hlt1 : C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w) <
        M * (Real.sqrt (l2NormSq (B (basisVec a) w)) / (2 * M)) := by
      have hnn : 0 ≤ rapidSeminorm k₂ (tailSeq N w) := rapidSeminorm_nonneg _ _
      have hCM : C * rapidSeminorm k₁ (basisVec a) ≤ M := by linarith
      calc C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w)
          ≤ M * rapidSeminorm k₂ (tailSeq N w) := mul_le_mul_of_nonneg_right hCM hnn
        _ < M * (Real.sqrt (l2NormSq (B (basisVec a) w)) / (2 * M)) :=
            mul_lt_mul_of_pos_left hN hMpos
    have hsimp : M * (Real.sqrt (l2NormSq (B (basisVec a) w)) / (2 * M)) =
        Real.sqrt (l2NormSq (B (basisVec a) w)) / 2 := by
      field_simp [ne_of_gt hMpos]
    rw [hsimp] at hlt1
    have hnnL : 0 ≤ C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w) :=
      mul_nonneg (mul_nonneg hC (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
    have hsqlt : (C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w)) ^ 2 <
        (Real.sqrt (l2NormSq (B (basisVec a) w)) / 2) ^ 2 := by
      nlinarith
    have hsqeval : (Real.sqrt (l2NormSq (B (basisVec a) w)) / 2) ^ 2 =
        l2NormSq (B (basisVec a) w) / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]; norm_num
    linarith
  ext v w
  change (B v w).1 _ = (0 : RapidSeq).1 _
  suffices hvw : B v w = 0 by rw [hvw]
  refine eq_zero_of_l2NormSq_le_zero _ ?_
  by_contra hpos
  push Not at hpos
  set M : ℝ := C * rapidSeminorm k₂ w + 1
  have hMpos : 0 < M := by
    have : 0 ≤ C * rapidSeminorm k₂ w := mul_nonneg hC (rapidSeminorm_nonneg _ _)
    linarith
  have hε : 0 < Real.sqrt (l2NormSq (B v w)) / (2 * M) := by positivity
  rcases exists_tail_rapidSeminorm_lt k₁ v hε with ⟨N, hN⟩
  have hEq : B v w = B (tailSeq N v) w := by
    conv_lhs => rw [eq_finset_sum_add_tail N v]
    rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    have hsum0 : ∑ i ∈ Finset.range N, (B (v.1 i • basisVec i)) w = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, hleft i w, smul_zero]
    rw [hsum0, zero_add]
  have hle := hbound (tailSeq N v) w
  rw [← hEq] at hle
  have hlt1 : C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w <
      Real.sqrt (l2NormSq (B v w)) / 2 := by
    have hnn : 0 ≤ rapidSeminorm k₁ (tailSeq N v) := rapidSeminorm_nonneg _ _
    have hCM : C * rapidSeminorm k₂ w ≤ M := by linarith
    calc C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w
        = (C * rapidSeminorm k₂ w) * rapidSeminorm k₁ (tailSeq N v) := by ring
      _ ≤ M * rapidSeminorm k₁ (tailSeq N v) := mul_le_mul_of_nonneg_right hCM hnn
      _ < M * (Real.sqrt (l2NormSq (B v w)) / (2 * M)) := mul_lt_mul_of_pos_left hN hMpos
      _ = Real.sqrt (l2NormSq (B v w)) / 2 := by field_simp [ne_of_gt hMpos]
  have hnnL : 0 ≤ C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w :=
    mul_nonneg (mul_nonneg hC (rapidSeminorm_nonneg _ _)) (rapidSeminorm_nonneg _ _)
  have hsqlt : (C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w) ^ 2 <
      (Real.sqrt (l2NormSq (B v w)) / 2) ^ 2 := by nlinarith
  have hsqeval : (Real.sqrt (l2NormSq (B v w)) / 2) ^ 2 = l2NormSq (B v w) / 4 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]; norm_num
  linarith

private lemma eq_zero_of_cont_complex_of_basis_zero
    {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ}
    (hcont : IsRapidToComplexCont B)
    (hbasis : ∀ a b : ℕ, B (basisVec a) (basisVec b) = 0) : B = 0 := by
  rcases hcont with ⟨k₁, k₂, C, hC, hbound⟩
  have hleft : ∀ (a : ℕ) (w : RapidSeq), B (basisVec a) w = 0 := by
    intro a w
    by_contra hne
    have hpos : 0 < ‖B (basisVec a) w‖ := norm_pos_iff.mpr hne
    set M : ℝ := C * rapidSeminorm k₁ (basisVec a) + 1
    have hMpos : 0 < M := by
      have : 0 ≤ C * rapidSeminorm k₁ (basisVec a) := mul_nonneg hC (rapidSeminorm_nonneg _ _)
      linarith
    have hε : 0 < ‖B (basisVec a) w‖ / (2 * M) := by positivity
    rcases exists_tail_rapidSeminorm_lt k₂ w hε with ⟨N, hN⟩
    have hEq : B (basisVec a) w = B (basisVec a) (tailSeq N w) := by
      conv_lhs => rw [eq_finset_sum_add_tail N w]
      rw [map_add, map_sum]
      have hsum0 : ∑ i ∈ Finset.range N, (B (basisVec a)) (w.1 i • basisVec i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hbasis a i, smul_zero]
      rw [hsum0, zero_add]
    have hle := hbound (basisVec a) (tailSeq N w)
    rw [← hEq] at hle
    have hnn : 0 ≤ rapidSeminorm k₂ (tailSeq N w) := rapidSeminorm_nonneg _ _
    have hCM : C * rapidSeminorm k₁ (basisVec a) ≤ M := by linarith
    have hlt1 : C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w) <
        ‖B (basisVec a) w‖ / 2 := by
      calc C * rapidSeminorm k₁ (basisVec a) * rapidSeminorm k₂ (tailSeq N w)
          ≤ M * rapidSeminorm k₂ (tailSeq N w) := mul_le_mul_of_nonneg_right hCM hnn
        _ < M * (‖B (basisVec a) w‖ / (2 * M)) := mul_lt_mul_of_pos_left hN hMpos
        _ = ‖B (basisVec a) w‖ / 2 := by field_simp [ne_of_gt hMpos]
    linarith
  ext v w
  change B v w = 0
  by_contra hne
  have hpos : 0 < ‖B v w‖ := norm_pos_iff.mpr hne
  set M : ℝ := C * rapidSeminorm k₂ w + 1
  have hMpos : 0 < M := by
    have : 0 ≤ C * rapidSeminorm k₂ w := mul_nonneg hC (rapidSeminorm_nonneg _ _)
    linarith
  have hε : 0 < ‖B v w‖ / (2 * M) := by positivity
  rcases exists_tail_rapidSeminorm_lt k₁ v hε with ⟨N, hN⟩
  have hEq : B v w = B (tailSeq N v) w := by
    conv_lhs => rw [eq_finset_sum_add_tail N v]
    rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    have hsum0 : ∑ i ∈ Finset.range N, (B (v.1 i • basisVec i)) w = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, hleft i w, smul_zero]
    rw [hsum0, zero_add]
  have hle := hbound (tailSeq N v) w
  rw [← hEq] at hle
  have hnn : 0 ≤ rapidSeminorm k₁ (tailSeq N v) := rapidSeminorm_nonneg _ _
  have hCM : C * rapidSeminorm k₂ w ≤ M := by linarith
  have hlt1 : C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w < ‖B v w‖ / 2 := by
    calc C * rapidSeminorm k₁ (tailSeq N v) * rapidSeminorm k₂ w
        = (C * rapidSeminorm k₂ w) * rapidSeminorm k₁ (tailSeq N v) := by ring
      _ ≤ M * rapidSeminorm k₁ (tailSeq N v) := mul_le_mul_of_nonneg_right hCM hnn
      _ < M * (‖B v w‖ / (2 * M)) := mul_lt_mul_of_pos_left hN hMpos
      _ = ‖B v w‖ / 2 := by field_simp [ne_of_gt hMpos]
  linarith

/-! ## Part 3a: `sl₂(ℝ)` Commutation Relations and Basis Action -/

private lemma holo_isSl2Rep (k : ℕ) : IsSl2Rep (holoDiscreteRep k) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · apply Subtype.ext; funext n
    cases n with
    | zero => simp [holoDiscreteRep]
    | succ m =>
      change ((k + 2 * (m + 1) : ℕ) : ℂ) *
          (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 m) -
          (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (((k + 2 * m : ℕ) : ℂ) * v.1 m)) =
          (2 : ℂ) *
            (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 m)
      push_cast; ring
  · apply Subtype.ext; funext n
    change ((k + 2 * n : ℕ) : ℂ) *
        (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) -
        (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((k + 2 * (n + 1) : ℕ) : ℂ) * v.1 (n + 1))) =
        (-2 : ℂ) *
          (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1))
    push_cast; ring
  · apply Subtype.ext; funext n
    cases n with
    | zero =>
      change (0 : ℂ) -
        (((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + (0 + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 0)) =
        -(((k + 2 * 0 : ℕ) : ℂ) * v.1 0)
      have hsq : Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + 0 : ℕ) : ℝ)) *
          Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + (0 + 1) - 1 : ℕ) : ℝ)) = (k : ℝ) := by
        have h1 : k + (0 + 1) - 1 = k + 0 := by omega
        rw [h1, Real.mul_self_sqrt (by positivity)]
        simp
      have hsqC : (((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + (0 + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ)) = (k : ℂ) := by
        exact_mod_cast hsq
      calc (0 : ℂ) -
            (((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
              (((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + (0 + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 0))
          = -((((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((k + (0 + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ)) * v.1 0) := by
              ring
        _ = -(((k + 2 * 0 : ℕ) : ℂ) * v.1 0) := by rw [hsqC]; simp
    | succ m =>
      change (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (m + 1))) -
          (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
            (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + ((m + 1) + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 (m + 1))) =
          -(((k + 2 * (m + 1) : ℕ) : ℂ) * v.1 (m + 1))
      have hsq1 : Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) *
          Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) := by
        have h1 : k + (m + 1) - 1 = k + m := by omega
        rw [h1, Real.mul_self_sqrt (by positivity)]
      have hsq2 : Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ)) *
          Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + ((m + 1) + 1) - 1 : ℕ) : ℝ)) =
          (((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ) := by
        have h2 : k + ((m + 1) + 1) - 1 = k + (m + 1) := by omega
        rw [h2, Real.mul_self_sqrt (by positivity)]
      have hsq1C : (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) : ℝ) : ℂ)) =
          (((m + 1 : ℕ) : ℂ) * ((k + m : ℕ) : ℂ)) := by exact_mod_cast hsq1
      have hsq2C : (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + ((m + 1) + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
          ((((m + 1) + 1 : ℕ) : ℂ) * ((k + (m + 1) : ℕ) : ℂ)) := by exact_mod_cast hsq2
      calc (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (m + 1))) -
            (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + ((m + 1) + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                v.1 (m + 1)))
          = ((((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) : ℝ) : ℂ)) -
            (((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((((m + 1) + 1 : ℕ) : ℝ) * ((k + ((m + 1) + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ))) *
            v.1 (m + 1) := by ring
        _ = ((((m + 1 : ℕ) : ℂ) * ((k + m : ℕ) : ℂ)) -
            ((((m + 1) + 1 : ℕ) : ℂ) * ((k + (m + 1) : ℕ) : ℂ))) * v.1 (m + 1) := by
            rw [hsq1C, hsq2C]
        _ = -(((k + 2 * (m + 1) : ℕ) : ℂ) * v.1 (m + 1)) := by push_cast; ring

private lemma antiHolo_isSl2Rep (k : ℕ) : IsSl2Rep (antiHoloDiscreteRep k) := by
  rcases holo_isSl2Rep k with ⟨hHE, hHF, hEF⟩
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · change -((holoDiscreteRep k).opH (-((holoDiscreteRep k).opF v))) -
        (-((holoDiscreteRep k).opF (-((holoDiscreteRep k).opH v)))) =
      (2 : ℂ) • (-((holoDiscreteRep k).opF v))
    rw [map_neg, map_neg, neg_neg, neg_neg, hHF v]
    simp [smul_neg, neg_smul]
  · change -((holoDiscreteRep k).opH (-((holoDiscreteRep k).opE v))) -
        (-((holoDiscreteRep k).opE (-((holoDiscreteRep k).opH v)))) =
      (-2 : ℂ) • (-((holoDiscreteRep k).opE v))
    rw [map_neg, map_neg, neg_neg, neg_neg, hHE v]
    simp [smul_neg, neg_smul]
  · change -((holoDiscreteRep k).opF (-((holoDiscreteRep k).opE v))) -
        (-((holoDiscreteRep k).opE (-((holoDiscreteRep k).opF v)))) =
      -(-((holoDiscreteRep k).opH v))
    rw [map_neg, map_neg, neg_neg, neg_neg, neg_neg]
    have h := hEF v
    calc (holoDiscreteRep k).opF ((holoDiscreteRep k).opE v) -
            (holoDiscreteRep k).opE ((holoDiscreteRep k).opF v)
        = -((holoDiscreteRep k).opE ((holoDiscreteRep k).opF v) -
            (holoDiscreteRep k).opF ((holoDiscreteRep k).opE v)) := by abel
      _ = -(-((holoDiscreteRep k).opH v)) := by rw [h]
      _ = (holoDiscreteRep k).opH v := neg_neg _

private lemma holo_opH_basis (k a : ℕ) :
    (holoDiscreteRep k).opH (basisVec a) = ((k + 2 * a : ℕ) : ℂ) • basisVec a := by
  apply Subtype.ext; funext n
  by_cases h : n = a
  · subst h; simp [holoDiscreteRep, basisVec]
  · simp [holoDiscreteRep, basisVec, h]

private lemma holo_opE_basis (k a : ℕ) :
    (holoDiscreteRep k).opE (basisVec a) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) • basisVec (a + 1) := by
  apply Subtype.ext; funext n
  cases n with
  | zero => simp [holoDiscreteRep, basisVec]
  | succ m =>
    by_cases h : m = a
    · subst h
      have hkn : k + (m + 1) - 1 = k + m := by omega
      change ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (basisVec m).1 m =
        ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) : ℝ) : ℂ) *
          (basisVec (m + 1)).1 (m + 1)
      rw [hkn]; simp [basisVec]
    · simp [holoDiscreteRep, basisVec, h]

private lemma holo_opF_basis_zero (k : ℕ) :
    (holoDiscreteRep k).opF (basisVec 0) = 0 := by
  apply Subtype.ext; funext n
  simp [holoDiscreteRep, basisVec]

private lemma holo_opF_basis_succ (k a : ℕ) :
    (holoDiscreteRep k).opF (basisVec (a + 1)) =
      ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((k + a : ℕ) : ℝ)) : ℝ) : ℂ) • basisVec a := by
  apply Subtype.ext; funext n
  by_cases h : n = a
  · subst h; simp [holoDiscreteRep, basisVec]
  · simp [holoDiscreteRep, basisVec, h]

/-! ## Part 3b: Explicit Direct Summand `D₂ × D₂ → D₄` -/

private lemma d2d2ToD4Map_basis (a b : ℕ) :
    d2d2ToD4Map (basisVec a) (basisVec b) =
      ((d2d2ToD4Coeff a b : ℝ) : ℂ) • basisVec (a + b) := by
  apply Subtype.ext; funext c
  change ∑ i ∈ Finset.range (c + 1),
      ((d2d2ToD4Coeff i (c - i) : ℝ) : ℂ) * (basisVec a).1 i * (basisVec b).1 (c - i) =
    ((d2d2ToD4Coeff a b : ℝ) : ℂ) * (basisVec (a + b)).1 c
  by_cases hc : c = a + b
  · subst hc
    rw [Finset.sum_eq_single a]
    · simp [basisVec]
    · intro i _ hia
      simp [basisVec, hia]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · have hzero : ∑ i ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff i (c - i) : ℝ) : ℂ) * (basisVec a).1 i * (basisVec b).1 (c - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases hia : i = a
      · subst hia
        have hi_le : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcb : c - i ≠ b := by omega
        simp [basisVec, hcb]
      · simp [basisVec, hia]
    rw [hzero]
    simp [basisVec, hc]

private lemma d2d2ToD4Map_ne_zero : d2d2ToD4Map ≠ 0 := by
  intro h0
  have h1 : (d2d2ToD4Map (basisVec 0) (basisVec 0)).1 0 = 0 := by rw [h0]; rfl
  rw [d2d2ToD4Map_basis] at h1
  have hcoeff : d2d2ToD4Coeff 0 0 = 1 := by
    unfold d2d2ToD4Coeff; norm_num
  simp [basisVec, hcoeff] at h1

private lemma d2d2ToD4Coeff_E_id (a b : ℕ) :
    d2d2ToD4Coeff (a + 1) b * Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) +
    d2d2ToD4Coeff a (b + 1) * Real.sqrt (((b + 1 : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) =
    Real.sqrt ((((a + b) + 1 : ℕ) : ℝ) * ((4 + (a + b) : ℕ) : ℝ)) * d2d2ToD4Coeff a b := by
  unfold d2d2ToD4Coeff
  set D : ℝ := (((a + b + 2 : ℝ) * (a + b + 3 : ℝ)) * (a + b + 4 : ℝ))
  have hDpos : 0 < D := by positivity
  have hA : (a : ℝ) + 1 > 0 := by positivity
  have hB : (b : ℝ) + 1 > 0 := by positivity
  have hA2 : (a : ℝ) + 2 > 0 := by positivity
  have hB2 : (b : ℝ) + 2 > 0 := by positivity
  have hAB1 : (a : ℝ) + (b : ℝ) + 1 > 0 := by positivity
  have hAB4 : (a : ℝ) + (b : ℝ) + 4 > 0 := by positivity
  have hterm1 :
      Real.sqrt ((6 * (((a + 1 : ℕ) + 1 : ℝ) * (b + 1 : ℝ))) /
        ((((a + 1 : ℕ) + b + 1 : ℝ) * ((a + 1 : ℕ) + b + 2 : ℝ)) * ((a + 1 : ℕ) + b + 3 : ℝ))) *
      Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) =
      ((a : ℝ) + 2) * Real.sqrt ((6 * (((a : ℝ) + 1) * ((b : ℝ) + 1))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((a : ℝ) + 2) = Real.sqrt (((a : ℝ) + 2) ^ 2) := (Real.sqrt_sq (le_of_lt hA2)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  have hterm2 :
      Real.sqrt ((6 * ((a + 1 : ℝ) * ((b + 1 : ℕ) + 1 : ℝ))) /
        (((a + (b + 1 : ℕ) + 1 : ℝ) * (a + (b + 1 : ℕ) + 2 : ℝ)) * (a + (b + 1 : ℕ) + 3 : ℝ))) *
      Real.sqrt (((b + 1 : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) =
      ((b : ℝ) + 2) * Real.sqrt ((6 * (((a : ℝ) + 1) * ((b : ℝ) + 1))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((b : ℝ) + 2) = Real.sqrt (((b : ℝ) + 2) ^ 2) := (Real.sqrt_sq (le_of_lt hB2)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  have hrhs :
      Real.sqrt ((((a + b) + 1 : ℕ) : ℝ) * ((4 + (a + b) : ℕ) : ℝ)) *
      Real.sqrt ((6 * ((a + 1 : ℝ) * (b + 1 : ℝ))) /
        (((a + b + 1 : ℝ) * (a + b + 2 : ℝ)) * (a + b + 3 : ℝ))) =
      (((a : ℝ) + (b : ℝ) + 4)) * Real.sqrt ((6 * (((a : ℝ) + 1) * ((b : ℝ) + 1))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((a : ℝ) + (b : ℝ) + 4) = Real.sqrt (((a : ℝ) + (b : ℝ) + 4) ^ 2) :=
      (Real.sqrt_sq (le_of_lt hAB4)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  rw [hterm1, hterm2, hrhs]; ring

private lemma d2d2ToD4Coeff_F_id_inner (a b : ℕ) :
    d2d2ToD4Coeff a (b + 1) * Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) +
    d2d2ToD4Coeff (a + 1) b * Real.sqrt (((b + 1 : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) =
    Real.sqrt ((((a + b + 1) + 1 : ℕ) : ℝ) * ((4 + (a + b + 1) : ℕ) : ℝ)) *
      d2d2ToD4Coeff (a + 1) (b + 1) := by
  unfold d2d2ToD4Coeff
  set D : ℝ := (((a + b + 2 : ℝ) * (a + b + 3 : ℝ)) * (a + b + 4 : ℝ))
  have hDpos : 0 < D := by positivity
  have hA1 : (a : ℝ) + 1 > 0 := by positivity
  have hB1 : (b : ℝ) + 1 > 0 := by positivity
  have hAB2 : (a : ℝ) + (b : ℝ) + 2 > 0 := by positivity
  have hterm1 :
      Real.sqrt ((6 * ((a + 1 : ℝ) * ((b + 1 : ℕ) + 1 : ℝ))) /
        (((a + (b + 1 : ℕ) + 1 : ℝ) * (a + (b + 1 : ℕ) + 2 : ℝ)) * (a + (b + 1 : ℕ) + 3 : ℝ))) *
      Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) =
      ((a : ℝ) + 1) * Real.sqrt ((6 * (((a : ℝ) + 2) * ((b : ℝ) + 2))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((a : ℝ) + 1) = Real.sqrt (((a : ℝ) + 1) ^ 2) := (Real.sqrt_sq (le_of_lt hA1)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  have hterm2 :
      Real.sqrt ((6 * (((a + 1 : ℕ) + 1 : ℝ) * (b + 1 : ℝ))) /
        ((((a + 1 : ℕ) + b + 1 : ℝ) * ((a + 1 : ℕ) + b + 2 : ℝ)) * ((a + 1 : ℕ) + b + 3 : ℝ))) *
      Real.sqrt (((b + 1 : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) =
      ((b : ℝ) + 1) * Real.sqrt ((6 * (((a : ℝ) + 2) * ((b : ℝ) + 2))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((b : ℝ) + 1) = Real.sqrt (((b : ℝ) + 1) ^ 2) := (Real.sqrt_sq (le_of_lt hB1)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  have hrhs :
      Real.sqrt ((((a + b + 1) + 1 : ℕ) : ℝ) * ((4 + (a + b + 1) : ℕ) : ℝ)) *
      Real.sqrt ((6 * (((a + 1 : ℕ) + 1 : ℝ) * ((b + 1 : ℕ) + 1 : ℝ))) /
        ((((a + 1 : ℕ) + (b + 1 : ℕ) + 1 : ℝ) * ((a + 1 : ℕ) + (b + 1 : ℕ) + 2 : ℝ)) *
          ((a + 1 : ℕ) + (b + 1 : ℕ) + 3 : ℝ))) =
      ((a : ℝ) + (b : ℝ) + 2) * Real.sqrt ((6 * (((a : ℝ) + 2) * ((b : ℝ) + 2))) / D) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((a : ℝ) + (b : ℝ) + 2) = Real.sqrt (((a : ℝ) + (b : ℝ) + 2) ^ 2) :=
      (Real.sqrt_sq (le_of_lt hAB2)).symm
    conv_rhs => rw [hsq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; dsimp [D]; field_simp; ring
  rw [hterm1, hterm2, hrhs]; ring

private lemma d2d2ToD4Coeff_F_id_edge (c : ℕ) :
    d2d2ToD4Coeff 0 c * Real.sqrt (((c + 1 : ℕ) : ℝ) * ((2 + c : ℕ) : ℝ)) =
    Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) * d2d2ToD4Coeff 0 (c + 1) := by
  unfold d2d2ToD4Coeff
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1; push_cast; field_simp; ring

private lemma d2d2ToD4Coeff_symm (a b : ℕ) : d2d2ToD4Coeff a b = d2d2ToD4Coeff b a := by
  unfold d2d2ToD4Coeff
  congr 1; ring

private lemma d2d2ToD4Map_equiv :
    IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) d2d2ToD4Map := by
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · apply Subtype.ext; funext c
    change (∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (((2 + 2 * a : ℕ) : ℂ) * v.1 a) * w.1 (c - a)) +
      (∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * (((2 + 2 * (c - a) : ℕ) : ℂ) * w.1 (c - a))) =
      ((4 + 2 * c : ℕ) : ℂ) * ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hnat : (2 + 2 * a) + (2 + 2 * (c - a)) = 4 + 2 * c := by omega
    have hcast : ((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * (c - a) : ℕ) : ℂ) = ((4 + 2 * c : ℕ) : ℂ) := by
      exact_mod_cast hnat
    calc ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (((2 + 2 * a : ℕ) : ℂ) * v.1 a) * w.1 (c - a) +
          ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * (((2 + 2 * (c - a) : ℕ) : ℂ) * w.1 (c - a))
        = (((2 + 2 * a : ℕ) : ℂ) + ((2 + 2 * (c - a) : ℕ) : ℂ)) *
          (((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)) := by ring
      _ = ((4 + 2 * c : ℕ) : ℂ) *
          (((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)) := by rw [hcast]
  · apply Subtype.ext; funext c
    cases c with
    | zero =>
      simp [d2d2ToD4Map, holoDiscreteRep]
    | succ m =>
      change (∑ a ∈ Finset.range (m + 2),
          ((d2d2ToD4Coeff a (m + 1 - a) : ℝ) : ℂ) *
            ((holoDiscreteRep 2).opE v).1 a * w.1 (m + 1 - a)) +
        (∑ a ∈ Finset.range (m + 2),
          ((d2d2ToD4Coeff a (m + 1 - a) : ℝ) : ℂ) *
            v.1 a * ((holoDiscreteRep 2).opE w).1 (m + 1 - a)) =
        ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((4 + (m + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ Finset.range (m + 1),
            ((d2d2ToD4Coeff a (m - a) : ℝ) : ℂ) * v.1 a * w.1 (m - a)
      have hS1 : ∑ a ∈ Finset.range (m + 2),
          ((d2d2ToD4Coeff a (m + 1 - a) : ℝ) : ℂ) *
            ((holoDiscreteRep 2).opE v).1 a * w.1 (m + 1 - a) =
          ∑ a ∈ Finset.range (m + 1),
            ((d2d2ToD4Coeff (a + 1) (m - a) : ℝ) : ℂ) *
              (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 a) *
              w.1 (m - a) := by
        rw [Finset.sum_range_succ']
        have h0 : ((holoDiscreteRep 2).opE v).1 0 = 0 := rfl
        rw [h0, mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsub : m + 1 - (a + 1) = m - a := by omega
        have h2a : 2 + (a + 1) - 1 = 2 + a := by omega
        rw [hsub]
        change ((d2d2ToD4Coeff (a + 1) (m - a) : ℝ) : ℂ) *
            (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + (a + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 a) *
            w.1 (m - a) = _
        rw [h2a]
      have hS2 : ∑ a ∈ Finset.range (m + 2),
          ((d2d2ToD4Coeff a (m + 1 - a) : ℝ) : ℂ) *
            v.1 a * ((holoDiscreteRep 2).opE w).1 (m + 1 - a) =
          ∑ a ∈ Finset.range (m + 1),
            ((d2d2ToD4Coeff a (m - a + 1) : ℝ) : ℂ) * v.1 a *
              (((Real.sqrt (((m - a + 1 : ℕ) : ℝ) * ((2 + (m - a) : ℕ) : ℝ)) : ℝ) : ℂ) *
                w.1 (m - a)) := by
        rw [Finset.sum_range_succ]
        have h0 : m + 1 - (m + 1) = 0 := by omega
        have hE0 : ((holoDiscreteRep 2).opE w).1 0 = 0 := rfl
        rw [h0, hE0, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : m + 1 - a = m - a + 1 := by omega
        have h2b : 2 + (m - a + 1) - 1 = 2 + (m - a) := by omega
        rw [hsub]
        change ((d2d2ToD4Coeff a (m - a + 1) : ℝ) : ℂ) * v.1 a *
            (((Real.sqrt (((m - a + 1 : ℕ) : ℝ) * ((2 + (m - a + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              w.1 (m - a)) = _
        rw [h2b]
      rw [hS1, hS2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hid := d2d2ToD4Coeff_E_id a (m - a)
      have hsum : a + (m - a) = m := by omega
      have h4m : 4 + (m + 1) - 1 = 4 + m := by omega
      rw [hsum] at hid
      rw [h4m]
      have hidC : (((d2d2ToD4Coeff (a + 1) (m - a) : ℝ) : ℂ) *
            ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) +
          ((d2d2ToD4Coeff a (m - a + 1) : ℝ) : ℂ) *
            ((Real.sqrt (((m - a + 1 : ℕ) : ℝ) * ((2 + (m - a) : ℕ) : ℝ)) : ℝ) : ℂ)) =
          ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((4 + m : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((d2d2ToD4Coeff a (m - a) : ℝ) : ℂ) := by exact_mod_cast hid
      calc ((d2d2ToD4Coeff (a + 1) (m - a) : ℝ) : ℂ) *
              (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 a) *
              w.1 (m - a) +
            ((d2d2ToD4Coeff a (m - a + 1) : ℝ) : ℂ) * v.1 a *
              (((Real.sqrt (((m - a + 1 : ℕ) : ℝ) * ((2 + (m - a) : ℕ) : ℝ)) : ℝ) : ℂ) *
                w.1 (m - a))
          = (((d2d2ToD4Coeff (a + 1) (m - a) : ℝ) : ℂ) *
              ((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) +
            ((d2d2ToD4Coeff a (m - a + 1) : ℝ) : ℂ) *
              ((Real.sqrt (((m - a + 1 : ℕ) : ℝ) * ((2 + (m - a) : ℕ) : ℝ)) : ℝ) : ℂ)) *
              v.1 a * w.1 (m - a) := by ring
        _ = ((Real.sqrt (((m + 1 : ℕ) : ℝ) * ((4 + m : ℕ) : ℝ)) : ℝ) : ℂ) *
              (((d2d2ToD4Coeff a (m - a) : ℝ) : ℂ) * v.1 a * w.1 (m - a)) := by rw [hidC]; ring
  · apply Subtype.ext; funext c
    change (∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) *
          (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a + 1)) *
          w.1 (c - a)) +
      (∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a *
          (((Real.sqrt (((c - a + 1 : ℕ) : ℝ) * ((2 + (c - a) : ℕ) : ℝ)) : ℝ) : ℂ) *
            w.1 (c - a + 1))) =
      ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑ i ∈ Finset.range (c + 2),
          ((d2d2ToD4Coeff i (c + 1 - i) : ℝ) : ℂ) * v.1 i * w.1 (c + 1 - i)
    -- Rewrite both sides as sums over i ∈ Finset.range (c + 2)
    have hL1 : ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) *
          (((Real.sqrt (((a + 1 : ℕ) : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (a + 1)) *
          w.1 (c - a) =
        ∑ i ∈ Finset.range (c + 2),
          if i = 0 then (0 : ℂ) else
            ((d2d2ToD4Coeff (i - 1) (c + 1 - i) : ℝ) : ℂ) *
              ((Real.sqrt ((i : ℝ) * ((2 + (i - 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 i * w.1 (c + 1 - i) := by
      rw [Finset.sum_range_succ' (f := fun i =>
        if i = 0 then (0 : ℂ) else
          ((d2d2ToD4Coeff (i - 1) (c + 1 - i) : ℝ) : ℂ) *
            ((Real.sqrt ((i : ℝ) * ((2 + (i - 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v.1 i * w.1 (c + 1 - i))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsub : c + 1 - (a + 1) = c - a := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub]
      ring
    have hL2 : ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a *
          (((Real.sqrt (((c - a + 1 : ℕ) : ℝ) * ((2 + (c - a) : ℕ) : ℝ)) : ℝ) : ℂ) *
            w.1 (c - a + 1)) =
        ∑ i ∈ Finset.range (c + 2),
          if i = c + 1 then (0 : ℂ) else
            ((d2d2ToD4Coeff i (c - i) : ℝ) : ℂ) *
              ((Real.sqrt (((c + 1 - i : ℕ) : ℝ) * ((2 + (c - i) : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 i * w.1 (c + 1 - i) := by
      rw [Finset.sum_range_succ (f := fun i =>
        if i = c + 1 then (0 : ℂ) else
          ((d2d2ToD4Coeff i (c - i) : ℝ) : ℂ) *
            ((Real.sqrt (((c + 1 - i : ℕ) : ℝ) * ((2 + (c - i) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v.1 i * w.1 (c + 1 - i))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : i ≠ c + 1 := by omega
      have hsub : c + 1 - i = c - i + 1 := by omega
      simp only [hne, ↓reduceIte, hsub]
      ring
    rw [hL1, hL2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ c + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      have h0ne : (0 : ℕ) ≠ c + 1 := (Nat.succ_ne_zero c).symm
      simp only [h0ne, ↓reduceIte, zero_add, Nat.sub_zero]
      have hedge := d2d2ToD4Coeff_F_id_edge c
      have hedgeC : ((d2d2ToD4Coeff 0 c : ℝ) : ℂ) *
          ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((2 + c : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((d2d2ToD4Coeff 0 (c + 1) : ℝ) : ℂ) := by exact_mod_cast hedge
      calc ((d2d2ToD4Coeff 0 c : ℝ) : ℂ) *
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((2 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
            v.1 0 * w.1 (c + 1)
          = (((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((d2d2ToD4Coeff 0 (c + 1) : ℝ) : ℂ)) * v.1 0 * w.1 (c + 1) := by rw [hedgeC]
        _ = _ := by ring
    · by_cases hic : i = c + 1
      · subst hic
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, add_zero]
        have hedge := d2d2ToD4Coeff_F_id_edge c
        rw [d2d2ToD4Coeff_symm 0 c, d2d2ToD4Coeff_symm 0 (c + 1)] at hedge
        have hedgeC : ((d2d2ToD4Coeff c 0 : ℝ) : ℂ) *
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((2 + c : ℕ) : ℝ)) : ℝ) : ℂ) =
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((d2d2ToD4Coeff (c + 1) 0 : ℝ) : ℂ) := by exact_mod_cast hedge
        calc ((d2d2ToD4Coeff c 0 : ℝ) : ℂ) *
              ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((2 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
              v.1 (c + 1) * w.1 0
            = (((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((d2d2ToD4Coeff (c + 1) 0 : ℝ) : ℂ)) * v.1 (c + 1) * w.1 0 := by rw [hedgeC]
          _ = _ := by ring
      · simp only [hi0, hic, ↓reduceIte]
        have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hic1 : i ≤ c := by omega
        set a := i - 1
        set b := c - i
        have ha_eq : a + 1 = i := by omega
        have hb_eq : b + 1 = c + 1 - i := by omega
        have hc_eq : a + b + 1 = c := by omega
        have hid := d2d2ToD4Coeff_F_id_inner a b
        rw [ha_eq, hb_eq, hc_eq] at hid
        have hidC : (((d2d2ToD4Coeff a (c + 1 - i) : ℝ) : ℂ) *
              ((Real.sqrt ((i : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) +
            ((d2d2ToD4Coeff i b : ℝ) : ℂ) *
              ((Real.sqrt (((c + 1 - i : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) : ℝ) : ℂ)) =
            ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((d2d2ToD4Coeff i (c + 1 - i) : ℝ) : ℂ) := by exact_mod_cast hid
        calc ((d2d2ToD4Coeff a (c + 1 - i) : ℝ) : ℂ) *
                ((Real.sqrt ((i : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 i * w.1 (c + 1 - i) +
              ((d2d2ToD4Coeff i b : ℝ) : ℂ) *
                ((Real.sqrt (((c + 1 - i : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) : ℝ) : ℂ) *
                v.1 i * w.1 (c + 1 - i)
            = (((d2d2ToD4Coeff a (c + 1 - i) : ℝ) : ℂ) *
                ((Real.sqrt ((i : ℝ) * ((2 + a : ℕ) : ℝ)) : ℝ) : ℂ) +
              ((d2d2ToD4Coeff i b : ℝ) : ℂ) *
                ((Real.sqrt (((c + 1 - i : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ)) : ℝ) : ℂ)) *
                v.1 i * w.1 (c + 1 - i) := by ring
          _ = ((Real.sqrt (((c + 1 : ℕ) : ℝ) * ((4 + c : ℕ) : ℝ)) : ℝ) : ℂ) *
                (((d2d2ToD4Coeff i (c + 1 - i) : ℝ) : ℂ) * v.1 i * w.1 (c + 1 - i)) := by
              rw [hidC]; ring

private lemma sum_nat_prod_anti (c : ℕ) :
    ∑ a ∈ Finset.range (c + 1), ((a + 1 : ℝ) * (((c - a : ℕ) : ℝ) + 1)) =
      (((c + 1 : ℝ) * (c + 2 : ℝ)) * (c + 3 : ℝ)) / 6 := by
  induction c with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlast : ((k + 1 : ℕ) + 1 : ℝ) * (((k + 1 - (k + 1) : ℕ) : ℝ) + 1) = (k + 2 : ℝ) := by
      simp; ring
    have hsplit : ∑ a ∈ Finset.range (k + 1), ((a + 1 : ℝ) * (((k + 1 - a : ℕ) : ℝ) + 1)) =
        (∑ a ∈ Finset.range (k + 1), ((a + 1 : ℝ) * (((k - a : ℕ) : ℝ) + 1))) +
        (∑ a ∈ Finset.range (k + 1), ((a + 1 : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : k + 1 - a = (k - a) + 1 := by omega
      rw [hsub]; push_cast; ring
    have hlin : ∑ a ∈ Finset.range (k + 1), ((a + 1 : ℝ)) = ((k + 1 : ℝ) * (k + 2 : ℝ)) / 2 := by
      clear ih hsplit hlast
      induction k with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]; push_cast; ring
    rw [hsplit, ih, hlin, hlast]; push_cast; ring

private lemma sum_d2d2ToD4Coeff_sq (c : ℕ) :
    ∑ a ∈ Finset.range (c + 1), (d2d2ToD4Coeff a (c - a)) ^ 2 = 1 := by
  have h1 : ∀ a ∈ Finset.range (c + 1),
      (d2d2ToD4Coeff a (c - a)) ^ 2 =
        (6 / (((c + 1 : ℝ) * (c + 2 : ℝ)) * (c + 3 : ℝ))) *
          ((a + 1 : ℝ) * (((c - a : ℕ) : ℝ) + 1)) := by
    intro a ha
    have ha_le : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    unfold d2d2ToD4Coeff
    rw [Real.sq_sqrt (by positivity)]
    have hsum : (a : ℝ) + ((c - a : ℕ) : ℝ) = (c : ℝ) := by
      rw [Nat.cast_sub ha_le]; ring
    rw [hsum]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_nat_prod_anti]
  have hpos : (((c + 1 : ℝ) * (c + 2 : ℝ)) * (c + 3 : ℝ)) ≠ 0 := by positivity
  field_simp [hpos]

private lemma d2d2ToD4Map_lift_coord (t : RapidSeq ⊗[ℂ] RapidSeq) (c : ℕ) :
    (TensorProduct.lift d2d2ToD4Map t).1 c =
      ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a) := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro v w
    rw [TensorProduct.lift.tmul]
    change ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a) =
      ∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * (v.1 a * w.1 (c - a))
    refine Finset.sum_congr rfl fun a _ => by ring
  · intro x y hx hy
    rw [map_add, map_add]
    change (TensorProduct.lift d2d2ToD4Map x).1 c + (TensorProduct.lift d2d2ToD4Map y).1 c = _
    rw [hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ * tensorMatrix x a (c - a) + _ * tensorMatrix y a (c - a) =
      _ * (tensorMatrix x a (c - a) + tensorMatrix y a (c - a))
    ring

private lemma summable_tensorMatrix_sq (t : RapidSeq ⊗[ℂ] RapidSeq) :
    (∀ a : ℕ, Summable (fun b : ℕ => ‖tensorMatrix t a b‖ ^ 2)) ∧
    Summable (fun a : ℕ => ∑' b : ℕ, ‖tensorMatrix t a b‖ ^ 2) := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨fun _ => by simp, by simp⟩
  · intro u v
    constructor
    · intro a
      have h := (summable_l2 v).mul_left (‖u.1 a‖ ^ 2)
      refine h.congr fun b => ?_
      rw [tensorMatrix_tmul, norm_mul, mul_pow]
    · have h := (summable_l2 u).mul_right (l2NormSq v)
      refine h.congr fun a => ?_
      change ‖u.1 a‖ ^ 2 * (∑' b : ℕ, ‖v.1 b‖ ^ 2) = ∑' b : ℕ, ‖tensorMatrix (u ⊗ₜ[ℂ] v) a b‖ ^ 2
      rw [← tsum_mul_left]
      congr 1; funext b; rw [tensorMatrix_tmul, norm_mul, mul_pow]
  · intro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    have h1 : ∀ a : ℕ, Summable (fun b : ℕ => ‖tensorMatrix (x + y) a b‖ ^ 2) := by
      intro a
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_)
        (((hx1 a).mul_left 2).add ((hy1 a).mul_left 2))
      rw [map_add]
      change ‖tensorMatrix x a b + tensorMatrix y a b‖ ^ 2 ≤
        2 * ‖tensorMatrix x a b‖ ^ 2 + 2 * ‖tensorMatrix y a b‖ ^ 2
      have htri : ‖tensorMatrix x a b + tensorMatrix y a b‖ ≤
          ‖tensorMatrix x a b‖ + ‖tensorMatrix y a b‖ := norm_add_le _ _
      have hsq : ‖tensorMatrix x a b + tensorMatrix y a b‖ ^ 2 ≤
          (‖tensorMatrix x a b‖ + ‖tensorMatrix y a b‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖tensorMatrix x a b‖ - ‖tensorMatrix y a b‖)]
    refine ⟨h1, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) (fun a => ?_)
      ((hx2.mul_left 2).add (hy2.mul_left 2))
    calc ∑' b : ℕ, ‖tensorMatrix (x + y) a b‖ ^ 2
        ≤ ∑' b : ℕ, (2 * ‖tensorMatrix x a b‖ ^ 2 + 2 * ‖tensorMatrix y a b‖ ^ 2) := by
          refine (h1 a).tsum_le_tsum (fun b => ?_)
            (((hx1 a).mul_left 2).add ((hy1 a).mul_left 2))
          rw [map_add]
          change ‖tensorMatrix x a b + tensorMatrix y a b‖ ^ 2 ≤
            2 * ‖tensorMatrix x a b‖ ^ 2 + 2 * ‖tensorMatrix y a b‖ ^ 2
          have htri : ‖tensorMatrix x a b + tensorMatrix y a b‖ ≤
              ‖tensorMatrix x a b‖ + ‖tensorMatrix y a b‖ := norm_add_le _ _
          have hsq : ‖tensorMatrix x a b + tensorMatrix y a b‖ ^ 2 ≤
              (‖tensorMatrix x a b‖ + ‖tensorMatrix y a b‖) ^ 2 := by gcongr
          nlinarith [sq_nonneg (‖tensorMatrix x a b‖ - ‖tensorMatrix y a b‖)]
      _ = (∑' b : ℕ, 2 * ‖tensorMatrix x a b‖ ^ 2) + (∑' b : ℕ, 2 * ‖tensorMatrix y a b‖ ^ 2) :=
          ((hx1 a).mul_left 2).tsum_add ((hy1 a).mul_left 2)
      _ = 2 * (∑' b : ℕ, ‖tensorMatrix x a b‖ ^ 2) + 2 * (∑' b : ℕ, ‖tensorMatrix y a b‖ ^ 2) := by
          rw [tsum_mul_left, tsum_mul_left]

private lemma d2d2ToD4Map_hilbBounded : IsRapidToL2HilbTensorBounded d2d2ToD4Map := by
  refine ⟨1, zero_le_one, fun t => ?_⟩
  rw [one_pow, one_mul]
  rcases summable_tensorMatrix_sq t with ⟨hsum_b, hsum_a⟩
  have hcoord : ∀ c : ℕ, ‖(TensorProduct.lift d2d2ToD4Map t).1 c‖ ^ 2 ≤
      ∑ a ∈ Finset.range (c + 1), ‖tensorMatrix t a (c - a)‖ ^ 2 := by
    intro c
    rw [d2d2ToD4Map_lift_coord]
    have htri : ‖∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a)‖ ≤
        ∑ a ∈ Finset.range (c + 1),
          d2d2ToD4Coeff a (c - a) * ‖tensorMatrix t a (c - a)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ d2d2ToD4Coeff a (c - a) from Real.sqrt_nonneg _)]
    have hsq : ‖∑ a ∈ Finset.range (c + 1),
        ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * tensorMatrix t a (c - a)‖ ^ 2 ≤
        (∑ a ∈ Finset.range (c + 1),
          d2d2ToD4Coeff a (c - a) * ‖tensorMatrix t a (c - a)‖) ^ 2 := by
      gcongr
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (c + 1))
      (fun a => d2d2ToD4Coeff a (c - a)) (fun a => ‖tensorMatrix t a (c - a)‖)
    rw [sum_d2d2ToD4Coeff_sq c, one_mul] at hcs
    exact hsq.trans hcs
  refine (summable_l2 (TensorProduct.lift d2d2ToD4Map t)).tsum_le_of_sum_le fun s => ?_
  let N : ℕ := s.sup id + 1
  calc ∑ c ∈ s, ‖(TensorProduct.lift d2d2ToD4Map t).1 c‖ ^ 2
      ≤ ∑ c ∈ s, ∑ a ∈ Finset.range (c + 1), ‖tensorMatrix t a (c - a)‖ ^ 2 :=
        Finset.sum_le_sum fun c _ => hcoord c
    _ = ∑ x ∈ s.sigma (fun c => Finset.range (c + 1)),
          ‖tensorMatrix t x.2 (x.1 - x.2)‖ ^ 2 :=
        (Finset.sum_sigma s (fun c => Finset.range (c + 1))
          (fun x : (c : ℕ) × ℕ => ‖tensorMatrix t x.2 (x.1 - x.2)‖ ^ 2)).symm
    _ = ∑ p ∈ (s.sigma (fun c => Finset.range (c + 1))).image
          (fun x : (c : ℕ) × ℕ => (x.2, x.1 - x.2)),
          ‖tensorMatrix t p.1 p.2‖ ^ 2 := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        rcases Finset.mem_sigma.mp hx with ⟨_, ha1⟩
        rcases Finset.mem_sigma.mp hy with ⟨_, ha2⟩
        have h1 : x.2 = y.2 := congrArg Prod.fst hxy
        have h2 : x.1 - x.2 = y.1 - y.2 := congrArg Prod.snd hxy
        have hx_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have hy_le : y.2 ≤ y.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
        have hc : x.1 = y.1 := by omega
        exact Sigma.ext hc (heq_of_eq h1)
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖tensorMatrix t p.1 p.2‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hc, ha⟩
        have hcN : x.1 < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hc)
        have ha_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
    _ = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ‖tensorMatrix t a b‖ ^ 2 :=
        Finset.sum_product _ _ _
    _ ≤ ∑ a ∈ Finset.range N, ∑' b : ℕ, ‖tensorMatrix t a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => (hsum_b a).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ ≤ hilbTensorNormSq t :=
        hsum_a.sum_le_tsum _ (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)

private lemma sl2Equiv_sub {ρ₁ ρ₂ ρ₃ : Sl2Rep RapidSeq}
    {B₁ B₂ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq}
    (h₁ : IsSl2BilinearEquiv ρ₁ ρ₂ ρ₃ B₁) (h₂ : IsSl2BilinearEquiv ρ₁ ρ₂ ρ₃ B₂) :
    IsSl2BilinearEquiv ρ₁ ρ₂ ρ₃ (B₁ + (-1 : ℂ) • B₂) := by
  rcases h₁ with ⟨hH1, hE1, hF1⟩
  rcases h₂ with ⟨hH2, hE2, hF2⟩
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← hH1, ← hH2, smul_add]
    abel
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← hE1, ← hE2, smul_add]
    abel
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← hF1, ← hF2, smul_add]
    abel

private lemma sl2Equiv_smul {ρ₁ ρ₂ ρ₃ : Sl2Rep RapidSeq}
    (c : ℂ) {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq}
    (h : IsSl2BilinearEquiv ρ₁ ρ₂ ρ₃ B) :
    IsSl2BilinearEquiv ρ₁ ρ₂ ρ₃ (c • B) := by
  rcases h with ⟨hH, hE, hF⟩
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · simp [LinearMap.smul_apply, map_smul, ← smul_add, hH]
  · simp [LinearMap.smul_apply, map_smul, ← smul_add, hE]
  · simp [LinearMap.smul_apply, map_smul, ← smul_add, hF]

private lemma d2d2ToD4_uniqueness (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) B)
    (hcont : IsRapidToL2Cont B) : ∃ c : ℂ, B = c • d2d2ToD4Map := by
  let c : ℂ := (B (basisVec 0) (basisVec 0)).1 0
  refine ⟨c, ?_⟩
  let Δ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq := B + (-1 : ℂ) • (c • d2d2ToD4Map)
  have hΔ_eq : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) Δ :=
    sl2Equiv_sub heq (sl2Equiv_smul c d2d2ToD4Map_equiv)
  have hΔ_cont : IsRapidToL2Cont Δ :=
    isRapidToL2Cont_sub hcont (isRapidToL2Cont_smul c (part2_hilb_implies_cont.1 _ d2d2ToD4Map_hilbBounded))
  have hΔ00 : (Δ (basisVec 0) (basisVec 0)).1 0 = 0 := by
    change (B (basisVec 0) (basisVec 0)).1 0 + (-1 : ℂ) * (c * (d2d2ToD4Map (basisVec 0) (basisVec 0)).1 0) = 0
    rw [d2d2ToD4Map_basis]
    have hcoeff : d2d2ToD4Coeff 0 0 = 1 := by unfold d2d2ToD4Coeff; norm_num
    simp [basisVec, hcoeff, c]
  have hH_loc : ∀ a b n : ℕ, n ≠ a + b → (Δ (basisVec a) (basisVec b)).1 n = 0 := by
    intro a b n hne
    have hH := hΔ_eq.1 (basisVec a) (basisVec b)
    rw [holo_opH_basis, holo_opH_basis, map_smul, LinearMap.smul_apply, map_smul] at hH
    have hcoord := congrArg (fun x : RapidSeq => x.1 n) hH
    change ((2 + 2 * a : ℕ) : ℂ) * (Δ (basisVec a) (basisVec b)).1 n +
        ((2 + 2 * b : ℕ) : ℂ) * (Δ (basisVec a) (basisVec b)).1 n =
      ((4 + 2 * n : ℕ) : ℂ) * (Δ (basisVec a) (basisVec b)).1 n at hcoord
    have hdiff : ((((4 + 2 * (a + b) : ℕ) : ℂ) - ((4 + 2 * n : ℕ) : ℂ)) *
        (Δ (basisVec a) (basisVec b)).1 n) = 0 := by
      push_cast at hcoord ⊢; linear_combination hcoord
    have hneC : (((4 + 2 * (a + b) : ℕ) : ℂ) - ((4 + 2 * n : ℕ) : ℂ)) ≠ 0 := by
      intro hz
      have heqN : (4 + 2 * (a + b) : ℕ) = 4 + 2 * n := by
        exact_mod_cast sub_eq_zero.mp hz
      omega
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  have hbasis : ∀ s a b : ℕ, a + b = s → Δ (basisVec a) (basisVec b) = 0 := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      apply Subtype.ext; funext n
      by_cases hn : n = 0
      · subst hn; exact hΔ00
      · exact hH_loc 0 0 n (by omega)
    | succ k ih =>
      intro a b hab
      have hF := hΔ_eq.2.2 (basisVec a) (basisVec b)
      have hF1 : Δ ((holoDiscreteRep 2).opF (basisVec a)) (basisVec b) = 0 := by
        cases a with
        | zero => rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply]
        | succ a' =>
          rw [holo_opF_basis_succ, map_smul, LinearMap.smul_apply, ih a' b (by omega), smul_zero]
      have hF2 : Δ (basisVec a) ((holoDiscreteRep 2).opF (basisVec b)) = 0 := by
        cases b with
        | zero => rw [holo_opF_basis_zero, map_zero]
        | succ b' =>
          rw [holo_opF_basis_succ, map_smul, ih a b' (by omega), smul_zero]
      rw [hF1, hF2, add_zero] at hF
      have hcoord := congrArg (fun x : RapidSeq => x.1 k) hF.symm
      change ((Real.sqrt (((k + 1 : ℕ) : ℝ) * ((4 + k : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Δ (basisVec a) (basisVec b)).1 (k + 1) = 0 at hcoord
      have hsq_ne : ((Real.sqrt (((k + 1 : ℕ) : ℝ) * ((4 + k : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) * ((4 + k : ℕ) : ℝ)) := by positivity
        exact_mod_cast ne_of_gt hpos
      have hdiag : (Δ (basisVec a) (basisVec b)).1 (k + 1) = 0 :=
        (mul_eq_zero.mp hcoord).resolve_left hsq_ne
      apply Subtype.ext; funext n
      by_cases hn : n = k + 1
      · subst hn; exact hdiag
      · exact hH_loc a b n (by omega)
  have hΔ0 : Δ = 0 := eq_zero_of_cont_l2_of_basis_zero hΔ_cont (fun a b => hbasis (a + b) a b rfl)
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have hpt : (Δ v w) = 0 := by rw [hΔ0]; rfl
  have hsub : B v w - c • d2d2ToD4Map v w = 0 := by
    simpa [Δ, LinearMap.add_apply, LinearMap.smul_apply, sub_eq_add_neg] using hpt
  exact sub_eq_zero.mp hsub

/-! ## Part 3c: Exact Vanishing `D₂ × D₂ → D₂` -/

private theorem part3c_vanishing (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 2) B)
    (hcont : IsRapidToL2Cont B) : B = 0 := by
  have hH_loc : ∀ a b n : ℕ, n ≠ a + b + 1 → (B (basisVec a) (basisVec b)).1 n = 0 := by
    intro a b n hne
    have hH := heq.1 (basisVec a) (basisVec b)
    rw [holo_opH_basis, holo_opH_basis, map_smul, LinearMap.smul_apply, map_smul] at hH
    have hcoord := congrArg (fun x : RapidSeq => x.1 n) hH
    change ((2 + 2 * a : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n +
        ((2 + 2 * b : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n =
      ((2 + 2 * n : ℕ) : ℂ) * (B (basisVec a) (basisVec b)).1 n at hcoord
    have hdiff : ((((4 + 2 * (a + b) : ℕ) : ℂ) - ((2 + 2 * n : ℕ) : ℂ)) *
        (B (basisVec a) (basisVec b)).1 n) = 0 := by
      push_cast at hcoord ⊢; linear_combination hcoord
    have hneC : (((4 + 2 * (a + b) : ℕ) : ℂ) - ((2 + 2 * n : ℕ) : ℂ)) ≠ 0 := by
      intro hz
      have heqN : (4 + 2 * (a + b) : ℕ) = 2 + 2 * n := by
        exact_mod_cast sub_eq_zero.mp hz
      omega
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  have hbasis : ∀ s a b : ℕ, a + b = s → B (basisVec a) (basisVec b) = 0 := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      have hF := heq.2.2 (basisVec 0) (basisVec 0)
      rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hF
      have hcoord := congrArg (fun x : RapidSeq => x.1 0) hF.symm
      change ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (B (basisVec 0) (basisVec 0)).1 1 = 0 at hcoord
      have hsq_ne : ((Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sqrt (((0 + 1 : ℕ) : ℝ) * ((2 + 0 : ℕ) : ℝ)) := by positivity
        exact_mod_cast ne_of_gt hpos
      have hdiag : (B (basisVec 0) (basisVec 0)).1 1 = 0 :=
        (mul_eq_zero.mp hcoord).resolve_left hsq_ne
      apply Subtype.ext; funext n
      by_cases hn : n = 1
      · subst hn; exact hdiag
      · exact hH_loc 0 0 n (by omega)
    | succ k ih =>
      intro a b hab
      have hF := heq.2.2 (basisVec a) (basisVec b)
      have hF1 : B ((holoDiscreteRep 2).opF (basisVec a)) (basisVec b) = 0 := by
        cases a with
        | zero => rw [holo_opF_basis_zero, map_zero, LinearMap.zero_apply]
        | succ a' =>
          rw [holo_opF_basis_succ, map_smul, LinearMap.smul_apply, ih a' b (by omega), smul_zero]
      have hF2 : B (basisVec a) ((holoDiscreteRep 2).opF (basisVec b)) = 0 := by
        cases b with
        | zero => rw [holo_opF_basis_zero, map_zero]
        | succ b' =>
          rw [holo_opF_basis_succ, map_smul, ih a b' (by omega), smul_zero]
      rw [hF1, hF2, add_zero] at hF
      have hcoord := congrArg (fun x : RapidSeq => x.1 (k + 1)) hF.symm
      change ((Real.sqrt ((((k + 1) + 1 : ℕ) : ℝ) * ((2 + (k + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
          (B (basisVec a) (basisVec b)).1 (k + 2) = 0 at hcoord
      have hsq_ne : ((Real.sqrt ((((k + 1) + 1 : ℕ) : ℝ) * ((2 + (k + 1) : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sqrt ((((k + 1) + 1 : ℕ) : ℝ) * ((2 + (k + 1) : ℕ) : ℝ)) := by positivity
        exact_mod_cast ne_of_gt hpos
      have hdiag : (B (basisVec a) (basisVec b)).1 (k + 2) = 0 :=
        (mul_eq_zero.mp hcoord).resolve_left hsq_ne
      apply Subtype.ext; funext n
      by_cases hn : n = k + 2
      · subst hn; exact hdiag
      · exact hH_loc a b n (by omega)
  exact eq_zero_of_cont_l2_of_basis_zero hcont (fun a b => hbasis (a + b) a b rfl)

/-! ## Part 3d: Strict Separation on `D₂ × D₂* → ℂ` -/

private lemma canonicalPairing_basis (a b : ℕ) :
    canonicalPairing (basisVec a) (basisVec b) = if a = b then 1 else 0 := by
  change ∑' n : ℕ, (basisVec a).1 n * (basisVec b).1 n = if a = b then 1 else 0
  rw [tsum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [basisVec]
    · simp [basisVec, hab]
  · intro n hna
    simp [basisVec, hna]

private lemma summable_norm_mul_rapid (v w : RapidSeq) : Summable (fun n : ℕ => ‖v.1 n * w.1 n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_norm_zero v).mul_right (rapidSeminorm 0 w))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_rapidSeminorm_zero w n) (norm_nonneg _)

private lemma summable_mul_rapid (v w : RapidSeq) : Summable (fun n : ℕ => v.1 n * w.1 n) :=
  Summable.of_norm (summable_norm_mul_rapid v w)

private lemma canonicalPairing_cont : IsRapidToComplexCont canonicalPairing := by
  refine ⟨0, 0, 1, zero_le_one, fun v w => ?_⟩
  rw [one_mul]
  change ‖∑' n : ℕ, v.1 n * w.1 n‖ ≤ rapidSeminorm 0 v * rapidSeminorm 0 w
  have hnorm : Summable (fun n : ℕ => ‖v.1 n * w.1 n‖) := summable_norm_mul_rapid v w
  calc ‖∑' n : ℕ, v.1 n * w.1 n‖
      ≤ ∑' n : ℕ, ‖v.1 n * w.1 n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, ‖v.1 n‖ * rapidSeminorm 0 w := by
        refine hnorm.tsum_le_tsum (fun n => ?_)
          ((summable_norm_zero v).mul_right (rapidSeminorm 0 w))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_rapidSeminorm_zero w n) (norm_nonneg _)
    _ = (∑' n : ℕ, ‖v.1 n‖) * rapidSeminorm 0 w := tsum_mul_right
    _ = rapidSeminorm 0 v * rapidSeminorm 0 w := by rw [← rapidSeminorm_zero_eq]

private lemma canonicalPairing_equiv :
    IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep canonicalPairing := by
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · change (∑' n : ℕ, ((holoDiscreteRep 2).opH v).1 n * w.1 n) +
        (∑' n : ℕ, v.1 n * (-((holoDiscreteRep 2).opH w)).1 n) = 0
    rw [← (summable_mul_rapid _ _).tsum_add (summable_mul_rapid _ _)]
    have hzero : (fun n : ℕ => ((holoDiscreteRep 2).opH v).1 n * w.1 n +
        v.1 n * (-((holoDiscreteRep 2).opH w)).1 n) = fun _ => 0 := by
      funext n
      change (((2 + 2 * n : ℕ) : ℂ) * v.1 n) * w.1 n +
        v.1 n * (-(((2 + 2 * n : ℕ) : ℂ) * w.1 n)) = 0
      ring
    rw [hzero, tsum_zero]
  · change (∑' n : ℕ, ((holoDiscreteRep 2).opE v).1 n * w.1 n) +
        (∑' n : ℕ, v.1 n * (-((holoDiscreteRep 2).opF w)).1 n) = 0
    have hshift : (∑' n : ℕ, ((holoDiscreteRep 2).opE v).1 n * w.1 n) =
        ∑' n : ℕ, ((holoDiscreteRep 2).opE v).1 (n + 1) * w.1 (n + 1) := by
      rw [(summable_mul_rapid ((holoDiscreteRep 2).opE v) w).tsum_eq_zero_add]
      have h0 : ((holoDiscreteRep 2).opE v).1 0 = 0 := rfl
      rw [h0, zero_mul, zero_add]
    have hsum_sh : Summable (fun n : ℕ => ((holoDiscreteRep 2).opE v).1 (n + 1) * w.1 (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_mul_rapid ((holoDiscreteRep 2).opE v) w)
    rw [hshift, ← hsum_sh.tsum_add (summable_mul_rapid v (-((holoDiscreteRep 2).opF w)))]
    have hzero : (fun n : ℕ => ((holoDiscreteRep 2).opE v).1 (n + 1) * w.1 (n + 1) +
        v.1 n * (-((holoDiscreteRep 2).opF w)).1 n) = fun _ => 0 := by
      funext n
      have h2n : 2 + (n + 1) - 1 = 2 + n := by omega
      change (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + (n + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 n) *
          w.1 (n + 1) +
        v.1 n * (-(((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 (n + 1))) = 0
      rw [h2n]; ring
    rw [hzero, tsum_zero]
  · change (∑' n : ℕ, ((holoDiscreteRep 2).opF v).1 n * w.1 n) +
        (∑' n : ℕ, v.1 n * (-((holoDiscreteRep 2).opE w)).1 n) = 0
    have hshift : (∑' n : ℕ, v.1 n * (-((holoDiscreteRep 2).opE w)).1 n) =
        ∑' n : ℕ, v.1 (n + 1) * (-((holoDiscreteRep 2).opE w)).1 (n + 1) := by
      rw [(summable_mul_rapid v (-((holoDiscreteRep 2).opE w))).tsum_eq_zero_add]
      have h0 : (-((holoDiscreteRep 2).opE w)).1 0 = 0 := by simp [holoDiscreteRep]
      rw [h0, mul_zero, zero_add]
    have hsum_sh : Summable (fun n : ℕ => v.1 (n + 1) * (-((holoDiscreteRep 2).opE w)).1 (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_mul_rapid v (-((holoDiscreteRep 2).opE w)))
    rw [hshift, ← (summable_mul_rapid ((holoDiscreteRep 2).opF v) w).tsum_add hsum_sh]
    have hzero : (fun n : ℕ => ((holoDiscreteRep 2).opF v).1 n * w.1 n +
        v.1 (n + 1) * (-((holoDiscreteRep 2).opE w)).1 (n + 1)) = fun _ => 0 := by
      funext n
      have h2n : 2 + (n + 1) - 1 = 2 + n := by omega
      change (((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1)) *
          w.1 n +
        v.1 (n + 1) *
          (-(((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((2 + (n + 1) - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * w.1 n)) = 0
      rw [h2n]; ring
    rw [hzero, tsum_zero]

private lemma sl2Equiv_complex_sub {ρ₁ ρ₂ : Sl2Rep RapidSeq}
    {B₁ B₂ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ}
    (h₁ : IsSl2BilinearEquiv ρ₁ ρ₂ trivialSl2Rep B₁)
    (h₂ : IsSl2BilinearEquiv ρ₁ ρ₂ trivialSl2Rep B₂) :
    IsSl2BilinearEquiv ρ₁ ρ₂ trivialSl2Rep (B₁ - B₂) := by
  rcases h₁ with ⟨hH1, hE1, hF1⟩
  rcases h₂ with ⟨hH2, hE2, hF2⟩
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · simp only [LinearMap.sub_apply, trivialSl2Rep, LinearMap.zero_apply] at hH1 hH2 ⊢
    linear_combination hH1 v w - hH2 v w
  · simp only [LinearMap.sub_apply, trivialSl2Rep, LinearMap.zero_apply] at hE1 hE2 ⊢
    linear_combination hE1 v w - hE2 v w
  · simp only [LinearMap.sub_apply, trivialSl2Rep, LinearMap.zero_apply] at hF1 hF2 ⊢
    linear_combination hF1 v w - hF2 v w

private lemma sl2Equiv_complex_smul {ρ₁ ρ₂ : Sl2Rep RapidSeq} (c : ℂ)
    {B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ}
    (h : IsSl2BilinearEquiv ρ₁ ρ₂ trivialSl2Rep B) :
    IsSl2BilinearEquiv ρ₁ ρ₂ trivialSl2Rep (c • B) := by
  rcases h with ⟨hH, hE, hF⟩
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  · simp only [LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at hH ⊢
    linear_combination c * hH v w
  · simp only [LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at hE ⊢
    linear_combination c * hE v w
  · simp only [LinearMap.smul_apply, trivialSl2Rep, LinearMap.zero_apply, smul_eq_mul] at hF ⊢
    linear_combination c * hF v w

private lemma canonicalPairing_uniqueness (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B)
    (hcont : IsRapidToComplexCont B) : ∃ c : ℂ, B = c • canonicalPairing := by
  let c : ℂ := B (basisVec 0) (basisVec 0)
  refine ⟨c, ?_⟩
  let Δ : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ := B - c • canonicalPairing
  have hΔ_eq : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep Δ :=
    sl2Equiv_complex_sub heq (sl2Equiv_complex_smul c canonicalPairing_equiv)
  have hΔ_cont : IsRapidToComplexCont Δ :=
    isRapidToComplexCont_sub hcont (isRapidToComplexCont_smul c canonicalPairing_cont)
  have hΔ00 : Δ (basisVec 0) (basisVec 0) = 0 := by
    change B (basisVec 0) (basisVec 0) - c * canonicalPairing (basisVec 0) (basisVec 0) = 0
    rw [canonicalPairing_basis]; simp [c]
  have hH_diag : ∀ a b : ℕ, a ≠ b → Δ (basisVec a) (basisVec b) = 0 := by
    intro a b hab
    have hH := hΔ_eq.1 (basisVec a) (basisVec b)
    change Δ ((holoDiscreteRep 2).opH (basisVec a)) (basisVec b) +
        Δ (basisVec a) (-((holoDiscreteRep 2).opH (basisVec b))) = 0 at hH
    rw [holo_opH_basis, holo_opH_basis, map_smul, LinearMap.smul_apply, map_neg, map_smul,
      smul_eq_mul, smul_eq_mul] at hH
    have hdiff : ((((2 + 2 * a : ℕ) : ℂ) - ((2 + 2 * b : ℕ) : ℂ)) *
        Δ (basisVec a) (basisVec b)) = 0 := by linear_combination hH
    have hneC : (((2 + 2 * a : ℕ) : ℂ) - ((2 + 2 * b : ℕ) : ℂ)) ≠ 0 := by
      intro hz
      have heqN : (2 + 2 * a : ℕ) = 2 + 2 * b := by exact_mod_cast sub_eq_zero.mp hz
      omega
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  have hdiag : ∀ a : ℕ, Δ (basisVec a) (basisVec a) = 0 := by
    intro a
    induction a with
    | zero => exact hΔ00
    | succ k ih =>
      have hE := hΔ_eq.2.1 (basisVec k) (basisVec (k + 1))
      change Δ ((holoDiscreteRep 2).opE (basisVec k)) (basisVec (k + 1)) +
          Δ (basisVec k) (-((holoDiscreteRep 2).opF (basisVec (k + 1)))) = 0 at hE
      rw [holo_opE_basis, holo_opF_basis_succ, map_smul, LinearMap.smul_apply, map_neg, map_smul,
        smul_eq_mul, smul_eq_mul, ih, mul_zero, neg_zero, add_zero] at hE
      have hsq_ne : ((Real.sqrt (((k + 1 : ℕ) : ℝ) * ((2 + k : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) * ((2 + k : ℕ) : ℝ)) := by positivity
        exact_mod_cast ne_of_gt hpos
      exact (mul_eq_zero.mp hE).resolve_left hsq_ne
  have hbasis : ∀ a b : ℕ, Δ (basisVec a) (basisVec b) = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · exact hH_diag a b hab
  have hΔ0 : Δ = 0 := eq_zero_of_cont_complex_of_basis_zero hΔ_cont hbasis
  exact sub_eq_zero.mp hΔ0

private lemma diagTensor_hilbNormSq (N : ℕ) :
    hilbTensorNormSq (∑ i ∈ Finset.range N, basisVec i ⊗ₜ[ℂ] basisVec i) = (N : ℝ) := by
  have hmat : ∀ a b : ℕ,
      tensorMatrix (∑ i ∈ Finset.range N, basisVec i ⊗ₜ[ℂ] basisVec i) a b =
        if a = b ∧ a < N then 1 else 0 := by
    intro a b
    rw [map_sum]
    have hsum : (∑ i ∈ Finset.range N, tensorMatrix (basisVec i ⊗ₜ[ℂ] basisVec i)) a b =
        ∑ i ∈ Finset.range N, tensorMatrix (basisVec i ⊗ₜ[ℂ] basisVec i) a b := by
      simp only [Finset.sum_apply]
    rw [hsum]
    by_cases h : a = b ∧ a < N
    · rcases h with ⟨rfl, haN⟩
      rw [if_pos ⟨rfl, haN⟩, Finset.sum_eq_single a]
      · simp [tensorMatrix_tmul, basisVec]
      · intro i _ hia
        simp [tensorMatrix_tmul, basisVec, Ne.symm hia]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr haN))
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      by_cases hia : a = i
      · subst hia
        have hab : b ≠ a := fun hba => h ⟨hba.symm, hiN⟩
        simp [tensorMatrix_tmul, basisVec, hab]
      · simp [tensorMatrix_tmul, basisVec, hia]
  unfold hilbTensorNormSq
  have hinner : ∀ a : ℕ,
      (∑' b : ℕ, ‖tensorMatrix (∑ i ∈ Finset.range N, basisVec i ⊗ₜ[ℂ] basisVec i) a b‖ ^ 2) =
        if a < N then 1 else 0 := by
    intro a
    rw [tsum_eq_single a]
    · rw [hmat a a]
      by_cases ha : a < N
      · simp [ha]
      · simp [ha]
    · intro b hba
      rw [hmat a b]
      have hne : ¬ (a = b ∧ a < N) := fun h => hba h.1.symm
      simp [hne]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Finset.sum_congr rfl (fun a ha => if_pos (Finset.mem_range.mp ha))]
    simp
  · intro a ha
    have hnot : ¬ a < N := fun hlt => ha (Finset.mem_range.mpr hlt)
    simp [hnot]

private lemma canonicalPairing_hilb_vanishing (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ)
    (heq : IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B)
    (hhilb : IsRapidToComplexHilbTensorBounded B) : B = 0 := by
  have hcont : IsRapidToComplexCont B := part2_hilb_implies_cont.2 B hhilb
  rcases canonicalPairing_uniqueness B heq hcont with ⟨c, rfl⟩
  rcases hhilb with ⟨C, hC, hbound⟩
  suffices hc : c = 0 by rw [hc, zero_smul]
  by_contra hc_ne
  have hcpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / ‖c‖ ^ 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (div_nonneg (sq_nonneg C) (le_of_lt hcpos)) hN
  let tN : RapidSeq ⊗[ℂ] RapidSeq := ∑ i ∈ Finset.range N, basisVec i ⊗ₜ[ℂ] basisVec i
  have hval : TensorProduct.lift (c • canonicalPairing) tN = c * (N : ℂ) := by
    dsimp [tN]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range N,
        TensorProduct.lift (c • canonicalPairing) (basisVec i ⊗ₜ[ℂ] basisVec i) = c := by
      intro i _
      rw [TensorProduct.lift.tmul]
      change c * canonicalPairing (basisVec i) (basisVec i) = c
      rw [canonicalPairing_basis]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hle := hbound tN
  rw [hval, diagTensor_hilbNormSq N, norm_mul, Complex.norm_natCast, mul_pow] at hle
  have hmul : C ^ 2 < ‖c‖ ^ 2 * (N : ℝ) := by
    rwa [div_lt_iff₀ hcpos, mul_comm] at hN
  have hstrict : C ^ 2 * (N : ℝ) < ‖c‖ ^ 2 * (N : ℝ) ^ 2 := by
    calc C ^ 2 * (N : ℝ)
        < (‖c‖ ^ 2 * (N : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_right hmul hNpos
      _ = ‖c‖ ^ 2 * (N : ℝ) ^ 2 := by ring
  linarith

/-! ## Final Assembly -/

end OMA

open OMA OMA.S_mo_405281 in
theorem OMA.solution : type_of% @OMA.S_mo_405281.main :=
  ⟨fun G V₁ V₂ W _ _ _ _ _ _ _ R₁ R₂ R₃ =>
      part1_universal_property G V₁ V₂ W R₁ R₂ R₃,
   part2_hilb_implies_cont,
   ⟨holo_isSl2Rep, antiHolo_isSl2Rep 2⟩,
   ⟨d2d2ToD4Map_ne_zero, d2d2ToD4Map_equiv,
    part2_hilb_implies_cont.1 d2d2ToD4Map d2d2ToD4Map_hilbBounded,
    d2d2ToD4Map_hilbBounded, d2d2ToD4_uniqueness⟩,
   part3c_vanishing,
   ⟨by rw [canonicalPairing_basis]; simp,
    canonicalPairing_equiv, canonicalPairing_cont,
    canonicalPairing_uniqueness, canonicalPairing_hilb_vanishing⟩⟩
