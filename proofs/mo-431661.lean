import OMAStatements.S_mo_431661
import Mathlib

/-! An isometric order embedding of the bidual into an ultrapower, extending
the diagonal. Compare the local reflexivity theorem for cones of K.-D. Kürsten
(Z. Anal. Anwend. 3 (1984), 245–262, Theorem 1, cited in desk note 1796243).
Here we work directly with all finite families of tests. Separating the
product of errors gives norm control on the linear relations and the positive
parts without having to choose linear maps on finite dimensional subspaces. -/

open Filter Topology

universe u

namespace OMA.S_mo_431661
variable {I E : Type u} [NormedAddCommGroup E]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/mo-391675.lean#L8-L19 (via LTS Wiki)
private theorem goldSep {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set (WeakDual ℝ E))
    (hC : Convex ℝ C) (hCc : IsClosed C) (g : WeakDual ℝ E) (hg : g ∉ C) :
    ∃ (x : E) (u : ℝ), (∀ a ∈ C, a x < u) ∧ u < g x := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point hC hCc hg
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
  refine ⟨x, u, fun a ha => ?_, ?_⟩
  · have := h1 a ha
    rw [← hx] at this
    exact this
  · rw [← hx] at h2
    exact h2

set_option maxHeartbeats 800000 in
/-- A bounded simultaneous version of Goldstine's theorem. Separate a point from
the weak-star closure of the appropriate ball and represent the separator by
evaluation. One product filter then gives all the required limits. -/
theorem goldFilter (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ F : Filter (StrongDual ℝ (StrongDual ℝ E) → E), F.NeBot ∧
      {f | ∀ ξ, ‖f ξ‖ ≤ ‖ξ‖} ∈ F ∧
      ∀ (ξ : StrongDual ℝ (StrongDual ℝ E)) (φ : StrongDual ℝ E),
      Tendsto (fun f => φ (f ξ)) F (𝓝 (ξ φ)) := by
  let J : E →ₗ[ℝ] WeakDual ℝ (StrongDual ℝ E) :=
    StrongDual.toWeakDual.toLinearMap.comp (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap
  let F := fun ξ : StrongDual ℝ (StrongDual ℝ E) => comap J (𝓝 (StrongDual.toWeakDual ξ))
  let B := fun ξ : StrongDual ℝ (StrongDual ℝ E) => Metric.closedBall (0 : E) ‖ξ‖
  refine ⟨Filter.pi F ⊓ principal (Set.pi Set.univ B), ?_, ?_, ?_⟩
  · apply pi_inf_principal_univ_pi_neBot.mpr
    intro ξ
    unfold F
    rw [neBot_inf_comap_iff_map', map_principal]
    change ClusterPt (StrongDual.toWeakDual ξ) (principal (J '' B ξ))
    rw [← mem_closure_iff_clusterPt]
    by_contra h
    have cv : Convex ℝ (J '' B ξ) := (convex_closedBall (0 : E) ‖ξ‖).linear_image J
    obtain ⟨φ, c, hl, hξ⟩ := goldSep _ cv.closure isClosed_closure _ h
    have sep (x : E) (hx : ‖x‖ ≤ ‖ξ‖) : φ x < c := by
      have hx' : x ∈ B ξ := by simpa [B] using hx
      have ht := hl (J x) (subset_closure (Set.mem_image_of_mem J hx'))
      exact ht
    have hnξ : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hc : 0 ≤ c := by simpa using (sep 0 (by simpa only [norm_zero] using hnξ)).le
    have hb : ‖‖ξ‖ • φ‖ ≤ c := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
      intro x hx
      have hn : ‖‖ξ‖ • x‖ ≤ ‖ξ‖ := by
        rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hnξ]
      have h₁ := sep _ hn
      have h₂ := sep (-(‖ξ‖ • x)) (by simpa using hn)
      rw [map_neg] at h₂
      rw [smul_apply, ← map_smul, Real.norm_eq_abs]
      exact abs_le.mpr ⟨neg_le.mp h₂.le, h₁.le⟩
    rw [norm_smul, Real.norm_of_nonneg hnξ] at hb
    have hgt : c < ξ φ := hξ
    have hnorm := ξ.le_opNorm φ
    rw [Real.norm_eq_abs] at hnorm
    exact hgt.not_ge ((le_abs_self _).trans (hnorm.trans hb))
  · apply mem_of_superset (mem_inf_of_right (mem_principal_self (Set.pi Set.univ B)))
    intro f hf ξ
    simpa [B] using hf ξ (Set.mem_univ ξ)
  · intro ξ φ
    have he : Tendsto (fun f => f ξ) (Filter.pi F ⊓ principal (Set.pi Set.univ B)) (F ξ) :=
      (tendsto_eval_pi F ξ).mono_left inf_le_left
    have hj : Tendsto (fun f : StrongDual ℝ (StrongDual ℝ E) → E => J (f ξ)) _ (𝓝 (StrongDual.toWeakDual ξ)) :=
      tendsto_comap.comp he
    exact ((WeakDual.eval_continuous φ).tendsto _).comp hj
open scoped Pointwise in
/-- Finite simultaneous approximation in norm from one-sided scalar tests.
Separate the product of all errors from zero and split its separating
functional into a sum of coordinate functionals. -/
theorem simultaneous {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Filter X} [F.NeBot] {S : Set X}
    (hS : Convex ℝ S) (hF : S ∈ F) {ι : Type u} [Fintype ι]
    (v : ι → X →ₗ[ℝ] Y) (T : ι → Set Y) (hT : ∀ i, Convex ℝ (T i))
    (h : ∀ i (φ : Y →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
      ∃ y ∈ T i, ∀ᶠ x in F, φ (v i x) < φ y + ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ S, ∀ i, ∃ y ∈ T i, ‖v i x - y‖ < ε := by
  classical
  let V : X →ₗ[ℝ] (ι → Y) := LinearMap.pi v
  let A : Set (ι → Y) := V '' S - Set.univ.pi T
  have hA : Convex ℝ A :=
    (hS.linear_image V).sub (convex_pi fun i _ => hT i)
  have hzero : (0 : ι → Y) ∈ closure A := by
    by_contra out
    obtain ⟨f, a, ha, hsep⟩ :=
      geometric_hahn_banach_point_closed hA.closure isClosed_closure out
    rw [map_zero] at ha
    let δ := a / (Fintype.card ι + 1 : ℝ)
    have hδ : 0 < δ := by unfold δ; positivity
    let g (i : ι) : Y →L[ℝ] ℝ := f.comp (ContinuousLinearMap.single ℝ (fun _ : ι => Y) i)
    choose y hy hy' using fun i => h i (g i) δ hδ
    have hev : ∀ᶠ x in F, ∀ i, g i (v i x) < g i (y i) + δ :=
      Filter.eventually_all.mpr hy'
    obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ x in F, x ∈ S from hF).and hev).exists
    have hmem : V x - y ∈ A := ⟨V x, ⟨x, hx, rfl⟩, y, fun i _ => hy i, rfl⟩
    have hsum : f (V x - y) ≤ a := by
      calc
        f (V x - y) = ∑ i, g i ((V x - y) i) :=
          (ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => Y) f (V x - y)).symm
        _ ≤ ∑ _i : ι, δ := by
          apply Finset.sum_le_sum
          intro i _
          change g i (v i x - y i) ≤ δ
          rw [map_sub]
          linarith [hx' i]
        _ ≤ a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have heq : δ * (Fintype.card ι + 1 : ℝ) = a :=
            div_mul_cancel₀ _ (by positivity)
          linarith
    exact (hsep _ (subset_closure hmem)).not_ge hsum
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp hzero ε hε
  rw [dist_zero_left] at hdist
  exact ⟨x, hx, fun i => ⟨y i, hy i (Set.mem_univ i), (pi_norm_lt_iff hε).mp hdist i⟩⟩


/-- A fine ultrafilter over finite families of scalar-tested convex constraints.
The natural number controls precision and ensures the ultrafilter is free. -/
theorem realizeTests {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Filter X} [F.NeBot] {S : Set X}
    (hS : Convex ℝ S) (hF : S ∈ F) :
    ∃ (I : Type u) (U : Ultrafilter I),
      (∀ i : I, ({i} : Set I) ∉ (U : Filter I)) ∧
      ∃ f : I → X, (∀ i, f i ∈ S) ∧
        ∀ (v : X →ₗ[ℝ] Y) (T : Set Y), Convex ℝ T →
          (∀ (φ : Y →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
            ∃ y ∈ T, ∀ᶠ x in F, φ (v x) < φ y + ε) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter I), ∃ y ∈ T, ‖v (f i) - y‖ < ε := by
  classical
  let C := {p : (X →ₗ[ℝ] Y) × Set Y // Convex ℝ p.2 ∧
    ∀ (φ : Y →L[ℝ] ℝ) (ε : ℝ), 0 < ε → ∃ y ∈ p.2, ∀ᶠ x in F, φ (p.1 x) < φ y + ε}
  let I := Finset C × ℕ
  let U : Ultrafilter I := Ultrafilter.of atTop
  have fine (i : I) : ∀ᶠ j in (U : Filter I), i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  refine ⟨I, U, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hj'⟩ := ((show ∀ᶠ j in (U : Filter I), j = i from hi).and
      (fine (∅, i.2 + 1))).exists
    subst j
    exact (Nat.not_succ_le_self _) hj'.2
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have realize (i : I) : ∃ x ∈ S, ∀ c : i.1, ∃ y ∈ c.val.val.2,
      ‖c.val.val.1 x - y‖ < δ i.2 :=
    simultaneous hS hF (fun c : i.1 => c.val.val.1) (fun c => c.val.val.2)
      (fun c => c.val.property.1) (fun c => c.val.property.2) _ (by unfold δ; positivity)
  choose f hf happrox using realize
  refine ⟨f, hf, ?_⟩
  intro v T hT h ε hε
  let c : C := ⟨(v,T), hT, h⟩
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
  filter_upwards [fine ({c}, N)] with i hi
  obtain ⟨y, hy, hdist⟩ := happrox i ⟨c, hi.1 (Finset.mem_singleton_self c)⟩
  exact ⟨y, hy, hdist.trans (hN i.2 hi.2)⟩

/-- Equality of the classes is precisely convergence of the difference to zero. -/
private theorem ultraClassEq (U : Ultrafilter I) (p q : BoundedFamily I E) :
    classOf U p = classOf U q ↔
      Tendsto (fun i => p i - q i) (U : Filter I) (𝓝 0) := by
  constructor
  · intro h
    replace h := Quot.eqvGen_exact h
    induction h with
    | rel p q h => exact tendsto_zero_iff_norm_tendsto_zero.mpr h
    | refl p => simp
    | symm p q _ h => simpa only [neg_sub, neg_zero] using h.neg
    | trans p q r _ _ h k => simpa only [sub_add_sub_cancel, add_zero] using h.add k
  · intro h
    exact Quot.sound (tendsto_zero_iff_norm_tendsto_zero.mp h)

/-- The weak-star values of the images of the bidual do not depend on the
representatives chosen in the ultrapower. -/
private theorem ultraEvaluation [NormedSpace ℝ E] {U : Ultrafilter I}
    {p q : BoundedFamily I E} (h : classOf U p = classOf U q)
    (φ : StrongDual ℝ E) {r : ℝ}
    (hp : Tendsto (fun i => φ (p i)) (U : Filter I) (𝓝 r)) :
    Tendsto (fun i => φ (q i)) (U : Filter I) (𝓝 r) := by
  have h0 := (φ.continuous.tendsto 0).comp ((ultraClassEq U p q).mp h)
  simpa only [Function.comp_def, map_sub, map_zero, sub_sub_cancel, sub_zero] using hp.sub h0

/-- Pass from simultaneous approximations to a linear order isometry. -/
theorem passToQuotient {E : Type u} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {I : Type u} (U : Ultrafilter I) (hU : ∀ i : I, ({i} : Set I) ∉ (U : Filter I))
    (f : I → StrongDual ℝ (StrongDual ℝ E) → E)
    (hb : ∀ i ξ, ‖f i ξ‖ ≤ ‖ξ‖)
    (hd : ∀ x : E, Tendsto (fun i => f i (NormedSpace.inclusionInDoubleDual ℝ E x)) (U : Filter I) (𝓝 x))
    (ha : ∀ ξ η, Tendsto (fun i => f i (ξ+η) - (f i ξ + f i η)) (U : Filter I) (𝓝 0))
    (hs : ∀ (a : ℝ) ξ, Tendsto (fun i => f i (a • ξ) - a • f i ξ) (U : Filter I) (𝓝 0))
    (ho : ∀ ξ η, BidualLE ξ η → Tendsto (fun i => ‖(f i ξ - f i η) ⊔ 0‖) (U : Filter I) (𝓝 0))
    (hw : ∀ ξ (φ : StrongDual ℝ E), Tendsto (fun i => φ (f i ξ)) (U : Filter I) (𝓝 (ξ φ))) :
      ∃ (I : Type u) (U : Ultrafilter I),
        (∀ i : I, ({i} : Set I) ∉ (U : Filter I)) ∧
        ∃ j : StrongDual ℝ (StrongDual ℝ E) → Ultrapower U E,
          (∀ x : E, j (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U x) ∧
          (∀ ξ η (f g : BoundedFamily I E),
            (j ξ = classOf U f ∧ j η = classOf U g → j (ξ + η) = classOf U (f + g))) ∧
          (∀ (a : ℝ) ξ (f : BoundedFamily I E),
            (j ξ = classOf U f → j (a • ξ) = classOf U (a • f))) ∧
          (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ,
            ∃ r : ℝ, HasUltrapowerNorm U (j ξ) r ∧ c * ‖ξ‖ ≤ r ∧ r ≤ C * ‖ξ‖) ∧
          (∀ ξ η, (UltrapowerLE U (j ξ) (j η) ↔ BidualLE ξ η)) := by
  let _ : TopologicalSpace I := ⊥
  let b : StrongDual ℝ (StrongDual ℝ E) → BoundedFamily I E := fun ξ =>
    @BoundedContinuousFunction.mkOfBound I E ⊥ _ ⟨fun i => f i ξ, continuous_bot⟩
      (‖ξ‖ + ‖ξ‖) (by
        intro i k
        rw [dist_eq_norm]
        exact (norm_sub_le (f i ξ) (f k ξ)).trans (add_le_add (hb i ξ) (hb k ξ)))
  refine ⟨I, U, hU, fun ξ => classOf U (b ξ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (ultraClassEq U _ _).mpr (tendsto_sub_nhds_zero_iff.mpr (hd x))
  · rintro ξ η p q ⟨hp, hq⟩
    apply (ultraClassEq U _ _).mpr
    have h := (ha ξ η).add (((ultraClassEq U (b ξ) p).mp hp).add
      ((ultraClassEq U (b η) q).mp hq))
    rw [add_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall (fun i => ?_))
    change (f i (ξ + η) - (f i ξ + f i η)) + ((f i ξ - p i) + (f i η - q i)) =
      f i (ξ + η) - (p i + q i)
    abel
  · intro a ξ p hp
    apply (ultraClassEq U _ _).mpr
    have h := (hs a ξ).add (((ultraClassEq U (b ξ) p).mp hp).const_smul a)
    rw [smul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall (fun i => ?_))
    change f i (a • ξ) - a • f i ξ + a • (f i ξ - p i) = f i (a • ξ) - a • p i
    rw [smul_sub, sub_add_sub_cancel]
  · refine ⟨1, 1, one_pos, one_pos, fun ξ => ?_⟩
    -- Adapted from the compact bound limit argument.
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/mo-315890.lean#L225-L235 (via LTS Wiki)
    let a := fun i => ‖f i ξ‖
    have hm : ((U.map a : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 ‖ξ‖) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      change ∀ᶠ i in (U : Filter I), a i ∈ Set.Icc 0 ‖ξ‖
      exact Eventually.of_forall (fun i => ⟨norm_nonneg _, hb i ξ⟩)
    obtain ⟨r, hr, ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map a) hm
    rw [Ultrafilter.coe_map] at ht
    have ht' : Tendsto a (U : Filter I) (𝓝 r) := ht
    refine ⟨r, ⟨b ξ, rfl, ht'⟩, ?_, by simpa only [one_mul] using hr.2⟩
    rw [one_mul]
    apply ξ.opNorm_le_bound hr.1
    intro φ
    rw [mul_comm]
    exact le_of_tendsto_of_tendsto' (hw ξ φ).norm (ht'.const_mul ‖φ‖)
      (fun i => φ.le_opNorm (f i ξ))
  · intro ξ η
    constructor
    · rintro ⟨p, q, hp, hq, ht⟩ φ hφ
      have hp' := ultraEvaluation (p := b ξ) hp φ (hw ξ φ)
      have hq' := ultraEvaluation (p := b η) hq φ (hw η φ)
      have hl := (φ.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr ht)
      rw [map_zero] at hl
      apply sub_nonpos.mp
      refine le_of_tendsto_of_tendsto' (hp'.sub hq') hl (fun i => ?_)
      rw [← map_sub]
      apply sub_nonneg.mp
      rw [Function.comp_apply, ← map_sub]
      exact hφ _ (sub_nonneg.mpr le_sup_left)
    · intro h
      exact ⟨b ξ, b η, rfl, rfl, ho ξ η h⟩

set_option maxHeartbeats 1600000 in
/-- Use one space E × ℝ for vector constraints and scalar observations.
Taking all finite sets of tests simultaneously avoids any separability assumption. -/
theorem bidualEmbedding (E : Type u) [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] :
      ∃ (I : Type u) (U : Ultrafilter I),
        (∀ i : I, ({i} : Set I) ∉ (U : Filter I)) ∧
        ∃ j : StrongDual ℝ (StrongDual ℝ E) → Ultrapower U E,
          (∀ x : E, j (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U x) ∧
          (∀ ξ η (f g : BoundedFamily I E),
            (j ξ = classOf U f ∧ j η = classOf U g → j (ξ + η) = classOf U (f + g))) ∧
          (∀ (a : ℝ) ξ (f : BoundedFamily I E),
            (j ξ = classOf U f → j (a • ξ) = classOf U (a • f))) ∧
          (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ,
            ∃ r : ℝ, HasUltrapowerNorm U (j ξ) r ∧ c * ‖ξ‖ ≤ r ∧ r ≤ C * ‖ξ‖) ∧
          (∀ ξ η, (UltrapowerLE U (j ξ) (j η) ↔ BidualLE ξ η)) := by
  classical
  let B := StrongDual ℝ (StrongDual ℝ E)
  let X := B → E
  let S : Set X := {f | ∀ ξ, ‖f ξ‖ ≤ ‖ξ‖}
  have hS : Convex ℝ S := by
    intro f hf g hg a b ha hb hab ξ
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    calc
      _ ≤ ‖a • f ξ‖ + ‖b • g ξ‖ := norm_add_le _ _
      _ = a * ‖f ξ‖ + b * ‖g ξ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ‖ξ‖ + b * ‖ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hf ξ) ha) (mul_le_mul_of_nonneg_left (hg ξ) hb)
      _ = ‖ξ‖ := by rw [← add_mul, hab, one_mul]
  obtain ⟨F, hne, hF, hw⟩ := goldFilter E
  obtain ⟨J, U, hu, f, hf, htest⟩ := realizeTests (Y := E × ℝ) hS hF
  let p (ξ : B) : X →ₗ[ℝ] E := LinearMap.proj (φ := fun _ : B => E) ξ
  have single (v : X →ₗ[ℝ] E × ℝ) (y : E × ℝ)
      (h : ∀ φ : StrongDual ℝ (E × ℝ), Tendsto (fun x => φ (v x)) F (𝓝 (φ y))) :
      Tendsto (fun i => v (f i)) (U : Filter J) (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht := htest v {y} (convex_singleton y)
      (fun φ δ hδ => ⟨y, rfl, (h φ).eventually_lt_const (lt_add_of_pos_right _ hδ)⟩) ε hε
    simpa only [dist_eq_norm, Set.mem_singleton_iff, exists_eq_left] using ht
  have vector (v : X →ₗ[ℝ] E) (y : E)
      (h : ∀ φ : StrongDual ℝ E, Tendsto (fun x => φ (v x)) F (𝓝 (φ y))) :
      Tendsto (fun i => v (f i)) (U : Filter J) (𝓝 y) :=
    (single ((LinearMap.inl ℝ E ℝ).comp v) (y,0)
      (fun φ => h (φ.comp (ContinuousLinearMap.inl ℝ E ℝ)))).fst_nhds
  refine passToQuotient U hu f hf ?_ ?_ ?_ ?_ ?_
  · intro x
    exact vector (p (NormedSpace.inclusionInDoubleDual ℝ E x)) x
      (fun φ => hw (NormedSpace.inclusionInDoubleDual ℝ E x) φ)
  · intro ξ η
    apply vector (p (ξ+η) - (p ξ + p η)) 0
    intro φ
    change Tendsto (fun x => φ (x (ξ+η) - (x ξ + x η))) F (𝓝 (φ 0))
    simp only [map_sub, map_add, map_zero]
    simpa only [add_apply, sub_self] using
      (hw (ξ+η) φ).sub ((hw ξ φ).add (hw η φ))
  · intro a ξ
    apply vector (p (a • ξ) - a • p ξ) 0
    intro φ
    change Tendsto (fun x => φ (x (a • ξ) - a • x ξ)) F (𝓝 (φ 0))
    simp only [map_sub, map_smul, map_zero]
    simpa only [smul_apply, sub_self] using
      (hw (a • ξ) φ).sub ((hw ξ φ).const_smul a)
  · intro ξ η hξη
    let v := (LinearMap.inl ℝ E ℝ).comp (p ξ - p η)
    have weak (φ : StrongDual ℝ (E × ℝ)) (δ : ℝ) (hδ : 0 < δ) :
        ∃ y ∈ Set.Iic (0 : E × ℝ), ∀ᶠ x in F, φ (v x) < φ y + δ := by
      let ψ : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
      have ht : Tendsto (fun x => φ (v x)) F (𝓝 (ξ ψ - η ψ)) := by
        change Tendsto (fun x => ψ (x ξ - x η)) F _
        simp only [map_sub]
        exact (hw ξ ψ).sub (hw η ψ)
      by_cases hp : ∀ z : E, 0 ≤ z → 0 ≤ ψ z
      · refine ⟨0, Set.mem_Iic.mpr le_rfl, ht.eventually_lt_const ?_⟩
        rw [map_zero, zero_add]
        exact lt_of_le_of_lt (sub_nonpos.mpr (hξη ψ hp)) hδ
      · push Not at hp
        obtain ⟨z, hz, hn⟩ := hp
        let t := max 0 ((ξ ψ - η ψ) / (-ψ z))
        have htz : ξ ψ - η ψ ≤ t * (-ψ z) :=
          (div_le_iff₀ (neg_pos.mpr hn)).mp (le_max_right _ _)
        have hv : -(t • z) ≤ 0 := neg_nonpos.mpr (smul_nonneg (le_max_left _ _) hz)
        refine ⟨(-(t • z), 0), ⟨hv,le_rfl⟩, ht.eventually_lt_const ?_⟩
        change ξ ψ - η ψ < ψ (-(t • z)) + δ
        rw [map_neg, map_smul, smul_eq_mul, ← mul_neg]
        exact lt_of_le_of_lt htz (lt_add_of_pos_right _ hδ)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [htest v _ (convex_Iic 0) weak ε hε] with i hi
    obtain ⟨y, hy, hdist⟩ := hi
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    apply lt_of_le_of_lt _ (lt_of_le_of_lt (norm_fst_le _) hdist)
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg le_sup_right]
    have hle : f i ξ - f i η ≤ f i ξ - f i η - y.1 :=
      le_sub_iff_add_le.mpr (add_le_of_nonpos_right hy.1)
    exact sup_le (hle.trans (le_abs_self _)) (abs_nonneg _)
  · intro ξ φ
    let v := (LinearMap.inr ℝ E ℝ).comp (φ.toLinearMap.comp (p ξ))
    exact (single v (0, ξ φ) (fun ψ =>
      (ψ.comp (ContinuousLinearMap.inr ℝ E ℝ)).continuous.continuousAt.tendsto.comp
        (hw ξ φ))).snd_nhds

end OMA.S_mo_431661

theorem OMA.solution : type_of% @OMA.S_mo_431661.main := by
  intro E _ _ _ _ _ _ _
  exact OMA.S_mo_431661.bidualEmbedding E
