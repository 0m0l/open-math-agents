import OMAStatements.S_mo_304813

open OMA.S_mo_304813
open NormedSpace ContinuousLinearMap Set Metric Function Filter
open scoped Topology NNReal

namespace OMA.P_mo_304813

universe u

variable {𝕜 : Type} {X Y : Type u} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem dual_lower [CompleteSpace X] [CompleteSpace Y] (U : X →L[𝕜] Y)
    (hU : Surjective U) : BoundedBelow (adjoint U) := by
  obtain ⟨C, hC, h⟩ := U.exists_preimage_norm_le hU
  refine ⟨C, hC, fun f => f.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := h y
  calc
    ‖f (U x)‖ ≤ ‖adjoint U f‖ * ‖x‖ := (adjoint U f).le_opNorm x
    _ ≤ (C * ‖adjoint U f‖) * ‖U x‖ := by
      rw [mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem anti (U : X →L[𝕜] Y) (h : BoundedBelow U) :
    ∃ K : ℝ≥0, AntilipschitzWith K U := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨⟨C, hC.le⟩, U.antilipschitz_of_bound h⟩

theorem onto_of_dual_lower [CompleteSpace X] (U : X →L[𝕜] Y)
    (h : BoundedBelow (adjoint U)) : Surjective U := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  obtain ⟨C, hC, h⟩ := h
  have ball_closure (y : Y) : y ∈ closure (U '' closedBall 0 (C * ‖y‖)) := by
    by_contra hn
    have hc : Convex ℝ (U '' closedBall 0 (C * ‖y‖)) :=
      (convex_closedBall _ _).linear_image (U.restrictScalars ℝ).toLinearMap
    obtain ⟨f, b, hb, hy⟩ := RCLike.geometric_hahn_banach_closed_point
      (𝕜 := 𝕜) hc.closure isClosed_closure hn
    have hb0 : 0 ≤ b := by
      have := hb 0 (subset_closure ⟨0, mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using mul_nonneg hC.le (norm_nonneg y)), U.map_zero⟩)
      simpa using this.le
    have hb' : ∀ x : X, ‖x‖ ≤ C * ‖y‖ → ‖(adjoint U f) x‖ ≤ b := by
      intro x hx
      obtain ⟨c, hc, he⟩ := RCLike.exists_norm_eq_mul_self (f (U x))
      have hh : c • x ∈ closedBall 0 (C * ‖y‖) := by
        rw [mem_closedBall_zero_iff, norm_smul, hc, one_mul]
        exact hx
      have hh' := hb (U (c • x)) (subset_closure ⟨c • x, hh, rfl⟩)
      rw [U.map_smul, f.map_smul, smul_eq_mul, ← he, RCLike.ofReal_re] at hh'
      exact hh'.le
    have hy0 : 0 < ‖y‖ := by
      by_contra! h
      have : y = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      simp [this] at hy
      linarith
    let R := C * ‖y‖
    have hR : 0 < R := mul_pos hC hy0
    have hnorm : ‖adjoint U f‖ ≤ b / R := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hb0 hR.le)
      intro x hx
      apply (le_div_iff₀ hR).mpr
      have hv := hb' ((R : 𝕜) • x) (by simp [norm_smul, hx, abs_of_nonneg hR.le, R, abs_of_pos hC])
      simpa [map_smul, norm_smul, abs_of_nonneg hR.le, mul_comm] using hv
    have bound : ‖adjoint U f‖ * (C * ‖y‖) ≤ b := (le_div_iff₀ hR).mp hnorm
    have hval := (RCLike.re_le_norm (f y)).trans (f.le_opNorm y)
    have hmul := mul_le_mul_of_nonneg_right (h f) (norm_nonneg y)
    nlinarith only [bound, hval, hmul, hy]
  have approx (y : Y) : ∃ x, ‖y - U x‖ ≤ (1 / 2) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ :=
      Metric.mem_closure_iff.mp (ball_closure y) _ (half_pos (norm_pos_iff.mpr hy))
    exact ⟨x, by rw [← dist_eq_norm]; linarith, mem_closedBall_zero_iff.mp hx⟩
  classical
  choose g hg using approx
  intro y
  let r (z : Y) := z - U (g z)
  let u (n : ℕ) := g (r^[n] y)
  have hr (n : ℕ) : ‖r^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      refine (hg _).1.trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
  have hu : Summable u := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_right (C * ‖y‖))
    calc
      ‖u n‖ ≤ C * ‖r^[n] y‖ := (hg _).2
      _ ≤ C * ((1 / 2) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hr n) hC.le
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have hs (n : ℕ) : U (∑ i ∈ Finset.range n, u i) = y - r^[n] y := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, U.map_add, ih, iterate_succ_apply']; simp only [r, u, sub_sub_eq_add_sub]; abel
  have hzero : Tendsto (fun n => r^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hr ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).mul (tendsto_const_nhds (x := ‖y‖))
  have hsum := (U.continuous.tendsto (∑' n, u n)).comp hu.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n => y - r^[n] y) atTop (𝓝 y) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := y)).sub hzero
  refine ⟨_, tendsto_nhds_unique hsum ?_⟩
  change Tendsto (fun n => U (∑ i ∈ Finset.range n, u i)) atTop (𝓝 y)
  simp_rw [hs]
  exact hlim

theorem finite_of_dual_finite [FiniteDimensional 𝕜 (StrongDual 𝕜 X)] :
    FiniteDimensional 𝕜 X := by
  let j : X →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := (inclusionInDoubleDual 𝕜 X).toLinearMap
  have hj : Injective j := (inclusionInDoubleDualLi (E := X) 𝕜).injective
  haveI : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := inferInstance
  exact FiniteDimensional.of_injective (V₂ := StrongDual 𝕜 (StrongDual 𝕜 X)) j hj

end OMA.P_mo_304813

open OMA.P_mo_304813

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_304813.main := by
  intro 𝕜 _ E F _ _ _ _ _ _ T
  constructor
  · intro hq ht Z _ _ _ hZ S _ hsurj
    let J := inclusionInDoubleDual 𝕜 E
    have hJ : Injective J := (inclusionInDoubleDualLi (E := E) 𝕜).injective
    let A := adjoint S
    let B := adjoint (S.comp (adjoint T))
    let M := A.range.comap J.toLinearMap
    have hS : Surjective S := fun z => by
      obtain ⟨v, hv⟩ := hsurj z
      exact ⟨adjoint T v, hv⟩
    obtain ⟨L, hL⟩ := anti A (dual_lower S hS)
    have hM : IsClosed (M : Set E) := by
      change IsClosed (J ⁻¹' (Set.range A))
      exact (hL.isClosed_range A.uniformContinuous).preimage J.continuous
    unfold QuasiReflexive at hq
    set P := (inclusionInDoubleDual 𝕜 E).range
    letI := hq
    let V := P.mkQ.comp A.toLinearMap
    let N := LinearMap.ker V
    haveI : N.CoFG := Submodule.CoFG.ker V
    have hin (x : N) : A x ∈ J.toLinearMap.range :=
      (Submodule.Quotient.mk_eq_zero _).mp x.property
    let f : N →ₗ[𝕜] E :=
      (A.toLinearMap.domRestrict N).codRestrictOfInjective J.toLinearMap hJ hin
    have hf (x : N) : J (f x) = A x :=
      LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ _
    have hm (x : N) : f x ∈ M := ⟨x, hf x |>.symm⟩
    have hMi : ¬ FiniteDimensional 𝕜 M := by
      intro hfin
      letI := hfin
      haveI : FiniteDimensional 𝕜 N := FiniteDimensional.of_injective (f.codRestrict M hm)
        (fun x y hxy => Subtype.ext (hL.injective (by
          rw [← hf x, ← hf y]
          exact congrArg (fun z : M => J z) hxy)))
      haveI : FiniteDimensional 𝕜 (StrongDual 𝕜 Z) := Module.Finite.of_submodule_quotient N
      exact hZ finite_of_dual_finite
    apply ht M hM hMi
    obtain ⟨C, hC, hB⟩ := dual_lower _ hsurj
    let D := ‖A‖ + 1
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨D * C, mul_pos hD hC, fun x => ?_⟩
    obtain ⟨z, hz⟩ := x.property
    have heq : B z = inclusionInDoubleDual 𝕜 F (T x) := by
      ext g
      exact congrArg (fun l : StrongDual 𝕜 (StrongDual 𝕜 E) => l (adjoint T g)) hz
    have hb : ‖z‖ ≤ C * ‖T x‖ := by
      have hh : ‖z‖ ≤ C * ‖B z‖ := hB z
      rw [heq, show ‖inclusionInDoubleDual 𝕜 F (T x)‖ = ‖T x‖ from
        (inclusionInDoubleDualLi (E := F) 𝕜).norm_map _] at hh
      exact hh
    change ‖(x : E)‖ ≤ D * C * ‖T x‖
    have hx : ‖(x : E)‖ = ‖A z‖ :=
      ((inclusionInDoubleDualLi (E := E) 𝕜).norm_map (x : E)).symm.trans (congrArg norm hz.symm)
    rw [hx, mul_assoc]
    exact (A.le_opNorm z).trans (mul_le_mul (by dsimp [D]; linarith) hb
      (norm_nonneg _) hD.le)
  · intro hF hT M hM hMi ⟨C, hC, h⟩
    let S : F →L[𝕜] StrongDual 𝕜 M := (adjoint M.subtypeL).comp (inclusionInDoubleDual 𝕜 F)
    have hS : Surjective S := by
      intro y
      obtain ⟨g, hg, -⟩ := exists_extension_norm_eq M y
      obtain ⟨x, hx⟩ := hF g
      exact ⟨x, by ext m; exact (congrArg (fun l : StrongDual 𝕜 (StrongDual 𝕜 F) => l m) hx).trans (hg m)⟩
    have repr (g : StrongDual 𝕜 (StrongDual 𝕜 M)) : ∃ m : M, inclusionInDoubleDual 𝕜 M m = g := by
      let f : StrongDual 𝕜 F := g.comp S
      have hf : f ∈ M := by
        by_contra hn
        letI : IsClosed (M : Set (StrongDual 𝕜 F)) := hM
        have hnq : M.mkQL f ≠ 0 := fun hz => hn ((Submodule.Quotient.mk_eq_zero _).mp hz)
        obtain ⟨q, -, hq⟩ := exists_dual_vector 𝕜 (M.mkQL f) (norm_ne_zero_iff.mpr hnq)
        obtain ⟨x, hx⟩ := hF (q.comp M.mkQL)
        have hs : S x = 0 := by
          ext m
          change inclusionInDoubleDual 𝕜 F x m = 0
          rw [hx]
          change q (Submodule.Quotient.mk (m : StrongDual 𝕜 F)) = 0
          rw [(Submodule.Quotient.mk_eq_zero _).mpr m.property, map_zero]
        have hx' : f x = q (M.mkQL f) := congrArg (fun l : StrongDual 𝕜 (StrongDual 𝕜 F) => l f) hx
        change g (S x) = _ at hx'
        rw [hs, map_zero, hq] at hx'
        exact hnq (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hx'.symm))
      refine ⟨⟨f, hf⟩, ?_⟩
      ext y
      obtain ⟨x, rfl⟩ := hS y
      rfl
    apply hT (StrongDual 𝕜 M) (fun hf => by
      letI := hf
      exact hMi finite_of_dual_finite) S hS
    apply onto_of_dual_lower
    refine ⟨C, hC, fun g => ?_⟩
    obtain ⟨m, rfl⟩ := repr g
    rw [show ‖inclusionInDoubleDual 𝕜 M m‖ = ‖m‖ from
      (inclusionInDoubleDualLi (E := M) 𝕜).norm_map m]
    exact h m
