import OMAStatements.S_mo_304813

namespace OMA.S_mo_304813.Sol

open ContinuousLinearMap NormedSpace Filter

noncomputable section

universe u

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F Z : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private theorem adj_apply (A : E →L[𝕜] F) (f : StrongDual 𝕜 F) (x : E) :
    adjoint A f x = f (A x) := rfl

private theorem adj_comp (A : E →L[𝕜] F) (B : F →L[𝕜] Z) :
    adjoint (B.comp A) = (adjoint A).comp (adjoint B) := by
  ext f x
  rfl

private theorem adj_boundedBelow [CompleteSpace E] [CompleteSpace F]
    (A : E →L[𝕜] F) (hA : Function.Surjective A) : BoundedBelow (adjoint A) := by
  obtain ⟨C, hC, h⟩ := A.exists_preimage_norm_le hA
  refine ⟨C, hC, fun f => f.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := h y
  calc
    ‖f (A x)‖ ≤ ‖adjoint A f‖ * ‖x‖ := (adjoint A f).le_opNorm x
    _ ≤ C * ‖adjoint A f‖ * ‖A x‖ := by
      rw [mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

private theorem closure_image_ball (A : E →L[𝕜] F)
    {C : ℝ} (hC : 0 < C) (hA : ∀ f, ‖f‖ ≤ C * ‖adjoint A f‖)
    (y : F) : y ∈ closure (A '' Metric.closedBall 0 (C * ‖y‖)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  by_cases hy : y = 0
  · subst y
    exact subset_closure ⟨0, by simp, A.map_zero⟩
  let R := C * ‖y‖
  have hR : 0 < R := mul_pos hC (norm_pos_iff.mpr hy)
  by_contra hn
  have hc : Convex ℝ (closure (A '' Metric.closedBall 0 R)) :=
    ((convex_closedBall (0 : E) R).linear_image (A.restrictScalars ℝ).toLinearMap).closure
  obtain ⟨f, t, ht, hty⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    hc isClosed_closure hn
  have hmem {x : E} (hx : ‖x‖ ≤ R) :
      RCLike.re (f (A x)) < t :=
    ht _ (subset_closure ⟨x, by simpa using hx, rfl⟩)
  have ht0 : 0 < t := by simpa using hmem (x := 0) (by simpa using hR.le)
  have hb : ∀ x : E, ‖x‖ = 1 → ‖adjoint A f x‖ ≤ t / R := by
    intro x hx
    let b := f (A x)
    change ‖b‖ ≤ t / R
    by_cases hz : b = 0
    · simpa [hz] using div_nonneg ht0.le hR.le
    let a : 𝕜 := (↑(R * ‖b‖) : 𝕜) / b
    have hab : a * b = (↑(R * ‖b‖) : 𝕜) := div_mul_cancel₀ _ hz
    have ha : ‖a‖ = R := by
      dsimp [a]
      rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ R * ‖b‖)]
      exact mul_div_cancel_right₀ R (norm_ne_zero_iff.mpr hz)
    have hh := hmem (x := a • x) (by rw [norm_smul, ha, hx, mul_one])
    rw [A.map_smul, f.map_smul, smul_eq_mul] at hh
    change RCLike.re (a * b) < t at hh
    rw [hab, RCLike.ofReal_re] at hh
    exact (le_div_iff₀ hR).2 (by linarith)
  have hb' : ‖adjoint A f‖ ≤ t / R :=
    opNorm_le_of_unit_norm (div_nonneg ht0.le hR.le) hb
  have hb'' : ‖adjoint A f‖ * R ≤ t := (le_div_iff₀ hR).1 hb'
  apply not_lt_of_ge hb''
  calc
    t < RCLike.re (f y) := hty
    _ ≤ ‖f y‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    _ ≤ ‖adjoint A f‖ * R := by
      dsimp [R]
      rw [← mul_assoc, mul_comm ‖adjoint A f‖ C]
      exact mul_le_mul_of_nonneg_right (hA f) (norm_nonneg _)

private theorem surjective_of_adj_boundedBelow [CompleteSpace E] (A : E →L[𝕜] F)
    (hA : BoundedBelow (adjoint A)) : Function.Surjective A := by
  obtain ⟨C, hC, h⟩ := hA
  have approx (y : F) : ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - A x‖ ≤ (1/2 : ℝ) * ‖y‖ := by
    by_cases hy : y = 0
    · subst y
      exact ⟨0, by simp, by simp⟩
    obtain ⟨b, ⟨x, hx, rfl⟩, hb⟩ :=
      Metric.mem_closure_iff.mp (closure_image_ball A hC h y) _
        (mul_pos (by norm_num) (norm_pos_iff.mpr hy) : 0 < (1/2 : ℝ) * ‖y‖)
    exact ⟨x, by simpa using hx, by simpa [dist_eq_norm] using hb.le⟩
  choose g hg herr using approx
  intro y
  let r : ℕ → F := Nat.rec y (fun _ z => z - A (g z))
  have hr (n : ℕ) : ‖r n‖ ≤ (1/2 : ℝ)^n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      calc
        ‖r (n + 1)‖ ≤ (1/2 : ℝ) * ‖r n‖ := herr _
        _ ≤ (1/2 : ℝ)^(n + 1) * ‖y‖ := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hd : Summable (fun n : ℕ => (1/2 : ℝ)^n * ‖y‖) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs : Summable (fun n => g (r n)) :=
    (hd.mul_left C).of_norm_bounded fun n =>
      (hg _).trans (mul_le_mul_of_nonneg_left (hr n) hC.le)
  have hz : Tendsto r atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hr (by simpa using hd.tendsto_atTop_zero))
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, A (g (r i))) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change y - r n + A (g (r n)) = y - (r n - A (g (r n)))
      abel
  refine ⟨∑' n, g (r n), tendsto_nhds_unique (hs.hasSum.mapL A).tendsto_sum_nat ?_⟩
  simpa only [hsum, sub_zero] using (tendsto_const_nhds (x := y)).sub hz

private theorem finite_of_dual_finite [FiniteDimensional 𝕜 (StrongDual 𝕜 E)] :
    FiniteDimensional 𝕜 E :=
  FiniteDimensional.of_injective (V₂ := StrongDual 𝕜 (StrongDual 𝕜 E))
    (inclusionInDoubleDual 𝕜 E).toLinearMap
    (inclusionInDoubleDualLi 𝕜 (E := E)).injective

private theorem finite_of_finite_ker {V W : Type u}
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (L : V →ₗ[𝕜] W) [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 L.ker] :
    FiniteDimensional 𝕜 V := by
  let : FiniteDimensional 𝕜 (V ⧸ L.ker) :=
    FiniteDimensional.of_injective L.quotKerEquivRange.toLinearMap
      L.quotKerEquivRange.injective
  exact Module.Finite.of_submodule_quotient L.ker

private theorem finite_of_comap_range {V W U : Type u}
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup U] [Module 𝕜 U] (j : V →ₗ[𝕜] U) (b : W →ₗ[𝕜] U)
    (hj : Function.Injective j) (hb : Function.Injective b)
    [FiniteDimensional 𝕜 (U ⧸ j.range)] [FiniteDimensional 𝕜 (b.range.comap j)] :
    FiniteDimensional 𝕜 W := by
  let L := j.range.mkQ.comp b
  let e := LinearEquiv.ofInjective j hj
  have hm (v : L.ker) : b v.1 ∈ j.range := by
    exact (Submodule.Quotient.mk_eq_zero j.range).1 (show L v.1 = 0 from v.2)
  let d : L.ker →ₗ[𝕜] j.range :=
    (b.comp L.ker.subtype).codRestrict j.range hm
  have hd (v : L.ker) : j (e.symm (d v)) = b v.1 :=
    congrArg Subtype.val (e.apply_symm_apply (d v))
  let l : L.ker →ₗ[𝕜] b.range.comap j :=
    (e.symm.toLinearMap.comp d).codRestrict _ fun v => by
      change j (e.symm (d v)) ∈ b.range
      exact ⟨v.1, (hd v).symm⟩
  have hl : Function.Injective l := by
    intro v w hvw
    apply Subtype.ext
    apply hb
    rw [← hd v, ← hd w]
    exact congrArg (fun x : b.range.comap j => j x.1) hvw
  let : FiniteDimensional 𝕜 L.ker := FiniteDimensional.of_injective l hl
  exact finite_of_finite_ker L

private theorem first_implication [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hE : QuasiReflexive 𝕜 E) (hT : StrictlySingular T) :
    StrictlyCosingular (adjoint T) := by
  intro Z _ _ _ hZ S hS hST
  unfold QuasiReflexive at hE
  let J := inclusionInDoubleDual 𝕜 E
  let B := adjoint S
  let M := B.range.comap J.toLinearMap
  have hJ : Function.Injective J := (inclusionInDoubleDualLi 𝕜 (E := E)).injective
  obtain ⟨C, hC, hB⟩ := adj_boundedBelow S hS
  have ha := AddMonoidHomClass.antilipschitz_of_bound B (K := ⟨C, hC.le⟩) hB
  have hMclosed : IsClosed (M : Set E) := (ha.isClosed_range B.uniformContinuous).preimage J.continuous
  have hMinf : ¬ FiniteDimensional 𝕜 M := by
    intro hMfinite
    let := hE
    let : FiniteDimensional 𝕜 (StrongDual 𝕜 Z) :=
      finite_of_comap_range (U := StrongDual 𝕜 (StrongDual 𝕜 E))
        J.toLinearMap B.toLinearMap hJ ha.injective
    exact hZ finite_of_dual_finite
  apply hT M hMclosed hMinf
  obtain ⟨D, hD, hST'⟩ := adj_boundedBelow (S.comp (adjoint T)) hST
  refine ⟨(‖B‖ + 1) * D, by positivity, ?_⟩
  intro x
  obtain ⟨f, hf⟩ : J x.1 ∈ B.range := x.2
  change B f = J x.1 at hf
  have hnorm : ‖B f‖ = ‖x‖ := by
    rw [hf]
    exact (inclusionInDoubleDualLi 𝕜 (E := E)).norm_map x.1
  have heq : adjoint (S.comp (adjoint T)) f =
      inclusionInDoubleDual 𝕜 F (T x.1) := by
    ext g
    change B f (adjoint T g) = g (T x.1)
    rw [hf]
    rfl
  have hf' : ‖f‖ ≤ D * ‖T x.1‖ := by
    have hh := hST' f
    rw [heq] at hh
    rw [← (inclusionInDoubleDualLi 𝕜 (E := F)).norm_map (T x.1)]
    exact hh
  calc
    ‖x‖ = ‖B f‖ := hnorm.symm
    _ ≤ ‖B‖ * ‖f‖ := B.le_opNorm f
    _ ≤ ‖B‖ * (D * ‖T x.1‖) := mul_le_mul_of_nonneg_left hf' (norm_nonneg B)
    _ ≤ _ := by
      change ‖B‖ * (D * ‖T x.1‖) ≤ (‖B‖ + 1) * D * ‖T x.1‖
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD.le)
        (norm_nonneg (T x.1))

private theorem second_implication [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hF : Reflexive 𝕜 F) (hT : StrictlyCosingular T) :
    StrictlySingular (adjoint T) := by
  intro M hM hMinf hbound
  let S := (adjoint M.subtypeL).comp (inclusionInDoubleDual 𝕜 F)
  have hS : Function.Surjective S := by
    intro f
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq M f
    obtain ⟨x, hx⟩ := hF g
    exact ⟨x, by
      ext m
      change inclusionInDoubleDual 𝕜 F x m.1 = f m
      rw [hx]
      exact hg m⟩
  have hmem (f : StrongDual 𝕜 (StrongDual 𝕜 M)) : adjoint S f ∈ M := by
    by_contra hn
    let : IsClosed (M : Set (StrongDual 𝕜 F)) := hM
    let q := M.mkQL
    have hq : q (adjoint S f) ≠ 0 := by
      simpa [q, Submodule.mkQL_apply] using hn
    obtain ⟨g, hg⟩ := SeparatingDual.exists_separating_of_ne (R := 𝕜) hq
    obtain ⟨x, hx⟩ := hF (g.comp q)
    have hz : S x = 0 := by
      ext m
      change inclusionInDoubleDual 𝕜 F x m.1 = 0
      rw [hx]
      have hqm : q m.1 = 0 := by simp [q, Submodule.mkQL_apply, m.2]
      simp [hqm]
    apply hg
    change (g.comp q) (adjoint S f) = g 0
    rw [← hx, dual_def, adj_apply, hz, map_zero, map_zero]
  have hZ : ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 M) := fun _ => hMinf finite_of_dual_finite
  apply hT (StrongDual 𝕜 M) hZ S hS
  apply surjective_of_adj_boundedBelow
  obtain ⟨C, hC, hC'⟩ := adj_boundedBelow S hS
  obtain ⟨D, hD, hD'⟩ := hbound
  refine ⟨C * D, mul_pos hC hD, fun f => ?_⟩
  have hf := hD' ⟨adjoint S f, hmem f⟩
  calc
    ‖f‖ ≤ C * ‖adjoint S f‖ := hC' f
    _ ≤ C * (D * ‖adjoint T (adjoint S f)‖) := mul_le_mul_of_nonneg_left hf hC.le
    _ = C * (D * ‖adjoint (S.comp T) f‖) := rfl
    _ = (C * D) * ‖adjoint (S.comp T) f‖ := (mul_assoc _ _ _).symm

end

end OMA.S_mo_304813.Sol

theorem OMA.solution : type_of% @OMA.S_mo_304813.main := by
  intro 𝕜 _ E F _ _ _ _ _ _ T
  constructor
  · intro hE hT
    exact OMA.S_mo_304813.Sol.first_implication T hE hT
  · intro hF hT
    exact OMA.S_mo_304813.Sol.second_implication T hF hT
