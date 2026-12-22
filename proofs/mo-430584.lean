import OMAStatements.S_mo_430584

open Matrix MeasureTheory OMA.S_mo_430584 Filter Topology
open scoped symmDiff

namespace FlowProof

section
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsProbabilityMeasure μ] {s : Set X}

lemma transitive_const [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MulAction.IsPretransitive G X]
    (hs : MeasurableSet s) (h : ∀ g : G, (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s) :
    EventuallyConst s (ae μ) := by
  let ν : Measure G := Measure.haar
  have H : ∀ᵐ x ∂μ, ∀ᵐ g ∂ν, g • x ∈ s ↔ x ∈ s := by
    rw [Measure.ae_ae_comm]
    · exact Eventually.of_forall fun g => (h g).mono fun x hx => Iff.of_eq hx
    · exact MeasurableSet.iff ((measurable_snd.smul measurable_fst) hs) (measurable_fst hs)
  obtain ⟨x,hx⟩ := H.exists
  change EventuallyConst (fun z => z ∈ s) (ae μ)
  rw [eventuallyConst_iff_exists_eventuallyEq]
  refine ⟨x ∈ s, H.mono fun y hy => ?_⟩
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq G x y
  obtain ⟨g,hg,hg'⟩ := (hy.and ((quasiMeasurePreserving_mul_right ν a).ae hx)).exists
  simp only [mul_smul, ha] at hg'
  exact propext (hg.symm.trans hg')

variable [SMulInvariantMeasure G X μ]

omit [IsTopologicalGroup G] in
lemma contract [T2Space X] [μ.InnerRegularCompactLTTop]
    (hs : MeasurableSet s) (d : G) (hd : (fun x : X => d • x) ⁻¹' s = s)
    (u : ℝ → G) (hu : Continuous u) (h0 : u 0 = 1)
    (q : ℝ) (hq : |q| < 1) (he : ∀ b, d * u b = u (q*b) * d) (b : ℝ) :
    (fun x : X => u b • x) ⁻¹' s =ᵐ[μ] s := by
  let F : C(G × X, X) := ⟨fun p => p.1 • p.2, continuous_fst.smul continuous_snd⟩
  have ht : Tendsto (fun n : ℕ => F.curry (u (q^n*b))) atTop (𝓝 (F.curry 1)) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const b
    simpa [Function.comp_def,h0] using ((F.curry.continuous.comp hu).continuousAt.tendsto.comp H)
  have L := tendsto_measure_symmDiff_preimage_nhds_zero ht
    (Eventually.of_forall fun n => measurePreserving_smul (u (q^n*b)) μ)
    (measurePreserving_smul (1 : G) μ) hs.nullMeasurableSet (measure_ne_top μ s)
  let D := fun c => μ (((fun x : X => u c • x) ⁻¹' s) ∆ s)
  have step (c : ℝ) : D (q*c) = D c := by
    unfold D
    rw [← measure_preimage_smul μ d, Set.preimage_symmDiff, hd]
    congr 2
    ext x
    change u (q*c) • (d • x) ∈ s ↔ u c • x ∈ s
    rw [← mul_smul, ← he, mul_smul]
    exact Set.ext_iff.mp hd _
  have E (n : ℕ) : D (q^n*b) = D b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, step, ih]
  change Tendsto (fun n : ℕ => μ (((fun x : X => u (q^n*b) • x) ⁻¹' s) ∆
    ((fun x : X => (1 : G) • x) ⁻¹' s))) atTop (𝓝 0) at L
  simp only [one_smul] at L
  apply measure_symmDiff_eq_zero_iff.mp
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := D b)).congr (fun n => (E n).symm)) L
end

section
variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}

lemma bridge (h : i ≠ j) (p : i ≠ k) (r : k ≠ j) (b : ℝ) :
    SpecialLinearGroup.transvection h b =
    SpecialLinearGroup.transvection p b * SpecialLinearGroup.transvection r 1 *
    SpecialLinearGroup.transvection p (-b) * SpecialLinearGroup.transvection r (-1) := by
  apply Subtype.ext
  change Matrix.transvection i j b = Matrix.transvection i k b * Matrix.transvection k j 1 *
    Matrix.transvection i k (-b) * Matrix.transvection k j (-1)
  simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ p.symm, single_mul_single_of_ne _ _ _ _ h.symm,
    single_mul_single_of_ne _ _ _ _ r.symm, mul_neg, zero_mul]
  simp only [← single_neg]
  abel

lemma diagprod (h : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    SpecialLinearGroup.diag2n h c hc =
    SpecialLinearGroup.transvection h (c-1) * (SpecialLinearGroup.transvection h.symm 1 *
    (SpecialLinearGroup.transvection h (c⁻¹-1) * SpecialLinearGroup.transvection h.symm (-c))) := by
  apply Subtype.ext
  change diagonal _ = Matrix.transvection i j (c-1) * (Matrix.transvection j i 1 *
    (Matrix.transvection i j (c⁻¹-1) * Matrix.transvection j i (-c)))
  rw [← mul_one (Matrix.transvection j i (-c))]
  ext x y
  by_cases xi : x = i
  · subst x
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm, diagonal_apply, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  · by_cases xj : x = j
    · subst x
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
        transvection_mul_apply_of_ne _ _ _ _ h.symm, diagonal_apply, Matrix.one_apply, if_neg h.symm]
      split_ifs <;> field_simp <;> ring
    · simp only [transvection_mul_apply_of_ne _ _ _ _ xi, transvection_mul_apply_of_ne _ _ _ _ xj,
        if_neg xi, if_neg xj, diagonal_apply, Matrix.one_apply]

lemma scale (h : i ≠ j) (d : Matrix.SpecialLinearGroup I ℝ) (a : I → ℝ)
    (hd : d.val = diagonal a) (q : ℝ) (hq : a i = q * a j) (b : ℝ) :
    d * SpecialLinearGroup.transvection h b =
    SpecialLinearGroup.transvection h (q*b) * d := by
  apply Subtype.ext
  change d.val * Matrix.transvection i j b = Matrix.transvection i j (q*b) * d.val
  rw [hd]
  ext x y
  rw [diagonal_mul, mul_diagonal]
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, h, hq]
      ring
    · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, Ne.symm hy]
      split <;> simp_all
  · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, Ne.symm hx]
    split <;> simp_all

lemma cont (h : i ≠ j) : Continuous (fun b : ℝ => SpecialLinearGroup.transvection h b) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun b : ℝ => Matrix.transvection i j b)
  apply continuous_matrix
  intro x y
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split <;> fun_prop

end

end FlowProof
open FlowProof

theorem OMA.solution : type_of% @OMA.S_mo_430584.main := by
  intro m n hm hn t ht μ hp hi
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let I := Fin m ⊕ Fin n
  letI : LocallyCompactSpace (Matrix I I ℝ) := inferInstanceAs (LocallyCompactSpace (I → I → ℝ))
  letI : SecondCountableTopology (Matrix I I ℝ) :=
    inferInstanceAs (SecondCountableTopology (I → I → ℝ))
  letI : SecondCountableTopology (RealSL m n) :=
    TopologicalSpace.secondCountableTopology_induced (RealSL m n) (Matrix I I ℝ) Subtype.val
  letI : Nontrivial (Fin m ⊕ Fin n) := ⟨Sum.inl 0, Sum.inr 0, by simp⟩
  letI : LocallyCompactSpace (RealSL m n) := by
    have hc : IsClosed {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    exact hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : IsClosed (integerSubgroup m n : Set (RealSL m n)) :=
    (Real.isClosedEmbedding_intCast.specialLinearGroup_map (n := Fin m ⊕ Fin n)
      (f := Int.castRingHom ℝ)).isClosed_range
  letI : MeasurableSpace (RealSL m n) := borel _
  letI : BorelSpace (RealSL m n) := ⟨rfl⟩
  refine ⟨measurePreserving_smul _ _, ⟨?_⟩⟩
  intro s hs hd
  apply transitive_const (G := RealSL m n) hs
  let P := fun g : RealSL m n => (fun x : LatticeSpace m n => g • x) ⁻¹' s =ᵐ[μ] s
  have pm (A B : RealSL m n) (ha : P A) (hb : P B) : P (A * B) := by
    have H := (measurePreserving_smul B μ).quasiMeasurePreserving.preimage_ae_eq ha
    unfold P
    simp only [mul_smul]
    exact H.trans hb
  let d := flow hm hn t
  let a := fun i => Real.exp (t * rate m n i)
  have ap (i) : 0 < a i := Real.exp_pos _
  have cross (i j : Fin m ⊕ Fin n) (h : i ≠ j) (ne : rate m n i ≠ rate m n j)
      (b : ℝ) : P (SpecialLinearGroup.transvection h b) := by
    have neq : a i ≠ a j := fun e => ne (mul_left_cancel₀ ht (Real.exp_injective e))
    rcases lt_or_gt_of_ne neq with l | l
    · exact contract hs d hd _ (cont h) (SpecialLinearGroup.transvection_coeff_zero h)
        (a i / a j) (by rw [abs_of_pos (div_pos (ap i) (ap j)), div_lt_one (ap j)]; exact l)
        (scale h d a rfl _ (div_mul_cancel₀ _ (ap j).ne').symm) b
    · have hd' : (fun x : LatticeSpace m n => d⁻¹ • x) ⁻¹' s = s := by
        ext x
        have H := Set.ext_iff.mp hd (d⁻¹ • x)
        change d • (d⁻¹ • x) ∈ s ↔ d⁻¹ • x ∈ s at H
        rw [smul_inv_smul] at H
        exact H.symm
      refine contract hs d⁻¹ hd' _ (cont h) (SpecialLinearGroup.transvection_coeff_zero h)
        (a j / a i) (by rw [abs_of_pos (div_pos (ap j) (ap i)), div_lt_one (ap i)]; exact l) ?_ b
      intro c
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, scale h d a rfl (a i / a j)
        (div_mul_cancel₀ _ (ap j).ne').symm, mul_assoc, mul_inv_cancel, mul_one]
      congr 1
      have hi' := (ap i).ne'
      have hj' := (ap j).ne'
      field_simp
  have lr (i : Fin m) (j : Fin n) : rate m n (.inl i) ≠ rate m n (.inr j) := by
    change (m : ℝ)⁻¹ ≠ -(n : ℝ)⁻¹
    exact ne_of_gt (lt_trans (neg_neg_of_pos (by positivity)) (by positivity))
  have tr (i j : Fin m ⊕ Fin n) (h : i ≠ j) (b : ℝ) :
      P (SpecialLinearGroup.transvection h b) := by
    have via (k : Fin m ⊕ Fin n) (p : i ≠ k) (r : k ≠ j)
        (u : rate m n i ≠ rate m n k) (v : rate m n k ≠ rate m n j) :
        P (SpecialLinearGroup.transvection h b) := by
      rw [bridge h p r]
      exact pm _ _ (pm _ _ (pm _ _ (cross _ _ p u _) (cross _ _ r v _))
        (cross _ _ p u _)) (cross _ _ r v _)
    cases i <;> cases j
    · exact via (.inr 0) (by simp) (by simp) (lr _ _) (lr _ _).symm
    · exact cross _ _ h (lr _ _) b
    · exact cross _ _ h (lr _ _).symm b
    · exact via (.inl 0) (by simp) (by simp) (lr _ _).symm (lr _ _)
  intro g
  refine SpecialLinearGroup.diagonal_transvection_induction' P g ?_ tr pm
  intro i j h c hc
  rw [diagprod h c hc]
  exact pm _ _ (tr _ _ h _) (pm _ _ (tr _ _ h.symm _) (pm _ _ (tr _ _ h _) (tr _ _ h.symm _)))
