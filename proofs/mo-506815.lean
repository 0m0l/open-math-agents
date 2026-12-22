import OMAStatements.S_mo_506815

open OMA.S_mo_506815
open scoped Matrix Matrix.Norms.Elementwise

noncomputable def W46_e (n : ℕ) (c : ℂ) : Rotated n c → Mat n :=
  Quotient.lift (fun p : Level n c => Matrix.vecMulVec p.val.1 p.val.2) (by
    intro p q h
    obtain ⟨s, hs, hz, hw⟩ := h
    ext i j
    simp only [Matrix.vecMulVec_apply]
    rw [hz i, hw j]; ring)

lemma W46_e_mk (n : ℕ) (c : ℂ) (p : Level n c) :
    W46_e n c (project p) = Matrix.vecMulVec p.val.1 p.val.2 := rfl

lemma W46_coord (n : ℕ) (B : Mat n) (i j : Fin (n+1)) : AnalyticAt ℂ (fun B : Mat n => B i j) B :=
  ((ContinuousLinearMap.proj (R := ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => Fin (n+1) → ℂ) i)).analyticAt B

lemma W46_sec (n : ℕ) (c : ℂ) (A : Mat n) (hA : A ∈ affineLocus n c) (i0 j0 : Fin (n+1))
    (h0 : A i0 j0 ≠ 0) :
    (fun i => A i j0) ⬝ᵥ (fun j => A i0 j / A i0 j0) = c ∧
      Matrix.vecMulVec (fun i => A i j0) (fun j => A i0 j / A i0 j0) = A := by
  obtain ⟨htr, hmin⟩ := hA
  constructor
  · rw [← htr, Matrix.trace, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hmin i i0 j0 i
    simp only [Matrix.diag_apply]
    field_simp
    linear_combination this
  · ext i j
    simp only [Matrix.vecMulVec_apply]
    have := hmin i i0 j0 j
    field_simp
    linear_combination this

lemma W46_ne (n : ℕ) (c : ℂ) (hc : c ≠ 0) (A : Mat n) (hA : A ∈ affineLocus n c) :
    ∃ i0 j0, A i0 j0 ≠ 0 := by
  by_contra h
  push_neg at h
  apply hc
  rw [← hA.1, Matrix.trace]
  simp [h]

lemma W46_range (n : ℕ) (c : ℂ) (hc : c ≠ 0) : Set.range (W46_e n c) = affineLocus n c := by
  ext A
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h p =>
      refine ⟨?_, ?_⟩
      · rw [show Quotient.mk _ p = project p from rfl, W46_e_mk]
        calc (Matrix.vecMulVec p.val.1 p.val.2).trace = p.val.1 ⬝ᵥ p.val.2 := by
              simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
          _ = c := p.property
      · intro i j k l
        rw [show Quotient.mk _ p = project p from rfl, W46_e_mk]
        simp only [Matrix.vecMulVec_apply]
        ring
  · intro hA
    obtain ⟨i0, j0, h0⟩ := W46_ne n c hc A hA
    obtain ⟨hdot, hvec⟩ := W46_sec n c A hA i0 j0 h0
    exact ⟨project ⟨((fun i => A i j0), (fun j => A i0 j / A i0 j0)), hdot⟩, hvec⟩

lemma W46_inj (n : ℕ) (c : ℂ) (hc : c ≠ 0) : Function.Injective (W46_e n c) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  apply Quotient.sound
  have h : Matrix.vecMulVec p.val.1 p.val.2 = Matrix.vecMulVec q.val.1 q.val.2 := hxy
  have hp := p.property
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, p.val.1 k * p.val.2 k ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [← dotProduct]; rw [hp]; exact hc
  have hp1 : p.val.1 k ≠ 0 := left_ne_zero_of_mul hk
  have hp2 : p.val.2 k ≠ 0 := right_ne_zero_of_mul hk
  have hkk := congrFun (congrFun h k) k
  simp only [Matrix.vecMulVec_apply] at hkk
  have hq2 : q.val.2 k ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hkk; exact hk hkk
  refine ⟨p.val.2 k / q.val.2 k, div_ne_zero hp2 hq2, ?_, ?_⟩
  · intro i
    have := congrFun (congrFun h i) k
    simp only [Matrix.vecMulVec_apply] at this
    field_simp
    linear_combination -this
  · intro j
    have := congrFun (congrFun h k) j
    simp only [Matrix.vecMulVec_apply] at this
    field_simp
    apply mul_left_cancel₀ hp1
    linear_combination (q.val.2 k) * this - (q.val.2 j) * hkk

lemma W46_cont (n : ℕ) (c : ℂ) : Continuous (W46_e n c) := by
  apply Continuous.quotient_lift
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.vecMulVec_apply]
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  have hrange := W46_range n c hc
  have hinj := W46_inj n c hc
  have hcont := W46_cont n c
  let G : Fin (n+1) → Fin (n+1) → Mat n → Pairs n :=
    fun i0 j0 B => (fun i => B i j0, fun j => B i0 j / B i0 j0)
  have hGan : ∀ i0 j0 (B : Mat n), B i0 j0 ≠ 0 → AnalyticAt ℂ (G i0 j0) B := by
    intro i0 j0 B hB
    refine AnalyticAt.prod (AnalyticAt.pi fun i => W46_coord n B i j0)
      (AnalyticAt.pi fun j => (W46_coord n B i0 j).div (W46_coord n B i0 j0) hB)
  have hGc : ∀ i0 j0 (B : Mat n), B i0 j0 ≠ 0 → ContinuousAt (G i0 j0) B :=
    fun i0 j0 B hB => (hGan i0 j0 B hB).continuousAt
  have hind : Topology.IsInducing (W46_e n c) := by
    rw [Topology.isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · exact (hcont.tendsto x).le_comap
    · intro N hN
      induction x using Quotient.inductionOn with
      | h p =>
      have hA : W46_e n c (Quotient.mk _ p) ∈ affineLocus n c := hrange ▸ ⟨_, rfl⟩
      obtain ⟨i0, j0, h0⟩ := W46_ne n c hc _ hA
      set A := W46_e n c (Quotient.mk _ p) with hAdef
      obtain ⟨hdot, hvec⟩ := W46_sec n c A hA i0 j0 h0
      have hpA : (Quotient.mk _ ⟨G i0 j0 A, hdot⟩ : Rotated n c) = Quotient.mk _ p := by
        apply hinj
        rw [← hAdef]
        exact hvec
      have hN' : (fun q : Level n c => (Quotient.mk _ q : Rotated n c)) ⁻¹' N ∈
          nhds (⟨G i0 j0 A, hdot⟩ : Level n c) := by
        apply (continuous_quotient_mk'.tendsto _)
        show N ∈ nhds (Quotient.mk (scalarOrbits n c) ⟨G i0 j0 A, hdot⟩)
        rw [hpA]; exact hN
      rw [show nhds (⟨G i0 j0 A, hdot⟩ : Level n c) =
        Filter.comap Subtype.val (nhds (G i0 j0 A)) from nhds_induced _ _, Filter.mem_comap] at hN'
      obtain ⟨W, hW, hWN⟩ := hN'
      have hV : {B : Mat n | B i0 j0 ≠ 0} ∩ G i0 j0 ⁻¹' W ∈ nhds A := by
        apply Filter.inter_mem
        · exact (isOpen_ne_fun (continuous_id.matrix_elem i0 j0) continuous_const).mem_nhds h0
        · exact hGc i0 j0 A h0 hW
      refine ⟨_, hV, ?_⟩
      intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      have hyA : W46_e n c y ∈ affineLocus n c := hrange ▸ ⟨y, rfl⟩
      obtain ⟨hdot', hvec'⟩ := W46_sec n c _ hyA i0 j0 hy1
      have hmem := hWN (show (⟨G i0 j0 (W46_e n c y), hdot'⟩ : Level n c).val ∈ W from hy2)
      have hyy : (Quotient.mk _ ⟨G i0 j0 (W46_e n c y), hdot'⟩ : Rotated n c) = y := by
        apply hinj
        exact hvec'
      simp only [Set.mem_preimage] at hmem
      rw [hyy] at hmem
      exact hmem
  have hclosed : IsClosed (affineLocus n c) := by
    have h1 : IsClosed {A : Mat n | A.trace = c} :=
      isClosed_eq (by unfold Matrix.trace Matrix.diag; fun_prop) continuous_const
    have h2 : IsClosed {A : Mat n | ∀ i j k l, A i k * A j l = A i l * A j k} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun l => isClosed_eq ?_ ?_ <;> fun_prop
    exact h1.inter h2
  refine ⟨W46_e n c, ⟨⟨hind, hinj⟩, hrange ▸ hclosed⟩, hrange, ?_, ?_, ?_⟩
  · intro g p
    rw [W46_e_mk, W46_e_mk]
    show Matrix.vecMulVec (g.val *ᵥ p.val.1) (p.val.2 ᵥ* star g.val) = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  · refine ⟨fun x => Matrix.vecMulVec x.1 x.2, ?_, fun p => rfl⟩
    intro x _
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
    simp only [Matrix.vecMulVec_apply]
    exact (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (V n) (V n))).analyticAt x).mul
      (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ (V n) (V n))).analyticAt x)
  · intro A hA
    rw [hrange] at hA
    obtain ⟨i0, j0, h0⟩ := W46_ne n c hc A hA
    refine ⟨{B | B i0 j0 ≠ 0}, isOpen_ne_fun (continuous_id.matrix_elem i0 j0) continuous_const, h0,
      G i0 j0, fun B hB => hGan i0 j0 B hB, ?_⟩
    rintro B ⟨hB0, hBr⟩
    rw [hrange] at hBr
    obtain ⟨hdot, hvec⟩ := W46_sec n c B hBr i0 j0 hB0
    exact ⟨⟨G i0 j0 B, hdot⟩, rfl, hvec⟩
