import OMAStatements.S_mo_254537

open scoped TensorProduct
open Module Matrix

namespace OMA.TripleDimensions

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev V3 := Fin 3 → ℂ

noncomputable def matAct {G : Type*} [Group G] (P Q : G →* M3) (g : G) : M3 →ₗ[ℂ] M3 :=
  (LinearMap.mul ℂ M3).flip (Q g⁻¹) ∘ₗ (LinearMap.mul ℂ M3) (P g)

@[simp] theorem matAct_apply {G : Type*} [Group G] (P Q : G →* M3) (g : G) (X : M3) :
    matAct P Q g X = P g * X * Q g⁻¹ := rfl

abbrev matSimple {G : Type*} (P : G → M3) : Prop :=
  ∀ T : Submodule ℂ V3, (∀ g x, x ∈ T → (P g).mulVecLin x ∈ T) → T = ⊥ ∨ T = ⊤

theorem rankSup {ι : Type*} [Fintype ι] (p : ι → Submodule ℂ V3) :
    finrank ℂ ((⨆ i, p i) : Submodule ℂ V3) ≤ ∑ i, finrank ℂ (p i) := by
  classical
  have hf (s : Finset ι) : finrank ℂ (s.sup p : Submodule ℂ V3) ≤ ∑ i ∈ s, finrank ℂ (p i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
  have he : Finset.univ.sup p = ⨆ i, p i :=
    le_antisymm (Finset.sup_le fun i _ => le_iSup p i)
      (iSup_le fun i => Finset.le_sup (Finset.mem_univ i))
  rw [← he]
  exact hf _

theorem rankOrbit {G : Type*} [Group G] (P Q : G →* M3) (simpP : matSimple P)
    (U : Submodule ℂ M3) (hu : ∀ g X, X ∈ U → matAct P Q g X ∈ U)
    (X : M3) (hX : X ∈ U) (hz : X ≠ 0) (hr : X.rank ≤ 1) : 3 ≤ finrank ℂ U := by
  classical
  let S : Set M3 := Set.range (fun g : G => matAct P Q g X)
  let T : Submodule ℂ M3 := Submodule.span ℂ S
  have hST : S ⊆ T := Submodule.subset_span
  have hTU : T ≤ U := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hu g X hX)
  let S' : Set T := Subtype.val ⁻¹' S
  have hs' : ⊤ ≤ Submodule.span ℂ S' := by
    have heq : Submodule.map T.subtype (Submodule.span ℂ S') = T := by
      rw [Submodule.map_span]
      congr 1
      ext a
      exact ⟨by rintro ⟨b,hb,rfl⟩; exact hb, fun ha => ⟨⟨a,hST ha⟩,ha,rfl⟩⟩
    rw [← Submodule.map_le_map_iff_of_injective T.subtype_injective, Submodule.map_top,
      Submodule.range_subtype, heq]
  let b := Basis.ofSpan hs'
  have hb i : (b i).val ∈ S := Basis.ofSpan_subset hs' (Set.mem_range_self i)
  let L : Submodule ℂ V3 := ⨆ A : T, (A.val : M3).mulVecLin.range
  have hL g x (hx : x ∈ L) : (P g).mulVecLin x ∈ L := by
    have ht g A (hA : A ∈ T) : matAct P Q g A ∈ T := by
      apply Submodule.span_induction (p := fun A _ => matAct P Q g A ∈ T) ?_ (by simp) ?_ ?_ hA
      · rintro A ⟨k,rfl⟩
        apply hST
        exact ⟨g*k, by simp [mul_assoc]⟩
      · intro a b _ _ ha hb
        rw [map_add]
        exact T.add_mem ha hb
      · intro c a _ ha
        rw [map_smul]
        exact T.smul_mem c ha
    have hl : L ≤ L.comap (P g).mulVecLin := by
      refine iSup_le fun A => ?_
      rintro _ ⟨y,rfl⟩
      let B : T := ⟨matAct P Q g A, ht g A A.property⟩
      apply (le_iSup (fun A : T => (A.val : M3).mulVecLin.range) B)
      refine ⟨(Q g).mulVecLin y, ?_⟩
      change (P g * A.val * Q g⁻¹) *ᵥ ((Q g) *ᵥ y) = (P g) *ᵥ (A.val *ᵥ y)
      simp [Matrix.mulVec_mulVec, mul_assoc, ← map_mul]
    exact hl hx
  have hLtop : L = ⊤ := by
    rcases simpP L hL with hh | hh
    · have hxT : X ∈ T := hST ⟨1, by simp⟩
      have he : X.mulVecLin.range ≤ L := le_iSup (fun A : T => (A.val : M3).mulVecLin.range) ⟨X,hxT⟩
      rw [hh, le_bot_iff, LinearMap.range_eq_bot] at he
      apply (hz ?_).elim
      apply Matrix.toLin'.injective
      change X.mulVecLin = (0 : M3).mulVecLin
      exact he.trans (by ext v i; simp)
    · exact hh
  have hbound : finrank ℂ L ≤ finrank ℂ T := by
    let L' : Submodule ℂ V3 := ⨆ i, ((b i).val : M3).mulVecLin.range
    have hle : L ≤ L' := by
      refine iSup_le fun A => ?_
      rintro _ ⟨y,rfl⟩
      have ha := congrArg (fun C : T => (C.val : M3).mulVecLin y) (b.sum_repr A)
      change (∑ i, b.repr A i • b i).val.mulVecLin y = A.val.mulVecLin y at ha
      rw [← ha]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply]
      exact L'.sum_mem fun i hi => L'.smul_mem _
        (le_iSup (fun i => ((b i).val : M3).mulVecLin.range) i ⟨y,rfl⟩)
    have hbb i : finrank ℂ (((b i).val : M3).mulVecLin.range) ≤ 1 := by
      obtain ⟨g,hg⟩ := hb i
      change matAct P Q g X = (b i).val at hg
      change ((b i).val : M3).rank ≤ 1
      rw [← hg, matAct_apply]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
    apply (Submodule.finrank_mono hle).trans
    apply (rankSup _).trans
    have he := Finset.sum_le_sum (fun i _ => hbb i) (s := Finset.univ)
    simpa [Module.finrank_eq_card_basis b] using he
  rw [hLtop, finrank_top] at hbound
  exact (by simpa [V3] using hbound : 3 ≤ finrank ℂ T) |>.trans (Submodule.finrank_mono hTU)

set_option maxHeartbeats 1000000 in
theorem rankAdjZero (X : M3) (h : X.adjugate = 0) : X.rank ≤ 1 := by
  classical
  by_cases hz : X = 0
  · simp [hz]
  have hm (i j k l : Fin 3) : X i j * X k l = X i l * X k j := by
    rw [Matrix.adjugate_fin_three] at h
    have h' (i j : Fin 3) := congrArg (fun A : M3 => A i j) h
    have h00 := h' 0 0
    have h01 := h' 0 1
    have h02 := h' 0 2
    have h10 := h' 1 0
    have h11 := h' 1 1
    have h12 := h' 1 2
    have h20 := h' 2 0
    have h21 := h' 2 1
    have h22 := h' 2 2
    simp [neg_add_eq_sub, sub_eq_zero] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
        show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
        show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, mul_comm] at * <;>
      first | rfl | assumption | (symm; assumption)
  have hex : ∃ i j, X i j ≠ 0 := by
    by_contra! he
    exact hz (Matrix.ext he)
  obtain ⟨i,j,hij⟩ := hex
  have hh : X = vecMulVec (fun k => X k j) (fun l => X i l / X i j) := by
    ext k l
    simp only [vecMulVec_apply, ← mul_div_assoc, eq_div_iff hij]
    simpa [mul_comm] using hm k l i j
  rw [hh]
  exact Matrix.rank_vecMulVec_le _ _

theorem singularInPencil (W : Submodule ℂ M3) (hw : finrank ℂ W = 2) :
    ∃ X ∈ W, X ≠ 0 ∧ X.det = 0 := by
  classical
  let b' := (finBasis ℂ W).reindex (finCongr hw)
  let X : M3 := b' 0
  let Y : M3 := b' 1
  have hX : X ∈ W := (b' 0).property
  have hY : Y ∈ W := (b' 1).property
  by_cases hx : X.det = 0
  · exact ⟨X, hX, fun h => b'.ne_zero 0 (Subtype.ext h), hx⟩
  let f := (X⁻¹ * Y).mulVecLin
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have hEq : (Y - z • X) *ᵥ v = 0 := by
    have he : (X⁻¹ * Y) *ᵥ v = z • v := hv.apply_eq_smul
    have hm := congrArg (fun w => X *ᵥ w) he
    change X *ᵥ ((X⁻¹ * Y) *ᵥ v) = X *ᵥ (z • v) at hm
    rw [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),
      one_mul, mulVec_smul] at hm
    rw [sub_mulVec, smul_mulVec, hm, sub_self]
  refine ⟨Y - z • X, W.sub_mem hY (W.smul_mem z hX), ?_, ?_⟩
  · intro h
    have h' : b' 1 = z • b' 0 := Subtype.ext (sub_eq_zero.mp h)
    have hh := congrArg (fun w => b'.repr w 1) h'
    simp at hh
  · have hn : ∃ i, v i ≠ 0 := by
      by_contra! he
      exact hv.2 (funext he)
    obtain ⟨i,hi⟩ := hn
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hEq
      (mem_nonZeroDivisors_iff_ne_zero.mpr hi)

theorem adjLinComb (a b : ℂ) (X Y : M3) :
    (a • X + b • Y).adjugate = (a*a) • X.adjugate + (b*b) • Y.adjugate +
      (a*b) • ((X+Y).adjugate - X.adjugate - Y.adjugate) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> ring

theorem adjSpanDim (W : Submodule ℂ M3) (hw : finrank ℂ W = 2) :
    finrank ℂ (Submodule.span ℂ (Matrix.adjugate '' (W : Set M3))) ≤ 3 := by
  classical
  let b := (finBasis ℂ W).reindex (finCongr hw)
  let X : M3 := b 0
  let Y : M3 := b 1
  let t : Fin 3 → M3 := ![X.adjugate, Y.adjugate, (X+Y).adjugate]
  let Z := Submodule.span ℂ (Set.range t)
  have hx : X.adjugate ∈ Z := Submodule.subset_span ⟨0,rfl⟩
  have hy : Y.adjugate ∈ Z := Submodule.subset_span ⟨1,rfl⟩
  have hxy : (X+Y).adjugate ∈ Z := Submodule.subset_span ⟨2,rfl⟩
  have hle : Submodule.span ℂ (Matrix.adjugate '' (W : Set M3)) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,hA,rfl⟩
    let a : W := ⟨A,hA⟩
    have ee := b.sum_repr a
    rw [Fin.sum_univ_two] at ee
    have he' : b.repr a 0 • X + b.repr a 1 • Y = A := congrArg Subtype.val ee
    rw [← he', adjLinComb]
    exact Z.add_mem (Z.add_mem (Z.smul_mem _ hx) (Z.smul_mem _ hy))
      (Z.smul_mem _ (Z.sub_mem (Z.sub_mem hxy hx) hy))
  exact (Submodule.finrank_mono hle).trans
    (by simpa [Z, Set.finrank] using (finrank_range_le_card (R := ℂ) t))

noncomputable def traceP : M3 →ₗ[ℂ] Dual ℂ M3 :=
  (Matrix.traceLinearMap (Fin 3) ℂ ℂ).compRight ℂ ∘ₗ LinearMap.mul ℂ M3

@[simp] theorem traceP_apply (X Y : M3) : traceP X Y = (X * Y).trace := rfl

theorem traceInjective : Function.Injective traceP := by
  intro X Y h
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Z
  exact LinearMap.congr_fun h Z

noncomputable def traceE : M3 ≃ₗ[ℂ] Dual ℂ M3 := by
  refine LinearEquiv.ofBijective traceP ⟨traceInjective, LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [← (LinearEquiv.ofInjective traceP traceInjective).finrank_eq, Subspace.dual_finrank_eq]

theorem dimMat : finrank ℂ M3 = 9 := by simp [M3, Module.finrank_matrix]

theorem annDim (U : Submodule ℂ M3) (hU : finrank ℂ U = 7) :
    finrank ℂ (U.dualAnnihilator.comap traceE.toLinearMap) = 2 := by
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have he := (traceE.submoduleMap (U.dualAnnihilator.comap traceE.toLinearMap)).finrank_eq
  rw [Submodule.map_comap_eq_of_surjective traceE.surjective] at he
  rw [dimMat, hU] at hd
  omega

theorem traceCompat {G : Type*} [Group G] (P Q : G →* M3) (g : G) (X Y : M3) :
    traceP (matAct Q P g X) Y = traceP X (matAct P Q g⁻¹ Y) := by
  simp only [traceP_apply, matAct_apply, inv_inv]
  calc
    _ = (Q g * (X * (P g⁻¹ * Y))).trace := by rw [mul_assoc, mul_assoc]
    _ = (X * (P g⁻¹ * Y) * Q g).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_assoc, mul_assoc]

theorem annStable {G : Type*} [Group G] (P Q : G →* M3) (U : Submodule ℂ M3)
    (hU : ∀ g X, X ∈ U → matAct P Q g X ∈ U) :
    ∀ g X, X ∈ U.dualAnnihilator.comap traceE.toLinearMap →
      matAct Q P g X ∈ U.dualAnnihilator.comap traceE.toLinearMap := by
  intro g X hX
  change traceP X ∈ U.dualAnnihilator at hX
  change traceP (matAct Q P g X) ∈ U.dualAnnihilator
  rw [Submodule.mem_dualAnnihilator] at hX ⊢
  intro Y hY
  rw [traceCompat]
  exact hX _ (hU _ _ hY)

theorem detGroup {G : Type*} [Group G] (R : G →* M3) (g : G) : (R g).det ≠ 0 := by
  have hh : R g * R g⁻¹ = 1 := by simp [← map_mul]
  have he := congrArg Matrix.det hh
  rw [Matrix.det_mul, Matrix.det_one] at he
  exact left_ne_zero_of_mul_eq_one he

theorem adjAct {G : Type*} [Group G] (P Q : G →* M3) (g : G) (X : M3) :
    (matAct Q P g X).adjugate = ((P g⁻¹).det * (Q g).det) • matAct P Q g X.adjugate := by
  have hadj (R : G →* M3) (g : G) : (R g).adjugate = (R g).det • R g⁻¹ := by
    have h := congrArg (· * R g⁻¹) (Matrix.adjugate_mul (R g))
    simpa [mul_assoc, ← map_mul, Matrix.smul_mul] using h
  simp only [matAct_apply, Matrix.adjugate_mul_distrib, hadj, inv_inv, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_assoc]
  rw [mul_comm (Q g).det]

theorem adjSpanStable {G : Type*} [Group G] (P Q : G →* M3) (W : Submodule ℂ M3)
    (hW : ∀ g X, X ∈ W → matAct Q P g X ∈ W) :
    ∀ g X, X ∈ Submodule.span ℂ (Matrix.adjugate '' (W : Set M3)) →
      matAct P Q g X ∈ Submodule.span ℂ (Matrix.adjugate '' (W : Set M3)) := by
  intro g X hX
  let Z := Submodule.span ℂ (Matrix.adjugate '' (W : Set M3))
  apply Submodule.span_induction (p := fun X _ => matAct P Q g X ∈ Z) ?_ (by simp [Z]) ?_ ?_ hX
  · rintro _ ⟨A,hA,rfl⟩
    have hh : (matAct Q P g A).adjugate ∈ Z := Submodule.subset_span ⟨_, hW g A hA,rfl⟩
    rw [adjAct] at hh
    exact (Z.smul_mem_iff (mul_ne_zero (detGroup P _) (detGroup Q _))).mp hh
  · intro A B _ _ hA hB
    rw [map_add]
    exact Z.add_mem hA hB
  · intro c A _ hA
    rw [map_smul]
    exact Z.smul_mem c hA

theorem noSimpleSeven {G : Type*} [Group G] (P Q : G →* M3)
    (hP : matSimple P) (hQ : matSimple Q) (U : Submodule ℂ M3) (hdU : finrank ℂ U = 7)
    (hU : ∀ g X, X ∈ U → matAct P Q g X ∈ U)
    (hs : ∀ T : Submodule ℂ M3, T ≤ U →
      (∀ g X, X ∈ T → matAct P Q g X ∈ T) → T = ⊥ ∨ T = U) : False := by
  classical
  let W := U.dualAnnihilator.comap traceE.toLinearMap
  have hdW : finrank ℂ W = 2 := annDim U hdU
  have hW : ∀ g X, X ∈ W → matAct Q P g X ∈ W := annStable P Q U hU
  obtain ⟨X,hX,hx0,hdet⟩ := singularInPencil W hdW
  have hxr : 2 ≤ X.rank := by
    by_contra! h
    have hh := rankOrbit Q P hQ W hW X hX hx0 (by omega)
    omega
  have hAdj0 : X.adjugate ≠ 0 := fun hh => by
    have := rankAdjZero X hh
    omega
  have hAdjR : X.adjugate.rank ≤ 1 := by
    have hh : X * X.adjugate = 0 := by simp [Matrix.mul_adjugate, hdet]
    have hr : X.rank + X.adjugate.rank ≤ 3 := by
      simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero hh
    omega
  let Z := Submodule.span ℂ (Matrix.adjugate '' (W : Set M3))
  have hdZ : finrank ℂ Z ≤ 3 := adjSpanDim W hdW
  have hZ : ∀ g Y, Y ∈ Z → matAct P Q g Y ∈ Z := adjSpanStable P Q W hW
  have hdZ' : 3 ≤ finrank ℂ Z := rankOrbit P Q hP Z hZ _
    (Submodule.subset_span ⟨X,hX,rfl⟩) hAdj0 hAdjR
  rcases hs (U ⊓ Z) inf_le_left (fun g Y hY => ⟨hU g Y hY.1, hZ g Y hY.2⟩) with hh | hh
  · have he := Submodule.finrank_sup_add_finrank_inf_eq U Z
    have hle := Submodule.finrank_le (U ⊔ Z)
    rw [dimMat] at hle
    rw [hh, finrank_bot, add_zero, hdU] at he
    have hsum : 7 + finrank ℂ Z ≤ 9 := he ▸ hle
    omega
  · have hle : U ≤ Z := hh ▸ inf_le_right
    have he := Submodule.finrank_mono hle
    have hseven : 7 ≤ finrank ℂ Z := hdU ▸ he
    exact (by decide : ¬ (7 ≤ 3)) (hseven.trans hdZ)

section Rep
variable {G : Type*} [Group G] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem simpleSub (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) (U : Submodule ℂ V)
    (hu : ∀ g x, x ∈ U → ρ g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have : IsSimpleOrder (Subrepresentation ρ) := h
  let U' : Subrepresentation ρ := ⟨U, hu⟩
  exact (eq_bot_or_eq_top U').imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

theorem dualSimpleSub [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (h : ρ.IsIrreducible)
    (U : Submodule ℂ (Dual ℂ V)) (hu : ∀ g x, x ∈ U → ρ.dual g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hh := simpleSub ρ h U.dualCoannihilator (by
    intro g x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro f hf
    have he := hx (ρ.dual g⁻¹ f) (hu _ _ hf)
    change f (ρ (g⁻¹)⁻¹ x) = 0 at he
    simpa using he)
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  rcases hh with hh | hh
  · right
    apply Submodule.eq_top_of_finrank_eq
    rw [hh, finrank_bot, add_zero] at hd
    simpa only [Subspace.dual_finrank_eq] using hd
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [hh, finrank_top] at hd
    omega

noncomputable def toHomEquiv [FiniteDimensional ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) : (ρ.tprod σ).Equiv (σ.dual.linHom ρ) := by
  let d : σ.Equiv σ.dual.dual := Representation.Equiv.mk (Module.evalEquiv ℂ W) (by
    intro g
    ext x y
    change y (σ g x) = y (σ (g⁻¹)⁻¹ x)
    simp)
  let d' : (σ.tprod ρ).Equiv (σ.dual.dual.tprod ρ) := Representation.Equiv.mk
    (TensorProduct.congr d.toLinearEquiv (LinearEquiv.refl ℂ V)) (by
      intro g
      apply TensorProduct.ext
      ext x y
      change (TensorProduct.congr d.toLinearEquiv (LinearEquiv.refl ℂ V))
          ((σ.tprod ρ) g (x ⊗ₜ[ℂ] y)) = (σ.dual.dual.tprod ρ) g
            ((TensorProduct.congr d.toLinearEquiv (LinearEquiv.refl ℂ V)) (x ⊗ₜ[ℂ] y))
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply]
      exact congrArg (· ⊗ₜ[ℂ] ρ g y)
        (Representation.IntertwiningMap.isIntertwining _ _ d.toIntertwiningMap g x))
  exact (Representation.TensorProduct.comm ρ σ).trans
    (d'.trans (Representation.Equiv.dualTensorHom σ.dual ρ))

theorem embedOfTensor [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (v : V ⊗[ℂ] W) (hv : v ∈ (ρ.tprod σ).invariants) (hv0 : v ≠ 0) :
    ∃ f : σ.dual.IntertwiningMap ρ, f ≠ 0 := by
  let τ := toHomEquiv ρ σ
  have hf : τ v ∈ (σ.dual.linHom ρ).invariants := by
    intro g
    change (σ.dual.linHom ρ) g (τ.toIntertwiningMap v) = τ.toIntertwiningMap v
    rw [← Representation.IntertwiningMap.isIntertwining _ _ τ.toIntertwiningMap g v, hv g]
  let e := Representation.invariantsEquivIntertwiningMap σ.dual ρ
  refine ⟨e ⟨τ v, hf⟩, ?_⟩
  intro h
  apply hv0
  apply τ.toLinearEquiv.injective
  have hh := e.injective (h.trans e.map_zero.symm)
  simpa using congrArg Subtype.val hh

noncomputable def matrices (b : Basis (Fin 3) ℂ V) (ρ : Representation ℂ G V) : G →* M3 :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ

theorem simpleMatrices (b : Basis (Fin 3) ℂ V) (ρ : Representation ℂ G V)
    (h : ∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    matSimple (matrices b ρ) := by
  intro T hT
  let e := b.equivFun
  have he (g : G) (x : V) : e (ρ g x) = (matrices b ρ g).mulVecLin (e x) :=
    (LinearMap.toMatrix_mulVec_repr b b (ρ g) x).symm
  have hh := h (T.comap e.toLinearMap) (by
    intro g x hx
    change e (ρ g x) ∈ T
    rw [he]
    exact hT g _ hx)
  have heq := Submodule.map_comap_eq_of_surjective e.surjective T
  rw [← heq]
  rcases hh with hh | hh
  · simp [hh]
  · simp [hh, LinearMap.range_eq_top.mpr e.surjective]

theorem imageSimple {ρ : Representation ℂ G V} (hρ : ∀ U : Submodule ℂ V,
    (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) (P Q : G →* M3)
    (f : V →ₗ[ℂ] M3) (hf : ∀ g x, f (ρ g x) = matAct P Q g (f x)) (hf0 : f ≠ 0) :
    Function.Injective f ∧ (∀ g X, X ∈ f.range → matAct P Q g X ∈ f.range) ∧
    ∀ T : Submodule ℂ M3, T ≤ f.range → (∀ g X, X ∈ T → matAct P Q g X ∈ T) →
      T = ⊥ ∨ T = f.range := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rcases hρ f.ker (fun g x hx => by
      change f x = 0 at hx
      change f (ρ g x) = 0
      rw [hf, hx, map_zero]) with hh | hh
    · exact hh
    · exact (hf0 (LinearMap.ker_eq_top.mp hh)).elim
  · rintro g _ ⟨x,rfl⟩
    exact ⟨ρ g x, hf g x⟩
  · intro T hT hstable
    have hh := hρ (T.comap f) (by
      intro g x hx
      change f (ρ g x) ∈ T
      rw [hf]
      exact hstable _ _ hx)
    have hm : (T.comap f).map f = T := by
      rw [Submodule.map_comap_eq, inf_eq_right.mpr hT]
    rw [← hm]
    rcases hh with hh | hh
    · simp [hh]
    · simp [hh]
end Rep

set_option maxHeartbeats 2000000 in
theorem noTriple {G : Type*} [Group G] (A B : Representation ℂ G V3)
    (C : Representation ℂ G (Fin 7 → ℂ)) (hA : A.IsIrreducible) (hB : B.IsIrreducible)
    (hC : C.IsIrreducible) (v : (V3 ⊗[ℂ] V3) ⊗[ℂ] (Fin 7 → ℂ))
    (hv0 : v ≠ 0) (hv : ∀ g, ((A.tprod B).tprod C) g v = v) : False := by
  classical
  obtain ⟨f,hf0⟩ := embedOfTensor (A.tprod B) C v hv hv0
  let bA := (finBasis ℂ V3).reindex (finCongr (by simp [V3] : finrank ℂ V3 = 3))
  let bB := (finBasis ℂ (Dual ℂ V3)).reindex
    (finCongr (by rw [Subspace.dual_finrank_eq]; simp [V3] : finrank ℂ (Dual ℂ V3) = 3))
  let P := matrices bA A
  let Q := matrices bB B.dual
  let E := toHomEquiv A B
  let m := LinearMap.toMatrix bB bA
  let F := m.toLinearMap ∘ₗ E.toLinearEquiv.toLinearMap ∘ₗ f.toLinearMap
  have hF0 : F ≠ 0 := by
    intro h0
    apply hf0
    ext x
    have he := LinearMap.congr_fun h0 x
    change m (E (f x)) = 0 at he
    apply E.toLinearEquiv.injective
    apply m.injective
    change m (E (f x)) = m (E 0)
    simpa using he
  have hF g x : F (C.dual g x) = matAct P Q g (F x) := by
    change m (E (f (C.dual g x))) = matAct P Q g (m (E (f x)))
    rw [Representation.IntertwiningMap.isIntertwining _ _ f g x]
    have hE := Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g (f x)
    change E ((A.tprod B) g (f x)) = (B.dual.linHom A) g (E (f x)) at hE
    rw [hE, matAct_apply]
    change (LinearMap.toMatrix bB bA) ((B.dual.linHom A) g (E (f x))) = _
    rw [Representation.linHom_apply, LinearMap.toMatrix_comp bB bA bA,
      LinearMap.toMatrix_comp bB bB bA]
    exact (mul_assoc _ _ _).symm
  obtain ⟨hi,hU,hs⟩ := imageSimple (dualSimpleSub C hC) P Q F hF hF0
  have hd : finrank ℂ F.range = 7 := by
    rw [← (LinearEquiv.ofInjective F hi).finrank_eq, Subspace.dual_finrank_eq]
    simp
  exact noSimpleSeven P Q (simpleMatrices bA A (simpleSub A hA))
    (simpleMatrices bB B.dual (dualSimpleSub B hB)) F.range hd hU hs

end OMA.TripleDimensions

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254537.main) := by
  classical
  intro h
  have hc : OMA.S_mo_254537.dimensionCriterion 3 3 7 := by
    unfold OMA.S_mo_254537.dimensionCriterion
    decide
  rcases h 3 3 7 (by decide) (by decide) (by decide) hc with ⟨H, _, hA, hB, hC, v, hv0, hv⟩
  exact OMA.TripleDimensions.noTriple _ _ _ hA hB hC v hv0 hv