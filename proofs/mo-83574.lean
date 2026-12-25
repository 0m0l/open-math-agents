import OMAStatements.S_mo_83574
import Mathlib

open OMA.S_mo_83574

private lemma det_fin4_eq (u₁ u₂ v₁ v₂ : Fin 4 → ℂ) :
    (Matrix.of ![u₁, u₂, v₁, v₂]).det =
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 2 * v₂ 3 - v₁ 3 * v₂ 2) -
      (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * (v₁ 1 * v₂ 3 - v₁ 3 * v₂ 1) +
      (u₁ 0 * u₂ 3 - u₁ 3 * u₂ 0) * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) +
      (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * (v₁ 0 * v₂ 3 - v₁ 3 * v₂ 0) -
      (u₁ 1 * u₂ 3 - u₁ 3 * u₂ 1) * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) +
      (u₁ 2 * u₂ 3 - u₁ 3 * u₂ 2) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h1 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hval3, hs2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma exists_gl_flag {n a b : ℕ}
    (W₁ U₁ W₂ U₂ : Submodule ℂ (Fin n → ℂ))
    (h1 : W₁ ≤ U₁) (h2 : W₂ ≤ U₂)
    (hWa : Module.finrank ℂ W₁ = a) (hWa' : Module.finrank ℂ W₂ = a)
    (hUb : Module.finrank ℂ U₁ = b) (hUb' : Module.finrank ℂ U₂ = b) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      W₁.map e.toLinearMap = W₂ ∧ U₁.map e.toLinearMap = U₂ := by
  let W1_in_U1 : Submodule ℂ U₁ := W₁.comap U₁.subtype
  let W2_in_U2 : Submodule ℂ U₂ := W₂.comap U₂.subtype
  obtain ⟨C1', hC1'⟩ := Submodule.exists_isCompl W1_in_U1
  obtain ⟨C2', hC2'⟩ := Submodule.exists_isCompl W2_in_U2
  obtain ⟨D1, hD1⟩ := Submodule.exists_isCompl U₁
  obtain ⟨D2, hD2⟩ := Submodule.exists_isCompl U₂
  let f1 : W1_in_U1 →ₗ[ℂ] W₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heW1 : W1_in_U1 ≃ₗ[ℂ] W₁ := LinearEquiv.ofBijective f1
    ⟨fun x y h => Subtype.ext (Subtype.ext (congr_arg (fun z : W₁ => z.1) h)),
     fun y => ⟨⟨⟨y.1, h1 y.2⟩, y.2⟩, rfl⟩⟩
  let f2 : W2_in_U2 →ₗ[ℂ] W₂ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heW2 : W2_in_U2 ≃ₗ[ℂ] W₂ := LinearEquiv.ofBijective f2
    ⟨fun x y h => Subtype.ext (Subtype.ext (congr_arg (fun z : W₂ => z.1) h)),
     fun y => ⟨⟨⟨y.1, h2 y.2⟩, y.2⟩, rfl⟩⟩
  have hfrW1 : Module.finrank ℂ W1_in_U1 = a := heW1.finrank_eq.trans hWa
  have hfrW2 : Module.finrank ℂ W2_in_U2 = a := heW2.finrank_eq.trans hWa'
  have hfrC1 : Module.finrank ℂ C1' = Module.finrank ℂ C2' := by
    have s1 := Submodule.finrank_add_eq_of_isCompl hC1'
    have s2 := Submodule.finrank_add_eq_of_isCompl hC2'
    omega
  have hfrD : Module.finrank ℂ D1 = Module.finrank ℂ D2 := by
    have s1 := Submodule.finrank_add_eq_of_isCompl hD1
    have s2 := Submodule.finrank_add_eq_of_isCompl hD2
    omega
  haveI : Module.Free ℂ W1_in_U1 := Module.Free.of_divisionRing ℂ W1_in_U1
  haveI : Module.Free ℂ W2_in_U2 := Module.Free.of_divisionRing ℂ W2_in_U2
  haveI : Module.Free ℂ C1' := Module.Free.of_divisionRing ℂ C1'
  haveI : Module.Free ℂ C2' := Module.Free.of_divisionRing ℂ C2'
  haveI : Module.Free ℂ D1 := Module.Free.of_divisionRing ℂ D1
  haveI : Module.Free ℂ D2 := Module.Free.of_divisionRing ℂ D2
  let eW : W1_in_U1 ≃ₗ[ℂ] W2_in_U2 :=
    (Module.finBasisOfFinrankEq ℂ W1_in_U1 hfrW1).equiv
      (Module.finBasisOfFinrankEq ℂ W2_in_U2 hfrW2) (Equiv.refl (Fin a))
  let eC : C1' ≃ₗ[ℂ] C2' :=
    (Module.finBasisOfFinrankEq ℂ C1' rfl).equiv
      (Module.finBasisOfFinrankEq ℂ C2' hfrC1.symm) (Equiv.refl _)
  let eD : D1 ≃ₗ[ℂ] D2 :=
    (Module.finBasisOfFinrankEq ℂ D1 rfl).equiv
      (Module.finBasisOfFinrankEq ℂ D2 hfrD.symm) (Equiv.refl _)
  let eqU1 : (W1_in_U1 × C1') ≃ₗ[ℂ] U₁ := Submodule.prodEquivOfIsCompl W1_in_U1 C1' hC1'
  let eqU2 : (W2_in_U2 × C2') ≃ₗ[ℂ] U₂ := Submodule.prodEquivOfIsCompl W2_in_U2 C2' hC2'
  let eU : U₁ ≃ₗ[ℂ] U₂ := (eqU1.symm.trans (eW.prodCongr eC)).trans eqU2
  let eqT1 : (U₁ × D1) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.prodEquivOfIsCompl U₁ D1 hD1
  let eqT2 : (U₂ × D2) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.prodEquivOfIsCompl U₂ D2 hD2
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := (eqT1.symm.trans (eU.prodCongr eD)).trans eqT2
  have heU_eq : ∀ u : U₁, e u.1 = (eU u).1 := fun u => by
    have hs : eqT1.symm u.1 = (u, 0) := eqT1.symm_apply_eq.mpr (by simp [eqT1])
    simp only [e, LinearEquiv.trans_apply, hs, LinearEquiv.prodCongr_apply, eD.map_zero]
    change (eU u).1 + (0 : Fin n → ℂ) = (eU u).1
    exact add_zero _
  have heW_eq : ∀ w : W1_in_U1, eU w.1 = (eW w).1 := fun w => by
    have hs : eqU1.symm w.1 = (w, 0) := eqU1.symm_apply_eq.mpr (by simp [eqU1])
    simp only [eU, LinearEquiv.trans_apply, hs, LinearEquiv.prodCongr_apply, eC.map_zero]
    change (eW w).1 + (0 : U₂) = (eW w).1
    exact add_zero _
  refine ⟨e, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      change e x ∈ W₂
      have heq : e x = ((eW ⟨⟨x, h1 hx⟩, hx⟩).1).1 := by
        calc e x = (eU ⟨x, h1 hx⟩).1 := heU_eq ⟨x, h1 hx⟩
          _ = ((eW ⟨⟨x, h1 hx⟩, hx⟩).1).1 := congr_arg Subtype.val (heW_eq ⟨⟨x, h1 hx⟩, hx⟩)
      rw [heq]; exact (eW ⟨⟨x, h1 hx⟩, hx⟩).2
    · intro hy
      let w := eW.symm ⟨⟨y, h2 hy⟩, hy⟩
      refine ⟨w.1.1, w.2, ?_⟩
      change e w.1.1 = y
      calc e w.1.1 = (eU w.1).1 := heU_eq w.1
        _ = ((eW w).1).1 := congr_arg Subtype.val (heW_eq w)
        _ = y := by simp [w]
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      change e x ∈ U₂
      rw [show e x = (eU ⟨x, hx⟩).1 from heU_eq ⟨x, hx⟩]; exact (eU ⟨x, hx⟩).2
    · intro hy
      let u := eU.symm ⟨y, hy⟩
      exact ⟨u.1, u.2, by change e u.1 = y; rw [heU_eq u]; simp [u]⟩

theorem OMA.solution : type_of% @OMA.S_mo_83574.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Transitivity of SL(n, ℂ) on two-step flags Fl(a, b; n)
    intro n a b W₁ U₁ W₂ U₂ hn h1 h2 hWa hWa' hUb hUb'
    obtain ⟨e, heW, heU⟩ := exists_gl_flag W₁ U₁ W₂ U₂ h1 h2 hWa hWa' hUb hUb'
    let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.toLinearMap
    have hM_mul : M.mulVecLin = e.toLinearMap := Matrix.toLin'_toMatrix' e.toLinearMap
    have hM_det_ne : M.det ≠ 0 := by
      have hunit : IsUnit M := by
        refine ⟨⟨M, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
        · change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
          rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e.symm_trans_self]
          exact LinearMap.toMatrix'_id
        · change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
          rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e.self_trans_symm]
          exact LinearMap.toMatrix'_id
      exact (Matrix.isUnit_iff_isUnit_det M).mp hunit |>.ne_zero
    let c : ℂ := M.det⁻¹
    have hc : c ≠ 0 := inv_ne_zero hM_det_ne
    have scaleEquiv : ∀ (P Q : Submodule ℂ (Fin n → ℂ)), IsCompl P Q →
        0 < Module.finrank ℂ P →
        ∃ s : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
          (LinearMap.toMatrix' s.toLinearMap).det = c ∧
          P.map s.toLinearMap = P ∧ (∀ x ∈ Q, s x = x) := by
      intro P Q hPQ hPpos
      have hPne : ∃ v : P, v ≠ 0 := by
        by_contra h; push Not at h
        have : Subsingleton P := ⟨fun x y => by rw [h x, h y]⟩
        have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := P)
        omega
      obtain ⟨v, hv⟩ := hPne
      let P0 : Submodule ℂ P := Submodule.span ℂ {v}
      obtain ⟨P1, hP1⟩ := Submodule.exists_isCompl P0
      have hfr0 : Module.finrank ℂ P0 = 1 := finrank_span_singleton hv
      let eqP : (P0 × P1) ≃ₗ[ℂ] P := Submodule.prodEquivOfIsCompl P0 P1 hP1
      let sP0 : P0 ≃ₗ[ℂ] P0 := LinearEquiv.smulOfNeZero ℂ P0 c hc
      let sP : P ≃ₗ[ℂ] P := (eqP.symm.trans (sP0.prodCongr (LinearEquiv.refl ℂ P1))).trans eqP
      let eqT : (P × Q) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.prodEquivOfIsCompl P Q hPQ
      let s : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
        (eqT.symm.trans (sP.prodCongr (LinearEquiv.refl ℂ Q))).trans eqT
      have hsP_map : P.map s.toLinearMap = P := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          have hsm : eqT.symm x = (⟨x, hx⟩, 0) := eqT.symm_apply_eq.mpr (by simp [eqT])
          change s x ∈ P
          have hval : s x = (sP ⟨x, hx⟩).1 := by simp [s, hsm, eqT]
          rw [hval]; exact (sP ⟨x, hx⟩).2
        · intro hy
          let x := sP.symm ⟨y, hy⟩
          refine ⟨x.1, x.2, ?_⟩
          have hsm : eqT.symm x.1 = (x, 0) := eqT.symm_apply_eq.mpr (by simp [eqT])
          change s x.1 = y
          simp [s, hsm, eqT, x]
      have hsQ_id : ∀ x ∈ Q, s x = x := by
        intro x hx
        have hsm : eqT.symm x = (0, ⟨x, hx⟩) := eqT.symm_apply_eq.mpr (by simp [eqT])
        simp [s, hsm, eqT]
      have hdet_s : (LinearMap.toMatrix' s.toLinearMap).det = c := by
        haveI : Module.Free ℂ P0 := Module.Free.of_divisionRing ℂ P0
        haveI : Module.Free ℂ P1 := Module.Free.of_divisionRing ℂ P1
        haveI : Module.Free ℂ Q := Module.Free.of_divisionRing ℂ Q
        let b0 : Module.Basis (Fin (Module.finrank ℂ P0)) ℂ P0 := Module.finBasis ℂ P0
        let b1 : Module.Basis (Fin (Module.finrank ℂ P1)) ℂ P1 := Module.finBasis ℂ P1
        let bQ : Module.Basis (Fin (Module.finrank ℂ Q)) ℂ Q := Module.finBasis ℂ Q
        let bPQ := (b0.prod b1).map eqP
        let b := (bPQ.prod bQ).map eqT
        have hdet_eq : (LinearMap.toMatrix' s.toLinearMap).det =
            (LinearMap.toMatrix b b s.toLinearMap).det := by
          have h1' : (LinearMap.toMatrix' s.toLinearMap).det = LinearMap.det s.toLinearMap := by
            rw [show LinearMap.toMatrix' s.toLinearMap =
              LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) s.toLinearMap from rfl,
              LinearMap.det_toMatrix]
          rw [h1', LinearMap.det_toMatrix]
        rw [hdet_eq]
        have hdiag : LinearMap.toMatrix b b s.toLinearMap =
            Matrix.diagonal (Sum.elim (Sum.elim (fun _ => c) (fun _ => 1)) (fun _ => 1)) := by
          ext i j
          rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
          cases j with
          | inl j1 =>
            cases j1 with
            | inl j0 =>
              have hs_act : s (b (Sum.inl (Sum.inl j0))) = c • b (Sum.inl (Sum.inl j0)) := by
                simp [b, bPQ, s, sP, eqT, eqP, sP0]
              change (b.repr (s (b (Sum.inl (Sum.inl j0))))) i = _
              rw [hs_act, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
                Finsupp.single_apply]
              by_cases h : i = Sum.inl (Sum.inl j0)
              · subst h; simp
              · simp [h, Ne.symm h]
            | inr j1' =>
              have hs_act : s (b (Sum.inl (Sum.inr j1'))) = b (Sum.inl (Sum.inr j1')) := by
                have h1' : eqT.symm (b (Sum.inl (Sum.inr j1'))) = (bPQ (Sum.inr j1'), 0) := by
                  simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
                    LinearEquiv.symm_apply_apply]; rfl
                have h2' : eqP.symm (bPQ (Sum.inr j1')) = (0, b1 j1') := by
                  simp only [bPQ, Module.Basis.map_apply, Module.Basis.prod_apply,
                    LinearEquiv.symm_apply_apply]; rfl
                have hval : s (b (Sum.inl (Sum.inr j1'))) =
                    eqT (eqP (sP0 0, b1 j1'), (0 : Q)) := by
                  simp only [s, sP, LinearEquiv.trans_apply, h1', h2',
                    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
                rw [hval, sP0.map_zero]
                have hrhs : b (Sum.inl (Sum.inr j1')) = eqT (eqP (0, b1 j1'), (0 : Q)) := by
                  simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
                    Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
                  congr 1
                  simp only [bPQ, Module.Basis.map_apply, Module.Basis.prod_apply,
                    Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
                rw [hrhs]
              change (b.repr (s (b (Sum.inl (Sum.inr j1'))))) i = _
              rw [hs_act, Module.Basis.repr_self, Finsupp.single_apply]
              by_cases h : i = Sum.inl (Sum.inr j1')
              · subst h; simp
              · simp [h, Ne.symm h]
          | inr jq =>
            have hs_act : s (b (Sum.inr jq)) = b (Sum.inr jq) := by
              have h1' : eqT.symm (b (Sum.inr jq)) = (0, bQ jq) := by
                simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
                  LinearEquiv.symm_apply_apply]; rfl
              have hval : s (b (Sum.inr jq)) = eqT (sP 0, bQ jq) := by
                simp only [s, LinearEquiv.trans_apply, h1', LinearEquiv.prodCongr_apply,
                  LinearEquiv.refl_apply]
              rw [hval, sP.map_zero]
              simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]; rfl
            change (b.repr (s (b (Sum.inr jq)))) i = _
            rw [hs_act, Module.Basis.repr_self, Finsupp.single_apply]
            by_cases h : i = Sum.inr jq
            · subst h; simp
            · simp [h, Ne.symm h]
        rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp [hfr0]
      exact ⟨s, hdet_s, hsP_map, hsQ_id⟩
    have hex_scale : ∃ s : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
        (LinearMap.toMatrix' s.toLinearMap).det = c ∧
        W₂.map s.toLinearMap = W₂ ∧ U₂.map s.toLinearMap = U₂ := by
      by_cases hUpos : 0 < Module.finrank ℂ U₂
      · by_cases hWpos : 0 < Module.finrank ℂ W₂
        · obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (W₂.comap U₂.subtype)
          let C : Submodule ℂ (Fin n → ℂ) := C'.map U₂.subtype
          have hWC_disj : Disjoint W₂ C := by
            rw [Submodule.disjoint_def]; rintro x hx ⟨⟨y, hyU⟩, hyC, rfl⟩
            have hmem : (⟨y, hyU⟩ : U₂) ∈ W₂.comap U₂.subtype ⊓ C' := ⟨hx, hyC⟩
            rw [hC'.inf_eq_bot] at hmem; simp at hmem; exact hmem
          have hWC_sup : W₂ ⊔ C = U₂ := by
            apply le_antisymm (sup_le h2 (by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy))
            intro y hy
            have hmem : (⟨y, hy⟩ : U₂) ∈ W₂.comap U₂.subtype ⊔ C' := by rw [hC'.sup_eq_top]; trivial
            obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hmem
            have heq : w.1 + z.1 = y := congr_arg Subtype.val hwz
            exact heq ▸ Submodule.add_mem_sup hw ⟨z, hz, rfl⟩
          obtain ⟨D, hD⟩ := Submodule.exists_isCompl U₂
          have hW_CD : IsCompl W₂ (C ⊔ D) := by
            refine ⟨?_, ?_⟩
            · rw [Submodule.disjoint_def]; intro x hxW hxCD
              obtain ⟨yc, hyc, yd, hyd, rfl⟩ := Submodule.mem_sup.mp hxCD
              have hd0 : yd = 0 := by
                have hmem : yd ∈ U₂ ⊓ D := ⟨by
                  have : yd = (yc + yd) - yc := by abel
                  rw [this]
                  exact U₂.sub_mem (h2 hxW) (hWC_sup ▸ Submodule.mem_sup_right hyc), hyd⟩
                rw [hD.inf_eq_bot] at hmem; exact hmem
              rw [hd0, add_zero] at hxW ⊢
              exact Submodule.disjoint_def.mp hWC_disj yc hxW hyc
            · rw [codisjoint_iff]
              calc W₂ ⊔ (C ⊔ D) = (W₂ ⊔ C) ⊔ D := (sup_assoc _ _ _).symm
                _ = U₂ ⊔ D := by rw [hWC_sup]
                _ = ⊤ := hD.sup_eq_top
          obtain ⟨s, hds, hWs, hCDid⟩ := scaleEquiv W₂ (C ⊔ D) hW_CD hWpos
          have hUs : U₂.map s.toLinearMap = U₂ := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩
              rw [← hWC_sup] at hx ⊢
              obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
              change s (w + z) ∈ W₂ ⊔ C
              rw [map_add, hCDid z (Submodule.mem_sup_left hz)]
              have hsw : s w ∈ W₂ := hWs ▸ ⟨w, hw, rfl⟩
              exact Submodule.add_mem_sup hsw hz
            · intro hy
              rw [← hWC_sup] at hy
              obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
              have hw' : w ∈ W₂.map s.toLinearMap := hWs.symm ▸ hw
              obtain ⟨w₀, hw₀, hsw₀⟩ := hw'
              refine ⟨w₀ + z, hWC_sup ▸ Submodule.add_mem_sup hw₀ hz, ?_⟩
              change s (w₀ + z) = w + z
              rw [map_add, show s w₀ = w from hsw₀, hCDid z (Submodule.mem_sup_left hz)]
          exact ⟨s, hds, hWs, hUs⟩
        · obtain ⟨D, hD⟩ := Submodule.exists_isCompl U₂
          obtain ⟨s, hds, hUs, _⟩ := scaleEquiv U₂ D hD hUpos
          have hWbot : W₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          exact ⟨s, hds, by simp [hWbot], hUs⟩
      · have hUbot : U₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hWbot : W₂ = ⊥ := le_bot_iff.mp (h2.trans hUbot.le)
        have hTpos : 0 < Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) := by
          rw [finrank_top, Module.finrank_fin_fun]; omega
        obtain ⟨s, hds, _, _⟩ := scaleEquiv ⊤ ⊥ isCompl_top_bot hTpos
        exact ⟨s, hds, by simp [hWbot], by simp [hUbot]⟩
    obtain ⟨s, hds, hsW, hsU⟩ := hex_scale
    let S : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' s.toLinearMap
    let G : Matrix (Fin n) (Fin n) ℂ := S * M
    have hGdet : G.det = 1 := by
      rw [Matrix.det_mul, hds]; exact inv_mul_cancel₀ hM_det_ne
    have hS_mul : S.mulVecLin = s.toLinearMap := Matrix.toLin'_toMatrix' s.toLinearMap
    refine ⟨⟨G, hGdet⟩, ?_, ?_⟩
    · change W₁.map (S * M).mulVecLin = W₂
      rw [Matrix.mulVecLin_mul, Submodule.map_comp, hM_mul, hS_mul, heW, hsW]
    · change U₁.map (S * M).mulVecLin = U₂
      rw [Matrix.mulVecLin_mul, Submodule.map_comp, hM_mul, hS_mul, heU, hsU]
  · -- (2) Plücker embedding into Klein quadric, alternating, GL(2, ℂ) equivariance
    intro u v a b c d
    refine ⟨?_, ?_, ?_⟩
    · unfold klein plucker; ring
    · ext i; fin_cases i <;> simp [plucker] <;> ring
    · ext i; fin_cases i <;> simp [plucker] <;> ring
  · -- (3) Degree-1 pencil Klein quadric = s * t * det ![u₁, u₂, v₁, v₂]
    intro u₁ u₂ v₁ v₂ s t
    rw [det_fin4_eq]; unfold klein plucker; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- (4) Entire projective line lies in Klein quadric iff det = 0
    intro u₁ u₂ v₁ v₂
    have hformula : ∀ s t : ℂ, klein (s • plucker u₁ u₂ + t • plucker v₁ v₂) =
        s * t * (Matrix.of ![u₁, u₂, v₁, v₂]).det := fun s t => by
      rw [det_fin4_eq]; unfold klein plucker; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    constructor
    · intro h
      have h11 := h 1 1
      rw [hformula 1 1] at h11
      simpa using h11
    · intro h s t; rw [hformula, h, mul_zero]
  · -- (5) Every flag (w, x, y) produces a line entirely inside the Klein quadric
    intro w x y s t
    have hformula : klein (s • plucker w x + t • plucker w y) =
        s * t * (Matrix.of ![w, x, w, y]).det := by
      rw [det_fin4_eq]; unfold klein plucker; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hformula]
    have hdet0 : (Matrix.of ![w, x, w, y]).det = 0 :=
      Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 2 by decide) (by ext j; simp)
    rw [hdet0, mul_zero]
