import OMAStatements.S_mo_408686

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OMA.S_mo_408686_Proof

private abbrev ZeroMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
private abbrev Zmod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev Qmod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ
private def Zsub : Submodule ℤ ℚ := LinearMap.range (Int.castAddHom ℚ).toIntLinearMap
private abbrev QZmod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℚ ⧸ Zsub)

private lemma isZero_ZeroMod : IsZero ZeroMod :=
  ModuleCat.isZero_of_subsingleton ZeroMod

private def ιZQ : Zmod ⟶ Qmod :=
  ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap

private def πQQZ : Qmod ⟶ QZmod :=
  ModuleCat.ofHom Zsub.mkQ

private lemma ιZQ_comp_πQQZ : ιZQ ≫ πQQZ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change Submodule.Quotient.mk (n : ℚ) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨n, rfl⟩

private lemma injective_ZeroMod : CategoryTheory.Injective ZeroMod where
  factors _ _ _ := ⟨0, isZero_ZeroMod.eq_of_tgt _ _⟩

private lemma injective_Qmod : CategoryTheory.Injective Qmod :=
  have : DivisibleBy ℚ ℤ :=
    { div := fun q n => q / (n : ℚ)
      div_zero := fun q => by simp
      div_cancel := fun {n} q hn => by
        have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
        change n • (q / (n : ℚ)) = q
        rw [zsmul_eq_mul]
        field_simp [hn'] }
  Module.injective_object_of_injective_module (inj := (Module.Baer.of_divisible ℚ).injective)

private lemma injective_QZmod : CategoryTheory.Injective QZmod :=
  have : DivisibleBy (ℚ ⧸ Zsub) ℤ :=
    { div := fun x n => Zsub.mkQ (Quotient.out x / (n : ℚ))
      div_zero := fun x => by simp
      div_cancel := fun {n} x hn => by
        have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
        change n • Zsub.mkQ (Quotient.out x / (n : ℚ)) = x
        rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn']
        exact Quotient.out_eq x }
  Module.injective_object_of_injective_module (inj := (Module.Baer.of_divisible (ℚ ⧸ Zsub)).injective)

private abbrev M_X : ℤ → ModuleCat.{0} ℤ
  | (0 : ℤ) => Zmod
  | _ => ZeroMod

private abbrev E_X : ℤ → ModuleCat.{0} ℤ
  | (0 : ℤ) => Qmod
  | (1 : ℤ) => QZmod
  | _ => ZeroMod

private abbrev I_X : ℤ → ModuleCat.{0} ℤ
  | (0 : ℤ) => Zmod
  | (1 : ℤ) => Qmod
  | (2 : ℤ) => QZmod
  | _ => ZeroMod

private def M_cx : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := M_X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def E_d : ∀ i j : ℤ, E_X i ⟶ E_X j
  | (0 : ℤ), (1 : ℤ) => πQQZ
  | _, _ => 0

private def E_cx : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := E_X
  d := E_d
  shape
    | (0 : ℤ), (1 : ℤ), h => by exfalso; exact h (by simp)
    | (0 : ℤ), Int.ofNat 0, _ => rfl
    | (0 : ℤ), Int.ofNat (_ + 2), _ => rfl
    | (0 : ℤ), Int.negSucc _, _ => rfl
    | Int.ofNat (_ + 1), _, _ => rfl
    | Int.negSucc _, _, _ => rfl
  d_comp_d'
    | (0 : ℤ), (1 : ℤ), _, _, _ => by
      change πQQZ ≫ E_d 1 _ = 0
      exact comp_zero
    | (0 : ℤ), Int.ofNat 0, _, _, _ => by change (0 : Qmod ⟶ Qmod) ≫ _ = 0; exact zero_comp
    | (0 : ℤ), Int.ofNat (_ + 2), _, _, _ => by change (0 : Qmod ⟶ ZeroMod) ≫ _ = 0; exact zero_comp
    | (0 : ℤ), Int.negSucc _, _, _, _ => by change (0 : Qmod ⟶ ZeroMod) ≫ _ = 0; exact zero_comp
    | Int.ofNat (_ + 1), _, _, _, _ => by change (0 : E_X _ ⟶ _) ≫ _ = 0; exact zero_comp
    | Int.negSucc _, _, _, _, _ => by change (0 : ZeroMod ⟶ _) ≫ _ = 0; exact zero_comp

private def I_d : ∀ i j : ℤ, I_X i ⟶ I_X j
  | (0 : ℤ), (1 : ℤ) => ιZQ
  | (1 : ℤ), (2 : ℤ) => πQQZ
  | _, _ => 0

private def I_cx : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := I_X
  d := I_d
  shape
    | (0 : ℤ), (1 : ℤ), h => by exfalso; exact h (by simp)
    | (1 : ℤ), (2 : ℤ), h => by exfalso; exact h (by simp)
    | (0 : ℤ), Int.ofNat 0, _ => rfl
    | (0 : ℤ), Int.ofNat (_ + 2), _ => rfl
    | (0 : ℤ), Int.negSucc _, _ => rfl
    | (1 : ℤ), Int.ofNat 0, _ => rfl
    | (1 : ℤ), Int.ofNat 1, _ => rfl
    | (1 : ℤ), Int.ofNat (_ + 3), _ => rfl
    | (1 : ℤ), Int.negSucc _, _ => rfl
    | Int.ofNat (_ + 2), _, _ => rfl
    | Int.negSucc _, _, _ => rfl
  d_comp_d'
    | (0 : ℤ), (1 : ℤ), (2 : ℤ), _, _ => ιZQ_comp_πQQZ
    | (0 : ℤ), (1 : ℤ), Int.ofNat 0, _, _ => by change ιZQ ≫ (0 : Qmod ⟶ Zmod) = 0; exact comp_zero
    | (0 : ℤ), (1 : ℤ), Int.ofNat 1, _, _ => by change ιZQ ≫ (0 : Qmod ⟶ Qmod) = 0; exact comp_zero
    | (0 : ℤ), (1 : ℤ), Int.ofNat (_ + 3), _, _ => by change ιZQ ≫ (0 : Qmod ⟶ ZeroMod) = 0; exact comp_zero
    | (0 : ℤ), (1 : ℤ), Int.negSucc _, _, _ => by change ιZQ ≫ (0 : Qmod ⟶ ZeroMod) = 0; exact comp_zero
    | (1 : ℤ), (2 : ℤ), _, _, _ => by change πQQZ ≫ (0 : QZmod ⟶ _) = 0; exact comp_zero
    | (0 : ℤ), Int.ofNat 0, _, _, _ => by change (0 : Zmod ⟶ Zmod) ≫ _ = 0; exact zero_comp
    | (0 : ℤ), Int.ofNat (_ + 2), _, _, _ => by change (0 : Zmod ⟶ _) ≫ _ = 0; exact zero_comp
    | (0 : ℤ), Int.negSucc _, _, _, _ => by change (0 : Zmod ⟶ ZeroMod) ≫ _ = 0; exact zero_comp
    | (1 : ℤ), Int.ofNat 0, _, _, _ => by change (0 : Qmod ⟶ Zmod) ≫ _ = 0; exact zero_comp
    | (1 : ℤ), Int.ofNat 1, _, _, _ => by change (0 : Qmod ⟶ Qmod) ≫ _ = 0; exact zero_comp
    | (1 : ℤ), Int.ofNat (_ + 3), _, _, _ => by change (0 : Qmod ⟶ ZeroMod) ≫ _ = 0; exact zero_comp
    | (1 : ℤ), Int.negSucc _, _, _, _ => by change (0 : Qmod ⟶ ZeroMod) ≫ _ = 0; exact zero_comp
    | Int.ofNat (_ + 2), _, _, _, _ => by change (0 : I_X _ ⟶ _) ≫ _ = 0; exact zero_comp
    | Int.negSucc _, _, _, _, _ => by change (0 : ZeroMod ⟶ _) ≫ _ = 0; exact zero_comp

private def f_f : ∀ j : ℤ, M_X j ⟶ E_X j
  | (0 : ℤ) => ιZQ
  | _ => 0

private def f_map : M_cx ⟶ E_cx where
  f := f_f
  comm'
    | (0 : ℤ), (1 : ℤ), _ => by change ιZQ ≫ πQQZ = 0 ≫ 0; rw [ιZQ_comp_πQQZ, zero_comp]
    | (0 : ℤ), Int.ofNat 0, _ => by change ιZQ ≫ (0 : Qmod ⟶ Qmod) = 0 ≫ ιZQ; rw [comp_zero, zero_comp]
    | (0 : ℤ), Int.ofNat (_ + 2), _ => by change ιZQ ≫ (0 : Qmod ⟶ ZeroMod) = 0 ≫ 0; rw [comp_zero, zero_comp]
    | (0 : ℤ), Int.negSucc _, _ => by change ιZQ ≫ (0 : Qmod ⟶ ZeroMod) = 0 ≫ 0; rw [comp_zero, zero_comp]
    | Int.ofNat (_ + 1), _, _ => isZero_ZeroMod.eq_of_src _ _
    | Int.negSucc _, _, _ => isZero_ZeroMod.eq_of_src _ _

private def g0_f : ∀ j : ℤ, I_X j ⟶ M_X j
  | (0 : ℤ) => 𝟙 Zmod
  | _ => 0

private def g0_map : I_cx ⟶ M_cx where
  f := g0_f
  comm'
    | (0 : ℤ), (1 : ℤ), _ => by change 𝟙 Zmod ≫ 0 = ιZQ ≫ (0 : Qmod ⟶ ZeroMod); rw [comp_zero, comp_zero]
    | (0 : ℤ), Int.ofNat 0, _ => by change 𝟙 Zmod ≫ 0 = 0 ≫ 𝟙 Zmod; rw [comp_zero, zero_comp]
    | (0 : ℤ), Int.ofNat (_ + 2), _ => isZero_ZeroMod.eq_of_tgt _ _
    | (0 : ℤ), Int.negSucc _, _ => isZero_ZeroMod.eq_of_tgt _ _
    | Int.ofNat (k + 1), (0 : ℤ), h => by
      exfalso; change (k : ℤ) + 1 + 1 = 0 at h; omega
    | Int.ofNat (_ + 1), Int.ofNat (_ + 1), _ => isZero_ZeroMod.eq_of_tgt _ _
    | Int.ofNat (_ + 1), Int.negSucc _, _ => isZero_ZeroMod.eq_of_tgt _ _
    | Int.negSucc _, _, _ => isZero_ZeroMod.eq_of_src _ _

private lemma I_cx_exactAt (j : ℤ) : I_cx.ExactAt j := by
  match j with
  | (0 : ℤ) =>
    rw [HomologicalComplex.exactAt_iff' I_cx (-1) 0 1 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change ℤ at x
    refine ⟨PUnit.unit, ?_⟩
    have hx' : (x : ℚ) = 0 := hx
    exact (Int.cast_eq_zero.mp hx').symm
  | (1 : ℤ) =>
    rw [HomologicalComplex.exactAt_iff' I_cx 0 1 2 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change ℚ at x
    have hx' : Submodule.Quotient.mk (p := Zsub) x = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at hx'
    obtain ⟨n, hn⟩ := hx'
    exact ⟨n, hn⟩
  | (2 : ℤ) =>
    rw [HomologicalComplex.exactAt_iff' I_cx 1 2 3 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x _
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective Zsub x
    exact ⟨q, rfl⟩
  | Int.ofNat (_ + 3) =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod
  | Int.negSucc _ =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod

private lemma E_cx_exactAt_ne_zero {j : ℤ} (hj : j ≠ 0) : E_cx.ExactAt j := by
  match j with
  | (0 : ℤ) => exact absurd rfl hj
  | (1 : ℤ) =>
    rw [HomologicalComplex.exactAt_iff' E_cx 0 1 2 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x _
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective Zsub x
    exact ⟨q, rfl⟩
  | Int.ofNat (_ + 2) =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod
  | Int.negSucc _ =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod

private lemma M_cx_exactAt_ne_zero {j : ℤ} (hj : j ≠ 0) : M_cx.ExactAt j := by
  match j with
  | (0 : ℤ) => exact absurd rfl hj
  | Int.ofNat (_ + 1) =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod
  | Int.negSucc _ =>
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ isZero_ZeroMod

private lemma quasiIso_f_map : QuasiIso f_map := by
  rw [quasiIso_iff]
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [quasiIsoAt_iff' f_map (-1) 0 1 (by simp) (by simp)]
    have hMf : (M_cx.sc' (-1) 0 1).f = 0 := rfl
    have hMg : (M_cx.sc' (-1) 0 1).g = 0 := rfl
    let dM : (M_cx.sc' (-1) 0 1).LeftHomologyData :=
      ShortComplex.LeftHomologyData.ofZeros (M_cx.sc' (-1) 0 1) hMf hMg
    have hEf : (E_cx.sc' (-1) 0 1).f = 0 := rfl
    have hEg_comp : (f_map.f 0) ≫ (E_cx.sc' (-1) 0 1).g = 0 := ιZQ_comp_πQQZ
    have hlim : IsLimit (KernelFork.ofι (f_map.f 0) hEg_comp) := by
      refine KernelFork.IsLimit.ofι _ _
        (fun {W} k hk =>
          let k' : W →ₗ[ℤ] ℚ := k.hom
          have hex : ∀ w : W, ∃ n : ℤ, (n : ℚ) = k' w := fun w => by
            have h0 : Submodule.Quotient.mk (p := Zsub) (k' w) = 0 := congr_arg (fun φ => φ w) hk
            exact (Submodule.Quotient.mk_eq_zero Zsub).mp h0
          ModuleCat.ofHom
            { toFun := fun w => Classical.choose (hex w)
              map_add' := fun w₁ w₂ => by
                apply Int.cast_injective (α := ℚ)
                rw [Int.cast_add, Classical.choose_spec (hex w₁), Classical.choose_spec (hex w₂),
                  Classical.choose_spec (hex (w₁ + w₂)), map_add]
              map_smul' := fun r w => by
                apply Int.cast_injective (α := ℚ)
                simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul]
                rw [Classical.choose_spec (hex _), Classical.choose_spec (hex _)]
                exact (k'.map_smul r w).trans (zsmul_eq_mul _ _) })
        (fun {W} k hk => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro w
          let k' : W →ₗ[ℤ] ℚ := k.hom
          have hex : ∀ w : W, ∃ n : ℤ, (n : ℚ) = k' w := fun w => by
            have h0 : Submodule.Quotient.mk (p := Zsub) (k' w) = 0 := congr_arg (fun φ => φ w) hk
            exact (Submodule.Quotient.mk_eq_zero Zsub).mp h0
          exact Classical.choose_spec (hex w))
        (fun {W} k hk m hm => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro w
          let k' : W →ₗ[ℤ] ℚ := k.hom
          let m' : W →ₗ[ℤ] ℤ := m.hom
          have hex : ∀ w : W, ∃ n : ℤ, (n : ℚ) = k' w := fun w => by
            have h0 : Submodule.Quotient.mk (p := Zsub) (k' w) = 0 := congr_arg (fun φ => φ w) hk
            exact (Submodule.Quotient.mk_eq_zero Zsub).mp h0
          have hmw : (m' w : ℚ) = k' w := congr_arg (fun φ => φ w) hm
          apply Int.cast_injective (α := ℚ)
          exact hmw.trans (Classical.choose_spec (hex w)).symm)
    let dE : (E_cx.sc' (-1) 0 1).LeftHomologyData :=
      ShortComplex.LeftHomologyData.ofIsLimitKernelFork (E_cx.sc' (-1) 0 1) hEf
        (KernelFork.ofι (f_map.f 0) hEg_comp) hlim
    let φ : M_cx.sc' (-1) 0 1 ⟶ E_cx.sc' (-1) 0 1 :=
      (shortComplexFunctor' (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (-1) 0 1).map f_map
    let hd : ShortComplex.LeftHomologyMapData φ dM dE :=
      { φK := 𝟙 Zmod
        φH := 𝟙 Zmod
        commi := by change 𝟙 Zmod ≫ ιZQ = 𝟙 Zmod ≫ ιZQ; rfl
        commf' := isZero_ZeroMod.eq_of_src _ _
        commπ := by change 𝟙 Zmod ≫ 𝟙 Zmod = 𝟙 Zmod ≫ 𝟙 Zmod; rfl }
    rw [hd.quasiIso_iff]
    change IsIso (𝟙 Zmod)
    infer_instance
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hM0 : IsZero (M_cx.homology j) :=
      (ShortComplex.exact_iff_isZero_homology (M_cx.sc j)).mp
        ((HomologicalComplex.exactAt_iff M_cx j).mp (M_cx_exactAt_ne_zero hj))
    have hE0 : IsZero (E_cx.homology j) :=
      (ShortComplex.exact_iff_isZero_homology (E_cx.sc j)).mp
        ((HomologicalComplex.exactAt_iff E_cx j).mp (E_cx_exactAt_ne_zero hj))
    exact ⟨⟨0, hM0.eq_of_src _ _, hE0.eq_of_src _ _⟩⟩

private def h_hom : ∀ i j : ℤ, I_cx.X i ⟶ E_cx.X j
  | (1 : ℤ), (0 : ℤ) => 𝟙 Qmod
  | (2 : ℤ), (1 : ℤ) => -𝟙 QZmod
  | _, _ => 0

private lemma homotopy_g0_comp_f : Nonempty (Homotopy (g0_map ≫ f_map) 0) := by
  refine ⟨{
    hom := h_hom
    zero := fun i j hij => by
      match i, j with
      | (1 : ℤ), (0 : ℤ) => exfalso; exact hij (by simp)
      | (2 : ℤ), (1 : ℤ) => exfalso; exact hij (by simp)
      | (1 : ℤ), Int.ofNat (_ + 1) => rfl
      | (1 : ℤ), Int.negSucc _ => rfl
      | (2 : ℤ), Int.ofNat 0 => rfl
      | (2 : ℤ), Int.ofNat (_ + 2) => rfl
      | (2 : ℤ), Int.negSucc _ => rfl
      | Int.ofNat 0, _ => rfl
      | Int.ofNat (_ + 3), _ => rfl
      | Int.negSucc _, _ => rfl
    comm := fun i => by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
      match i with
      | (0 : ℤ) =>
        change 𝟙 Zmod ≫ ιZQ = ιZQ ≫ 𝟙 Qmod + (0 : Zmod ⟶ ZeroMod) ≫ (0 : ZeroMod ⟶ Qmod) + 0
        simp
      | (1 : ℤ) =>
        change (0 : Qmod ⟶ ZeroMod) ≫ (0 : ZeroMod ⟶ QZmod) = πQQZ ≫ (-𝟙 QZmod) + 𝟙 Qmod ≫ πQQZ + 0
        simp
      | (2 : ℤ) =>
        exact isZero_ZeroMod.eq_of_tgt _ _
      | Int.ofNat (_ + 3) =>
        exact isZero_ZeroMod.eq_of_src _ _
      | Int.negSucc _ =>
        exact isZero_ZeroMod.eq_of_src _ _ }⟩

private lemma not_homotopy_g0 : ¬ Nonempty (Homotopy g0_map 0) := by
  rintro ⟨h⟩
  have hcomm := h.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at hcomm
  simp only [HomologicalComplex.zero_f_apply, add_zero] at hcomm
  have hMprev : M_cx.d (-1) 0 = 0 := rfl
  rw [hMprev, comp_zero, add_zero] at hcomm
  let ψ : ℚ →ₗ[ℤ] ℤ := (h.hom 1 0).hom
  have hψ1 : ψ (1 : ℚ) = 0 := by
    by_contra hne
    let n : ℤ := 2 * |ψ 1| + 1
    have hn_pos : 0 < n := by positivity
    have hdiv : n * ψ ((1 : ℚ) / (n : ℚ)) = ψ (1 : ℚ) := by
      have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hn_pos)
      calc n * ψ ((1 : ℚ) / (n : ℚ))
          = n • ψ ((1 : ℚ) / (n : ℚ)) := by rw [smul_eq_mul]
        _ = ψ (n • ((1 : ℚ) / (n : ℚ))) := (map_zsmul ψ n _).symm
        _ = ψ (1 : ℚ) := by rw [zsmul_eq_mul]; field_simp [hn']
    have hq_ne : ψ ((1 : ℚ) / (n : ℚ)) ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hdiv
      exact hne hdiv.symm
    have hq_abs : 1 ≤ |ψ ((1 : ℚ) / (n : ℚ))| := by
      have := abs_pos.mpr hq_ne
      omega
    have hmul : |ψ (1 : ℚ)| = n * |ψ ((1 : ℚ) / (n : ℚ))| := by
      rw [← hdiv, abs_mul, abs_of_pos hn_pos]
    nlinarith [abs_nonneg (ψ (1 : ℚ))]
  have h1 : (1 : ℤ) = ψ (1 : ℚ) := by
    have h1' := congr_arg (fun φ : Zmod ⟶ Zmod => φ (1 : ℤ)) hcomm
    have hd1 : (I_cx.d 0 1 ≫ h.hom 1 0) (1 : ℤ) = ψ (1 : ℚ) := by
      change ψ ((1 : ℤ) : ℚ) = ψ (1 : ℚ)
      rw [Int.cast_one]
    exact hd1.symm.trans h1'.symm |>.symm
  rw [hψ1] at h1
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h1

private theorem main_proof :
    ¬ (∀ (R : Type) [Ring R] (I M E : CochainComplex (ModuleCat.{0} R) ℤ) (f : M ⟶ E),
      (∀ j : ℤ, I.ExactAt j) →
      (∃ a : ℤ, (∀ j : ℤ, j < a → IsZero (I.X j)) ∧
        (∀ j : ℤ, a < j → CategoryTheory.Injective (I.X j))) →
      (∀ j : ℤ, j ≠ 0 → IsZero (M.X j)) →
      (∀ j : ℤ, j < 0 → IsZero (E.X j)) →
      (∀ j : ℤ, CategoryTheory.Injective (E.X j)) →
      QuasiIso f →
      ∀ n : ℤ,
        let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
        Function.Bijective (fun g : Q.obj I ⟶ (Q.obj M)⟦n⟧ =>
          g ≫ (Q.map f)⟦n⟧')) := by
  intro hall
  have hI_bound : ∃ a : ℤ, (∀ j : ℤ, j < a → IsZero (I_cx.X j)) ∧
      (∀ j : ℤ, a < j → CategoryTheory.Injective (I_cx.X j)) := by
    refine ⟨0, ?_, ?_⟩
    · intro j hj
      match j with
      | Int.negSucc _ => exact isZero_ZeroMod
      | Int.ofNat _ => exact absurd hj (not_lt.mpr (Int.natCast_nonneg _))
    · intro j hj
      match j with
      | (1 : ℤ) => exact injective_Qmod
      | (2 : ℤ) => exact injective_QZmod
      | Int.ofNat (_ + 3) => exact injective_ZeroMod
      | (0 : ℤ) => omega
      | Int.negSucc _ => omega
  have hM_zero : ∀ j : ℤ, j ≠ 0 → IsZero (M_cx.X j) := by
    intro j hj
    match j with
    | (0 : ℤ) => exact absurd rfl hj
    | Int.ofNat (_ + 1) => exact isZero_ZeroMod
    | Int.negSucc _ => exact isZero_ZeroMod
  have hE_neg : ∀ j : ℤ, j < 0 → IsZero (E_cx.X j) := by
    intro j hj
    match j with
    | Int.negSucc _ => exact isZero_ZeroMod
    | Int.ofNat _ => exact absurd hj (not_lt.mpr (Int.natCast_nonneg _))
  have hE_inj : ∀ j : ℤ, CategoryTheory.Injective (E_cx.X j) := by
    intro j
    match j with
    | (0 : ℤ) => exact injective_Qmod
    | (1 : ℤ) => exact injective_QZmod
    | Int.ofNat (_ + 2) => exact injective_ZeroMod
    | Int.negSucc _ => exact injective_ZeroMod
  have hbij := hall ℤ I_cx M_cx E_cx f_map I_cx_exactAt hI_bound hM_zero hE_neg hE_inj
    quasiIso_f_map 0
  let Q := HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  let eM : Q.obj M_cx ≅ (Q.obj M_cx)⟦(0 : ℤ)⟧ :=
    ((shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ).app (Q.obj M_cx)).symm
  let eE : Q.obj E_cx ≅ (Q.obj E_cx)⟦(0 : ℤ)⟧ :=
    ((shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ).app (Q.obj E_cx)).symm
  have hnat : eM.hom ≫ (Q.map f_map)⟦(0 : ℤ)⟧' = Q.map f_map ≫ eE.hom := by
    have h := (shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ).inv.naturality
      (Q.map f_map)
    simpa [eM, eE] using h.symm
  have hcomp_zero : Q.map g0_map ≫ Q.map f_map = 0 := by
    rw [← Q.map_comp, HomotopyCategory.quotient_map_eq_zero_iff]
    exact homotopy_g0_comp_f
  have heq : (Q.map g0_map ≫ eM.hom) ≫ (Q.map f_map)⟦(0 : ℤ)⟧' =
      (0 : Q.obj I_cx ⟶ (Q.obj M_cx)⟦(0 : ℤ)⟧) ≫ (Q.map f_map)⟦(0 : ℤ)⟧' := by
    rw [Category.assoc, hnat, ← Category.assoc, hcomp_zero, zero_comp, zero_comp]
  have hzero_shift : Q.map g0_map ≫ eM.hom = 0 := hbij.1 heq
  have hzero : Q.map g0_map = 0 := by
    calc Q.map g0_map = Q.map g0_map ≫ eM.hom ≫ eM.inv := by simp
      _ = (Q.map g0_map ≫ eM.hom) ≫ eM.inv := by rw [Category.assoc]
      _ = 0 := by rw [hzero_shift, zero_comp]
  exact not_homotopy_g0 ((HomotopyCategory.quotient_map_eq_zero_iff g0_map).mp hzero)

end OMA.S_mo_408686_Proof

theorem OMA.solution : type_of% @OMA.S_mo_408686.main :=
  OMA.S_mo_408686_Proof.main_proof
