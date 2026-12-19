import OMAStatements.S_mo_109620

/-! Disproof of MathOverflow 109620 over `F = ℚ_[3]` with `n = 1` via a ramified character of `SO₂(ℚ_[3])`. -/

open OMA.S_mo_109620 Topology

noncomputable section

abbrev F3 := ℚ_[3]

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma fin2_sum {α : Type*} [AddCommMonoid α] (f : Fin (2 * 1) → α) :
    ∑ i : Fin (2 * 1), f i = f 0 + f 1 :=
  @Fin.sum_univ_two α _ f

private lemma so2_diag (M : SO2n F3 1) :
    M.1.val 0 1 = 0 ∧ M.1.val 1 0 = 0 ∧ M.1.val 0 0 * M.1.val 1 1 = 1 := by
  have ho := M.2.1
  have hd := M.2.2
  have h00 := congr_fun (congr_fun ho 0) 0
  have h11 := congr_fun (congr_fun ho 1) 1
  have h01 := congr_fun (congr_fun ho 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, splitJ, Matrix.of_apply, fin2_sum]
    at h00 h11 h01
  norm_num at h00 h11 h01
  rw [Matrix.det_fin_two] at hd
  have h2 : (2 : F3) ≠ 0 := by norm_num
  have h01' : M.1.val 0 0 * M.1.val 1 1 + M.1.val 0 1 * M.1.val 1 0 = 1 := by linear_combination h01
  have had : M.1.val 0 0 * M.1.val 1 1 = 1 :=
    mul_left_cancel₀ h2 (by linear_combination h01' + hd)
  have hac : M.1.val 0 0 * M.1.val 1 0 = 0 :=
    mul_left_cancel₀ h2 (by linear_combination h00)
  have hbd : M.1.val 0 1 * M.1.val 1 1 = 0 :=
    mul_left_cancel₀ h2 (by linear_combination h11)
  have ha : M.1.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
  have hd0 : M.1.val 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one had
  exact ⟨mul_eq_zero.mp hbd |>.resolve_right hd0, mul_eq_zero.mp hac |>.resolve_left ha, had⟩

private def so2ToUnit : SO2n F3 1 →* F3ˣ where
  toFun M := Units.mk0 (M.1.val 0 0) (left_ne_zero_of_mul_eq_one (so2_diag M).2.2)
  map_one' := by ext; simp
  map_mul' A B := by
    ext
    change (A.1.val * B.1.val) 0 0 = A.1.val 0 0 * B.1.val 0 0
    rw [Matrix.mul_apply, fin2_sum, (so2_diag A).1, zero_mul, add_zero]

private def unitPart (x : F3ˣ) : ℤ_[3] :=
  ⟨x.val * (3 : F3) ^ (-x.val.valuation), (Padic.norm_le_one_iff_val_nonneg _).mpr (by
    rw [Padic.valuation_mul x.ne_zero (zpow_ne_zero _ (by norm_num)),
      show (3 : F3) = ((3 : ℕ) : F3) from by norm_num,
      Padic.valuation_zpow, Padic.valuation_p]
    ring_nf; exact le_rfl)⟩

private lemma unitPart_mul (x y : F3ˣ) : unitPart (x * y) = unitPart x * unitPart y := by
  apply Subtype.ext
  rw [PadicInt.coe_mul]
  change (x * y : F3) * (3 : F3) ^ (-(x * y : F3).valuation) =
    (x.val * (3 : F3) ^ (-x.val.valuation)) * (y.val * (3 : F3) ^ (-y.val.valuation))
  rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add, zpow_add₀ (by norm_num : (3 : F3) ≠ 0)]
  ring

private lemma unitPart_toZMod_ne_zero (x : F3ˣ) : PadicInt.toZMod (unitPart x) ≠ 0 := by
  intro h0
  have hmul : unitPart x * unitPart x⁻¹ = 1 := by
    rw [← unitPart_mul, mul_inv_cancel]
    apply Subtype.ext; change (1 : F3) * (3 : F3) ^ (-(1 : F3).valuation) = 1; simp
  have h1 := congrArg PadicInt.toZMod hmul
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

private def chi3Z : F3ˣ →* ℤˣ where
  toFun x := if PadicInt.toZMod (unitPart x) = 1 then 1 else -1
  map_one' := by
    have h1 : unitPart 1 = 1 := by
      apply Subtype.ext; change (1 : F3) * (3 : F3) ^ (-(1 : F3).valuation) = 1; simp
    simp [h1]
  map_mul' x y := by
    have hx := unitPart_toZMod_ne_zero x
    have hy := unitPart_toZMod_ne_zero y
    rw [unitPart_mul, map_mul]
    generalize PadicInt.toZMod (unitPart x) = a at hx ⊢
    generalize PadicInt.toZMod (unitPart y) = b at hy ⊢
    revert a b hx hy; decide

private def chi3 : F3ˣ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp chi3Z

private lemma chi3_neg_one : chi3 (-1) = -1 := by
  have hn1 : unitPart (-1) = -1 := by
    apply Subtype.ext
    change (-1 : F3) * (3 : F3) ^ (-(-1 : F3).valuation) = (-1 : F3)
    have hv : (-1 : F3).valuation = 0 := by
      have : (-1 : F3) = ((-1 : ℤ) : F3) := by norm_num
      rw [this, Padic.valuation_intCast]; simp
    simp [hv]
  have hZ : chi3Z (-1) = -1 := by
    simp only [chi3Z, MonoidHom.coe_mk, OneHom.coe_mk, hn1, map_neg, map_one]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  simp [chi3, hZ]

private lemma norm_add_le_max (a b : F3) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  Padic.nonarchimedean a b

private lemma chi3_of_norm_sub_lt_one {x : F3ˣ} (hx : ‖x.val - 1‖ < 1) : chi3 x = 1 := by
  have hx_le : ‖x.val‖ ≤ 1 := by
    calc ‖x.val‖ = ‖(x.val - 1) + 1‖ := by ring_nf
      _ ≤ max ‖x.val - 1‖ ‖(1 : F3)‖ := norm_add_le_max (x.val - 1) 1
      _ ≤ 1 := max_le hx.le (by simp)
  have hx_ge : 1 ≤ ‖x.val‖ := by
    by_contra hlt; push Not at hlt
    have h1 : ‖(1 : F3)‖ ≤ max ‖1 - x.val‖ ‖x.val‖ := by
      simpa only [sub_add_cancel] using norm_add_le_max (1 - x.val) x.val
    rw [norm_one, norm_sub_rev] at h1
    exact absurd h1 (not_le_of_gt (max_lt hx hlt))
  have hx_inv : ‖x⁻¹.val‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
    exact hx_ge
  have hv0 : x.val.valuation = 0 := by
    have hnn : 0 ≤ x.val.valuation := (Padic.norm_le_one_iff_val_nonneg _).mp hx_le
    have hnp : 0 ≤ x⁻¹.val.valuation := (Padic.norm_le_one_iff_val_nonneg _).mp hx_inv
    rw [Units.val_inv_eq_inv_val, Padic.valuation_inv] at hnp
    omega
  let xz : ℤ_[3] := ⟨x.val, hx_le⟩
  have hu : unitPart x = xz := by apply Subtype.ext; change x.val * (3 : F3) ^ (-x.val.valuation) = x.val; simp [hv0]
  have hxz1 : ‖xz - 1‖ < 1 := by
    change ‖((xz - 1 : ℤ_[3]) : F3)‖ < 1
    rw [PadicInt.coe_sub, PadicInt.coe_one]
    exact hx
  have hdvd : (3 : ℤ_[3]) ∣ xz - 1 := (PadicInt.norm_lt_one_iff_dvd _).mp hxz1
  have hmem : xz - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact hdvd
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  have hZ : chi3Z x = 1 := by simp [chi3Z, hu, hmem]
  simp [chi3, hZ]

private lemma norm_sub_eq_one_of_dist_lt_one {x y : F3} (hx : ‖x‖ = 1) (hy : ‖y - x‖ < 1) :
    ‖y‖ = 1 := by
  refine le_antisymm ?_ ?_
  · calc ‖y‖ = ‖(y - x) + x‖ := by ring_nf
      _ ≤ max ‖y - x‖ ‖x‖ := norm_add_le_max (y - x) x
      _ ≤ 1 := max_le hy.le hx.le
  · by_contra hlt; push Not at hlt
    have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le_max (x - y) y
    rw [hx, norm_sub_rev] at h1
    exact absurd h1 (not_le_of_gt (max_lt hy hlt))

private lemma isIrreducible_of_complex {G : Type} [Group G] (σ : Representation ℂ G ℂ) :
    σ.IsIrreducible := by
  rw [Representation.IsIrreducible, isSimpleOrder_iff]
  refine ⟨⟨⊥, ⊤, fun h => ?_⟩, fun W => ?_⟩
  · have hsub : (⊥ : Submodule ℂ ℂ) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hmem : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := hsub ▸ trivial
    exact one_ne_zero ((Submodule.mem_bot ℂ).mp hmem)
  · by_cases h0 : W = ⊥
    · exact Or.inl h0
    · right; apply Subrepresentation.toSubmodule_injective
      apply le_antisymm le_top; intro z _
      have hne : ∃ w ∈ W, w ≠ 0 := by
        by_contra hall; push Not at hall; apply h0
        exact Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr hall)
      obtain ⟨w, hw, hw0⟩ := hne
      simpa [hw0] using W.toSubmodule.smul_mem (z * w⁻¹) hw

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109620.main) := by
  intro hmain
  let pi : SO2n F3 1 →* ℂˣ := chi3.comp so2ToUnit
  let ρ : Representation ℂ (SO2n F3 1) ℂ :=
    { toFun := fun g => ((pi g : ℂˣ) : ℂ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [map_mul]; ring }
  let K : Subgroup (SO2n F3 1) :=
    { carrier := {M | ‖M.1.val 0 0‖ = 1}
      one_mem' := by simp
      mul_mem' := fun {A B} hA hB => by
        change ‖(A.1.val * B.1.val) 0 0‖ = 1
        rw [Matrix.mul_apply, fin2_sum, (so2_diag A).1, zero_mul, add_zero, norm_mul, hA, hB, one_mul]
      inv_mem' := fun {A} hA => by
        have hmul : A⁻¹ * A = 1 := inv_mul_cancel A
        have h00 := congrArg (fun M : SO2n F3 1 => ‖(so2ToUnit M : F3)‖) hmul
        simp only [map_mul, map_one, Units.val_mul, Units.val_one, norm_mul, norm_one] at h00
        change ‖A⁻¹.1.val 0 0‖ * ‖A.1.val 0 0‖ = 1 at h00
        rw [hA, mul_one] at h00
        exact h00 }
  have hcont00 : Continuous (fun M : SO2n F3 1 => M.1.val 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_induced_dom)
  have hK_open : IsOpen (K : Set (SO2n F3 1)) := by
    have hS : IsOpen {x : F3 | ‖x‖ = 1} := Metric.isOpen_iff.mpr fun x hx =>
      ⟨1, one_pos, fun y hy => norm_sub_eq_one_of_dist_lt_one hx (by simpa [dist_eq_norm] using hy)⟩
    exact hS.preimage hcont00
  have hK_compact : IsCompact (K : Set (SO2n F3 1)) := by
    let emb : SO2n F3 1 → (Fin (2 * 1) → Fin (2 * 1) → F3) := fun M => M.1.val
    have hind : Topology.IsInducing emb := ⟨rfl⟩
    rw [hind.isCompact_iff]
    let B : Set (Fin (2 * 1) → Fin (2 * 1) → F3) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1
    have hBc : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    refine IsCompact.of_isClosed_subset hBc ?_ ?_
    · have himg : emb '' (K : Set (SO2n F3 1)) =
          {A : Fin (2 * 1) → Fin (2 * 1) → F3 |
            A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 * A 1 1 = 1 ∧ ‖A 0 0‖ = 1} := by
        ext A; constructor
        · rintro ⟨M, hM, rfl⟩; exact ⟨(so2_diag M).1, (so2_diag M).2.1, (so2_diag M).2.2, hM⟩
        · rintro ⟨h01, h10, h00, hn⟩
          let Am : Matrix (Fin (2 * 1)) (Fin (2 * 1)) F3 := A
          have hdet : Am.det = 1 := by
            rw [Matrix.det_fin_two]; simp [Am, h01, h10, h00]
          let invAm : Matrix (Fin (2 * 1)) (Fin (2 * 1)) F3 :=
            Matrix.of fun i j => if i = 0 ∧ j = 0 then A 1 1 else if i = 1 ∧ j = 1 then A 0 0 else 0
          let gGL : Matrix.GeneralLinearGroup (Fin (2 * 1)) F3 :=
            ⟨Am, invAm,
              by ext i j; rw [Matrix.mul_apply, fin2_sum]
                 fin_cases i <;> fin_cases j <;> simp [Am, invAm, h01, h10, h00, mul_comm],
              by ext i j; rw [Matrix.mul_apply, fin2_sum]
                 fin_cases i <;> fin_cases j <;> simp [Am, invAm, h01, h10, h00, mul_comm]⟩
          have ho : Matrix.transpose Am * splitJ F3 1 * Am = splitJ F3 1 := by
            ext i j; rw [Matrix.mul_apply, fin2_sum]
            simp only [Matrix.mul_apply, fin2_sum, Matrix.transpose_apply, splitJ, Matrix.of_apply,
              Fin.isValue]
            fin_cases i <;> fin_cases j <;> norm_num [Am, h01, h10] <;>
              simp [mul_comm, h00]
          exact ⟨⟨gGL, ho, hdet⟩, hn, rfl⟩
      rw [himg]
      have hc00 : Continuous (fun A : Fin (2 * 1) → Fin (2 * 1) → F3 => A 0 0) :=
        (continuous_apply 0).comp (continuous_apply 0)
      have hc01 : Continuous (fun A : Fin (2 * 1) → Fin (2 * 1) → F3 => A 0 1) :=
        (continuous_apply 1).comp (continuous_apply 0)
      have hc10 : Continuous (fun A : Fin (2 * 1) → Fin (2 * 1) → F3 => A 1 0) :=
        (continuous_apply 0).comp (continuous_apply 1)
      have hc11 : Continuous (fun A : Fin (2 * 1) → Fin (2 * 1) → F3 => A 1 1) :=
        (continuous_apply 1).comp (continuous_apply 1)
      exact (isClosed_eq hc01 continuous_const).inter <| (isClosed_eq hc10 continuous_const).inter <|
        (isClosed_eq (hc00.mul hc11) continuous_const).inter (isClosed_eq hc00.norm continuous_const)
    · rintro A ⟨M, hM, rfl⟩ i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd := so2_diag M
      fin_cases i <;> fin_cases j
      · exact (hM : ‖M.1.val 0 0‖ = 1).le
      · simp [emb, hd.1]
      · simp [emb, hd.2.1]
      · have h1 := congrArg norm hd.2.2
        rw [norm_mul, (hM : ‖M.1.val 0 0‖ = 1), one_mul, norm_one] at h1
        exact h1.le
  have hker_open : IsOpen {g : SO2n F3 1 | pi g = 1} := by
    have hU : IsOpen {g : SO2n F3 1 | ‖g.1.val 0 0 - 1‖ < 1} :=
      (Metric.isOpen_ball (x := (1 : F3)) (ε := 1)).preimage hcont00
    rw [isOpen_iff_mem_nhds]; intro g hg
    have hmem1 : (1 : SO2n F3 1) ∈ {g : SO2n F3 1 | ‖g.1.val 0 0 - 1‖ < 1} := by
      change ‖(1 : F3) - 1‖ < 1; rw [sub_self, norm_zero]; exact one_pos
    have hnhds : (fun x : SO2n F3 1 => g⁻¹ * x) ⁻¹' {g : SO2n F3 1 | ‖g.1.val 0 0 - 1‖ < 1} ∈ 𝓝 g := by
      refine IsOpen.mem_nhds ?_ (by simp only [Set.mem_preimage, inv_mul_cancel]; exact hmem1)
      have hmul_cont : Continuous (fun x : SO2n F3 1 => g⁻¹ * x) :=
        continuous_induced_rng.mpr (Continuous.matrix_mul continuous_const continuous_induced_dom)
      exact hU.preimage hmul_cont
    refine Filter.mem_of_superset hnhds fun x hx => ?_
    have hpx : pi (g⁻¹ * x) = 1 := chi3_of_norm_sub_lt_one hx
    rw [map_mul, map_inv, hg, inv_one, one_mul] at hpx
    exact hpx
  have hρ_irr : ρ.IsIrreducible := isIrreducible_of_complex ρ
  have hρ_adm : IsAdmissible ρ := by
    refine ⟨fun v => ?_, fun _ _ _ => inferInstance⟩
    by_cases hv : v = 0
    · subst hv
      have heq : {g : SO2n F3 1 | ρ g 0 = 0} = Set.univ := by
        ext g; simp only [Set.mem_ofPred_eq, map_zero, Set.mem_univ]
      rw [heq]; exact isOpen_univ
    · have : {g : SO2n F3 1 | ρ g v = v} = {g : SO2n F3 1 | pi g = 1} := by
        ext g
        change ((pi g : ℂˣ) : ℂ) * v = v ↔ pi g = 1
        rw [mul_left_eq_self₀, or_iff_left hv]; exact Units.val_eq_one
      rw [this]; exact hker_open
  let H := SO2nSub F3 1 (by omega)
  let ρ' : Representation ℂ H ℂ := ρ.comp H.subtype
  have hρ'_irr : ρ'.IsIrreducible := isIrreducible_of_complex ρ'
  have hρ'_adm : IsAdmissible ρ' :=
    ⟨fun v => (hρ_adm.1 v).preimage continuous_subtype_val, fun _ _ _ => inferInstance⟩
  have hKH : Nontrivial (fixedSubspace ρ' (K.subgroupOf H)) := by
    refine ⟨⟨⟨1, fun k _ => ?_⟩, ⟨0, fun _ _ => by simp⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    have hk := k.2
    change Matrix.mulVec k.1.1.val (ePlus F3 1 (by omega)) = ePlus F3 1 (by omega) at hk
    have hk0 := congr_fun hk 0
    rw [Matrix.mulVec, dotProduct, fin2_sum] at hk0
    simp only [ePlus, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceSub,
      ↓reduceIte, mul_one, or_true, true_or] at hk0
    rw [(so2_diag k.1).1, add_zero] at hk0
    have hunit1 : so2ToUnit k.1 = 1 := by ext; exact hk0
    simp [ρ', ρ, pi, hunit1]
  have hG_not := hmain 3 F3 1 (by omega) ℂ ρ hρ_irr hρ_adm hρ'_irr hρ'_adm K hK_compact hK_open hKH
  let gGL : Matrix.GeneralLinearGroup (Fin (2 * 1)) F3 := ⟨-1, -1, by simp, by simp⟩
  let g : SO2n F3 1 := ⟨gGL, by simp [gGL], by simp [gGL, Matrix.det_fin_two]⟩
  have hgK : g ∈ K := by change ‖(-1 : F3)‖ = 1; simp
  have hpg : pi g = -1 := by
    have hgU : so2ToUnit g = -1 := by ext; simp [so2ToUnit, g, gGL]
    simp [pi, hgU, chi3_neg_one]
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, hne⟩ := hG_not
  have hv0 : v = 0 := by
    have h1 := hv g hgK; dsimp [ρ] at h1; rw [hpg] at h1; push_cast at h1
    have h2 : (2 : ℂ) * v = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hw0 : w = 0 := by
    have h1 := hw g hgK; dsimp [ρ] at h1; rw [hpg] at h1; push_cast at h1
    have h2 : (2 : ℂ) * w = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply hne; ext; exact hv0.trans hw0.symm

end
