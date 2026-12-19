import OMAStatements.S_mo_145942

namespace OMA.P_mo_145942

private abbrev R := MvPolynomial (Fin 2) ℂ
private abbrev K := FractionRing R
private abbrev Γℝ := WithZero (Multiplicative ℝ)
private abbrev ΓLex := WithZero (Multiplicative (Lex (Fin 2 → ℤ)))

private noncomputable def wt (m : Fin 2 →₀ ℕ) : ℝ :=
  (m 0 : ℝ) + (m 1 : ℝ) * Real.sqrt 2

private lemma int_add_sqrt_two_eq_zero {a b : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hrat : Real.sqrt 2 = ((-a : ℤ) : ℝ) / (b : ℝ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨(-a : ℚ) / (b : ℚ), by push_cast; simpa using hrat.symm⟩

private lemma wt_zero : wt 0 = 0 := by
  simp [wt]

private lemma wt_add (m₁ m₂ : Fin 2 →₀ ℕ) : wt (m₁ + m₂) = wt m₁ + wt m₂ := by
  simp only [wt, Finsupp.add_apply, Nat.cast_add]
  ring

private lemma wt_injective : Function.Injective wt := by
  intro m₁ m₂ h
  have h0 : (((m₁ 0 : ℤ) - (m₂ 0 : ℤ) : ℤ) : ℝ) +
      (((m₁ 1 : ℤ) - (m₂ 1 : ℤ) : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
    simp only [wt] at h
    push_cast
    linarith
  obtain ⟨h00, h11⟩ := int_add_sqrt_two_eq_zero h0
  ext i
  fin_cases i
  · exact Int.ofNat.inj (sub_eq_zero.mp h00)
  · exact Int.ofNat.inj (sub_eq_zero.mp h11)

private noncomputable def degWt (p : R) (hp : p ≠ 0) : ℝ :=
  p.support.sup' (MvPolynomial.support_nonempty.mpr hp) wt

private lemma exists_mem_support_eq_degWt {p : R} (hp : p ≠ 0) :
    ∃ m ∈ p.support, wt m = degWt p hp := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hp) wt
  exact ⟨m, hm, heq.symm⟩

private lemma wt_le_degWt {p : R} (hp : p ≠ 0) {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    wt m ≤ degWt p hp :=
  Finset.le_sup' wt hm

private lemma degWt_mul {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) :
    degWt (p * q) (mul_ne_zero hp hq) = degWt p hp + degWt q hq := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hcoeff : (p * q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hb : b ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hmab : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [← hmab, wt_add]
    exact add_le_add (wt_le_degWt hp ha) (wt_le_degWt hq hb)
  · obtain ⟨a₀, ha₀, hwa₀⟩ := exists_mem_support_eq_degWt hp
    obtain ⟨b₀, hb₀, hwb₀⟩ := exists_mem_support_eq_degWt hq
    have hmem : a₀ + b₀ ∈ (p * q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (a₀, b₀)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha₀)
          (MvPolynomial.mem_support_iff.mp hb₀)
      · intro x hx hne
        by_contra hmul
        have hx1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul)
        have hx2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul)
        have hsum : x.1 + x.2 = a₀ + b₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h1 : wt x.1 ≤ wt a₀ := hwa₀.symm ▸ wt_le_degWt hp hx1
        have h2 : wt x.2 ≤ wt b₀ := hwb₀.symm ▸ wt_le_degWt hq hx2
        have hwt : wt x.1 + wt x.2 = wt a₀ + wt b₀ := by
          rw [← wt_add, hsum, wt_add]
        have heq1 : x.1 = a₀ := wt_injective (by linarith)
        have heq2 : x.2 = b₀ := wt_injective (by linarith)
        exact hne (Prod.ext heq1 heq2)
      · intro hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
        exact (hnot rfl).elim
    calc degWt p hp + degWt q hq
        = wt a₀ + wt b₀ := by rw [hwa₀, hwb₀]
      _ = wt (a₀ + b₀) := (wt_add a₀ b₀).symm
      _ ≤ degWt (p * q) (mul_ne_zero hp hq) := wt_le_degWt (mul_ne_zero hp hq) hmem

private noncomputable def vPoly : Valuation R Γℝ where
  toFun p := if hp : p = 0 then 0 else WithZero.coe (Multiplicative.ofAdd (degWt p hp))
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : R) ≠ 0 := one_ne_zero
    simp only [h1, ↓reduceDIte]
    have hdeg : degWt (1 : R) h1 = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m hm => ?_
        have : m = 0 := by
          have := MvPolynomial.mem_support_iff.mp hm
          simp [MvPolynomial.coeff_one] at this
          exact this.symm
        simp [this, wt_zero]
      · have h0 : (0 : Fin 2 →₀ ℕ) ∈ (1 : R).support := by
          simp
        simpa [wt_zero] using wt_le_degWt h1 h0
    simp [hdeg]
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    have hpq : p * q ≠ 0 := mul_ne_zero hp hq
    simp only [hp, hq, hpq, ↓reduceDIte]
    rw [degWt_mul hp hq, ofAdd_add, WithZero.coe_mul]
  map_add_le_max' p q := by
    by_cases hpq : p + q = 0
    · simp [hpq]
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp only [hp, hq, hpq, ↓reduceDIte]
    have hle : degWt (p + q) hpq ≤ max (degWt p hp) (degWt q hq) := by
      refine Finset.sup'_le _ _ fun m hm => ?_
      have hne : p.coeff m + q.coeff m ≠ 0 := by
        simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] using hm
      by_cases hpm : p.coeff m = 0
      · have hqm : m ∈ q.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; exact hne (by simp [hpm, h0])
        exact le_max_of_le_right (wt_le_degWt hq hqm)
      · exact le_max_of_le_left (wt_le_degWt hp (MvPolynomial.mem_support_iff.mpr hpm))
    rw [le_max_iff] at hle ⊢
    rcases hle with h | h
    · left; exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)
    · right; exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

private lemma vPoly_eq_zero_iff (p : R) : vPoly p = 0 ↔ p = 0 := by
  change (if hp : p = 0 then (0 : Γℝ) else WithZero.coe (Multiplicative.ofAdd (degWt p hp))) = 0 ↔ _
  by_cases hp : p = 0
  · simp [hp]
  · simp [hp]

private lemma vPoly_C {c : ℂ} (hc : c ≠ 0) : vPoly (MvPolynomial.C c) = 1 := by
  have hne : (MvPolynomial.C c : R) ≠ 0 := MvPolynomial.C_ne_zero.mpr hc
  change (if hp : (MvPolynomial.C c : R) = 0 then (0 : Γℝ)
    else WithZero.coe (Multiplicative.ofAdd (degWt (MvPolynomial.C c) hp))) = 1
  simp only [hne, ↓reduceDIte]
  have hdeg : degWt (MvPolynomial.C c : R) hne = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun m hm => ?_
      have : m = 0 := by
        by_contra hm0
        have := MvPolynomial.mem_support_iff.mp hm
        simp [MvPolynomial.coeff_C, Ne.symm hm0] at this
      simp [this, wt_zero]
    · have h0 : (0 : Fin 2 →₀ ℕ) ∈ (MvPolynomial.C c : R).support := by
        simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hc]
      simpa [wt_zero] using wt_le_degWt hne h0
  simp [hdeg]

private lemma vPoly_X (i : Fin 2) :
    vPoly (MvPolynomial.X i) = WithZero.coe (Multiplicative.ofAdd (wt (Finsupp.single i 1))) := by
  have hne : (MvPolynomial.X i : R) ≠ 0 := MvPolynomial.X_ne_zero i
  change (if hp : (MvPolynomial.X i : R) = 0 then (0 : Γℝ)
    else WithZero.coe (Multiplicative.ofAdd (degWt (MvPolynomial.X i) hp))) = _
  simp only [hne, ↓reduceDIte]
  congr 2
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have : m = Finsupp.single i 1 := by
      by_contra h
      have := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_X] at this
      exact this (if_neg (Ne.symm h))
    simp [this]
  · have hmem : Finsupp.single i 1 ∈ (MvPolynomial.X i : R).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X]
      simp
    exact wt_le_degWt hne hmem

private lemma hS_supp : nonZeroDivisors R ≤ vPoly.supp.primeCompl := by
  intro p hp
  change vPoly p ≠ 0
  rw [ne_eq, vPoly_eq_zero_iff]
  exact nonZeroDivisors.ne_zero hp

private noncomputable def v : Valuation K Γℝ :=
  vPoly.extendToLocalization hS_supp K

private lemma v_algebraMap (p : R) : v (algebraMap R K p) = vPoly p :=
  Valuation.extendToLocalization_apply_map_apply vPoly hS_supp K p

private lemma v_isTrivialOn : v.IsTrivialOn ℂ := by
  refine ⟨fun c hc => ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ R K c]
  change v (algebraMap R K (MvPolynomial.C c)) = 1
  rw [v_algebraMap, vPoly_C hc]

private noncomputable def x0 : K := algebraMap R K (MvPolynomial.X 0)
private noncomputable def x1 : K := algebraMap R K (MvPolynomial.X 1)

private lemma v_x0 : v x0 = WithZero.coe (Multiplicative.ofAdd (1 : ℝ)) := by
  simp [x0, v_algebraMap, vPoly_X, wt]

private lemma v_x1 : v x1 = WithZero.coe (Multiplicative.ofAdd (Real.sqrt 2)) := by
  simp [x1, v_algebraMap, vPoly_X, wt]

private lemma x0_ne_zero : x0 ≠ 0 := by
  intro h
  have := congrArg v h
  simp [v_x0] at this

private lemma x1_ne_zero : x1 ≠ 0 := by
  intro h
  have := congrArg v h
  simp [v_x1] at this

private lemma v_zpow_pair (a b : ℤ) :
    v (x0 ^ a * x1 ^ b) =
      WithZero.coe (Multiplicative.ofAdd ((a : ℝ) + (b : ℝ) * Real.sqrt 2)) := by
  rw [map_mul, map_zpow₀, map_zpow₀, v_x0, v_x1]
  rw [← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul]
  congr 1
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  congr 1
  simp [zsmul_eq_mul]

private lemma v_eq_int_comb {x : K} (hx : x ≠ 0) :
    ∃ a b : ℤ, v x = WithZero.coe (Multiplicative.ofAdd ((a : ℝ) + (b : ℝ) * Real.sqrt 2)) := by
  obtain ⟨⟨p, ⟨q, hq⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    intro hp
    apply hx
    subst hp
    simp
  have hmk := Valuation.extendToLocalization_mk' vPoly hS_supp K p ⟨q, hq⟩
  change v (IsLocalization.mk' K p ⟨q, hq⟩) = vPoly p * (vPoly q)⁻¹ at hmk
  obtain ⟨m, _, hwm⟩ := exists_mem_support_eq_degWt hp0
  obtain ⟨n, _, hwn⟩ := exists_mem_support_eq_degWt hq0
  refine ⟨(m 0 : ℤ) - (n 0 : ℤ), (m 1 : ℤ) - (n 1 : ℤ), ?_⟩
  rw [hmk]
  have hvp : vPoly p = WithZero.coe (Multiplicative.ofAdd (degWt p hp0)) := by
    change (if h : p = 0 then (0 : Γℝ) else WithZero.coe (Multiplicative.ofAdd (degWt p h))) = _
    simp [hp0]
  have hvq : vPoly q = WithZero.coe (Multiplicative.ofAdd (degWt q hq0)) := by
    change (if h : q = 0 then (0 : Γℝ) else WithZero.coe (Multiplicative.ofAdd (degWt q h))) = _
    simp [hq0]
  rw [hvp, hvq, ← WithZero.coe_inv, ← WithZero.coe_mul, ← ofAdd_neg, ← ofAdd_add]
  congr 2
  rw [← hwm, ← hwn]
  simp only [wt]
  push_cast
  ring

private noncomputable def uOf (f : Fin 2 → ℤ) : Γℝˣ :=
  Units.mk0 (WithZero.coe (Multiplicative.ofAdd ((f 0 : ℝ) + (f 1 : ℝ) * Real.sqrt 2)))
    WithZero.coe_ne_zero

private lemma uOf_mem_valueGroup (f : Fin 2 → ℤ) :
    uOf f ∈ MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom := by
  apply MonoidWithZeroHom.mem_valueGroup
  refine ⟨x0 ^ (f 0) * x1 ^ (f 1), ?_⟩
  simpa [uOf] using v_zpow_pair (f 0) (f 1)

private noncomputable def phi :
    (Fin 2 → ℤ) →+ Additive (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) where
  toFun f := Additive.ofMul ⟨uOf f, uOf_mem_valueGroup f⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [uOf]
  map_add' f g := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp only [toMul_ofMul, toMul_add, Subgroup.coe_mul, Units.val_mul, uOf, Units.val_mk0,
      ← WithZero.coe_mul, ← ofAdd_add, Pi.add_apply]
    congr 2
    push_cast
    ring

private lemma phi_bijective : Function.Bijective phi := by
  constructor
  · intro f g h
    have hval : (uOf f : Γℝ) = (uOf g : Γℝ) := by
      have h1 := congrArg (fun z => ((Additive.toMul z : MonoidWithZeroHom.valueGroup
        v.toMonoidWithZeroHom) : Γℝˣ).val) h
      simpa [phi] using h1
    simp only [uOf, Units.val_mk0, WithZero.coe_inj, EmbeddingLike.apply_eq_iff_eq] at hval
    have h0 : ((f 0 - g 0 : ℤ) : ℝ) + ((f 1 - g 1 : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
      push_cast; linarith
    obtain ⟨h00, h11⟩ := int_add_sqrt_two_eq_zero h0
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h00
    · exact sub_eq_zero.mp h11
  · intro y
    let S : Subgroup Γℝˣ :=
      { carrier := {u | ∃ f : Fin 2 → ℤ, uOf f = u}
        one_mem' := ⟨0, by apply Units.ext; simp [uOf]⟩
        mul_mem' := by
          rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
          refine ⟨f + g, ?_⟩
          apply Units.ext
          simp only [uOf, Units.val_mul, Units.val_mk0, ← WithZero.coe_mul,
            ← ofAdd_add, Pi.add_apply]
          congr 2; push_cast; ring
        inv_mem' := by
          rintro _ ⟨f, rfl⟩
          refine ⟨-f, ?_⟩
          apply Units.ext
          simp only [uOf, Units.val_inv_eq_inv_val, Units.val_mk0, ← WithZero.coe_inv,
            ← ofAdd_neg, Pi.neg_apply]
          congr 2; push_cast; ring }
    have hle : MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ S := by
      rw [MonoidWithZeroHom.valueGroup_def, Subgroup.closure_le]
      intro u hu
      obtain ⟨x, hx⟩ := hu
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        have : (u : Γℝ) = 0 := by simpa using hx.symm
        exact u.ne_zero this
      obtain ⟨a, b, hab⟩ := v_eq_int_comb hx0
      refine ⟨![a, b], ?_⟩
      apply Units.ext
      change WithZero.coe (Multiplicative.ofAdd ((a : ℝ) + (b : ℝ) * Real.sqrt 2)) = (u : Γℝ)
      rw [← hab]
      exact hx
    obtain ⟨f, hf⟩ := hle (Additive.toMul y).2
    refine ⟨f, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    exact hf

private lemma rank_valueGroup_eq_two :
    Module.rank ℤ (Additive (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom)) = (2 : ℕ) := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] Additive (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
    (AddEquiv.ofBijective phi phi_bijective).toIntLinearEquiv
  rw [← e.rank_eq, rank_fun']
  simp

private lemma lex_fin2_pos_iff (g : Lex (Fin 2 → ℤ)) :
    (0 : Lex (Fin 2 → ℤ)) < g ↔
      0 < ofLex g 0 ∨ (ofLex g 0 = 0 ∧ 0 < ofLex g 1) := by
  constructor
  · intro h
    obtain ⟨i, hi_eq, hi_lt⟩ := h
    fin_cases i
    · left; exact hi_lt
    · right
      refine ⟨?_, hi_lt⟩
      exact (hi_eq 0 (by decide)).symm
  · rintro (h0 | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj => absurd hj (by omega), h0⟩
    · refine ⟨1, fun j hj => ?_, h1⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact h0.symm

private lemma lex_fin2_lt_iff (g h : Lex (Fin 2 → ℤ)) :
    g < h ↔ ofLex g 0 < ofLex h 0 ∨ (ofLex g 0 = ofLex h 0 ∧ ofLex g 1 < ofLex h 1) := by
  constructor
  · intro hlt
    obtain ⟨i, hi_eq, hi_lt⟩ := hlt
    fin_cases i
    · left; exact hi_lt
    · right
      exact ⟨hi_eq 0 (by decide), hi_lt⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj => absurd hj (by omega), h0⟩
    · refine ⟨1, fun j hj => ?_, h1⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact h0

private lemma lex_fin2_ext {g h : Lex (Fin 2 → ℤ)}
    (h0 : ofLex g 0 = ofLex h 0) (h1 : ofLex g 1 = ofLex h 1) : g = h := by
  apply ofLex.injective
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma exists_least_pos_of_sub_closed (H : Set (Lex (Fin 2 → ℤ)))
    (hneg : ∀ g ∈ H, -g ∈ H)
    (hsub : ∀ g ∈ H, ∀ h ∈ H, g - h ∈ H)
    (hne : ∃ g ∈ H, (0 : Lex (Fin 2 → ℤ)) < g) :
    ∃ g₀ ∈ H, (0 : Lex (Fin 2 → ℤ)) < g₀ ∧ ∀ h ∈ H, (0 : Lex (Fin 2 → ℤ)) < h → g₀ ≤ h := by
  classical
  by_cases hcase : ∃ g ∈ H, ofLex g 0 = 0 ∧ ofLex g 1 ≠ 0
  · obtain ⟨g, hgH, hg0, hg1⟩ := hcase
    have hex : ∃ k : ℕ, 0 < k ∧ toLex (![(0 : ℤ), (k : ℤ)]) ∈ H := by
      rcases lt_or_gt_of_ne hg1 with hlt | hgt
      · refine ⟨(-ofLex g 1).toNat, by omega, ?_⟩
        have heq : toLex (![(0 : ℤ), ((-ofLex g 1).toNat : ℤ)]) = -g := by
          refine lex_fin2_ext ?_ ?_
          · change (0 : ℤ) = -ofLex g 0; omega
          · change ((-ofLex g 1).toNat : ℤ) = -ofLex g 1; omega
        rw [heq]
        exact hneg g hgH
      · refine ⟨(ofLex g 1).toNat, by omega, ?_⟩
        have heq : toLex (![(0 : ℤ), ((ofLex g 1).toNat : ℤ)]) = g := by
          refine lex_fin2_ext ?_ ?_
          · change (0 : ℤ) = ofLex g 0; omega
          · change ((ofLex g 1).toNat : ℤ) = ofLex g 1; omega
        rw [heq]
        exact hgH
    let k₀ := Nat.find hex
    obtain ⟨hk₀_pos, hk₀_mem⟩ := Nat.find_spec hex
    refine ⟨toLex (![(0 : ℤ), (k₀ : ℤ)]), hk₀_mem, ?_, ?_⟩
    · rw [lex_fin2_pos_iff]
      right
      exact ⟨rfl, Int.natCast_pos.mpr hk₀_pos⟩
    · intro h hhH hhpos
      rw [lex_fin2_pos_iff] at hhpos
      rcases hhpos with h0 | ⟨h0, h1⟩
      · exact le_of_lt ((lex_fin2_lt_iff _ _).mpr (Or.inl h0))
      · have hle : k₀ ≤ (ofLex h 1).toNat := by
          apply Nat.find_min' hex
          refine ⟨by omega, ?_⟩
          have heq : toLex (![(0 : ℤ), ((ofLex h 1).toNat : ℤ)]) = h := by
            refine lex_fin2_ext ?_ ?_
            · change (0 : ℤ) = ofLex h 0; omega
            · change ((ofLex h 1).toNat : ℤ) = ofLex h 1; omega
          rw [heq]
          exact hhH
        by_cases heq1 : (k₀ : ℤ) = ofLex h 1
        · have heq : toLex (![(0 : ℤ), (k₀ : ℤ)]) = h :=
            lex_fin2_ext (by change (0 : ℤ) = ofLex h 0; omega)
              (by change (k₀ : ℤ) = ofLex h 1; exact heq1)
          exact le_of_eq heq
        · refine le_of_lt ((lex_fin2_lt_iff _ _).mpr (Or.inr ⟨h0.symm, ?_⟩))
          change (k₀ : ℤ) < ofLex h 1
          omega
  · push Not at hcase
    have hex : ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, toLex (![(k : ℤ), b]) ∈ H := by
      obtain ⟨g, hgH, hgpos⟩ := hne
      rw [lex_fin2_pos_iff] at hgpos
      rcases hgpos with h0 | ⟨h0, h1⟩
      · refine ⟨(ofLex g 0).toNat, by omega, ofLex g 1, ?_⟩
        have heq : toLex (![((ofLex g 0).toNat : ℤ), ofLex g 1]) = g := by
          refine lex_fin2_ext ?_ ?_
          · change ((ofLex g 0).toNat : ℤ) = ofLex g 0; omega
          · rfl
        rw [heq]
        exact hgH
      · exact absurd (hcase g hgH h0) (ne_of_gt h1)
    let k₀ := Nat.find hex
    obtain ⟨hk₀_pos, b₀, hb₀_mem⟩ := Nat.find_spec hex
    let g₀ : Lex (Fin 2 → ℤ) := toLex (![(k₀ : ℤ), b₀])
    refine ⟨g₀, hb₀_mem, ?_, ?_⟩
    · rw [lex_fin2_pos_iff]
      left
      exact Int.natCast_pos.mpr hk₀_pos
    · intro h hhH hhpos
      rw [lex_fin2_pos_iff] at hhpos
      rcases hhpos with h0 | ⟨h0, h1⟩
      · have hle : k₀ ≤ (ofLex h 0).toNat := by
          apply Nat.find_min' hex
          refine ⟨by omega, ofLex h 1, ?_⟩
          have heq : toLex (![((ofLex h 0).toNat : ℤ), ofLex h 1]) = h := by
            refine lex_fin2_ext ?_ ?_
            · change ((ofLex h 0).toNat : ℤ) = ofLex h 0; omega
            · rfl
          rw [heq]
          exact hhH
        by_cases heq0 : (k₀ : ℤ) = ofLex h 0
        · have hd0 : ofLex (h - g₀) 0 = 0 := by
            change ofLex h 0 - (k₀ : ℤ) = 0
            omega
          have hd1 : ofLex (h - g₀) 1 = 0 := hcase (h - g₀) (hsub h hhH g₀ hb₀_mem) hd0
          have heq : g₀ = h :=
            lex_fin2_ext heq0 (by
              change b₀ = ofLex h 1
              have : ofLex h 1 - b₀ = 0 := hd1
              omega)
          exact le_of_eq heq
        · refine le_of_lt ((lex_fin2_lt_iff _ _).mpr (Or.inl ?_))
          change (k₀ : ℤ) < ofLex h 0
          omega
      · exact absurd (hcase h hhH h0) (ne_of_gt h1)

end OMA.P_mo_145942

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145942.main) := by
  intro hmain
  obtain ⟨w, hw⟩ :=
    hmain ℂ 2 (by omega) OMA.P_mo_145942.Γℝ OMA.P_mo_145942.v
      OMA.P_mo_145942.v_isTrivialOn OMA.P_mo_145942.rank_valueGroup_eq_two
  have hw_lt : ∀ x y : OMA.P_mo_145942.K,
      OMA.P_mo_145942.v x < OMA.P_mo_145942.v y ↔ w x < w y := by
    intro x y
    simp only [lt_iff_le_not_ge, hw x y, hw y x]
  have hw_ne_zero : ∀ x : OMA.P_mo_145942.K, x ≠ 0 → w x ≠ 0 := by
    intro x hx h0
    have : w (1 : OMA.P_mo_145942.K) = 0 := by
      have := congrArg (· * w x⁻¹) h0
      rw [← map_mul, mul_inv_cancel₀ hx, zero_mul] at this
      exact this
    rw [map_one] at this
    exact one_ne_zero this
  let H : Set (Lex (Fin 2 → ℤ)) :=
    {g | ∃ x : OMA.P_mo_145942.K, x ≠ 0 ∧ w x = WithZero.coe (Multiplicative.ofAdd g)}
  have hneg : ∀ g ∈ H, -g ∈ H := by
    rintro g ⟨x, hx, hwx⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    rw [map_inv₀, hwx, ← WithZero.coe_inv, ← ofAdd_neg]
  have hsub : ∀ g ∈ H, ∀ h ∈ H, g - h ∈ H := by
    rintro g ⟨x, hx, hwx⟩ h ⟨y, hy, hwy⟩
    refine ⟨x / y, div_ne_zero hx hy, ?_⟩
    rw [map_div₀, hwx, hwy, ← WithZero.coe_div, ← ofAdd_sub]
  have hne : ∃ g ∈ H, (0 : Lex (Fin 2 → ℤ)) < g := by
    have hv1 : (1 : OMA.P_mo_145942.Γℝ) < OMA.P_mo_145942.v OMA.P_mo_145942.x0 := by
      rw [OMA.P_mo_145942.v_x0]
      exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr zero_lt_one)
    have hw1 : (1 : OMA.P_mo_145942.ΓLex) < w OMA.P_mo_145942.x0 := by
      have := (hw_lt 1 OMA.P_mo_145942.x0).mp (by simpa using hv1)
      simpa using this
    obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp (hw_ne_zero _ OMA.P_mo_145942.x0_ne_zero)
    refine ⟨Multiplicative.toAdd u, ⟨OMA.P_mo_145942.x0, OMA.P_mo_145942.x0_ne_zero, ?_⟩, ?_⟩
    · simpa using hu.symm
    · rw [← hu] at hw1
      exact Multiplicative.ofAdd_lt.mp (WithZero.coe_lt_coe.mp (by simpa using hw1))
  obtain ⟨g₀, ⟨x₀, hx₀, hwx₀⟩, hg₀_pos, hg₀_min⟩ :=
    OMA.P_mo_145942.exists_least_pos_of_sub_closed H hneg hsub hne
  have hw1_x₀ : (1 : OMA.P_mo_145942.ΓLex) < w x₀ := by
    rw [hwx₀]
    exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr hg₀_pos)
  have hv1_x₀ : (1 : OMA.P_mo_145942.Γℝ) < OMA.P_mo_145942.v x₀ := by
    have := (hw_lt 1 x₀).mpr (by simpa using hw1_x₀)
    simpa using this
  obtain ⟨a, b, hab⟩ := OMA.P_mo_145942.v_eq_int_comb hx₀
  have hpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    rw [hab] at hv1_x₀
    exact Multiplicative.ofAdd_lt.mp (WithZero.coe_lt_coe.mp (by simpa using hv1_x₀))
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let a' : ℤ := 2 * b - a
  let b' : ℤ := a - b
  have hident : (a' : ℝ) + (b' : ℝ) * Real.sqrt 2 =
      ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (Real.sqrt 2 - 1) := by
    simp only [a', b']
    push_cast
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(b : ℝ) * hsq
  have hpos' : (0 : ℝ) < (a' : ℝ) + (b' : ℝ) * Real.sqrt 2 := by
    rw [hident]
    exact mul_pos hpos (by linarith)
  have hlt' : (a' : ℝ) + (b' : ℝ) * Real.sqrt 2 < (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    rw [hident]
    nlinarith
  let x₁ : OMA.P_mo_145942.K := OMA.P_mo_145942.x0 ^ a' * OMA.P_mo_145942.x1 ^ b'
  have hx₁ : x₁ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero a' OMA.P_mo_145942.x0_ne_zero)
      (zpow_ne_zero b' OMA.P_mo_145942.x1_ne_zero)
  have hv_x₁ : OMA.P_mo_145942.v x₁ =
      WithZero.coe (Multiplicative.ofAdd ((a' : ℝ) + (b' : ℝ) * Real.sqrt 2)) :=
    OMA.P_mo_145942.v_zpow_pair a' b'
  have hv1_x₁ : (1 : OMA.P_mo_145942.Γℝ) < OMA.P_mo_145942.v x₁ := by
    rw [hv_x₁]
    exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr hpos')
  have hv_x₁_lt : OMA.P_mo_145942.v x₁ < OMA.P_mo_145942.v x₀ := by
    rw [hv_x₁, hab]
    exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr hlt')
  have hw1_x₁ : (1 : OMA.P_mo_145942.ΓLex) < w x₁ := by
    have := (hw_lt 1 x₁).mp (by simpa using hv1_x₁)
    simpa using this
  have hw_x₁_lt : w x₁ < w x₀ := (hw_lt x₁ x₀).mp hv_x₁_lt
  obtain ⟨u₁, hu₁⟩ := WithZero.ne_zero_iff_exists.mp (hw_ne_zero x₁ hx₁)
  let g₁ : Lex (Fin 2 → ℤ) := Multiplicative.toAdd u₁
  have hg₁_mem : g₁ ∈ H := ⟨x₁, hx₁, by simpa [g₁] using hu₁.symm⟩
  have hg₁_pos : (0 : Lex (Fin 2 → ℤ)) < g₁ := by
    rw [← hu₁] at hw1_x₁
    exact Multiplicative.ofAdd_lt.mp (WithZero.coe_lt_coe.mp (by simpa [g₁] using hw1_x₁))
  have hg₁_lt : g₁ < g₀ := by
    rw [← hu₁, hwx₀] at hw_x₁_lt
    exact Multiplicative.ofAdd_lt.mp (WithZero.coe_lt_coe.mp (by simpa [g₁] using hw_x₁_lt))
  exact not_lt_of_ge (hg₀_min g₁ hg₁_mem hg₁_pos) hg₁_lt
