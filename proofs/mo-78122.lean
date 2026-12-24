import OMAStatements.S_mo_78122

open OMA.S_mo_78122
open scoped MonoidAlgebra

namespace OMA.P_mo_78122

abbrev GL2 (ℓ : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)

private lemma exists_prime_gt_and_dvd_succ (p n : ℕ) (hp : p.Prime) :
    ∃ ℓ > n, ℓ.Prime ∧ p ∣ ℓ + 1 := by
  have hcop : (p - 1).Coprime p := by
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨ℓ, hℓn, hℓp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n hp.ne_zero hcop
  refine ⟨ℓ, hℓn, hℓp, ?_⟩
  have h2 : ℓ + 1 ≡ p - 1 + 1 [MOD p] := hmod.add_right 1
  rw [Nat.sub_add_cancel hp.one_lt.le] at h2
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h2)

private noncomputable def primeSeq (p : ℕ) (hp : p.Prime) : ℕ → ℕ
  | 0 => Classical.choose (exists_prime_gt_and_dvd_succ p 2 hp)
  | i + 1 => Classical.choose (exists_prime_gt_and_dvd_succ p ((primeSeq p hp i) ^ 4) hp)

private lemma primeSeq_spec (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (primeSeq p hp i).Prime ∧ p ∣ primeSeq p hp i + 1 ∧ 3 ≤ primeSeq p hp i := by
  cases i with
  | zero =>
    have h := Classical.choose_spec (exists_prime_gt_and_dvd_succ p 2 hp)
    exact ⟨h.2.1, h.2.2, h.1⟩
  | succ i =>
    have h := Classical.choose_spec (exists_prime_gt_and_dvd_succ p ((primeSeq p hp i) ^ 4) hp)
    have h3 : 3 ≤ primeSeq p hp i := (primeSeq_spec p hp i).2.2
    have hpow : 2 ≤ (primeSeq p hp i) ^ 4 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left h3 4)
    have hgt : (primeSeq p hp i) ^ 4 < primeSeq p hp (i + 1) := h.1
    exact ⟨h.2.1, h.2.2, by omega⟩

private lemma primeSeq_gt_pow4 (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (primeSeq p hp i) ^ 4 < primeSeq p hp (i + 1) :=
  (Classical.choose_spec (exists_prime_gt_and_dvd_succ p ((primeSeq p hp i) ^ 4) hp)).1

private def transvectionUpper {ℓ : ℕ} (b : ZMod ℓ) : GL2 ℓ where
  val := !![1, b; 0, 1]
  inv := !![1, -b; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private def transvectionLower {ℓ : ℕ} (c : ZMod ℓ) : GL2 ℓ where
  val := !![1, 0; c, 1]
  inv := !![1, 0; -c, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private def scaleMat {ℓ : ℕ} (a : (ZMod ℓ)ˣ) : GL2 ℓ where
  val := !![(a : ZMod ℓ), 0; 0, 1]
  inv := !![((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ), 0; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma card_le_GL2 (ℓ : ℕ) [NeZero ℓ] : ℓ ≤ Fintype.card (GL2 ℓ) := by
  have hinj : Function.Injective (transvectionUpper (ℓ := ℓ)) := by
    intro a b hab
    have h := congr_arg (fun g : GL2 ℓ => g.val 0 1) hab
    simpa [transvectionUpper] using h
  calc ℓ = Fintype.card (ZMod ℓ) := (ZMod.card ℓ).symm
    _ ≤ Fintype.card (GL2 ℓ) := Fintype.card_le_of_injective _ hinj

private lemma card_GL2_le (ℓ : ℕ) [NeZero ℓ] : Fintype.card (GL2 ℓ) ≤ ℓ ^ 4 := by
  have hinj : Function.Injective (Units.val : GL2 ℓ → Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
    fun _ _ h => Units.ext h
  have hle : Fintype.card (GL2 ℓ) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
    Fintype.card_le_of_injective _ hinj
  have hcard : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = ℓ ^ 4 := by
    change Fintype.card (Fin 2 → Fin 2 → ZMod ℓ) = ℓ ^ 4
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  exact hle.trans hcard.le

private lemma gl2_det_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (g : GL2 ℓ) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have hu : IsUnit (Matrix.det g.val) := Matrix.isUnit_det_of_invertible g.val
  rw [Matrix.det_fin_two] at hu
  exact hu.ne_zero

private lemma gl2_col_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (g : GL2 ℓ) (x : ZMod ℓ)
    (h1 : g.val 1 0 * x + g.val 1 1 = 0) : g.val 0 0 * x + g.val 0 1 ≠ 0 := by
  intro h0
  have hdet := gl2_det_ne_zero g
  apply hdet
  have hcomb : g.val 1 0 * (g.val 0 0 * x + g.val 0 1) -
      g.val 0 0 * (g.val 1 0 * x + g.val 1 1) = 0 := by
    rw [h0, h1]; ring
  have hcomb2 : g.val 1 1 * (g.val 0 0 * x + g.val 0 1) -
      g.val 0 1 * (g.val 1 0 * x + g.val 1 1) = 0 := by
    rw [h0, h1]; ring
  have heq : (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) * x = 0 := by
    linear_combination hcomb2
  have heq2 : -(g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) = 0 := by
    linear_combination hcomb
  linear_combination -heq2

private lemma gl2_first_col_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (g : GL2 ℓ)
    (h1 : g.val 1 0 = 0) : g.val 0 0 ≠ 0 := by
  intro h0
  have hdet := gl2_det_ne_zero g
  rw [h0, h1] at hdet
  simp at hdet

private def p1Act {ℓ : ℕ} [Fact ℓ.Prime] (g : GL2 ℓ) : Option (ZMod ℓ) → Option (ZMod ℓ)
  | none =>
      if g.val 1 0 = 0 then none else some (g.val 0 0 / g.val 1 0)
  | some x =>
      if g.val 1 0 * x + g.val 1 1 = 0 then none
      else some ((g.val 0 0 * x + g.val 0 1) / (g.val 1 0 * x + g.val 1 1))

private lemma p1Act_one {ℓ : ℕ} [Fact ℓ.Prime] (o : Option (ZMod ℓ)) :
    p1Act (1 : GL2 ℓ) o = o := by
  cases o with
  | none => simp [p1Act]
  | some x => simp [p1Act]

private lemma p1Act_mul {ℓ : ℕ} [Fact ℓ.Prime] (g h : GL2 ℓ) (o : Option (ZMod ℓ)) :
    p1Act (g * h) o = p1Act g (p1Act h o) := by
  have hgh00 : (g * h).val 0 0 = g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh01 : (g * h).val 0 1 = g.val 0 0 * h.val 0 1 + g.val 0 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh10 : (g * h).val 1 0 = g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh11 : (g * h).val 1 1 = g.val 1 0 * h.val 0 1 + g.val 1 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases o with
  | none =>
    simp only [p1Act, hgh00, hgh10]
    by_cases hh10 : h.val 1 0 = 0
    · have hh00 : h.val 0 0 ≠ 0 := gl2_first_col_ne_zero h hh10
      simp only [hh10, mul_zero, add_zero, ↓reduceIte, p1Act]
      by_cases hg10 : g.val 1 0 = 0
      · simp [hg10]
      · have hprod : g.val 1 0 * h.val 0 0 ≠ 0 := mul_ne_zero hg10 hh00
        simp only [hprod, hg10, ↓reduceIte, Option.some.injEq]
        field_simp [hh00, hg10]
    · simp only [hh10, ↓reduceIte, p1Act]
      have hden : g.val 1 0 * (h.val 0 0 / h.val 1 0) + g.val 1 1 =
          (g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0) / h.val 1 0 := by
        field_simp [hh10]
      have hnum : g.val 0 0 * (h.val 0 0 / h.val 1 0) + g.val 0 1 =
          (g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0) / h.val 1 0 := by
        field_simp [hh10]
      rw [hden, hnum]
      by_cases hd : g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0 = 0
      · simp [hd]
      · have hd' : (g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0) / h.val 1 0 ≠ 0 :=
          div_ne_zero hd hh10
        simp only [hd, hd', ↓reduceIte, Option.some.injEq]
        field_simp [hh10, hd]
  | some x =>
    simp only [p1Act, hgh00, hgh01, hgh10, hgh11]
    have hnum_id : (g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0) * x +
        (g.val 0 0 * h.val 0 1 + g.val 0 1 * h.val 1 1) =
        g.val 0 0 * (h.val 0 0 * x + h.val 0 1) + g.val 0 1 * (h.val 1 0 * x + h.val 1 1) := by
      ring
    have hden_id : (g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0) * x +
        (g.val 1 0 * h.val 0 1 + g.val 1 1 * h.val 1 1) =
        g.val 1 0 * (h.val 0 0 * x + h.val 0 1) + g.val 1 1 * (h.val 1 0 * x + h.val 1 1) := by
      ring
    rw [hnum_id, hden_id]
    by_cases hh : h.val 1 0 * x + h.val 1 1 = 0
    · have hh0 : h.val 0 0 * x + h.val 0 1 ≠ 0 := gl2_col_ne_zero h x hh
      simp only [hh, mul_zero, add_zero, ↓reduceIte, p1Act]
      by_cases hg10 : g.val 1 0 = 0
      · simp [hg10]
      · have hprod : g.val 1 0 * (h.val 0 0 * x + h.val 0 1) ≠ 0 := mul_ne_zero hg10 hh0
        simp only [hprod, hg10, ↓reduceIte, Option.some.injEq]
        field_simp [hh0, hg10]
    · simp only [hh, ↓reduceIte, p1Act]
      have hden : g.val 1 0 * ((h.val 0 0 * x + h.val 0 1) / (h.val 1 0 * x + h.val 1 1)) +
          g.val 1 1 =
          (g.val 1 0 * (h.val 0 0 * x + h.val 0 1) + g.val 1 1 * (h.val 1 0 * x + h.val 1 1)) /
          (h.val 1 0 * x + h.val 1 1) := by
        rw [← mul_div_assoc, add_div, mul_div_cancel_right₀ _ hh]
      have hnum : g.val 0 0 * ((h.val 0 0 * x + h.val 0 1) / (h.val 1 0 * x + h.val 1 1)) +
          g.val 0 1 =
          (g.val 0 0 * (h.val 0 0 * x + h.val 0 1) + g.val 0 1 * (h.val 1 0 * x + h.val 1 1)) /
          (h.val 1 0 * x + h.val 1 1) := by
        rw [← mul_div_assoc, add_div, mul_div_cancel_right₀ _ hh]
      rw [hden, hnum]
      by_cases hd : g.val 1 0 * (h.val 0 0 * x + h.val 0 1) +
          g.val 1 1 * (h.val 1 0 * x + h.val 1 1) = 0
      · simp [hd]
      · have hd' : (g.val 1 0 * (h.val 0 0 * x + h.val 0 1) +
            g.val 1 1 * (h.val 1 0 * x + h.val 1 1)) / (h.val 1 0 * x + h.val 1 1) ≠ 0 :=
          div_ne_zero hd hh
        simp only [hd, hd', ↓reduceIte, Option.some.injEq]
        rw [div_div_div_cancel_right₀ hh]

private def p1Equiv {ℓ : ℕ} [Fact ℓ.Prime] (g : GL2 ℓ) : Option (ZMod ℓ) ≃ Option (ZMod ℓ) where
  toFun := p1Act g
  invFun := p1Act g⁻¹
  left_inv o := by rw [← p1Act_mul, inv_mul_cancel, p1Act_one]
  right_inv o := by rw [← p1Act_mul, mul_inv_cancel, p1Act_one]

private abbrev F (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

section ModuleConstruction

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

private lemma charP_F (p : ℕ) [Fact p.Prime] : CharP (F p) p := by
  exact charP_of_injective_algebraMap (algebraMap (ZMod p) (F p)).injective p

private abbrev PermMod (p ℓ : ℕ) [Fact p.Prime] := Option (ZMod ℓ) → F p

private noncomputable def gAct (g : GL2 ℓ) : PermMod p ℓ →ₗ[F p] PermMod p ℓ where
  toFun f o := f (p1Act g⁻¹ o)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma gAct_one (f : PermMod p ℓ) : gAct (p := p) (1 : GL2 ℓ) f = f := by
  ext o
  simp [gAct, p1Act_one]

private lemma gAct_mul (g h : GL2 ℓ) (f : PermMod p ℓ) :
    gAct (p := p) (g * h) f = gAct g (gAct h f) := by
  ext o
  simp [gAct, mul_inv_rev, p1Act_mul]

private noncomputable def aug : PermMod p ℓ →ₗ[F p] F p where
  toFun f := ∑ o : Option (ZMod ℓ), f o
  map_add' f₁ f₂ := Finset.sum_add_distrib
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

private lemma aug_gAct (g : GL2 ℓ) (f : PermMod p ℓ) : aug (gAct (p := p) g f) = aug f := by
  simp only [aug, LinearMap.coe_mk, AddHom.coe_mk, gAct]
  exact Equiv.sum_comp (p1Equiv g⁻¹) f

private noncomputable abbrev AugSub (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :=
  LinearMap.ker (aug (p := p) (ℓ := ℓ))

private noncomputable def uAct (g : GL2 ℓ) : AugSub p ℓ →ₗ[F p] AugSub p ℓ where
  toFun u := ⟨gAct g u.1, by
    change aug (gAct g u.1) = 0
    rw [aug_gAct]
    exact u.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma uAct_one (u : AugSub p ℓ) : uAct (p := p) (1 : GL2 ℓ) u = u :=
  Subtype.ext (gAct_one u.1)

private lemma uAct_mul (g h : GL2 ℓ) (u : AugSub p ℓ) :
    uAct (p := p) (g * h) u = uAct g (uAct h u) :=
  Subtype.ext (gAct_mul g h u.1)

private noncomputable def constVec (p ℓ : ℕ) [Fact p.Prime] : PermMod p ℓ := fun _ => 1

private lemma aug_constVec (hdvd : p ∣ ℓ + 1) : aug (constVec p ℓ) = 0 := by
  haveI : CharP (F p) p := charP_F p
  simp only [aug, LinearMap.coe_mk, AddHom.coe_mk, constVec, Finset.sum_const,
    Finset.card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul, mul_one]
  exact (CharP.cast_eq_zero_iff (F p) p (ℓ + 1)).mpr hdvd

private noncomputable def constVecU (hdvd : p ∣ ℓ + 1) : AugSub p ℓ :=
  ⟨constVec p ℓ, aug_constVec hdvd⟩

private lemma uAct_constVecU (hdvd : p ∣ ℓ + 1) (g : GL2 ℓ) :
    uAct g (constVecU (p := p) (ℓ := ℓ) hdvd) = constVecU hdvd := by
  ext o
  rfl

private noncomputable def constLine (hdvd : p ∣ ℓ + 1) : Submodule (F p) (AugSub p ℓ) :=
  Submodule.span (F p) {constVecU (p := p) (ℓ := ℓ) hdvd}

private abbrev HeartMod (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hdvd : p ∣ ℓ + 1) :=
  AugSub p ℓ ⧸ constLine (p := p) (ℓ := ℓ) hdvd

private noncomputable def vAct (hdvd : p ∣ ℓ + 1) (g : GL2 ℓ) :
    HeartMod p ℓ hdvd →ₗ[F p] HeartMod p ℓ hdvd :=
  Submodule.mapQ (constLine hdvd) (constLine hdvd) (uAct g) (by
    intro u hu
    rw [constLine, Submodule.mem_span_singleton] at hu
    rw [Submodule.mem_comap, constLine, Submodule.mem_span_singleton]
    rcases hu with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [map_smul, uAct_constVecU])

private noncomputable def heartRep (hdvd : p ∣ ℓ + 1) :
    Representation (F p) (GL2 ℓ) (HeartMod p ℓ hdvd) where
  toFun := vAct hdvd
  map_one' := by
    ext u
    change Submodule.Quotient.mk (uAct 1 u) = Submodule.Quotient.mk u
    rw [uAct_one]
  map_mul' g h := by
    ext u
    change Submodule.Quotient.mk (uAct (g * h) u) =
      Submodule.Quotient.mk (uAct g (uAct h u))
    rw [uAct_mul]

private noncomputable abbrev heartObj (hdvd : p ∣ ℓ + 1) : Rep (F p) (GL2 ℓ) :=
  Rep.of (heartRep hdvd)

private noncomputable def uEquiv : AugSub p ℓ ≃ₗ[F p] (ZMod ℓ → F p) where
  toFun u x := u.1 (some x)
  invFun h := ⟨fun o => match o with
    | none => -(∑ x : ZMod ℓ, h x)
    | some x => h x, by
    change ∑ o : Option (ZMod ℓ), _ = 0
    rw [Fintype.sum_option]
    simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    ext o
    cases o with
    | none =>
      have hu : ∑ o : Option (ZMod ℓ), u.1 o = 0 := u.2
      rw [Fintype.sum_option] at hu
      exact (eq_neg_of_add_eq_zero_left hu).symm
    | some x => rfl
  right_inv h := by
    ext x
    rfl

private lemma finrank_heartObj (hdvd : p ∣ ℓ + 1) :
    Module.finrank (F p) (heartObj (p := p) (ℓ := ℓ) hdvd) = ℓ - 1 := by
  have hU : Module.finrank (F p) (AugSub p ℓ) = ℓ := by
    rw [uEquiv.finrank_eq, Module.finrank_pi, ZMod.card]
  have hne : constVecU (p := p) (ℓ := ℓ) hdvd ≠ 0 := by
    intro h
    have h0 := congr_arg (fun u : AugSub p ℓ => u.1 none) h
    simp [constVecU, constVec] at h0
  have hL : Module.finrank (F p) (constLine (p := p) (ℓ := ℓ) hdvd) = 1 :=
    finrank_span_singleton hne
  have hsum := Submodule.finrank_quotient_add_finrank (constLine (p := p) (ℓ := ℓ) hdvd)
  change Module.finrank (F p) (heartObj hdvd) + Module.finrank (F p) (constLine hdvd) =
    Module.finrank (F p) (AugSub p ℓ) at hsum
  omega

private lemma ell_cast_ne_zero (hdvd : p ∣ ℓ + 1) : (ℓ : F p) ≠ 0 := by
  haveI : CharP (F p) p := charP_F p
  intro h
  have hd : p ∣ ℓ := (CharP.cast_eq_zero_iff (F p) p ℓ).mp h
  have h1 : p ∣ 1 := (Nat.dvd_add_right hd).mp hdvd
  exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (Fact.out : p.Prime).one_lt h1

private lemma exists_prim_root (hdvd : p ∣ ℓ + 1) (hℓ3 : 3 ≤ ℓ) :
    ∃ ζ : F p, ζ ≠ 1 ∧ ζ ^ ℓ = 1 ∧ ∑ i ∈ Finset.range ℓ, ζ ^ i = 0 := by
  let poly : Polynomial (F p) := ∑ i ∈ Finset.range ℓ, Polynomial.X ^ i
  have hdeg : poly.degree ≠ 0 := by
    intro h0
    have hnd0 : poly.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hc1 : poly.coeff 1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1' : poly.coeff 1 = 1 := by
      simp only [poly, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    exact one_ne_zero (hc1'.symm.trans hc1)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root poly hdeg
  have hsum : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0 := by
    simpa [poly, Polynomial.IsRoot, Polynomial.eval_finset_sum] using hζ
  have hne : ζ ≠ 1 := by
    intro h1
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact ell_cast_ne_zero hdvd hsum
  have hpow : ζ ^ ℓ = 1 := by
    have hm : (ζ - 1) * ∑ i ∈ Finset.range ℓ, ζ ^ i = ζ ^ ℓ - 1 := by
      have := geom_sum_mul ζ ℓ
      linear_combination this
    rw [hsum, mul_zero] at hm
    exact sub_eq_zero.mp hm.symm
  exact ⟨ζ, hne, hpow, hsum⟩

private lemma zmod_pow_add {ζ : F p} (hpow : ζ ^ ℓ = 1) (a b : ZMod ℓ) :
    ζ ^ a.val * ζ ^ b.val = ζ ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, ζ ^ (n % ℓ) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n ℓ]
    rw [pow_add, pow_mul, hpow, one_pow, mul_one]
  exact (hmod (a.val + b.val)).symm

private lemma zmod_sum_char {ζ : F p} (hsum : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0)
    (k : ZMod ℓ) :
    ∑ b : ZMod ℓ, ζ ^ (k * b).val = if k = 0 then (ℓ : F p) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [ZMod.card]
  · simp only [hk, ↓reduceIte]
    have hbij : Function.Bijective (fun b : ZMod ℓ => k * b) :=
      (mulLeft_bijective₀ k hk)
    let e : ZMod ℓ ≃ ZMod ℓ := Equiv.ofBijective _ hbij
    change ∑ b : ZMod ℓ, ζ ^ (e b).val = 0
    rw [Equiv.sum_comp e (fun x : ZMod ℓ => ζ ^ x.val)]
    have hfin : ∑ x : ZMod ℓ, ζ ^ x.val = ∑ i ∈ Finset.range ℓ, ζ ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) ℓ]
      let e2 : Fin ℓ ≃ ZMod ℓ := (ZMod.finEquiv ℓ).toEquiv
      rw [← Equiv.sum_comp e2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hval : (e2 i).val = i.val := by
        change (ZMod.finEquiv ℓ i).val = i.val
        cases ℓ with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m => rfl
      rw [hval]
    rw [hfin, hsum]

private lemma p1Act_transvectionUpper_inv (b : ZMod ℓ) (x : ZMod ℓ) :
    p1Act (transvectionUpper b)⁻¹ (some x) = some (x - b) := by
  have hinv : (transvectionUpper b)⁻¹.val = !![1, -b; 0, 1] := rfl
  simp [p1Act, hinv, sub_eq_add_neg]

private lemma p1Act_scaleMat_inv (a : (ZMod ℓ)ˣ) (x : ZMod ℓ) :
    p1Act (scaleMat a)⁻¹ (some x) = some ((a⁻¹ : (ZMod ℓ)ˣ) * x) := by
  change (if (0 : ZMod ℓ) * x + 1 = 0 then none
    else some ((((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * x + 0) / ((0 : ZMod ℓ) * x + 1))) = _
  rw [zero_mul, zero_add, add_zero, div_one, if_neg one_ne_zero]

private lemma isSimpleModule_heartObj (hdvd : p ∣ ℓ + 1) (hℓ3 : 3 ≤ ℓ) :
    IsSimpleModule (F p)[GL2 ℓ] (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModule := by
  obtain ⟨ζ, _, hpow, hsum⟩ := exists_prim_root (p := p) (ℓ := ℓ) hdvd hℓ3
  have hℓne : (ℓ : F p) ≠ 0 := ell_cast_ne_zero hdvd
  let χ : ZMod ℓ → AugSub p ℓ := fun k => uEquiv.symm (fun x => ζ ^ (k * x).val)
  let bχ : ZMod ℓ → HeartMod p ℓ hdvd := fun k => Submodule.Quotient.mk (χ k)
  have hχ0 : χ 0 = constVecU hdvd := by
    apply uEquiv.injective
    ext x
    simp [χ, uEquiv, constVecU, constVec]
  have hbχ0 : bχ 0 = 0 := by
    change Submodule.Quotient.mk (χ 0) = 0
    rw [hχ0, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hFourier : ∀ v : HeartMod p ℓ hdvd, ∃ c : ZMod ℓ → F p,
      v = ∑ k ∈ Finset.univ.erase (0 : ZMod ℓ), c k • bχ k := by
    intro v
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (constLine hdvd) v
    let c : ZMod ℓ → F p := fun k =>
      (ℓ : F p)⁻¹ * ∑ y : ZMod ℓ, uEquiv u y * ζ ^ ((-k) * y).val
    refine ⟨c, ?_⟩
    have hu : u = ∑ k : ZMod ℓ, c k • χ k := by
      apply uEquiv.injective
      ext x
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        χ, LinearEquiv.apply_symm_apply, c]
      calc uEquiv u x
          = (ℓ : F p)⁻¹ * (uEquiv u x * (ℓ : F p)) := by field_simp [hℓne]
        _ = (ℓ : F p)⁻¹ * ∑ y : ZMod ℓ, uEquiv u y *
              (if x - y = 0 then (ℓ : F p) else 0) := by
            congr 1
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hy
              have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
              simp [hxy]
            · intro hx; exact (hx (Finset.mem_univ x)).elim
        _ = (ℓ : F p)⁻¹ * ∑ y : ZMod ℓ, uEquiv u y *
              ∑ k : ZMod ℓ, ζ ^ ((x - y) * k).val := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [zmod_sum_char hsum (x - y)]
        _ = ∑ k : ZMod ℓ, ((ℓ : F p)⁻¹ * ∑ y : ZMod ℓ, uEquiv u y * ζ ^ ((-k) * y).val) *
              ζ ^ (k * x).val := by
            rw [Finset.mul_sum]
            trans ∑ y : ZMod ℓ, ∑ k : ZMod ℓ,
                (ℓ : F p)⁻¹ * (uEquiv u y * ζ ^ ((x - y) * k).val)
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hmul : ζ ^ ((-k) * y).val * ζ ^ (k * x).val = ζ ^ ((x - y) * k).val := by
                rw [zmod_pow_add hpow]
                have heq : (-k) * y + k * x = (x - y) * k := by ring
                rw [heq]
              calc (ℓ : F p)⁻¹ * (uEquiv u y * ζ ^ ((x - y) * k).val)
                  = (ℓ : F p)⁻¹ * (uEquiv u y * (ζ ^ ((-k) * y).val * ζ ^ (k * x).val)) := by
                    rw [hmul]
                _ = (ℓ : F p)⁻¹ * (uEquiv u y * ζ ^ ((-k) * y).val) * ζ ^ (k * x).val := by
                    ring
    change (constLine hdvd).mkQ u = _
    conv_lhs => rw [hu]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ)), map_smul]
    change c 0 • bχ 0 + _ = _
    rw [hbχ0, smul_zero, zero_add]
    rfl
  have hTrans : ∀ (b k : ZMod ℓ),
      vAct hdvd (transvectionUpper b) (bχ k) = ζ ^ (-(k * b)).val • bχ k := by
    intro b k
    change Submodule.Quotient.mk (uAct (transvectionUpper b) (χ k)) =
      Submodule.Quotient.mk (ζ ^ (-(k * b)).val • χ k)
    congr 1
    apply uEquiv.injective
    ext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, χ, LinearEquiv.apply_symm_apply]
    change (χ k).1 (p1Act (transvectionUpper b)⁻¹ (some x)) = _
    rw [p1Act_transvectionUpper_inv]
    change uEquiv (χ k) (x - b) = _
    simp only [χ, LinearEquiv.apply_symm_apply]
    rw [zmod_pow_add hpow]
    congr 2
    ring
  have hScale : ∀ (a : (ZMod ℓ)ˣ) (k : ZMod ℓ),
      vAct hdvd (scaleMat a) (bχ k) = bχ (k * (a⁻¹ : (ZMod ℓ)ˣ)) := by
    intro a k
    change Submodule.Quotient.mk (uAct (scaleMat a) (χ k)) =
      Submodule.Quotient.mk (χ (k * (a⁻¹ : (ZMod ℓ)ˣ)))
    congr 1
    apply uEquiv.injective
    ext x
    simp only [χ, LinearEquiv.apply_symm_apply]
    change (χ k).1 (p1Act (scaleMat a)⁻¹ (some x)) = _
    rw [p1Act_scaleMat_inv]
    change uEquiv (χ k) ((a⁻¹ : (ZMod ℓ)ˣ) * x) = _
    simp only [χ, LinearEquiv.apply_symm_apply]
    congr 2
    ring
  have hNontrivV : Nontrivial (heartObj (p := p) (ℓ := ℓ) hdvd) := by
    have hfr : 0 < Module.finrank (F p) (heartObj (p := p) (ℓ := ℓ) hdvd) := by
      rw [finrank_heartObj hdvd]; omega
    exact Module.nontrivial_of_finrank_pos hfr
  haveI : Nontrivial (Submodule (F p)[GL2 ℓ] (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModule) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : heartObj (p := p) (ℓ := ℓ) hdvd)
    have hmem : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm x ∈
        (⊤ : Submodule (F p)[GL2 ℓ] (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModule) := trivial
    rw [← h, Submodule.mem_bot] at hmem
    exact hx ((heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm.injective (by simpa using hmem))
  suffices IsSimpleOrder (Submodule (F p)[GL2 ℓ] (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModule) from
    ⟨⟩
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · left; exact hW
  · right
    have hex : ∃ w : HeartMod p ℓ hdvd, w ≠ 0 ∧
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm w ∈ W := by
      by_contra h
      push_neg at h
      apply hW
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        by_contra hx0
        have h1 : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv x ≠ 0 := by
          intro hz
          exact hx0 ((heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.injective
            (hz.trans (map_zero _).symm))
        have hx' : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm
            ((heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv x) ∈ W := by
          simpa using hx
        exact h ((heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv x) h1 hx'
      · rintro rfl; exact W.zero_mem
    obtain ⟨w, hw0, hwW⟩ := hex
    obtain ⟨c, hwc⟩ := hFourier w
    have hk0 : ∃ k₀ ∈ Finset.univ.erase (0 : ZMod ℓ), c k₀ ≠ 0 := by
      by_contra h
      push_neg at h
      apply hw0
      rw [hwc]
      exact Finset.sum_eq_zero fun k hk => by rw [h k hk, zero_smul]
    obtain ⟨k₀, hk₀_mem, hck₀⟩ := hk0
    have hk₀_ne : k₀ ≠ 0 := Finset.ne_of_mem_erase hk₀_mem
    have hW_smul : ∀ (r : F p) (v : HeartMod p ℓ hdvd),
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm v ∈ W →
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (r • v) ∈ W := by
      intro r v hv
      rw [Representation.asModuleEquiv_symm_map_smul]
      exact W.smul_mem _ hv
    have hW_act : ∀ (g : GL2 ℓ) (v : HeartMod p ℓ hdvd),
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm v ∈ W →
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (vAct hdvd g v) ∈ W := by
      intro g v hv
      have h1 := W.smul_mem (MonoidAlgebra.of (F p) (GL2 ℓ) g) hv
      rw [← Representation.asModuleEquiv_symm_map_rho] at h1
      exact h1
    have hproj_mem : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm
        (∑ b : ZMod ℓ, ζ ^ (k₀ * b).val • vAct hdvd (transvectionUpper b) w) ∈ W := by
      rw [map_sum]
      exact W.sum_mem fun b _ => hW_smul _ _ (hW_act _ _ hwW)
    have hproj_eq : ∑ b : ZMod ℓ, ζ ^ (k₀ * b).val • vAct hdvd (transvectionUpper b) w =
        (c k₀ * (ℓ : F p)) • bχ k₀ := by
      rw [hwc]
      simp_rw [map_sum, map_smul, hTrans, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k₀]
      · rw [← Finset.sum_smul]
        congr 1
        have h1 : ∀ b : ZMod ℓ, ζ ^ (k₀ * b).val * (c k₀ * ζ ^ (-(k₀ * b)).val) = c k₀ := by
          intro b
          calc ζ ^ (k₀ * b).val * (c k₀ * ζ ^ (-(k₀ * b)).val)
              = c k₀ * (ζ ^ (k₀ * b).val * ζ ^ (-(k₀ * b)).val) := by ring
            _ = c k₀ * ζ ^ ((k₀ * b) + -(k₀ * b)).val := by rw [zmod_pow_add hpow]
            _ = c k₀ := by simp
        simp_rw [h1]
        simp [ZMod.card, mul_comm]
      · intro k hk hkne
        rw [← Finset.sum_smul]
        have hzero : ∑ b : ZMod ℓ, ζ ^ (k₀ * b).val * (c k * ζ ^ (-(k * b)).val) = 0 := by
          have h1 : ∀ b : ZMod ℓ,
              ζ ^ (k₀ * b).val * (c k * ζ ^ (-(k * b)).val) =
              c k * ζ ^ ((k₀ - k) * b).val := by
            intro b
            calc ζ ^ (k₀ * b).val * (c k * ζ ^ (-(k * b)).val)
                = c k * (ζ ^ (k₀ * b).val * ζ ^ (-(k * b)).val) := by ring
              _ = c k * ζ ^ ((k₀ * b) + -(k * b)).val := by rw [zmod_pow_add hpow]
              _ = c k * ζ ^ ((k₀ - k) * b).val := by
                have heq : k₀ * b + -(k * b) = (k₀ - k) * b := by ring
                rw [heq]
          simp_rw [h1, ← Finset.mul_sum, zmod_sum_char hsum (k₀ - k)]
          have hsub : k₀ - k ≠ 0 := sub_ne_zero.mpr hkne.symm
          simp [hsub]
        rw [hzero, zero_smul]
      · intro hnot; exact (hnot hk₀_mem).elim
    have hbχk₀ : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (bχ k₀) ∈ W := by
      have hproj_mem' : (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm
          ((c k₀ * (ℓ : F p)) • bχ k₀) ∈ W := by
        have heq : (∑ b : ZMod ℓ, ζ ^ (k₀ * b).val • vAct hdvd (transvectionUpper b) w :
            heartObj (p := p) (ℓ := ℓ) hdvd) = (c k₀ * (ℓ : F p)) • bχ k₀ := hproj_eq
        rwa [heq] at hproj_mem
      have hne : c k₀ * (ℓ : F p) ≠ 0 := mul_ne_zero hck₀ hℓne
      have := hW_smul (c k₀ * (ℓ : F p))⁻¹ _ hproj_mem'
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    have hall : ∀ k ∈ Finset.univ.erase (0 : ZMod ℓ),
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (bχ k) ∈ W := by
      intro k hk
      have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
      let a : (ZMod ℓ)ˣ := Units.mk0 (k₀ * k⁻¹) (mul_ne_zero hk₀_ne (inv_ne_zero hkne))
      have hact := hW_act (scaleMat a) (bχ k₀) hbχk₀
      rw [hScale a k₀] at hact
      have ha : k₀ * (a⁻¹ : (ZMod ℓ)ˣ) = k := by
        have hval : ((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = (k₀ * k⁻¹)⁻¹ := by
          simp [a]
        rw [hval, mul_inv, inv_inv]
        field_simp [hk₀_ne]
      rwa [ha] at hact
    rw [eq_top_iff]
    intro x _
    obtain ⟨d, hd⟩ := hFourier ((heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv x)
    have hmem : ∑ k ∈ Finset.univ.erase (0 : ZMod ℓ),
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (d k • bχ k) ∈ W :=
      W.sum_mem fun k hk => hW_smul (d k) (bχ k) (hall k hk)
    have hx : x = ∑ k ∈ Finset.univ.erase (0 : ZMod ℓ),
        (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.symm (d k • bχ k) := by
      apply (heartObj (p := p) (ℓ := ℓ) hdvd).ρ.asModuleEquiv.injective
      rw [map_sum]
      simp only [LinearEquiv.apply_symm_apply]
      exact hd
    rwa [hx]

private lemma transvectionUpper_pow (n : ℕ) :
    (transvectionUpper (ℓ := ℓ) 1) ^ n = transvectionUpper (n : ZMod ℓ) := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionUpper]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [transvectionUpper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma transvectionLower_pow (n : ℕ) :
    (transvectionLower (ℓ := ℓ) 1) ^ n = transvectionLower (n : ZMod ℓ) := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionLower]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [transvectionLower, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma nontrivial_H1_heartObj (hdvd : p ∣ ℓ + 1) :
    Nontrivial (groupCohomology.H1 (heartObj (p := p) (ℓ := ℓ) hdvd)) := by
  let eInf : PermMod p ℓ := fun o => if o = none then 1 else 0
  have haug_eInf : aug eInf = 1 := by
    simp [aug, eInf, Fintype.sum_option]
  let cU : GL2 ℓ → AugSub p ℓ := fun g =>
    ⟨gAct g eInf - eInf, by
      change aug (gAct g eInf - eInf) = 0
      rw [map_sub, aug_gAct, sub_self]⟩
  let c : GL2 ℓ → heartObj (p := p) (ℓ := ℓ) hdvd := fun g => Submodule.Quotient.mk (cU g)
  have hc : c ∈ groupCohomology.cocycles₁ (heartObj (p := p) (ℓ := ℓ) hdvd) := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g h
    change (Submodule.Quotient.mk (cU (g * h)) : HeartMod p ℓ hdvd) =
      Submodule.Quotient.mk (uAct g (cU h) + cU g)
    congr 1
    ext o
    change (gAct (g * h) eInf - eInf) o = (gAct g (gAct h eInf - eInf) + (gAct g eInf - eInf)) o
    rw [gAct_mul, map_sub]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hnot : c ∉ groupCohomology.coboundaries₁ (heartObj (p := p) (ℓ := ℓ) hdvd) := by
    rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (constLine hdvd) v
    let w : PermMod p ℓ := eInf - u.1
    have haug_w : aug w = 1 := by
      have hu : aug u.1 = 0 := u.2
      rw [map_sub, haug_eInf, hu, sub_zero]
    have hshift : ∀ g : GL2 ℓ, ∃ α : F p, gAct g w - w = α • constVec p ℓ := by
      intro g
      have hvg := congr_fun hv g
      change vAct hdvd g (Submodule.Quotient.mk u) - Submodule.Quotient.mk u =
        Submodule.Quotient.mk (cU g) at hvg
      have hsub : Submodule.Quotient.mk (cU g - (uAct g u - u)) =
          (0 : HeartMod p ℓ hdvd) := by
        rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, ← hvg]
        exact sub_self _
      rw [Submodule.Quotient.mk_eq_zero, constLine, Submodule.mem_span_singleton] at hsub
      rcases hsub with ⟨α, hα⟩
      refine ⟨α, ?_⟩
      have hval := congr_arg Subtype.val hα
      ext o
      have ho := congr_fun hval o
      change α * constVec p ℓ o = (gAct g eInf - eInf - (gAct g u.1 - u.1)) o at ho
      have hgw : (gAct g w - w) o = (gAct g eInf - eInf - (gAct g u.1 - u.1)) o := by
        change (gAct g (eInf - u.1) - (eInf - u.1)) o = _
        rw [map_sub]
        simp only [Pi.sub_apply]
        ring
      rw [hgw, ← ho]
      rfl
    let χ : GL2 ℓ → F p := fun g => Classical.choose (hshift g)
    have hχ : ∀ g : GL2 ℓ, gAct g w - w = χ g • constVec p ℓ :=
      fun g => Classical.choose_spec (hshift g)
    have hχ_mul : ∀ g h : GL2 ℓ, χ (g * h) = χ g + χ h := by
      intro g h
      have h1 : gAct (g * h) w - w = (χ g + χ h) • constVec p ℓ := by
        calc gAct (g * h) w - w
            = gAct g (gAct h w - w) + (gAct g w - w) := by
              rw [gAct_mul, map_sub (gAct g) (gAct h w) w, sub_add_sub_cancel]
          _ = gAct g (χ h • constVec p ℓ) + χ g • constVec p ℓ := by
              rw [hχ h, hχ g]
          _ = χ h • constVec p ℓ + χ g • constVec p ℓ := by
              rw [map_smul]; rfl
          _ = (χ g + χ h) • constVec p ℓ := by
              rw [add_smul, add_comm]
      have h2 := hχ (g * h)
      have h3 := congr_fun (h2.symm.trans h1) none
      simpa [constVec] using h3
    have hχ_one : χ 1 = 0 := by
      have h := hχ_mul 1 1
      rw [mul_one] at h
      exact (add_left_cancel (a := χ 1) (by simpa using h.symm)).symm
    have hχ_pow : ∀ (g : GL2 ℓ) (n : ℕ), χ (g ^ n) = (n : F p) * χ g := by
      intro g n
      induction n with
      | zero => simp [hχ_one]
      | succ n ih =>
        rw [pow_succ, hχ_mul, ih, Nat.cast_succ]
        ring
    have hχ_order : ∀ g : GL2 ℓ, g ^ ℓ = 1 → χ g = 0 := by
      intro g hg
      have h1 := hχ_pow g ℓ
      rw [hg, hχ_one] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (ell_cast_ne_zero hdvd)
    have hUp_pow : (transvectionUpper (ℓ := ℓ) 1) ^ ℓ = 1 := by
      rw [transvectionUpper_pow, ZMod.natCast_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionUpper]
    have hLo_pow : (transvectionLower (ℓ := ℓ) 1) ^ ℓ = 1 := by
      rw [transvectionLower_pow, ZMod.natCast_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionLower]
    have hw_up : gAct (transvectionUpper (ℓ := ℓ) 1) w = w := by
      have h := hχ (transvectionUpper 1)
      rw [hχ_order _ hUp_pow, zero_smul] at h
      exact sub_eq_zero.mp h
    have hw_lo : gAct (transvectionLower (ℓ := ℓ) 1) w = w := by
      have h := hχ (transvectionLower 1)
      rw [hχ_order _ hLo_pow, zero_smul] at h
      exact sub_eq_zero.mp h
    have hw_some : ∀ x : ZMod ℓ, w (some x) = w (some 0) := by
      have hstep : ∀ x : ZMod ℓ, w (some (x - 1)) = w (some x) := by
        intro x
        have hx := congr_fun hw_up (some x)
        simpa [gAct, p1Act_transvectionUpper_inv] using hx
      have hnat : ∀ n : ℕ, w (some (n : ZMod ℓ)) = w (some 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hs := hstep ((n : ZMod ℓ) + 1)
          rw [add_sub_cancel_right] at hs
          rw [Nat.cast_succ, ← hs, ih]
      intro x
      have hx : ((x.val : ℕ) : ZMod ℓ) = x := ZMod.natCast_zmod_val x
      rw [← hx]
      exact hnat x.val
    have hw_none : w none = w (some 0) := by
      have h1 := congr_fun hw_lo (some 1)
      have hp1 : p1Act (transvectionLower (ℓ := ℓ) 1)⁻¹ (some 1) = none := by
        have hinv : (transvectionLower (ℓ := ℓ) 1)⁻¹.val = !![1, 0; -1, 1] := rfl
        simp [p1Act, hinv]
      have heq : w none = w (some 1) := by
        simpa [gAct, hp1] using h1
      rw [heq, hw_some 1]
    have hconst : w = w (some 0) • constVec p ℓ := by
      ext o
      cases o with
      | none => simp [constVec, hw_none]
      | some x => simp [constVec, hw_some x]
    rw [hconst, map_smul, aug_constVec hdvd, smul_zero] at haug_w
    exact zero_ne_one haug_w
  let z : groupCohomology.H1 (heartObj (p := p) (ℓ := ℓ) hdvd) :=
    groupCohomology.H1π (heartObj hdvd) ⟨c, hc⟩
  have hz : z ≠ 0 := by
    dsimp [z]
    rw [groupCohomology.H1π_eq_zero_iff]
    exact hnot
  exact ⟨⟨z, 0, hz⟩⟩

end ModuleConstruction

private lemma dim_ineq {ℓ : ℕ} [NeZero ℓ] (hℓ3 : 3 ≤ ℓ) :
    (Fintype.card (GL2 ℓ) : ℝ) ^ (0.01 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
  have hcard : Fintype.card (GL2 ℓ) ≤ ℓ ^ 4 := card_GL2_le ℓ
  have hpow : ℓ ^ 4 ≤ (ℓ - 1) ^ 100 := by
    have h1 : ℓ ≤ 2 * (ℓ - 1) := by omega
    have h2 : 2 ≤ ℓ - 1 := by omega
    calc ℓ ^ 4 ≤ (2 * (ℓ - 1)) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ 4 * (ℓ - 1) ^ 4 := by ring
      _ ≤ (ℓ - 1) ^ 4 * (ℓ - 1) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 4)
      _ = (ℓ - 1) ^ 8 := by ring
      _ ≤ (ℓ - 1) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_nat : Fintype.card (GL2 ℓ) ≤ (ℓ - 1) ^ 100 := hcard.trans hpow
  have hle_real : (Fintype.card (GL2 ℓ) : ℝ) ≤ (((ℓ - 1 : ℕ) : ℝ) ^ (100 : ℕ)) := by
    exact_mod_cast hle_nat
  have hnonneg : (0 : ℝ) ≤ (Fintype.card (GL2 ℓ) : ℝ) := Nat.cast_nonneg _
  have hbase : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (Fintype.card (GL2 ℓ) : ℝ) ^ (0.01 : ℝ)
      ≤ (((ℓ - 1 : ℕ) : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) :=
        Real.rpow_le_rpow hnonneg hle_real (by norm_num)
    _ = (((ℓ - 1 : ℕ) : ℝ) ^ ((100 : ℕ) : ℝ)) ^ (0.01 : ℝ) := by rw [Real.rpow_natCast]
    _ = ((ℓ - 1 : ℕ) : ℝ) ^ (((100 : ℕ) : ℝ) * (0.01 : ℝ)) := by rw [← Real.rpow_mul hbase]
    _ = ((ℓ - 1 : ℕ) : ℝ) := by norm_num

end OMA.P_mo_78122

theorem OMA.solution : type_of% @OMA.S_mo_78122.main := by
  intro p hp
  let ℓ : ℕ → ℕ := OMA.P_mo_78122.primeSeq p hp.out
  haveI hℓprime : ∀ i, Fact (ℓ i).Prime := fun i =>
    ⟨(OMA.P_mo_78122.primeSeq_spec p hp.out i).1⟩
  have hℓdvd : ∀ i, p ∣ ℓ i + 1 := fun i =>
    (OMA.P_mo_78122.primeSeq_spec p hp.out i).2.1
  have hℓ3 : ∀ i, 3 ≤ ℓ i := fun i =>
    (OMA.P_mo_78122.primeSeq_spec p hp.out i).2.2
  refine ⟨fun i => OMA.P_mo_78122.GL2 (ℓ i), fun _ => inferInstance, fun _ => inferInstance,
    fun i => OMA.P_mo_78122.heartObj (hℓdvd i), ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun i => ?_
    calc Fintype.card (OMA.P_mo_78122.GL2 (ℓ i))
        ≤ (ℓ i) ^ 4 := OMA.P_mo_78122.card_GL2_le (ℓ i)
      _ < ℓ (i + 1) := OMA.P_mo_78122.primeSeq_gt_pow4 p hp.out i
      _ ≤ Fintype.card (OMA.P_mo_78122.GL2 (ℓ (i + 1))) :=
        OMA.P_mo_78122.card_le_GL2 (ℓ (i + 1))
  · intro i
    refine ⟨OMA.P_mo_78122.isSimpleModule_heartObj (hℓdvd i) (hℓ3 i), ?_,
      OMA.P_mo_78122.nontrivial_H1_heartObj (hℓdvd i)⟩
    rw [OMA.P_mo_78122.finrank_heartObj (hℓdvd i)]
    exact OMA.P_mo_78122.dim_ineq (hℓ3 i)
