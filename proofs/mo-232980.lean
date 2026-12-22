import OMAStatements.S_mo_232980
/- References:
Paul Monsky, The Fricke involution and expansions at infinity, 2016, https://mathoverflow.net/questions/232980
Ihor Sokoliuk, prime-level trace argument, 2026, https://github.com/lefttosolve2/open-math-agents/pull/154952
Jacob Sturm, On the congruence of modular forms, 1987, level-one order bound in Mathlib, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.html#ModularForm.sturm_bound_levelOne
Mathlib, discriminant product expansion, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/Discriminant.html#ModularForm.discriminant_eq_q_prod
Mathlib, Fourier coefficients of normalized Eisenstein series, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.html#EisensteinSeries.E_qExpansion_coeff
Lean arguments adapted from proofs/PartitionParity.bellaiche_nicolas.even.R2.H2.R1.H1.lean, proofs/oeis-a294089.lean, and proofs/OeisA179524.conjecture2.lean.
-/

namespace OMA.FrickeProof

open UpperHalfPlane ModularForm CongruenceSubgroup ModularGroup
open Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ModularForm Pointwise Manifold

private abbrev level (p : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (Gamma0 p).map (mapGL ℝ)

private abbrev fullLevel : Subgroup (GL (Fin 2) ℝ) :=
  (mapGL (R := ℤ) (n := Fin 2) ℝ).range

private lemma level_le (p : ℕ) : level p ≤ fullLevel :=
  Subgroup.map_le_range (mapGL ℝ) (Gamma0 p)

private lemma map_entry (g : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ g).val i j) = g.val i j := rfl

private lemma det_entries (g : SL(2, ℤ)) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans g.property

private lemma bottom_nonzero {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (hc : (g.val 1 0 : ZMod p) = 0) : (g.val 1 1 : ZMod p) ≠ 0 := by
  intro hd
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (det_entries g)
  push_cast at h
  simp [hc, hd] at h

/-- A left coset of Gamma0 is determined by its projective bottom row modulo p. -/
private noncomputable def bottomClass (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) :
    Option (ZMod p) :=
  if (g.val 1 0 : ZMod p) = 0 then none else some ((g.val 1 1 : ZMod p) / g.val 1 0)

private lemma bottomClass_eq {p : ℕ} [Fact p.Prime] (g h : SL(2, ℤ)) :
    bottomClass p g = bottomClass p h ↔ g * h⁻¹ ∈ Gamma0 p := by
  rw [Gamma0_mem]
  have he : (g * h⁻¹).val 1 0 = g.val 1 0 * h.val 1 1 - g.val 1 1 * h.val 1 0 := by
    rw [SL2_inv_expl]
    change (g.val * !![h.val 1 1, -h.val 0 1; -h.val 1 0, h.val 0 0]) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [he]
  push_cast
  by_cases hg : (g.val 1 0 : ZMod p) = 0 <;> by_cases hh : (h.val 1 0 : ZMod p) = 0
  · simp [bottomClass, hg, hh]
  · simp [bottomClass, hg, hh, bottom_nonzero g hg]
  · simp [bottomClass, hg, hh, bottom_nonzero h hh]
  · simp only [bottomClass, hg, hh, ↓reduceIte, Option.some.injEq]
    rw [div_eq_div_iff hg hh, sub_eq_zero, eq_comm, mul_comm (g.val 1 0 : ZMod p)]

private def unipotentRep (j : ℤ) : SL(2, ℤ) :=
  ⟨!![0, 1; -1, -j], by simp [Matrix.det_fin_two_of]⟩

private def rep (p : ℕ) : Option (ZMod p) → SL(2, ℤ)
  | none => 1
  | some j => unipotentRep j.val

private lemma bottomClass_rep {p : ℕ} [Fact p.Prime] (i : Option (ZMod p)) :
    bottomClass p (rep p i) = i := by
  cases i with
  | none => simp [bottomClass, rep]
  | some j =>
    simp [bottomClass, rep, unipotentRep]

private lemma rep_rel {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ)) :
    g * (rep p (bottomClass p g))⁻¹ ∈ Gamma0 p :=
  (bottomClass_eq _ _).mp (bottomClass_rep _).symm

private lemma rep_mul_injective {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ)) :
    Function.Injective (fun i => bottomClass p (rep p i * g)) := by
  intro i j h
  have hmem := (bottomClass_eq _ _).mp h
  rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc (rep p i), mul_inv_cancel, mul_one] at hmem
  simpa only [bottomClass_rep] using (bottomClass_eq _ _).mpr hmem

private noncomputable def W (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; (p : ℝ), 0]
    (by simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0))

private noncomputable def B (p : ℕ) (hp : 0 < p) (j : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)]
    (by simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0))

private lemma W_mul_rep (p : ℕ) (hp : 0 < p) (j : ℤ) :
    W p hp * mapGL ℝ (unipotentRep j) = B p hp j := by
  ext i j'
  change ((W p hp).val * (mapGL ℝ (unipotentRep j)).val) i j' = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_entry]
  fin_cases i <;> fin_cases j' <;> simp [W, B, unipotentRep]

private lemma W_conj {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (hg : g ∈ Gamma0 p) :
    ∃ h ∈ Gamma0 p, W p hp * mapGL ℝ g = mapGL ℝ h * W p hp ∧
      mapGL ℝ g * W p hp = W p hp * mapGL ℝ h := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let h : SL(2, ℤ) :=
    ⟨!![g.val 1 1, -c; -(p : ℤ) * g.val 0 1, g.val 0 0], by
      rw [Matrix.det_fin_two_of]
      have he := det_entries g
      rw [hc] at he
      linear_combination he⟩
  refine ⟨h, Gamma0_mem.mpr ?_, ?_⟩
  · change ((-(p : ℤ) * g.val 0 1 : ℤ) : ZMod p) = 0
    push_cast
    simp
  · have hcast := congrArg (fun x : ℤ => (x : ℝ)) hc
    push_cast at hcast
    constructor <;> ext i j
    · change ((W p hp).val * (mapGL ℝ g).val) i j = ((mapGL ℝ h).val * (W p hp).val) i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_entry]
      fin_cases i <;> fin_cases j <;> simp [W, h, hcast] <;> ring
    · change ((mapGL ℝ g).val * (W p hp).val) i j = ((W p hp).val * (mapGL ℝ h).val) i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_entry]
      fin_cases i <;> fin_cases j <;> simp [W, h, hcast] <;> ring

private lemma W_normalizes {p : ℕ} (hp : 0 < p) :
    ConjAct.toConjAct (W p hp)⁻¹ • level p = level p := by
  apply le_antisymm
  · intro a ha
    obtain ⟨b, ⟨g, hg, rfl⟩, hab⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp ha
    obtain ⟨h, hh, _, he⟩ := W_conj hp g hg
    rw [ConjAct.toConjAct_smul, inv_inv, mul_assoc, he, inv_mul_cancel_left] at hab
    exact hab ▸ ⟨h, hh, rfl⟩
  · rintro a ⟨g, hg, rfl⟩
    obtain ⟨h, hh, he, _⟩ := W_conj hp g hg
    refine (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, ⟨h, hh, rfl⟩, ?_⟩
    rw [ConjAct.toConjAct_smul, inv_inv, mul_assoc, ← he, inv_mul_cancel_left]

private noncomputable def W_form {p : ℕ} (hp : 0 < p) {k : ℤ}
    (f : ModularForm (level p) k) : ModularForm (level p) k :=
  ModularForm.mcast rfl (ModularForm.translate f (W p hp)) (W_normalizes hp).symm

private lemma coe_W_form {p : ℕ} (hp : 0 < p) {k : ℤ}
    (f : ModularForm (level p) k) :
    ⇑(W_form hp f) = (f : ℍ → ℂ) ∣[k] W p hp := rfl

private noncomputable def traceFun {p : ℕ} [Fact p.Prime] {k : ℤ}
    (f : ModularForm (level p) k) : ℍ → ℂ :=
  ∑ i : Option (ZMod p), (f : ℍ → ℂ) ∣[k] rep p i

private lemma slash_sl_of_mem {p : ℕ} {k : ℤ} (f : ModularForm (level p) k)
    (a : SL(2, ℤ)) (ha : a ∈ Gamma0 p) : (f : ℍ → ℂ) ∣[k] a = f :=
  SlashInvariantFormClass.slash_action_eq f _ ⟨a, ha, rfl⟩

private lemma traceFun_invariant {p : ℕ} [Fact p.Prime] {k : ℤ}
    (f : ModularForm (level p) k) (g : SL(2, ℤ)) :
    traceFun f ∣[k] g = traceFun f := by
  classical
  let e : Option (ZMod p) ≃ Option (ZMod p) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rep_mul_injective g))
  unfold traceFun
  rw [SlashAction.sum_slash]
  apply Fintype.sum_equiv e
  intro i
  rw [← SlashAction.slash_mul]
  let a := rep p i * g
  let b := rep p (bottomClass p a)
  change (f : ℍ → ℂ) ∣[k] a = (f : ℍ → ℂ) ∣[k] b
  have h := slash_sl_of_mem f (a * b⁻¹) (rep_rel a)
  rw [show a = (a * b⁻¹) * b by simp [mul_assoc], SlashAction.slash_mul, h]

private lemma traceFun_bounded {p : ℕ} [Fact p.Prime] {k : ℤ}
    (f : ModularForm (level p) k) : IsBoundedAtImInfty (traceFun f) := by
  classical
  unfold traceFun
  let G (i : Option (ZMod p)) : ℍ → ℂ := (f : ℍ → ℂ) ∣[k] rep p i
  change IsBoundedAtImInfty (∑ i, G i)
  have hg (i) : IsBoundedAtImInfty (G i) := ModularFormClass.bdd_at_infty_slash f (rep p i)
  generalize (Finset.univ : Finset (Option (ZMod p))) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero_form_isBoundedAtImInfty : IsBoundedAtImInfty (0 : ℍ → ℂ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Filter.BoundedAtFilter.add (hg i) ih

private noncomputable def traceForm {p : ℕ} [Fact p.Prime] {k : ℤ}
    (f : ModularForm (level p) k) : ModularForm fullLevel k where
  toFun := traceFun f
  slash_action_eq' := by
    rintro _ ⟨g, rfl⟩
    exact traceFun_invariant f g
  holo' := by
    change MDiff (traceFun f)
    unfold traceFun
    apply MDifferentiable.sum
    intro i _
    exact ModularFormClass.holo (ModularForm.translate f (mapGL ℝ (rep p i)))
  bdd_at_cusps' := by
    intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    rw [traceFun_invariant]
    exact traceFun_bounded f

private def atLevel (p : ℕ) {k : ℤ} (f : ModularForm fullLevel k) :
    ModularForm (level p) k where
  toFun := f
  slash_action_eq' := fun _ h => SlashInvariantFormClass.slash_action_eq f _ (level_le p h)
  holo' := ModularFormClass.holo f
  bdd_at_cusps' := fun h => f.bdd_at_cusps' (IsCusp.mono (level_le p) h)

private lemma periodOne (p : ℕ) : (1 : ℝ) ∈ (level p).strictPeriods := by
  rw [strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩

private lemma W_det {p : ℕ} (hp : 0 < p) : (W p hp).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp [W, Matrix.det_fin_two_of]

private lemma B_det {p : ℕ} (hp : 0 < p) (j : ℤ) : (B p hp j).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp [B, Matrix.det_fin_two_of]

private lemma W_denom {p : ℕ} (hp : 0 < p) (z : ℍ) :
    denom (W p hp) (z : ℂ) = (p : ℂ) * (z : ℂ) := by
  simp [denom, W]

private lemma B_denom {p : ℕ} (hp : 0 < p) (j : ℤ) (z : ℍ) :
    denom (B p hp j) (z : ℂ) = (p : ℂ) := by
  simp [denom, B]

private lemma coe_W_smul {p : ℕ} (hp : 0 < p) (z : ℍ) :
    ((W p hp • z : ℍ) : ℂ) = -1 / ((p : ℂ) * (z : ℂ)) := by
  rw [coe_smul_of_det_pos (by rw [W_det]; exact_mod_cast hp), W_denom]
  simp [num, W]

private lemma coe_B_smul {p : ℕ} (hp : 0 < p) (j : ℤ) (z : ℍ) :
    ((B p hp j • z : ℍ) : ℂ) = ((z : ℂ) + (j : ℂ)) / (p : ℂ) := by
  rw [coe_smul_of_det_pos (by rw [B_det]; exact_mod_cast hp), B_denom]
  simp [num, B]

private lemma sigma_W {p : ℕ} (hp : 0 < p) (c : ℂ) : σ (W p hp) c = c := by
  have hpos : 0 < (W p hp).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, W_det]
    exact_mod_cast hp
  simp [σ, hpos]

private lemma sigma_B {p : ℕ} (hp : 0 < p) (j : ℤ) (c : ℂ) : σ (B p hp j) c = c := by
  have hpos : 0 < (B p hp j).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, B_det]
    exact_mod_cast hp
  simp [σ, hpos]

private lemma slash_B {p : ℕ} (hp : 0 < p) (j : ℤ) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] B p hp j) z = (p : ℂ)⁻¹ * f (B p hp j • z) := by
  rw [ModularForm.slash_apply, sigma_B, B_det, abs_of_nonneg (Nat.cast_nonneg _),
    Complex.ofReal_natCast, B_denom, mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne')]
  simp [show k - 1 + -k = -1 by ring, mul_comm]

private lemma slash_W_mul {p : ℕ} (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] W p hp) z = (p : ℂ)⁻¹ * (z : ℂ) ^ (-k) * f (W p hp • z) := by
  rw [ModularForm.slash_apply, sigma_W, W_det, abs_of_nonneg (Nat.cast_nonneg _),
    Complex.ofReal_natCast, W_denom, mul_zpow, mul_assoc, ← mul_assoc ((p : ℂ) ^ _),
    ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne')]
  rw [show k - 1 + -k = -1 by ring, _root_.zpow_neg_one]
  ring

private def scale {p : ℕ} (hp : 0 < p) (z : ℍ) : ℍ :=
  ⟨(p : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr hp) z.im_pos⟩

private lemma slash_W_levelOne {p : ℕ} (hp : 0 < p) {k : ℤ}
    (f : ModularForm fullLevel k) (z : ℍ) :
    ((f : ℍ → ℂ) ∣[k] W p hp) z = (p : ℂ) ^ (k - 1) * f (scale hp z) := by
  have harg : W p hp • z = ModularGroup.S • scale hp z := by
    ext
    rw [coe_W_smul, UpperHalfPlane.modular_S_smul]
    simp [scale, div_eq_mul_inv]
  have hs := congrFun (SlashInvariantFormClass.slash_action_eq f _ ⟨ModularGroup.S, rfl⟩)
    (scale hp z)
  change ((f : ℍ → ℂ) ∣[k] ModularGroup.S) (scale hp z) = _ at hs
  rw [ModularForm.SL_slash_apply] at hs
  have hsd : denom (mapGL ℝ ModularGroup.S) (scale hp z : ℂ) = (p : ℂ) * z := by
    change ((mapGL ℝ ModularGroup.S).val 1 0 : ℂ) * (scale hp z : ℂ) +
      ((mapGL ℝ ModularGroup.S).val 1 1 : ℂ) = _
    rw [show (mapGL ℝ ModularGroup.S).val 1 0 = 1 by rw [map_entry]; norm_num [ModularGroup.S],
      show (mapGL ℝ ModularGroup.S).val 1 1 = 0 by rw [map_entry]; norm_num [ModularGroup.S]]
    simp [scale]
  change f (ModularGroup.S • scale hp z) *
    denom (mapGL ℝ ModularGroup.S) (scale hp z : ℂ) ^ (-k) = f (scale hp z) at hs
  rw [hsd, ← harg] at hs
  rw [ModularForm.slash_apply, sigma_W, W_det, abs_of_nonneg (Nat.cast_nonneg _),
    Complex.ofReal_natCast, W_denom, mul_comm (f _), mul_assoc, hs]

open Function Periodic

private lemma qParam_pow_nat {p : ℕ} (hp : 0 < p) (z : ℂ) :
    (qParam (p : ℝ) z) ^ p = qParam 1 z := by
  simp only [qParam, ← Complex.exp_nat_mul, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
  congr 1
  field_simp [(Nat.cast_ne_zero.mpr hp.ne' : (p : ℂ) ≠ 0)]

private lemma qParam_at_B {p : ℕ} (hp : 0 < p) (j : ℤ) (z : ℍ) :
    qParam 1 (B p hp j • z : ℍ) = qParam (p : ℝ) z * qParam (p : ℝ) (j : ℂ) := by
  rw [coe_B_smul]
  simp only [qParam, Complex.ofReal_natCast, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

private lemma qParam_at_scale {p : ℕ} (hp : 0 < p) (z : ℍ) :
    qParam 1 (scale hp z) = qParam 1 z ^ p := by
  simp only [qParam, scale, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma hasSum_expand {p : ℕ} (hp : 0 < p) (c : PowerSeries ℂ) (q v : ℂ)
    (hs : HasSum (fun n : ℕ => c.coeff n • (q ^ p) ^ n) v) :
    HasSum (fun n : ℕ => ((PowerSeries.expand p hp.ne') c).coeff n • q ^ n) v := by
  have he : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  apply (he.hasSum_iff ?_).mp
  · convert hs using 1
    ext n
    simp [PowerSeries.coeff_expand, hp.ne', pow_mul]
  · intro n hn
    have hnd : ¬ p ∣ n := by
      intro hd
      obtain ⟨a, rfl⟩ := hd
      exact hn ⟨a, rfl⟩
    simp [PowerSeries.coeff_expand, hnd]

private lemma traceFun_W_apply {p : ℕ} [Fact p.Prime] (hp : 0 < p) {k : ℤ}
    (f : ModularForm (level p) k) (z : ℍ) :
    traceForm (W_form hp f) z = W_form hp f z +
      ∑ j : ZMod p, (p : ℂ)⁻¹ * f (B p hp (j.val : ℤ) • z) := by
  change (∑ i : Option (ZMod p), ((W_form hp f : ℍ → ℂ) ∣[k] rep p i)) z = _
  rw [Finset.sum_apply, Fintype.sum_option]
  simp only [rep, SlashAction.slash_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coe_W_form, ModularForm.SL_slash, ← SlashAction.slash_mul]
  change ((f : ℍ → ℂ) ∣[k] (W p hp * mapGL ℝ (unipotentRep j.val))) z = _
  rw [W_mul_rep, slash_B]

private lemma periodNat_fullLevel (p : ℕ) : (p : ℝ) ∈ fullLevel.strictPeriods := by
  simpa using fullLevel.strictPeriods.nsmul_mem one_mem_strictPeriods_SL p

/-- At width p, compare the coefficients of index p * n and then return to width one. -/
private lemma trace_coeff {p : ℕ} [Fact p.Prime] (hp : 0 < p) {k : ℤ}
    (f : ModularForm (level p) k) (n : ℕ) :
    (qExpansion 1 (traceForm (W_form hp f) : ℍ → ℂ)).coeff n =
      (qExpansion 1 (W_form hp f : ℍ → ℂ)).coeff n +
        (qExpansion 1 (f : ℍ → ℂ)).coeff (p * n) := by
  let A := qExpansion 1 (f : ℍ → ℂ)
  let H := qExpansion 1 (W_form hp f : ℍ → ℂ)
  let T := qExpansion 1 (traceForm (W_form hp f) : ℍ → ℂ)
  let E := PowerSeries.expand p hp.ne' (R := ℂ)
  let c (m : ℕ) : ℂ := (E H).coeff m +
    ∑ j : ZMod p, (p : ℂ)⁻¹ * ((qParam (p : ℝ) (j.val : ℤ)) ^ m * A.coeff m)
  have hs₁ (z : ℍ) : HasSum (fun m : ℕ => (E T).coeff m • qParam (p : ℝ) z ^ m)
      (traceForm (W_form hp f) z) := by
    apply hasSum_expand hp
    rw [qParam_pow_nat hp]
    exact ModularForm.hasSum_qExpansion (traceForm (W_form hp f)) one_pos one_mem_strictPeriods_SL _
  have hs₂ (z : ℍ) : HasSum (fun m : ℕ => c m • qParam (p : ℝ) z ^ m)
      (traceForm (W_form hp f) z) := by
    have hh : HasSum (fun m : ℕ => (E H).coeff m • qParam (p : ℝ) z ^ m)
        (W_form hp f z) := by
      apply hasSum_expand hp
      rw [qParam_pow_nat hp]
      exact ModularForm.hasSum_qExpansion (W_form hp f) one_pos (periodOne p) _
    have hb (j : ZMod p) : HasSum (fun m : ℕ =>
        ((p : ℂ)⁻¹ * (qParam (p : ℝ) (j.val : ℤ) ^ m * A.coeff m)) • qParam (p : ℝ) z ^ m)
        ((p : ℂ)⁻¹ * f (B p hp (j.val : ℤ) • z)) := by
      have h := (ModularForm.hasSum_qExpansion (f := f) one_pos (periodOne p)
        (B p hp (j.val : ℤ) • z)).mul_left (p : ℂ)⁻¹
      rw [qParam_at_B hp] at h
      have he (m : ℕ) : (p : ℂ)⁻¹ * (A.coeff m •
          (qParam (p : ℝ) z * qParam (p : ℝ) (j.val : ℤ)) ^ m) =
          ((p : ℂ)⁻¹ * (qParam (p : ℝ) (j.val : ℤ) ^ m * A.coeff m)) •
            qParam (p : ℝ) z ^ m := by
        simp only [smul_eq_mul, mul_pow]
        ring
      simpa only [← he] using! h
    have hs := hh.add (hasSum_sum (s := Finset.univ) fun j _ => hb j)
    rw [traceFun_W_apply hp]
    convert hs using 1
    ext m
    simp only [c, add_smul, Finset.sum_smul]
  have hana := ModularFormClass.analyticAt_cuspFunction_zero (traceForm (W_form hp f))
    (Nat.cast_pos.mpr hp) (periodNat_fullLevel p)
  have he := (UpperHalfPlane.qExpansion_coeff_unique _ (Nat.cast_pos.mpr hp) hana hs₁ (p * n)).trans
    (UpperHalfPlane.qExpansion_coeff_unique _ (Nat.cast_pos.mpr hp) hana hs₂ (p * n)).symm
  change (E T).coeff (p * n) = c (p * n) at he
  simp only [c, E, PowerSeries.coeff_expand, dvd_mul_right, if_pos, Nat.mul_div_cancel_left _ hp,
    pow_mul, qParam_pow_nat hp] at he
  have hu (j : ZMod p) : qParam 1 ((j.val : ℤ) : ℂ) = 1 := by
    simpa [qParam, mul_comm] using Complex.exp_int_mul_two_pi_mul_I j.val
  simp only [hu, one_pow, one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at he
  rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), one_mul] at he

private lemma W_levelOne_qExpansion {p : ℕ} (hp : 0 < p) {k : ℤ}
    (f : ModularForm fullLevel k) :
    qExpansion 1 (W_form hp (atLevel p f) : ℍ → ℂ) =
      (p : ℂ) ^ (k - 1) • PowerSeries.expand p hp.ne' (qExpansion 1 (f : ℍ → ℂ)) := by
  ext n
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (periodOne p)
    (f := W_form hp (atLevel p f)) (c := fun n => (((p : ℂ) ^ (k - 1) • PowerSeries.expand p hp.ne'
      (qExpansion 1 (f : ℍ → ℂ))) : PowerSeries ℂ).coeff n) ?_ n
  intro z
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL (scale hp z)
  rw [qParam_at_scale] at h
  have hs := (hasSum_expand hp _ _ _ h).mul_left ((p : ℂ) ^ (k - 1))
  rw [coe_W_form]
  change HasSum _ (((f : ℍ → ℂ) ∣[k] W p hp) z)
  rw [slash_W_levelOne]
  simpa only [PowerSeries.coeff_smul, smul_eq_mul, mul_assoc] using hs


open scoped Topology ArithmeticFunction.sigma
open Filter

private def away (p : ℕ) : Subring ℂ where
  carrier := {x | ∃ a : ℤ, ∃ e : ℕ, x * (p : ℂ) ^ e = (a : ℂ)}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, e, ha⟩ ⟨b, f, hb⟩
    refine ⟨a * (p : ℤ) ^ f + b * (p : ℤ) ^ e, e + f, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination (p : ℂ) ^ f * ha + (p : ℂ) ^ e * hb
  mul_mem' := by
    rintro x y ⟨a, e, ha⟩ ⟨b, f, hb⟩
    refine ⟨a * b, e + f, ?_⟩
    push_cast
    rw [pow_add, ← ha, ← hb]
    ring
  neg_mem' := by
    rintro x ⟨a, e, ha⟩
    exact ⟨-a, e, by rw [neg_mul, ha, Int.cast_neg]⟩

private lemma away_zpow {p : ℕ} (hp : 0 < p) (k : ℤ) : (p : ℂ) ^ k ∈ away p := by
  cases k with
  | ofNat n => exact ⟨(p : ℤ) ^ n, 0, by simp⟩
  | negSucc n =>
    exact ⟨1, n + 1, by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]
      simp⟩

private def seriesIn (R : Subring ℂ) (A : PowerSeries ℂ) : Prop :=
  ∀ n, A.coeff n ∈ R

private lemma seriesIn_zero (R : Subring ℂ) : seriesIn R 0 := by
  intro n
  simp

private lemma seriesIn_one (R : Subring ℂ) : seriesIn R 1 := by
  intro n
  by_cases h : n = 0 <;> simp [PowerSeries.coeff_one, h]

private lemma seriesIn_mul {R : Subring ℂ} {A B : PowerSeries ℂ}
    (ha : seriesIn R A) (hb : seriesIn R B) : seriesIn R (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact R.sum_mem fun ij _ => R.mul_mem (ha _) (hb _)

private lemma seriesIn_pow {R : Subring ℂ} {A : PowerSeries ℂ}
    (ha : seriesIn R A) (n : ℕ) : seriesIn R (A ^ n) := by
  induction n with
  | zero => simpa using seriesIn_one R
  | succ n ih => rw [pow_succ]; exact seriesIn_mul ih ha

private lemma seriesIn_smul {R : Subring ℂ} {A : PowerSeries ℂ} {x : ℂ}
    (hx : x ∈ R) (ha : seriesIn R A) : seriesIn R (x • A) := by
  intro n
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  exact R.mul_mem hx (ha n)

private lemma seriesIn_expand {p : ℕ} (hp : p ≠ 0) {R : Subring ℂ} {A : PowerSeries ℂ}
    (ha : seriesIn R A) : seriesIn R (PowerSeries.expand p hp A) := by
  intro n
  rw [PowerSeries.coeff_expand]
  split_ifs
  · exact ha _
  · exact R.zero_mem

/-- A series with integral coefficients and leading coefficient one can be cancelled. -/
private lemma seriesIn_cancel {R : Subring ℂ} {A B : PowerSeries ℂ} (r : ℕ)
    (hb : seriesIn R B) (hvanish : ∀ i < r, B.coeff i = 0) (hlead : B.coeff r = 1)
    (hab : seriesIn R (B * A)) : seriesIn R A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := Finset.HasAntidiagonal.antidiagonal (r + n)
    have hm : (r, n) ∈ s := by simp [s]
    have he := Finset.sum_erase_add s (fun ij => B.coeff ij.1 * A.coeff ij.2) hm
    rw [hlead, one_mul, ← PowerSeries.coeff_mul] at he
    have hs : (∑ ij ∈ s.erase (r, n), B.coeff ij.1 * A.coeff ij.2) ∈ R := by
      apply R.sum_mem
      rintro ⟨i, j⟩ hij
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hij
      have hij' : i + j = r + n := by simpa [s] using hmem
      by_cases hi : i < r
      · simp [hvanish _ hi]
      · have hlt : j < n := by
          by_contra! hh
          have hi' : i = r := by omega
          have hj' : j = n := by omega
          exact hne (by subst i; subst j; rfl)
        exact R.mul_mem (hb i) (ih j hlt)
    have hsub : A.coeff n = (B * A).coeff (r + n) -
        (∑ ij ∈ s.erase (r, n), B.coeff ij.1 * A.coeff ij.2) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact he
    rw [hsub]
    exact R.sub_mem (hab _) hs

private lemma eisenstein_four_coeff (n : ℕ) : ∃ a : ℤ,
    (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n = (a : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  rw [hb] at h
  rw [h]
  split_ifs
  · exact ⟨1, by simp⟩
  · refine ⟨240 * (σ 3 n : ℤ), ?_⟩
    push_cast
    norm_num

private lemma bernoulliSix : bernoulli 6 = 1 / 42 := by
  have h₂ : bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]
  have h₃ : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h₄ : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have h₅ : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [bernoulli_zero, bernoulli_one, h₂, h₃, h₄, h₅] at h
  norm_num [Nat.choose_eq_factorial_div_factorial] at h
  linarith

private lemma eisenstein_six_coeff (n : ℕ) : ∃ a : ℤ,
    (qExpansion 1 (E₆ : ℍ → ℂ)).coeff n = (a : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ n
  rw [bernoulliSix] at h
  rw [h]
  split_ifs
  · exact ⟨1, by simp⟩
  · refine ⟨-504 * (σ 5 n : ℤ), ?_⟩
    push_cast
    norm_num

private lemma eisenstein_four_zero : (qExpansion 1 (E₄ : ℍ → ℂ)).coeff 0 = 1 := by
  exact (EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 0).trans (if_pos rfl)

private lemma eisenstein_six_zero : (qExpansion 1 (E₆ : ℍ → ℂ)).coeff 0 = 1 := by
  exact (EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 0).trans (if_pos rfl)

private lemma seriesIn_of_int {R : Subring ℂ} {A : PowerSeries ℂ}
    (h : ∀ n, ∃ a : ℤ, A.coeff n = (a : ℂ)) : seriesIn R A := by
  intro n
  obtain ⟨a, ha⟩ := h n
  rw [ha]
  exact intCast_mem R a

section Discriminant

open Complex

private noncomputable def discrPoly (N : ℕ) : Polynomial ℤ :=
  Polynomial.X * (∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))) ^ 24

private noncomputable def discrApprox (N : ℕ) : ℂ → ℂ :=
  fun q => ((discrPoly N).map (Int.castRingHom ℂ)).eval q

private lemma discrApprox_apply (N : ℕ) (q : ℂ) :
    discrApprox N q = q * (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ 24 := by
  simp [discrApprox, discrPoly, Polynomial.map_prod, Polynomial.eval_prod]

private noncomputable def discrProd (q : ℂ) : ℂ := ∏' i : ℕ, (1 - q ^ (i + 1))

private lemma discr_tluo : TendstoLocallyUniformlyOn discrApprox
    (fun q => q * discrProd q ^ 24) atTop (Metric.ball 0 1) := by
  have hG : ContinuousOn discrProd (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hP : TendstoLocallyUniformlyOn (fun N q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
      discrProd atTop (Metric.ball 0 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hconst (g : ℂ → ℂ) : TendstoLocallyUniformlyOn (fun (_ : ℕ) => g) g atTop (Metric.ball 0 1) := by
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hpow : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun N q => (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ m) (fun q => discrProd q ^ m)
        atTop (Metric.ball 0 1) := by
    intro m
    induction m with
    | zero => simpa using (hconst (fun _ => 1))
    | succ m ih =>
      convert ih.mul₀ hP (hG.pow m) hG using 1
      · ext N q
        simp only [Pi.mul_apply, pow_succ]
      · ext q
        simp only [Pi.mul_apply, pow_succ]
  have h := (hconst id).mul₀ (hpow 24) continuousOn_id (hG.pow 24)
  convert h using 1
  · ext N q
    simp only [discrApprox_apply, Pi.mul_apply, id_eq]
  · rfl

private lemma iter_poly (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

private lemma discrIter_tluo (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv k (discrApprox N))
      (iteratedDeriv k (fun q => q * discrProd q ^ 24)) atTop (Metric.ball 0 1) := by
  induction k with
  | zero => simpa using discr_tluo
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Filter.Eventually.of_forall fun N => by
      change DifferentiableOn ℂ (iteratedDeriv k (fun q => ((discrPoly N).map (Int.castRingHom ℂ)).eval q)) _
      rw [iter_poly]
      exact (Polynomial.differentiable _).differentiableOn) Metric.isOpen_ball

private lemma discr_eventually : cuspFunction 1 ModularForm.discriminant =ᶠ[nhds 0]
    (fun q => q * discrProd q ^ 24) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))]
    with q hq
  rw [ModularForm.discriminant_cuspFunction_eqOn hq]
  simp only [discrProd]
  rw [(ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

private lemma iter_eventually {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[nhds 0] iteratedDeriv k g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv

private lemma discr_coeff_int (k : ℕ) : ∃ a : ℤ,
    (qExpansion 1 ModularForm.discriminant).coeff k = (a : ℂ) := by
  rw [UpperHalfPlane.qExpansion_coeff, (iter_eventually discr_eventually k).eq_of_nhds]
  have hc : IsClosed (Set.range (fun z : ℤ => (z : ℂ))) := by
    have hr := (Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real).isClosed_range
    simpa only [Function.comp_def, Complex.ofReal_intCast] using hr
  have ht := (discrIter_tluo k).tendsto_at (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))
  have ht' := (tendsto_const_nhds (x := (k.factorial : ℂ)⁻¹)).mul ht
  have hm := hc.mem_of_tendsto ht' (Filter.Eventually.of_forall fun N => by
    refine ⟨(discrPoly N).coeff k, ?_⟩
    change ((discrPoly N).coeff k : ℂ) = (k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun q => ((discrPoly N).map (Int.castRingHom ℂ)).eval q) 0
    rw [iter_poly]
    dsimp only
    rw [← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, Polynomial.coeff_map]
    simp [Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_ne_zero])
  exact ⟨hm.choose, hm.choose_spec.symm⟩

end Discriminant

private noncomputable abbrev deltaMF : ModularForm fullLevel 12 := CuspForm.discriminant

private lemma delta_shift :
    ∃ D : PowerSeries ℂ, qExpansion 1 (deltaMF : ℍ → ℂ) = PowerSeries.X * D ∧
      PowerSeries.constantCoeff D = 1 := by
  have hz := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant
    one_pos one_mem_strictPeriods_SL
  obtain ⟨D, hD⟩ := (PowerSeries.X_dvd_iff (φ := qExpansion 1 (deltaMF : ℍ → ℂ))).mpr
    (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  refine ⟨D, hD, ?_⟩
  have h := ModularForm.discriminant_qExpansion_coeff_one
  change (qExpansion 1 (deltaMF : ℍ → ℂ)).coeff 1 = 1 at h
  rwa [hD, show (1 : ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff] at h

private lemma weighted_basis (d i : ℕ) (hi : i ≤ d) :
    ∃ f : ModularForm fullLevel (12 * (d : ℤ)),
      (∀ R : Subring ℂ, seriesIn R (qExpansion 1 (f : ℍ → ℂ))) ∧
      (∀ n < i, (qExpansion 1 (f : ℍ → ℂ)).coeff n = 0) ∧
      (qExpansion 1 (f : ℍ → ℂ)).coeff i = 1 := by
  let f : ModularForm fullLevel (12 * (d : ℤ)) :=
    ModularForm.mcast (show (i : ℤ) * 12 + (3 * (d - i) : ℕ) * 4 = 12 * (d : ℤ) by
      push_cast
      rw [Nat.cast_sub hi]
      ring) ((deltaMF.pow i).mul (E₄.pow (3 * (d - i))))
  have hq : qExpansion 1 (f : ℍ → ℂ) =
      (qExpansion 1 (deltaMF : ℍ → ℂ)) ^ i * (qExpansion 1 (E₄ : ℍ → ℂ)) ^ (3 * (d - i)) := by
    simp only [f, ModularForm.coe_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  refine ⟨f, fun R => ?_, ?_⟩
  · rw [hq]
    exact seriesIn_mul (seriesIn_pow (seriesIn_of_int discr_coeff_int) _)
      (seriesIn_pow (seriesIn_of_int eisenstein_four_coeff) _)
  · obtain ⟨D, hD, hD0⟩ := delta_shift
    have hE0 : PowerSeries.constantCoeff (qExpansion 1 (E₄ : ℍ → ℂ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, eisenstein_four_zero]
    rw [hq, hD, mul_pow, mul_assoc]
    refine ⟨fun n hn => by simp [PowerSeries.coeff_X_pow_mul', hn.not_ge], ?_⟩
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff, hD0, hE0]

/-- Subtract the successive leading terms and apply the level-one Sturm bound. -/
private lemma levelOne_integral_prefix {R : Subring ℂ} (d : ℕ)
    (f : ModularForm fullLevel (12 * (d : ℤ)))
    (hf : ∀ n ≤ d, (qExpansion 1 (f : ℍ → ℂ)).coeff n ∈ R) :
    seriesIn R (qExpansion 1 (f : ℍ → ℂ)) := by
  have aux (t : ℕ) : ∀ n, n + t = d + 1 → ∀ f : ModularForm fullLevel (12 * (d : ℤ)),
      (∀ i < n, (qExpansion 1 (f : ℍ → ℂ)).coeff i = 0) →
      (∀ i ≤ d, (qExpansion 1 (f : ℍ → ℂ)).coeff i ∈ R) →
      seriesIn R (qExpansion 1 (f : ℍ → ℂ)) := by
    induction t with
    | zero =>
      intro n hn g hg _
      have hg0 : g = 0 := by
        apply ModularForm.sturm_bound_levelOne
        have he : (12 * (d : ℤ)).toNat / 12 = d := by omega
        rw [he]
        apply lt_of_lt_of_le (show (d : ℕ∞) < (d + 1 : ℕ) by exact_mod_cast Nat.lt_succ_self d)
        exact PowerSeries.nat_le_order _ _ (fun i hi => hg i (by omega))
      rw [hg0]
      simpa only [FunLike.coe_zero, qExpansion_zero] using seriesIn_zero R
    | succ t ih =>
      intro n hn g hg hgi
      have hnd : n ≤ d := by omega
      obtain ⟨b, hb, hblow, hbdiag⟩ := weighted_basis d n hnd
      let a := (qExpansion 1 (g : ℍ → ℂ)).coeff n
      let g' := g - a • b
      have hq (i : ℕ) : (qExpansion 1 (g' : ℍ → ℂ)).coeff i =
          (qExpansion 1 (g : ℍ → ℂ)).coeff i - a * (qExpansion 1 (b : ℍ → ℂ)).coeff i := by
        change (qExpansion 1 ((g : ℍ → ℂ) - ⇑(a • b))).coeff i = _
        rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL g (a • b),
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a b,
          map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      have hg' := ih (n + 1) (by omega) g' (fun i hi => by
        rw [hq]
        by_cases he : i = n
        · subst i
          simp [hbdiag, a]
        · rw [hg i (by omega), hblow i (by omega), mul_zero, sub_zero])
        (fun i hi => by rw [hq]; exact R.sub_mem (hgi i hi) (R.mul_mem (hgi n hnd) (hb R i)))
      intro i
      have he := R.add_mem (hg' i) (R.mul_mem (hgi n hnd) (hb R i))
      rwa [hq, sub_add_cancel] at he
  exact aux (d + 1) 0 (by omega) f (by simp) hf

private noncomputable def multiplier (r a b : ℕ) :
    ModularForm fullLevel ((r : ℤ) * 12 + (a : ℤ) * 4 + (b : ℤ) * 6) :=
  ((deltaMF.pow r).mul (E₄.pow a)).mul (E₆.pow b)

private lemma multiplier_data (r a b : ℕ) :
    (∀ R : Subring ℂ, seriesIn R (qExpansion 1 (multiplier r a b : ℍ → ℂ))) ∧
    ∃ U : PowerSeries ℂ, PowerSeries.constantCoeff U = 1 ∧
      qExpansion 1 (multiplier r a b : ℍ → ℂ) = PowerSeries.X ^ r * U := by
  have hq : qExpansion 1 (multiplier r a b : ℍ → ℂ) =
      (qExpansion 1 (deltaMF : ℍ → ℂ)) ^ r *
      (qExpansion 1 (E₄ : ℍ → ℂ)) ^ a * (qExpansion 1 (E₆ : ℍ → ℂ)) ^ b := by
    simp only [multiplier, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  refine ⟨fun R => ?_, ?_⟩
  · rw [hq]
    exact seriesIn_mul
      (seriesIn_mul (seriesIn_pow (seriesIn_of_int discr_coeff_int) r)
        (seriesIn_pow (seriesIn_of_int eisenstein_four_coeff) a))
      (seriesIn_pow (seriesIn_of_int eisenstein_six_coeff) b)
  · obtain ⟨D, hD, hD0⟩ := delta_shift
    refine ⟨D ^ r * (qExpansion 1 (E₄ : ℍ → ℂ)) ^ a *
      (qExpansion 1 (E₆ : ℍ → ℂ)) ^ b, ?_, ?_⟩
    · have hE4 : PowerSeries.constantCoeff (qExpansion 1 (E₄ : ℍ → ℂ)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, eisenstein_four_zero]
      have hE6 : PowerSeries.constantCoeff (qExpansion 1 (E₆ : ℍ → ℂ)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, eisenstein_six_zero]
      simp [hD0, hE4, hE6]
    · rw [hq, hD, mul_pow]
      ac_rfl

private lemma qExpansion_W_product {p : ℕ} (hp : 0 < p) {k w : ℤ}
    (f : ModularForm (level p) k) (g : ModularForm fullLevel w) :
    qExpansion 1 (W_form hp (f.mul (atLevel p g)) : ℍ → ℂ) =
      ((p : ℂ) ^ w) •
        (PowerSeries.expand p hp.ne' (qExpansion 1 (g : ℍ → ℂ)) *
          qExpansion 1 (W_form hp f : ℍ → ℂ)) := by
  have he : (W_form hp (f.mul (atLevel p g)) : ℍ → ℂ) =
      (p : ℂ) • ⇑((W_form hp f).mul (W_form hp (atLevel p g))) := by
    simp only [coe_W_form, ModularForm.coe_mul, ModularForm.mul_slash, W_det,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    rfl
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hscalar : (p : ℂ) * (p : ℂ) ^ (w - 1) = (p : ℂ) ^ w := by
    nth_rewrite 1 [← zpow_one (p : ℂ)]
    rw [← zpow_add₀ hp']
    congr 1
    ring
  rw [he, ModularForm.qExpansion_smul one_pos (periodOne p),
    ModularForm.qExpansion_mul one_pos (periodOne p), W_levelOne_qExpansion,
    mul_smul_comm, smul_smul, hscalar, mul_comm]

/-- Multiplying by a high discriminant power puts the Fricke term above the Sturm bound. -/
private lemma W_integral_even {p : ℕ} (hp : p.Prime) (m : ℤ)
    (f : ModularForm (level p) (m + m)) (hf : seriesIn (away p) (qExpansion 1 (f : ℍ → ℂ))) :
    seriesIn (away p) (qExpansion 1 (W_form hp.pos f : ℍ → ℂ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let a := (m % 3).toNat
  let b := (m % 2).toNat
  let d := m - m / 3 - m / 2
  let r := d.natAbs + 1
  let w := (r : ℤ) * 12 + (a : ℤ) * 4 + (b : ℤ) * 6
  let D := (d + (r : ℤ)).toNat
  have hD : (D : ℤ) = d + (r : ℤ) := by
    dsimp [D, r]
    omega
  have hweight : m + m + w = 12 * (D : ℤ) := by
    dsimp [w, d, a, b] at hD ⊢
    omega
  have hlarge : D < p * r := by
    have hlt : D < 2 * r := by
      dsimp [r] at hD ⊢
      omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right r hp.two_le)
  let g := multiplier r a b
  let F := f.mul (atLevel p g)
  let H := W_form hp.pos F
  let T : ModularForm fullLevel (12 * (D : ℤ)) :=
    ModularForm.mcast hweight (traceForm H)
  let B := PowerSeries.expand p hp.ne_zero (qExpansion 1 (g : ℍ → ℂ))
  let A := qExpansion 1 (W_form hp.pos f : ℍ → ℂ)
  obtain ⟨hg, U, hU0, hU⟩ := multiplier_data r a b
  have hg' : seriesIn (away p) (qExpansion 1 (g : ℍ → ℂ)) := hg _
  have hF : seriesIn (away p) (qExpansion 1 (F : ℍ → ℂ)) := by
    rw [show qExpansion 1 (F : ℍ → ℂ) =
        qExpansion 1 (f : ℍ → ℂ) * qExpansion 1 (g : ℍ → ℂ) from
      ModularForm.qExpansion_mul one_pos (periodOne p) f (atLevel p g)]
    exact seriesIn_mul hf hg'
  have hH : qExpansion 1 (H : ℍ → ℂ) = (p : ℂ) ^ w • (B * A) :=
    qExpansion_W_product hp.pos f g
  have hB : B = PowerSeries.X ^ (p * r) * PowerSeries.expand p hp.ne_zero U := by
    dsimp only [B, g]
    rw [hU, map_mul, map_pow, PowerSeries.expand_X, pow_mul]
  have hB0 := PowerSeries.constantCoeff_expand p hp.ne_zero U
  have hT (n : ℕ) : (qExpansion 1 (T : ℍ → ℂ)).coeff n =
      (qExpansion 1 (H : ℍ → ℂ)).coeff n + (qExpansion 1 (F : ℍ → ℂ)).coeff (p * n) :=
    trace_coeff hp.pos F n
  have hlow : ∀ n < p * r, (qExpansion 1 (H : ℍ → ℂ)).coeff n = 0 := by
    intro n hn
    rw [hH, PowerSeries.coeff_smul, hB, mul_assoc,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
  have htrace : seriesIn (away p) (qExpansion 1 (T : ℍ → ℂ)) := by
    apply levelOne_integral_prefix D
    intro n hn
    rw [hT, hlow n (lt_of_le_of_lt hn hlarge), zero_add]
    exact hF _
  have hHintegral : seriesIn (away p) (qExpansion 1 (H : ℍ → ℂ)) := by
    intro n
    have h := (away p).sub_mem (htrace n) (hF (p * n))
    rwa [hT, add_sub_cancel_right] at h
  have hc : seriesIn (away p) (B * A) := by
    have h := seriesIn_smul (away_zpow hp.pos (-w)) hHintegral
    rw [hH, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
      neg_add_cancel, zpow_zero, one_smul] at h
    exact h
  refine seriesIn_cancel (B := B) (p * r) (seriesIn_expand hp.ne_zero hg') ?_ ?_ hc
  · intro n hn
    rw [hB, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hB, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, hB0, hU0]

private lemma mapGL_neg_one : mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℝ) := by
  ext i j
  rw [map_entry]
  fin_cases i <;> fin_cases j <;> simp

private lemma odd_form_zero {p : ℕ} {k : ℤ} (hk : Odd k)
    (f : ModularForm (level p) k) : (f : ℍ → ℂ) = 0 := by
  funext z
  have hm : (-1 : SL(2, ℤ)) ∈ Gamma0 p := by simp [Gamma0_mem]
  have hs := congrFun (slash_sl_of_mem f (-1) hm) z
  rw [ModularForm.SL_slash_apply] at hs
  change f ((mapGL ℝ (-1 : SL(2, ℤ))) • z) *
    denom (mapGL ℝ (-1 : SL(2, ℤ))) z ^ (-k) = f z at hs
  rw [mapGL_neg_one, UpperHalfPlane.neg_smul, one_smul, denom_neg, denom_one,
    _root_.zpow_neg, hk.neg_one_zpow, inv_neg, inv_one, mul_neg, mul_one] at hs
  change f z = 0
  linear_combination -(1 / 2 : ℂ) * hs

private lemma fricke_even_eq {p : ℕ} (hp : 0 < p) (m : ℤ)
    (f : ModularForm (level p) (m + m)) :
    OMA.S_mo_232980.fricke p (m + m) f =
      (p : ℂ) ^ (1 - m) • (W_form hp f : ℍ → ℂ) := by
  funext z
  rw [OMA.S_mo_232980.fricke]
  have hexp : -((m + m : ℤ) : ℝ) / 2 = ((-m : ℤ) : ℝ) := by push_cast; ring
  have harg : UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ))) = W p hp • z := by
    rw [← coe_W_smul hp]
    simp
  have hR : Real.rpow (p : ℝ) ((-m : ℤ) : ℝ) = (p : ℝ) ^ (-m) :=
    Real.rpow_intCast _ _
  have hscalar : (p : ℂ) ^ (1 - m) * (p : ℂ)⁻¹ = (p : ℂ) ^ (-m) := by
    rw [← _root_.zpow_neg_one (p : ℂ), ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne')]
    congr 1
    ring
  rw [hexp, hR, Complex.ofReal_zpow, Complex.ofReal_natCast, harg, Pi.smul_apply,
    coe_W_form, slash_W_mul, smul_eq_mul, ← hscalar]
  ring

private theorem fricke_integral (p : ℕ) (hp : p.Prime) (k : ℤ)
    (f : ModularForm (level p) k) (hf : OMA.S_mo_232980.hasIntegralExpansionAwayFrom p f) :
    OMA.S_mo_232980.hasIntegralExpansionAwayFrom p (OMA.S_mo_232980.fricke p k f) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | hk
  · change seriesIn (away p) (qExpansion 1 (f : ℍ → ℂ)) at hf
    change seriesIn (away p) (qExpansion 1 (OMA.S_mo_232980.fricke p (m + m) f))
    rw [fricke_even_eq hp.pos,
      ModularForm.qExpansion_smul one_pos (periodOne p) _ (W_form hp.pos f)]
    exact seriesIn_smul (away_zpow hp.pos _) (W_integral_even hp m f hf)
  · have hzero : OMA.S_mo_232980.fricke p k f = 0 := by
      rw [odd_form_zero hk f]
      funext z
      simp [OMA.S_mo_232980.fricke]
    change seriesIn (away p) (qExpansion 1 (OMA.S_mo_232980.fricke p k f))
    rw [hzero, qExpansion_zero]
    exact seriesIn_zero _

end OMA.FrickeProof

open OMA.FrickeProof

theorem OMA.solution : type_of% @OMA.S_mo_232980.main := by
  exact fricke_integral

