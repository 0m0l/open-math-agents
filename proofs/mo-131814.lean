import OMAStatements.S_mo_131814

/-
Crux. There exists a weight two cusp form h for Γ₀(23) such that, for every z : ℍ,
h(z) = (η(z)η(23z))² and, for every n : ℕ, the coefficient of exp(2πiz)ⁿ in h
at infinity equals the coefficient of Xⁿ in the integer polynomial
(X ∏_{0 ≤ j < n} (1 - X^(j+1))(1 - X^(23(j+1))))², cast to ℂ.
-/

namespace OMA.Mo131814

open OMA.S_mo_131814 UpperHalfPlane CongruenceSubgroup Polynomial
open scoped MatrixGroups ModularForm NumberField Manifold

private abbrev G0 : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma0 23)
private abbrev S23 := CuspForm G0 2

private def hecke {R : Type*} [Ring R] (p : ℕ) (s : ℕ → R) (n : ℕ) : R :=
  s (p * n) + if p ≠ 23 ∧ p ∣ n then (p : R) * s (n / p) else 0

section

open Matrix
open scoped Pointwise

private abbrev MatZ := Matrix (Fin 2) (Fin 2) ℤ

private def heckeRep (p : ℕ) : Option (Fin p) → MatZ
  | none => !![(p : ℤ), 0; 0, 1]
  | some b => !![1, ((b : ℕ) : ℤ); 0, (p : ℤ)]

private theorem heckeRep_det (p : ℕ) (i : Option (Fin p)) :
    (heckeRep p i).det = p := by
  cases i <;> simp [heckeRep, Matrix.det_fin_two]

private def heckeAllowed (p : ℕ) (i : Option (Fin p)) : Prop := p ≠ 23 ∨ i.isSome

private theorem columns_proportional {F : Type*} [Field F] {a b c d : F}
    (h : a * d - b * c = 0) (hne : a ≠ 0 ∨ c ≠ 0) :
    ∃ j : F, b = j * a ∧ d = j * c := by
  rcases hne with ha | hc
  · refine ⟨b / a, (div_mul_cancel₀ b ha).symm, ?_⟩
    field_simp
    linear_combination h
  · refine ⟨d / c, ?_, (div_mul_cancel₀ d hc).symm⟩
    field_simp
    linear_combination -h

private def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using h⟩

private theorem hecke_factor (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (hdet : a * d - b * c = p) (hc : (23 : ℤ) ∣ c) (ha : p = 23 → ¬ (p : ℤ) ∣ a) :
    ∃ j : Option (Fin p), heckeAllowed p j ∧
      ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
        !![a,b;c,d] = (δ : MatZ) * heckeRep p j := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  by_cases hcol : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c
  · obtain ⟨ha', hc'⟩ := hcol
    have hne : p ≠ 23 := fun h ↦ ha h ha'
    have hac := Int.ediv_mul_cancel ha'
    have hcc := Int.ediv_mul_cancel hc'
    have hδ : (a / (p : ℤ)) * d - b * (c / (p : ℤ)) = 1 := by
      apply mul_right_cancel₀ hpz
      linear_combination hdet + d * hac - b * hcc
    refine ⟨none, Or.inl hne, mkSL (a / p) b (c / p) d hδ, ?_, ?_⟩
    · rw [Gamma0_mem]
      change ((c / (p : ℤ) : ℤ) : ZMod 23) = 0
      have hp' : (p : ZMod 23) ≠ 0 := fun h ↦
        hne (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 23).mp h)).resolve_left
          (by decide)).symm
      have hh := congrArg (Int.castRingHom (ZMod 23)) hcc
      change (((c / (p : ℤ) * p : ℤ) : ZMod 23) = (c : ZMod 23)) at hh
      rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd c 23).mpr hc] at hh
      exact (mul_eq_zero.mp hh).resolve_right (by simpa only [Int.cast_natCast] using hp')
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mkSL, heckeRep, Matrix.mul_apply, Fin.sum_univ_two, hac, hcc]
  · have hz : (a : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
      simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, not_and_or] using hcol
    have hdet' : (a : ZMod p) * d - (b : ZMod p) * c = 0 := by
      have h := congrArg (Int.castRingHom (ZMod p)) hdet
      change (((a * d - b * c : ℤ) : ZMod p) = ((p : ℤ) : ZMod p)) at h
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self] using h
    obtain ⟨j, hjb, hjd⟩ := columns_proportional hdet' hz
    let k : ℤ := j.val
    have hk : (k : ZMod p) = j := by simp [k]
    have hb' : (p : ℤ) ∣ b - k * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, hk, ← hjb, sub_self]
    have hd' : (p : ℤ) ∣ d - k * c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, hk, ← hjd, sub_self]
    have hb'' := Int.ediv_mul_cancel hb'
    have hd'' := Int.ediv_mul_cancel hd'
    have hδ : a * ((d - k * c) / p) - ((b - k * a) / p) * c = 1 := by
      apply mul_right_cancel₀ hpz
      linear_combination hdet + a * hd'' - c * hb''
    refine ⟨some ⟨j.val, ZMod.val_lt j⟩, Or.inr rfl,
      mkSL a ((b - k * a) / p) c ((d - k * c) / p) hδ, ?_, ?_⟩
    · exact Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c 23).mpr hc)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mkSL, heckeRep, Matrix.mul_apply, Fin.sum_univ_two, ← show k = (j.val : ℤ) by rfl,
          hb'', hd''] <;> ring

private theorem hecke_route (p : ℕ) (hp : p.Prime) (i : Option (Fin p))
    (hi : heckeAllowed p i) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    ∃ j : Option (Fin p), heckeAllowed p j ∧
      ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
        heckeRep p i * (γ : MatZ) = (δ : MatZ) * heckeRep p j := by
  let A := heckeRep p i * (γ : MatZ)
  have hA : !![A 0 0, A 0 1; A 1 0, A 1 1] = A := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = p := by
    rw [← Matrix.det_fin_two, Matrix.det_mul, heckeRep_det,
      Matrix.SpecialLinearGroup.det_coe, mul_one]
  have hcγ : (23 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 23).mp (Gamma0_mem.mp hγ)
  have hc : (23 : ℤ) ∣ A 1 0 := by
    cases i <;> simp [A, heckeRep, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hcγ,
      dvd_mul_of_dvd_right hcγ]
  have ha : p = 23 → ¬ (p : ℤ) ∣ A 0 0 := by
    rintro rfl hd
    cases i with
    | none => simp [heckeAllowed] at hi
    | some b =>
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0) 23).mpr hd
      have hzγ := Gamma0_mem.mp hγ
      simp [A, heckeRep, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hzγ] at hz
      have hh := Matrix.SpecialLinearGroup.det_coe γ
      rw [Matrix.det_fin_two] at hh
      have hh' := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hh
      push_cast at hh'
      rw [hz, hzγ, zero_mul, mul_zero, sub_zero] at hh'
      have hz1 : (0 : ZMod 23) = 1 := hh'
      exact (by decide : ¬ ((0 : ZMod 23) = 1)) hz1
  change ∃ j, heckeAllowed p j ∧ ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
    A = (δ : MatZ) * heckeRep p j
  rw [← hA]
  exact hecke_factor p hp _ _ _ _ hdet hc ha

private theorem hecke_rep_unique (p : ℕ) (hp : p.Prime) {i j : Option (Fin p)}
    (δ : SL(2, ℤ)) (h : heckeRep p i = (δ : MatZ) * heckeRep p j) : i = j := by
  letI : Fact p.Prime := ⟨hp⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have h10 := congrArg (fun A : MatZ ↦ A 1 0) h
      have h11 := congrArg (fun A : MatZ ↦ A 1 1) h
      simp [heckeRep, Matrix.mul_apply, Fin.sum_univ_two] at h10 h11
      rw [← h10, zero_mul, zero_add] at h11
      have hz := congrArg (fun x : ℤ ↦ (x : ZMod p)) h11
      simp at hz
  | some i =>
    cases j with
    | none =>
      have h00 := congrArg (fun A : MatZ ↦ A 0 0) h
      simp [heckeRep, Matrix.mul_apply, Fin.sum_univ_two] at h00
      have hz := congrArg (fun x : ℤ ↦ (x : ZMod p)) h00
      simp at hz
    | some j =>
      congr 1
      apply Fin.ext
      have h00 := congrArg (fun A : MatZ ↦ A 0 0) h
      have h01 := congrArg (fun A : MatZ ↦ A 0 1) h
      simp [heckeRep, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      rw [← h00, one_mul] at h01
      have hz := congrArg (fun x : ℤ ↦ (x : ZMod p)) h01
      simp at hz
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
        using congrArg ZMod.val hz

private abbrev HeckeIndices (p : ℕ) := {i : Option (Fin p) // heckeAllowed p i}

private theorem hecke_permutation (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 23) :
    ∃ σ : Equiv.Perm (HeckeIndices p), ∀ i : HeckeIndices p,
      ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
        heckeRep p i.1 * (γ : MatZ) = (δ : MatZ) * heckeRep p (σ i).1 := by
  classical
  have h (i : HeckeIndices p) :
      ∃ j : HeckeIndices p, ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
        heckeRep p i.1 * (γ : MatZ) = (δ : MatZ) * heckeRep p j.1 := by
    obtain ⟨j, hj, δ, hδ, heq⟩ := hecke_route p hp i.1 i.2 γ hγ
    exact ⟨⟨j, hj⟩, δ, hδ, heq⟩
  choose j δ hδ hEq using h
  have hj : Function.Injective j := by
    intro i₁ i₂ heq
    apply Subtype.ext
    apply hecke_rep_unique p hp (δ i₁ * (δ i₂)⁻¹)
    have H : heckeRep p i₁.val * (γ : MatZ) =
        (↑(δ i₁ * (δ i₂)⁻¹) : MatZ) * (heckeRep p i₂.val * (γ : MatZ)) := by
      rw [hEq i₁, hEq i₂, heq, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
      simp
    calc
      heckeRep p i₁.val =
          (heckeRep p i₁.val * (γ : MatZ)) * (↑γ⁻¹ : MatZ) := by
        rw [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
        simp
      _ = _ := by
        rw [H, mul_assoc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
        simp
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj), fun i ↦ ⟨δ i, hδ i, hEq i⟩⟩

private noncomputable def heckeQ (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((heckeRep p i).map (Int.castRingHom ℚ)) (by
    change ((Int.castRingHom ℚ).mapMatrix (heckeRep p i)).det ≠ 0
    rw [← RingHom.map_det, heckeRep_det]
    change (((p : ℤ) : ℚ) ≠ 0)
    exact_mod_cast hp.ne_zero)

private noncomputable def heckeR (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    GL (Fin 2) ℝ :=
  (heckeQ p hp i).map (Rat.castHom ℝ)

private theorem heckeR_matrix (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    (heckeR p hp i : Matrix (Fin 2) (Fin 2) ℝ) = (heckeRep p i).map (Int.castRingHom ℝ) := by
  ext u v
  change (((heckeRep p i u v : ℤ) : ℚ) : ℝ) = _
  simp

private theorem heckeR_route (p : ℕ) (hp : p.Prime) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 23) :
    ∃ σ : Equiv.Perm (HeckeIndices p), ∀ i : HeckeIndices p,
      ∃ δ : SL(2, ℤ), δ ∈ Gamma0 23 ∧
        heckeR p hp i.1 * Matrix.SpecialLinearGroup.mapGL ℝ γ =
          Matrix.SpecialLinearGroup.mapGL ℝ δ * heckeR p hp (σ i).1 := by
  obtain ⟨σ, hσ⟩ := hecke_permutation p hp γ hγ
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨δ, hδ, heq⟩ := hσ i
  refine ⟨δ, hδ, Units.ext ?_⟩
  have hm := congrArg (fun A : MatZ ↦ A.map (Int.castRingHom ℝ)) heq
  simp only [Matrix.GeneralLinearGroup.coe_mul, heckeR_matrix,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [Matrix.map_mul, Matrix.map_mul] at hm
  exact hm

private noncomputable def heckeSum (p : ℕ) (hp : p.Prime) (f : S23) :
    S23 := by
  classical
  letI : Fintype (HeckeIndices p) := Fintype.ofFinite _
  refine
    { toFun := ∑ i : HeckeIndices p, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp i.1
      slash_action_eq' := ?_
      holo' := ?_
      zero_at_cusps' := ?_ }
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨σ, hσ⟩ := heckeR_route p hp γ hγ
    rw [SlashAction.sum_slash]
    calc
      _ = ∑ i : HeckeIndices p, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp (σ i).1 := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨δ, hδ, heq⟩ := hσ i
        rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ (show Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ G0 from ⟨δ, hδ, rfl⟩)]
      _ = _ := Equiv.sum_comp σ (fun i : HeckeIndices p ↦ (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp i.1)
  · exact .sum fun i _ ↦ (CuspForm.translate f (heckeR p hp i.1)).holo'
  · intro c hc γ hγ
    rw [SlashAction.sum_slash, Finset.sum_fn]
    unfold IsZeroAtImInfty Filter.ZeroAtFilter
    rw [show (0 : ℂ) = ∑ _ : HeckeIndices p, (0 : ℂ) by simp]
    apply tendsto_finsetSum
    intro i _
    letI : (ConjAct.toConjAct (heckeR p hp i.1)⁻¹ • G0).IsArithmetic := by
      simpa only [heckeR, map_inv] using Subgroup.IsArithmetic.conj G0 (heckeQ p hp i.1)⁻¹
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (ConjAct.toConjAct (heckeR p hp i.1)⁻¹ • G0)).mpr
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G0).mp hc)
    exact (CuspForm.translate f (heckeR p hp i.1)).zero_at_cusps' hc' γ hγ

private theorem heckeR_det (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    (heckeR p hp i).det.val = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, heckeR_matrix]
  change ((Int.castRingHom ℝ).mapMatrix (heckeRep p i)).det = _
  rw [← RingHom.map_det, heckeRep_det]
  rfl

private theorem heckeR_pos (p : ℕ) (hp : p.Prime) (i : Option (Fin p)) :
    0 < (heckeR p hp i).det.val := by
  rw [heckeR_det]
  exact_mod_cast hp.pos

private theorem heckeR_smul_none (p : ℕ) (hp : p.Prime) (z : ℍ) :
    ((heckeR p hp none • z : ℍ) : ℂ) = (p : ℂ) * z := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (heckeR_pos p hp none)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, heckeR_matrix, heckeRep]

private theorem heckeR_smul_some (p : ℕ) (hp : p.Prime) (b : Fin p) (z : ℍ) :
    ((heckeR p hp (some b) • z : ℍ) : ℂ) = ((z : ℂ) + (b.val : ℂ)) / p := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (heckeR_pos p hp (some b))]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, heckeR_matrix, heckeRep]

private theorem slash_none (p : ℕ) (hp : p.Prime) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] heckeR p hp none) z = (p : ℂ) * f (heckeR p hp none • z) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (heckeR_pos p hp none), heckeR_det]
  simp [UpperHalfPlane.denom, heckeR_matrix, heckeRep, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
    mul_comm]

private theorem slash_some (p : ℕ) (hp : p.Prime) (b : Fin p) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] heckeR p hp (some b)) z =
      (p : ℂ)⁻¹ * f (heckeR p hp (some b) • z) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (heckeR_pos p hp (some b)), heckeR_det]
  simp [UpperHalfPlane.denom, heckeR_matrix, heckeRep, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
    _root_.zpow_neg]
  field_simp

private theorem heckeSum_apply (p : ℕ) (hp : p.Prime) (f : S23) (z : ℍ) :
    heckeSum p hp f z =
      (∑ b : Fin p, (p : ℂ)⁻¹ * f (heckeR p hp (some b) • z)) +
        if p ≠ 23 then (p : ℂ) * f (heckeR p hp none • z) else 0 := by
  classical
  letI : Fintype (HeckeIndices p) := Fintype.ofFinite _
  change ((∑ i : HeckeIndices p, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp i.val) : ℍ → ℂ) z = _
  rw [Finset.sum_apply]
  by_cases h : p = 23
  · let e : Fin p ≃ HeckeIndices p := Equiv.ofBijective
      (fun b ↦ ⟨some b, Or.inr rfl⟩) (by
        constructor
        · intro a b he
          exact Option.some.inj (congrArg Subtype.val he)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [heckeAllowed, h] at hi
          | some b => exact ⟨b, rfl⟩)
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp i.val) z)]
    rw [if_neg (not_not_intro h), add_zero]
    apply Finset.sum_congr rfl
    intro b _
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp (some b)) z = _
    exact slash_some p hp b f z
  · let e : Option (Fin p) ≃ HeckeIndices p :=
      { toFun := fun i ↦ ⟨i, Or.inl h⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Equiv.sum_comp e (fun i : HeckeIndices p ↦
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeR p hp i.val) z), Fintype.sum_option]
    simp [e, h, slash_none, slash_some, add_comm]

open scoped ModularForm in
private theorem sum_roots (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    (∑ b : Fin p, (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ n) ^ b.val) =
      if p ∣ n then (p : ℂ) else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp
  change ∑ b : Fin p, (ζ ^ n) ^ b.val = _
  by_cases h : p ∣ n
  · simp [h, (hz.pow_eq_one_iff_dvd n).mpr h]
  · have hne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (fun hh ↦ h ((hz.pow_eq_one_iff_dvd n).mp hh))
    rw [if_neg h]
    apply mul_right_cancel₀ hne
    rw [zero_mul, Fin.sum_univ_eq_sum_range, geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul,
      hz.pow_eq_one, one_pow, sub_self]

private theorem period23 : (1 : ℝ) ∈ G0.strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
    (show ModularGroup.T ∈ Gamma0 23 by
      apply Gamma0_mem.mpr
      change ((0 : ℤ) : ZMod 23) = 0
      simp)]
  exact AddSubgroup.mem_zmultiples _

private noncomputable abbrev qOne := Function.Periodic.qParam 1

private theorem hasSum_at (f : S23) (z : ℍ) :
    HasSum (fun m ↦ fourierCoeff f m * qOne z ^ m) (f z) :=
  by
    letI : Fact (IsCusp OnePoint.infty G0) := ⟨G0.isCusp_of_mem_strictPeriods one_pos period23⟩
    exact ModularForm.hasSum_qExpansion f one_pos period23 z

private theorem hasSum_hecke_mean (p : ℕ) (hp : p.Prime) (f : S23) (z : ℍ) :
    HasSum (fun n ↦ fourierCoeff f (p * n) * qOne z ^ n)
      (∑ b : Fin p, (p : ℂ)⁻¹ * f (heckeR p hp (some b) • z)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let w := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hw : w ^ p = qOne z := by
    rw [show w = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ)) by rfl,
      ← Complex.exp_nat_mul]
    unfold qOne Function.Periodic.qParam
    congr 1
    simp only [Complex.ofReal_one, div_one]
    field_simp
  have hζ (b : Fin p) : qOne ((heckeR p hp (some b) • z : ℍ) : ℂ) = w * ζ ^ b.val := by
    unfold qOne Function.Periodic.qParam
    rw [heckeR_smul_some]
    simp only [Complex.ofReal_one, div_one, w, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let term (n : ℕ) := if p ∣ n then fourierCoeff f n * w ^ n else 0
  have hterm : HasSum term (∑ b : Fin p, (p : ℂ)⁻¹ * f (heckeR p hp (some b) • z)) := by
    have hs := (hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun b _ ↦
      hasSum_at f (heckeR p hp (some b) • z)).mul_left ((p : ℂ)⁻¹)
    rw [Finset.mul_sum] at hs
    apply hs.congr_fun
    intro n
    have hb (b : Fin p) : (w * ζ ^ b.val) ^ n = w ^ n * (ζ ^ n) ^ b.val := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm b.val n, pow_mul]
    simp only [hζ, hb, ← mul_assoc, ← Finset.mul_sum]
    rw [sum_roots p hp.ne_zero n]
    by_cases h : p ∣ n
    · simp only [term, if_pos h]
      field_simp
    · simp [term, h]
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  have hs := (hinj.hasSum_iff (f := term) (fun n hn ↦ by
    apply if_neg
    exact fun ⟨d, hd⟩ ↦ hn ⟨d, hd.symm⟩)).mpr hterm
  apply hs.congr_fun
  intro n
  simp [Function.comp_def, term, pow_mul, hw]

private theorem hasSum_hecke_extra (p : ℕ) (hp : p.Prime) (f : S23) (z : ℍ) :
    HasSum (fun n ↦ (if p ≠ 23 ∧ p ∣ n then (p : ℂ) * fourierCoeff f (n / p) else 0)
        * qOne z ^ n)
      (if p ≠ 23 then (p : ℂ) * f (heckeR p hp none • z) else 0) := by
  by_cases h : p = 23
  · simp [h]
  simp only [h, ne_eq, not_false_eq_true, true_and, if_true]
  let term (n : ℕ) :=
    (if p ∣ n then (p : ℂ) * fourierCoeff f (n / p) else 0) * qOne z ^ n
  change HasSum term _
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  apply (hinj.hasSum_iff (fun n hn ↦ by
    have hn' : ¬ p ∣ n := fun ⟨d, hd⟩ ↦ hn ⟨d, hd.symm⟩
    simp [term, hn'])).mp
  have hs := (hasSum_at f (heckeR p hp none • z)).mul_left (p : ℂ)
  have hq : qOne ((heckeR p hp none • z : ℍ) : ℂ) = qOne z ^ p := by
    unfold qOne Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, heckeR_smul_none]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    ring
  apply hs.congr_fun
  intro n
  simp [Function.comp_def, term, hq, Nat.mul_div_cancel_left n hp.pos, pow_mul, mul_assoc]

private theorem heckeSum_coeff (p : ℕ) (hp : p.Prime) (f : S23) (n : ℕ) :
    fourierCoeff (heckeSum p hp f) n =
      fourierCoeff f (p * n) +
        if p ≠ 23 ∧ p ∣ n then (p : ℂ) * fourierCoeff f (n / p) else 0 := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos period23 (f := heckeSum p hp f)
    (c := fun n ↦ fourierCoeff f (p * n) +
      if p ≠ 23 ∧ p ∣ n then (p : ℂ) * fourierCoeff f (n / p) else 0)
    (fun z ↦ ?_) n
  simpa only [smul_eq_mul, add_mul, heckeSum_apply] using
    (hasSum_hecke_mean p hp f z).add (hasSum_hecke_extra p hp f z)

end

private theorem hecke_lift (p : ℕ) (hp : p.Prime) (f : S23) :
    ∃ g : S23, ∀ n : ℕ, fourierCoeff g n = hecke p (fourierCoeff f) n := by
  exact ⟨heckeSum p hp f, fun n ↦ heckeSum_coeff p hp f n⟩

private noncomputable def etaTrunc (n : ℕ) : ℤ[X] :=
  X * ∏ j ∈ Finset.range n, (1 - X ^ (j + 1)) * (1 - X ^ (23 * (j + 1)))

private noncomputable def etaCoeff (n : ℕ) : ℤ := ((etaTrunc n) ^ 2).coeff n

private def shiftDiff (a : ℕ → ℤ) (d m : ℕ) : ℤ :=
  a m - if d ≤ m then a (m - d) else 0

private def etaWork : ℕ → ℕ → ℤ
  | 0, m => if 2 = m then 1 else 0
  | n + 1, m =>
    shiftDiff (shiftDiff (shiftDiff (shiftDiff (etaWork n)
      (n + 1)) (n + 1)) (23 * (n + 1))) (23 * (n + 1)) m

private theorem coeff_mul_factor (P : ℤ[X]) (d m : ℕ) :
    (P * (1 - X ^ d)).coeff m = shiftDiff P.coeff d m := by
  simp [mul_sub, Polynomial.coeff_mul_X_pow', shiftDiff]

private theorem etaWork_eq (n m : ℕ) : (etaTrunc n ^ 2).coeff m = etaWork n m := by
  induction n generalizing m with
  | zero => simp [etaWork, etaTrunc, Polynomial.coeff_X_pow, eq_comm]
  | succ n ih =>
    have hfac : etaTrunc (n + 1) =
        etaTrunc n * ((1 - X ^ (n + 1)) * (1 - X ^ (23 * (n + 1)))) := by
      simp [etaTrunc, Finset.prod_range_succ, mul_assoc]
    rw [hfac, show (etaTrunc n * ((1 - X ^ (n + 1)) * (1 - X ^ (23 * (n + 1))))) ^ 2 =
      etaTrunc n ^ 2 * (1 - X ^ (n + 1)) * (1 - X ^ (n + 1)) *
        (1 - X ^ (23 * (n + 1))) * (1 - X ^ (23 * (n + 1))) by ring]
    simp only [etaWork, coeff_mul_factor, shiftDiff, ih]

private theorem etaCoeff_values :
    etaCoeff 1 = 0 ∧ etaCoeff 2 = 1 ∧ etaCoeff 4 = -1 ∧ etaCoeff 8 = -2 := by
  simp only [etaCoeff, etaWork_eq]
  decide

section
open Matrix ModularForm
open scoped Pointwise

private def etaExp {m : ℕ} (a b c d : ZMod m) : ZMod m :=
  if c = 1 ∨ c = -1 then c * (a + d) - 3 - (if c = -1 then 6 else 0)
  else a * (-c + b) - (if a = -1 then 6 else 0)

private def EtaRules (m : ℕ) : Prop :=
  ∀ a b c d : ZMod m, a * d - b * c = 1 →
    etaExp (-c) (-d) a b = etaExp a b c d - 3 ∧
    etaExp (a + c) (b + d) c d = etaExp a b c d + 1 ∧
    etaExp a (-b) (-c) d = -etaExp a b c d

private theorem etaRules3 : EtaRules 3 := by unfold EtaRules; decide

private theorem etaRules4 : EtaRules 4 := by unfold EtaRules; decide

private def etaCombine (x : ZMod 3) (y : ZMod 4) : ZMod 12 :=
  4 * (x.val : ZMod 12) + 9 * (y.val : ZMod 12)

private theorem etaCombine_rules : ∀ (x : ZMod 3) (y : ZMod 4),
    etaCombine (x - 3) (y - 3) = etaCombine x y - 3 ∧
    etaCombine (x + 1) (y + 1) = etaCombine x y + 1 ∧
    etaCombine (-x) (-y) = -etaCombine x y := by decide

private def etaIndexMod (m : ℕ) (A : SL(2, ℤ)) : ZMod m :=
  let M : Matrix (Fin 2) (Fin 2) ℤ := A
  etaExp (M 0 0) (M 0 1) (M 1 0) (M 1 1)

private def etaIndex (A : SL(2, ℤ)) : ZMod 12 :=
  etaCombine (etaIndexMod 3 A) (etaIndexMod 4 A)

private theorem etaIndex_one : etaIndex 1 = 0 := by decide

private theorem det_mod {m : ℕ} (A : SL(2, ℤ)) :
    (A 0 0 : ZMod m) * (A 1 1 : ZMod m) - (A 0 1 : ZMod m) * (A 1 0 : ZMod m) = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at h
  have hc := congrArg (Int.castRingHom (ZMod m)) h
  push_cast
  simpa only [map_sub, map_mul, map_one, Int.coe_castRingHom] using hc

private theorem etaIndex_S (A : SL(2, ℤ)) :
    etaIndex (ModularGroup.S * A) = etaIndex A - 3 := by
  have h3 := (etaRules3 _ _ _ _ (det_mod A)).1
  have h4 := (etaRules4 _ _ _ _ (det_mod A)).1
  have h := (etaCombine_rules (etaIndexMod 3 A) (etaIndexMod 4 A)).1
  unfold etaIndexMod at h
  rw [← h3, ← h4] at h
  have hmat : (↑(ModularGroup.S * A) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-A 1 0, -A 1 1; A 0 0, A 0 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  simpa [etaIndex, etaIndexMod, hmat] using h

private theorem etaIndex_T (A : SL(2, ℤ)) :
    etaIndex (ModularGroup.T * A) = etaIndex A + 1 := by
  have h3 := (etaRules3 _ _ _ _ (det_mod A)).2.1
  have h4 := (etaRules4 _ _ _ _ (det_mod A)).2.1
  have h := (etaCombine_rules (etaIndexMod 3 A) (etaIndexMod 4 A)).2.1
  unfold etaIndexMod at h
  rw [← h3, ← h4] at h
  have hmat : (↑(ModularGroup.T * A) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![A 0 0 + A 1 0, A 0 1 + A 1 1; A 1 0, A 1 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  simpa [etaIndex, etaIndexMod, hmat] using h

private noncomputable def etaSquare (z : ℍ) : ℂ := ModularForm.eta z ^ 2

private theorem sqrt_square {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
  convert Complex.exp_log hz using 1 <;> push_cast <;> ring

private theorem etaSquare_S :
    (etaSquare ∣[(1 : ℤ)] ModularGroup.S) = (-Complex.I) • etaSquare := by
  funext z
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  have he : ModularForm.eta (-(z : ℂ)⁻¹) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  simp only [etaSquare, UpperHalfPlane.coe_mk, one_div, inv_neg, he, mul_pow, inv_pow, sqrt_square z.ne_zero,
    sqrt_square Complex.I_ne_zero, _root_.zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul]
  rw [Complex.inv_I]
  field_simp [z.ne_zero]

private theorem etaSquare_T :
    (etaSquare ∣[(1 : ℤ)] ModularGroup.T) =
      Complex.exp (2 * Real.pi * Complex.I / 12) • etaSquare := by
  funext z
  have hden : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, hden]
  have hq (n : ℕ) : eta_q n ((1 : ℂ) + z) = eta_q n z := by
    rw [eta_q_eq_pow, eta_q_eq_pow]
    congr 1
    convert (Complex.exp_periodic (2 * Real.pi * Complex.I * (z : ℂ))) using 1 <;> ring
  have ht : ModularForm.eta ((1 : ℂ) + z) = Complex.exp (2 * Real.pi * Complex.I / 24) * ModularForm.eta z := by
    unfold ModularForm.eta Function.Periodic.qParam
    simp only [hq, Complex.ofReal_ofNat]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hζ : Complex.exp (2 * Real.pi * Complex.I / 24) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / 12) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [etaSquare, UpperHalfPlane.coe_vadd, Complex.ofReal_one, ht,
    Pi.smul_apply, smul_eq_mul, mul_pow, _root_.one_zpow, mul_one, hζ]

private noncomputable def etaRoot := Complex.exp (2 * Real.pi * Complex.I / 12)

private noncomputable def etaMultiplier (x : ZMod 12) : ℂ := etaRoot ^ x.val

private theorem etaMultiplier_ne (x : ZMod 12) : etaMultiplier x ≠ 0 := by
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

private theorem etaMultiplier_add (x y : ZMod 12) :
    etaMultiplier (x + y) = etaMultiplier x * etaMultiplier y := by
  have hζ : IsPrimitiveRoot etaRoot 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
  rw [etaMultiplier, ZMod.val_add]
  calc
    _ = etaRoot ^ ((x.val + y.val) % orderOf etaRoot) :=
      congrArg (fun m : ℕ ↦ etaRoot ^ ((x.val + y.val) % m)) hζ.eq_orderOf
    _ = _ := by rw [pow_mod_orderOf, pow_add]; rfl

private theorem etaMultiplier_zero : etaMultiplier 0 = 1 := by
  simp [etaMultiplier]

private theorem etaMultiplier_one : etaMultiplier 1 = etaRoot := by
  rw [etaMultiplier, show (1 : ZMod 12).val = 1 by decide, pow_one]

private theorem etaMultiplier_neg_three : etaMultiplier (-3) = -Complex.I := by
  rw [etaMultiplier, show (-3 : ZMod 12).val = 9 by decide, etaRoot, ← Complex.exp_nat_mul]
  have h := Complex.exp_periodic (-Real.pi / 2 * Complex.I)
  have hx : (9 : ℂ) * (2 * Real.pi * Complex.I / 12) =
      -Real.pi / 2 * Complex.I + 2 * Real.pi * Complex.I := by ring
  norm_num only [Nat.cast_ofNat]
  rw [hx, h, Complex.exp_neg_pi_div_two_mul_I]

private theorem etaSquare_mul_gen (A B : SL(2, ℤ))
    (hB : B = ModularGroup.S ∨ B = ModularGroup.T) :
    ((etaSquare ∣[(1 : ℤ)] (B * A)) = etaMultiplier (etaIndex (B * A)) • etaSquare) ↔
      ((etaSquare ∣[(1 : ℤ)] A) = etaMultiplier (etaIndex A) • etaSquare) := by
  have h (x : ZMod 12) (hx : etaSquare ∣[(1 : ℤ)] B = etaMultiplier x • etaSquare)
      (hidx : etaIndex (B * A) = x + etaIndex A) :
      ((etaSquare ∣[(1 : ℤ)] (B * A)) = etaMultiplier (etaIndex (B * A)) • etaSquare) ↔
        ((etaSquare ∣[(1 : ℤ)] A) = etaMultiplier (etaIndex A) • etaSquare) := by
    rw [SlashAction.slash_mul, hx, ModularForm.SL_smul_slash, hidx, etaMultiplier_add, mul_smul]
    exact (smul_right_injective _ (etaMultiplier_ne x)).eq_iff
  rcases hB with rfl | rfl
  · exact h (-3) (by rw [etaMultiplier_neg_three, etaSquare_S])
      (by rw [etaIndex_S]; ring)
  · exact h 1 (by rw [etaMultiplier_one, etaSquare_T]; rfl)
      (by rw [etaIndex_T, add_comm])

private theorem etaSquare_slash (A : SL(2, ℤ)) :
    (etaSquare ∣[(1 : ℤ)] A) = etaMultiplier (etaIndex A) • etaSquare := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hA using Subgroup.closure_induction_left with
  | one => simp [etaIndex_one, etaMultiplier_zero]
  | mul_left B hB C _ ih =>
    exact (etaSquare_mul_gen C B (by simpa using hB)).mpr ih
  | inv_mul_cancel B hB C _ ih =>
    apply (etaSquare_mul_gen (B⁻¹ * C) B (by simpa using hB)).mp
    simpa using ih

private noncomputable def etaD : GL (Fin 2) ℝ := heckeR 23 (by decide) none

private noncomputable def etaProduct (z : ℍ) : ℂ :=
  (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2

private theorem etaD_smul (z : ℍ) : ((etaD • z : ℍ) : ℂ) = 23 * (z : ℂ) := by
  exact heckeR_smul_none 23 (by decide) z

private theorem etaProduct_ne_zero (z : ℍ) : etaProduct z ≠ 0 := by
  unfold etaProduct
  apply pow_ne_zero
  refine mul_ne_zero (ModularForm.eta_ne_zero z.2) (ModularForm.eta_ne_zero ?_)
  rw [← etaD_smul]
  exact (etaD • z).2

private theorem etaProduct_holo : MDiff etaProduct := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (f := fun z : ℂ ↦ (ModularForm.eta z * ModularForm.eta (23 * z)) ^ 2)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have h23 : 23 * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      exact (etaD_smul (⟨z, hz⟩ : ℍ)) ▸ (etaD • (⟨z, hz⟩ : ℍ)).2
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mul
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h23).comp z
        (by fun_prop))).pow 2).differentiableWithinAt
  · simp [etaProduct, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem discriminant_slash_etaD (z : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] etaD) z =
      (23 : ℂ) ^ 11 * ModularForm.discriminant (etaD • z) := by
  have hpos : 0 < etaD.det.val := heckeR_pos 23 (by decide) none
  have hdet : etaD.det.val = 23 := heckeR_det 23 (by decide) none
  have hden : UpperHalfPlane.denom etaD z = 1 := by
    change UpperHalfPlane.denom (heckeR 23 (by decide) none) z = 1
    simp [UpperHalfPlane.denom, heckeR_matrix, heckeRep]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hpos, hden, hdet]
  simp [mul_comm]

private theorem etaProduct_slash_pow (γ : SL(2, ℤ)) (z : ℍ) :
    ((etaProduct ∣[(2 : ℤ)] γ) z) ^ 12 =
      ((23 : ℂ) ^ 11)⁻¹ * (ModularForm.discriminant ∣[(12 : ℤ)] γ) z *
        ((ModularForm.discriminant ∣[(12 : ℤ)] etaD) ∣[(12 : ℤ)] γ) z := by
  simp only [ModularForm.SL_slash_apply, etaProduct, mul_pow, ← pow_mul,
    ModularForm.discriminant, discriminant_slash_etaD, etaD_smul, Nat.reduceMul]
  have hd := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
  have hz : ((UpperHalfPlane.denom γ z) ^ (-(2 : ℤ))) ^ (12 : ℕ) =
      (UpperHalfPlane.denom γ z) ^ (-(12 : ℤ)) * (UpperHalfPlane.denom γ z) ^ (-(12 : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hd]
    norm_num
  rw [hz]
  have h23 : ((23 : ℂ) ^ 11) ≠ 0 := by norm_num
  field_simp
  <;> ring

private theorem etaProduct_zero {c : OnePoint ℝ} (hc : IsCusp c G0) :
    OnePoint.IsZeroAt c etaProduct 2 := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G0).mp hc)]
  intro γ hγ
  let Δ' := CuspForm.translate CuspForm.discriminant etaD
  let G' : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct etaD⁻¹ • 𝒮ℒ
  letI : G'.IsArithmetic := by
    simpa only [G', etaD, heckeR, map_inv] using
      Subgroup.IsArithmetic.conj 𝒮ℒ (heckeQ 23 (by decide) none)⁻¹
  have hc1 := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G0).mp hc
  have hc2 := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G').mpr hc1
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] γ) :=
    CuspForm.discriminant.zero_at_cusps' hc1 _ hγ
  have h2 : IsZeroAtImInfty ((ModularForm.discriminant ∣[(12 : ℤ)] etaD) ∣[(12 : ℤ)] γ) :=
    Δ'.zero_at_cusps' hc2 _ hγ
  unfold IsZeroAtImInfty Filter.ZeroAtFilter at *
  have h := (h1.const_mul (((23 : ℂ) ^ 11)⁻¹)).mul h2
  simp only [mul_zero] at h
  have hp : Filter.Tendsto (fun z ↦ ((etaProduct ∣[(2 : ℤ)] γ) z) ^ 12)
      atImInfty (nhds 0) := by
    simpa only [etaProduct_slash_pow] using h
  rw [Metric.tendsto_nhds] at hp ⊢
  intro ε hε
  filter_upwards [hp (ε ^ 12) (by positivity)] with z hz
  rw [dist_zero_right, norm_pow] at hz
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 12 hε.le hz

private theorem etaIndex_conjugate (γ δ : SL(2, ℤ))
    (ha : δ 0 0 = γ 0 0) (hb : δ 0 1 = 23 * γ 0 1)
    (hc : γ 1 0 = 23 * δ 1 0) (hd : δ 1 1 = γ 1 1) :
    etaIndex δ = -etaIndex γ := by
  have hmod (m : ℕ) (hr : EtaRules m) (h23 : (23 : ZMod m) = -1) :
      etaIndexMod m δ = -etaIndexMod m γ := by
    have hc' := congrArg (fun x : ℤ ↦ (x : ZMod m)) hc
    push_cast at hc'
    rw [h23, neg_one_mul] at hc'
    have hc'' : (δ 1 0 : ZMod m) = -(γ 1 0 : ZMod m) :=
      by rw [hc', neg_neg]
    dsimp only [etaIndexMod]
    rw [ha, hb, hd, hc'']
    push_cast
    rw [h23, neg_one_mul]
    exact (hr _ _ _ _ (det_mod γ)).2.2
  unfold etaIndex
  rw [hmod 3 etaRules3 (by decide), hmod 4 etaRules4 (by decide)]
  exact (etaCombine_rules _ _).2.2

private theorem etaD_route (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    ∃ δ : SL(2, ℤ), etaIndex δ = -etaIndex γ ∧
      etaD * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ δ * etaD := by
  have hc : (23 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 23).mp (Gamma0_mem.mp hγ)
  let c := γ 1 0 / 23
  have hc' : 23 * c = γ 1 0 := Int.mul_ediv_cancel' hc
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have hδ : γ 0 0 * γ 1 1 - (23 * γ 0 1) * c = 1 := by
    linear_combination hdet - γ 0 1 * hc'
  let δ := mkSL (γ 0 0) (23 * γ 0 1) c (γ 1 1) hδ
  refine ⟨δ, etaIndex_conjugate γ δ rfl rfl hc'.symm rfl, Units.ext ?_⟩
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  change (heckeR 23 (by decide) none : Matrix (Fin 2) (Fin 2) ℝ) *
      (γ : MatZ).map (Int.castRingHom ℝ) =
    (δ : MatZ).map (Int.castRingHom ℝ) * (heckeR 23 (by decide) none : Matrix (Fin 2) (Fin 2) ℝ)
  rw [heckeR_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, heckeRep, mkSL, δ]
  · ring
  · have hz : γ 1 0 = c * 23 := hc'.symm.trans (mul_comm 23 c)
    simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat] using
      congrArg (Int.castRingHom ℝ) hz

private theorem etaSquare_slash_etaD :
    (etaSquare ∣[(1 : ℤ)] etaD) = fun z : ℍ ↦ ModularForm.eta (23 * (z : ℂ)) ^ 2 := by
  funext z
  have hpos : 0 < etaD.det.val := heckeR_pos 23 (by decide) none
  have hden : UpperHalfPlane.denom etaD z = 1 := by
    change UpperHalfPlane.denom (heckeR 23 (by decide) none) z = 1
    simp [UpperHalfPlane.denom, heckeR_matrix, heckeRep]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hpos, hden]
  simp [etaSquare, etaD_smul]

private theorem etaProduct_slash_eq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    etaProduct ∣[(2 : ℤ)] γ = etaProduct := by
  obtain ⟨δ, hidx, hr⟩ := etaD_route γ hγ
  have hprod : etaProduct = etaSquare * (etaSquare ∣[(1 : ℤ)] etaD) := by
    rw [etaSquare_slash_etaD]
    funext z
    simp [etaProduct, etaSquare, mul_pow]
  have htw : ((etaSquare ∣[(1 : ℤ)] etaD) ∣[(1 : ℤ)] γ) =
      etaMultiplier (etaIndex δ) • (etaSquare ∣[(1 : ℤ)] etaD) := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
    change (etaSquare ∣[(1 : ℤ)] (etaD * Matrix.SpecialLinearGroup.mapGL ℝ γ)) = _
    rw [hr, SlashAction.slash_mul]
    have h := ModularForm.SL_slash (f := etaSquare) (k := (1 : ℤ)) δ
    change (etaSquare ∣[(1 : ℤ)] δ) =
      (etaSquare ∣[(1 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ δ) at h
    rw [← h, etaSquare_slash, ModularForm.smul_slash]
    have hp : 0 < etaD.det.val := heckeR_pos 23 (by decide) none
    rw [UpperHalfPlane.σ, if_pos hp]
    rfl
  rw [hprod, show (2 : ℤ) = 1 + 1 by decide, ModularForm.mul_slash_SL2, htw, etaSquare_slash]
  funext z
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, ← etaMultiplier_add, hidx, add_neg_cancel, etaMultiplier_zero, one_mul]

private noncomputable def etaCuspForm : S23 where
  toFun := etaProduct
  slash_action_eq' := by
    rintro g ⟨γ, hγ, rfl⟩
    exact etaProduct_slash_eq γ hγ
  holo' := etaProduct_holo
  zero_at_cusps' := etaProduct_zero

end

section
open ModularForm Filter
open scoped Topology

private noncomputable def etaQProduct (q : ℂ) : ℂ :=
  (q * (∏' j : ℕ, (1 - q ^ (j + 1))) * (∏' j : ℕ, (1 - (q ^ 23) ^ (j + 1)))) ^ 2

private theorem etaProduct_q (z : ℍ) :
    (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2 =
      etaQProduct (Function.Periodic.qParam 1 z) := by
  have hq : Function.Periodic.qParam 1 (23 * (z : ℂ)) =
      Function.Periodic.qParam 1 z ^ 23 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    push_cast
    ring
  have hs : Function.Periodic.qParam 24 (z : ℂ) *
      Function.Periodic.qParam 24 (23 * (z : ℂ)) = Function.Periodic.qParam 1 z := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold ModularForm.eta etaQProduct
  simp only [ModularForm.eta_q, hq]
  congr 1
  rw [← hs]
  ring

private theorem etaQProduct_eqOn (h : S23)
    (hh : ∀ z : ℍ, h z = (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2) :
    Set.EqOn (UpperHalfPlane.cuspFunction 1 h) etaQProduct (Metric.ball 0 1) := by
  intro q hq
  by_cases h0 : q = 0
  · subst q
    rw [(CuspFormClass.zero_at_infty h).cuspFunction_apply_zero one_pos]
    simp [etaQProduct]
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) one_pos
        (by simpa [dist_zero_right] using hq) h0
    simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ h0,
      Function.comp_apply, ofComplex_apply_of_im_pos him, hh]
    let z : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    change (η (z : ℂ) * η (23 * (z : ℂ))) ^ 2 = etaQProduct q
    rw [etaProduct_q, show Function.Periodic.qParam 1 (z : ℂ) = q from
      Function.Periodic.qParam_right_inv one_ne_zero h0]

private theorem etaQProduct_limit :
    TendstoLocallyUniformlyOn (fun m (q : ℂ) ↦ aeval q (etaTrunc m ^ 2))
      etaQProduct atTop (Metric.ball 0 1) := by
  have h1 := multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange
  have hmaps : Set.MapsTo (fun q : ℂ ↦ q ^ 23) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h2 := h1.comp (fun q : ℂ ↦ q ^ 23) hmaps (by fun_prop)
  have hc1 := differentiableOn_tprod_one_sub_pow.continuousOn
  have hc2 := hc1.comp (continuousOn_id.pow 23) hmaps
  have hid : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ (id : ℂ → ℂ)) id atTop
      (Metric.ball 0 1) := by
    intro u hu x hx
    exact ⟨Set.univ, univ_mem, .of_forall fun m y _ ↦ refl_mem_uniformity hu⟩
  have h12 := (hid.mul₀ h1 continuousOn_id hc1).mul₀ h2 (continuousOn_id.mul hc1) hc2
  refine (h12.mul₀ h12 ((continuousOn_id.mul hc1).mul hc2)
    ((continuousOn_id.mul hc1).mul hc2)).congr ?_ |>.congr_right ?_
  · intro m q _
    simp [etaTrunc, Finset.prod_mul_distrib, pow_mul, pow_two, mul_assoc]
  · intro q _
    simp [etaQProduct, pow_two]

private theorem etaCoeff_stable {n m : ℕ} (hn : n ≤ m) :
    (etaTrunc m ^ 2).coeff n = etaCoeff n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => simp [etaCoeff]
  | succ r ih =>
    simp only [etaWork_eq] at ih ⊢
    rw [Nat.add_succ, etaWork]
    have h1 : ¬n + r + 1 ≤ n := by omega
    have h2 : ¬23 * (n + r + 1) ≤ n := by omega
    simp [shiftDiff, h1, h2, ih]

private theorem iteratedDeriv_aeval_eq (n : ℕ) (P : ℤ[X]) :
    iteratedDeriv n (fun q : ℂ ↦ aeval q P) =
      fun q : ℂ ↦ aeval q (derivative^[n] P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext q
    rw [Polynomial.deriv_aeval, Function.iterate_succ_apply']

private theorem etaCusp_coeff (h : S23)
    (hh : ∀ z : ℍ, h z = (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2)
    (n : ℕ) : fourierCoeff h n = (etaCoeff n : ℂ) := by
  have hlim (k : ℕ) : TendstoLocallyUniformlyOn
      (fun m ↦ iteratedDeriv k (fun q : ℂ ↦ aeval q (etaTrunc m ^ 2)))
      (iteratedDeriv k (UpperHalfPlane.cuspFunction 1 h)) atTop (Metric.ball 0 1) := by
    induction k with
    | zero =>
      simpa only [iteratedDeriv_zero] using etaQProduct_limit.congr_right
        (etaQProduct_eqOn h hh).symm
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Filter.Eventually.of_forall (fun m ↦ by
        rw [iteratedDeriv_aeval_eq]
        exact Polynomial.differentiableOn_aeval _)) Metric.isOpen_ball
  have h0 := (hlim n).tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have he : (fun m ↦ iteratedDeriv n (fun q : ℂ ↦ aeval q (etaTrunc m ^ 2)) 0)
      =ᶠ[atTop] fun _ ↦ (n.factorial : ℂ) * (etaCoeff n : ℂ) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [iteratedDeriv_aeval_eq]
    dsimp only
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self, etaCoeff_stable hm, nsmul_eq_mul]
  have hv := tendsto_nhds_unique h0 (tendsto_const_nhds.congr' he.symm)
  rw [OMA.S_mo_131814.fourierCoeff, UpperHalfPlane.qExpansion_coeff, hv]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n) _
end

private theorem eta_cusp :
    ∃ h : S23, (∀ z : ℍ, h z = (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2) ∧
      (∀ n : ℕ, fourierCoeff h n = (etaCoeff n : ℂ)) := by
  exact ⟨etaCuspForm, fun _ ↦ rfl, etaCusp_coeff etaCuspForm (fun _ ↦ rfl)⟩

section
open Matrix ModularForm Filter
open scoped Pointwise Topology Classical

private abbrev SLZ := SL(2, ℤ)
private noncomputable abbrev slR := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ
private noncomputable abbrev qParam (w : ℝ) (z : ℍ) := Function.Periodic.qParam w z

private theorem gamma0_cusp_reps (A : SLZ) :
    A ∈ Gamma0 23 ∨ ∃ (B : SLZ) (t : ℤ), B ∈ Gamma0 23 ∧
      A = B * (ModularGroup.S * ModularGroup.T ^ t) := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  by_cases hA : A ∈ Gamma0 23
  · exact Or.inl hA
  right
  have hc : (A 1 0 : ZMod 23) ≠ 0 := fun h ↦ hA (Gamma0_mem.mpr h)
  let t : ℤ := ((A 1 1 : ZMod 23) / (A 1 0 : ZMod 23)).val
  let B := A * (ModularGroup.S * ModularGroup.T ^ t)⁻¹
  refine ⟨B, t, Gamma0_mem.mpr ?_, by
    change A = A * (ModularGroup.S * ModularGroup.T ^ t)⁻¹ * _
    rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  have hB : B 1 0 = A 1 0 * t - A 1 1 := by
    simp [B, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, ModularGroup.coe_S,
      ModularGroup.coe_T_zpow, Matrix.mul_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, sub_eq_add_neg]
  rw [hB, Int.cast_sub, Int.cast_mul]
  have ht : (t : ZMod 23) = (A 1 1 : ZMod 23) / (A 1 0 : ZMod 23) := by simp [t]
  rw [ht, mul_div_left_comm, div_self hc, mul_one, sub_self]

private theorem slR_T_zpow (t : ℤ) :
    slR (ModularGroup.T ^ t) = Matrix.GeneralLinearGroup.upperRightHom (t : ℝ) := by
  apply Units.ext
  calc
    _ = (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) :=
      congrArg (fun (m : Matrix (Fin 2) (Fin 2) ℤ) ↦ m.map (Int.castRingHom ℝ))
        (ModularGroup.coe_T_zpow t)
    _ = _ := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.GeneralLinearGroup.upperRightHom]

private theorem slash_T_iterate (F : ℍ → ℂ) (k t : ℤ) (z : ℍ) :
    (F ∣[k] (ModularGroup.T ^ t : SLZ)) z = F ((t : ℝ) +ᵥ z) := by
  rw [SL_slash_apply, modular_T_zpow_smul]
  change _ * (UpperHalfPlane.denom (slR (ModularGroup.T ^ t)) z) ^ (-k) = _
  rw [slR_T_zpow]
  have hden : UpperHalfPlane.denom (Matrix.GeneralLinearGroup.upperRightHom (t : ℝ)) z = 1 := by
    simp [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom]
  rw [hden, _root_.one_zpow, mul_one]

private theorem tendsto_vadd_inf (t : ℝ) :
    Tendsto (fun z : ℍ ↦ t +ᵥ z) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have him (z : ℍ) : (t +ᵥ z).im = z.im := by
    change (((t +ᵥ z : ℍ) : ℂ)).im = (z : ℂ).im
    simp [UpperHalfPlane.coe_vadd, Complex.add_im]
  simpa only [Function.comp_def, him] using
    (tendsto_comap : Tendsto UpperHalfPlane.im (comap UpperHalfPlane.im atTop) atTop)

private theorem tendsto_other_cusp {F : ℍ → ℂ} {k : ℤ}
    (hinv : ∀ A : SLZ, A ∈ Gamma0 23 → F ∣[k] A = F)
    {c d : ℂ} (hInf : Tendsto F atImInfty (𝓝 c))
    (h₀ : Tendsto (F ∣[k] ModularGroup.S) atImInfty (𝓝 d)) (A : SLZ) :
    Tendsto (F ∣[k] A) atImInfty (𝓝 (if A ∈ Gamma0 23 then c else d)) := by
  classical
  by_cases hA : A ∈ Gamma0 23
  · rwa [if_pos hA, hinv A hA]
  obtain ⟨B, t, hB, hEq⟩ := (gamma0_cusp_reps A).resolve_left hA
  rw [if_neg hA, hEq, SlashAction.slash_mul, hinv B hB, SlashAction.slash_mul]
  refine (h₀.comp (tendsto_vadd_inf (t : ℝ))).congr fun z ↦ ?_
  exact (slash_T_iterate (F ∣[k] ModularGroup.S) k t z).symm

private theorem bdd_from_two_cusps {F : ℍ → ℂ} {k : ℤ}
    (hinv : ∀ A : SLZ, A ∈ Gamma0 23 → F ∣[k] A = F)
    {c d : ℂ} (hInf : Tendsto F atImInfty (𝓝 c))
    (h₀ : Tendsto (F ∣[k] ModularGroup.S) atImInfty (𝓝 d))
    {a : OnePoint ℝ} (ha : IsCusp a G0) : OnePoint.IsBoundedAt a F k := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G0).mp ha)]
  intro A _
  have ht := tendsto_other_cusp hinv hInf h₀ A
  exact ht.isBigO_one ℝ

private noncomputable abbrev Sconj : Subgroup (GL (Fin 2) ℝ) :=
  ConjAct.toConjAct (slR ModularGroup.S)⁻¹ • G0

private theorem period_at_zero : (23 : ℝ) ∈ Sconj.strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  let T23 := ModularGroup.T ^ (23 : ℤ)
  let B := ModularGroup.S * T23 * ModularGroup.S⁻¹
  have hB : B ∈ Gamma0 23 := by
    apply Gamma0_mem.mpr
    have hM : T23.val = !![1, 23; 0, 1] := ModularGroup.coe_T_zpow 23
    change (((ModularGroup.S.val * T23.val * (ModularGroup.S⁻¹).val) 1 0 : ℤ) :
      ZMod 23) = 0
    have hs : ModularGroup.S.val = !![0, -1; 1, 0] := rfl
    have hsi : (ModularGroup.S⁻¹).val = !![0, 1; -1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    rw [hM, hsi, hs]
    decide
  have hT : slR T23 = Matrix.GeneralLinearGroup.upperRightHom (23 : ℝ) := by
    exact slR_T_zpow 23
  rw [← hT]
  change slR T23 ∈ ConjAct.toConjAct (slR ModularGroup.S)⁻¹ • (G0 : Set _)
  refine ⟨slR B, ⟨B, hB, rfl⟩, ?_⟩
  simp [ConjAct.smul_def, B, mul_assoc]

private theorem cusp_profile {Γ : Subgroup (GL (Fin 2) ℝ)} (f : CuspForm Γ 2)
    {w : ℝ} (hw : 0 < w) (hp : w ∈ Γ.strictPeriods) (n : ℕ)
    (hn : (n : ℕ∞) ≤ analyticOrderAt (UpperHalfPlane.cuspFunction w f) 0) :
    ∃ u : ℂ, Tendsto (fun z : ℍ ↦ f z / qParam w z ^ n) atImInfty (𝓝 u) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f hw hp
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt ha).mp hn
  refine ⟨g 0, (hg.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hw)).congr' ?_⟩
  filter_upwards [(qParam_tendsto_atImInfty hw).eventually he] with z hz
  change UpperHalfPlane.cuspFunction w f (qParam w z) = _ at hz
  rw [SlashInvariantFormClass.eq_cuspFunction f z hp hw.ne', sub_zero, smul_eq_mul] at hz
  change g (qParam w z) = _
  rw [hz]
  field_simp [Function.Periodic.qParam_ne_zero]

private theorem cusp_profile_one {Γ : Subgroup (GL (Fin 2) ℝ)} (f : CuspForm Γ 2)
    {w : ℝ} (hw : 0 < w) (hp : w ∈ Γ.strictPeriods) :
    Tendsto (fun z : ℍ ↦ f z / qParam w z) atImInfty
      (𝓝 (deriv (UpperHalfPlane.cuspFunction w f) 0)) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f hw hp
  have hn : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (UpperHalfPlane.cuspFunction w f) 0 := by
    exact Order.one_le_iff_ne_zero.mpr
      (ha.analyticOrderAt_ne_zero.mpr (CuspFormClass.cuspFunction_apply_zero f hw hp))
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt ha).mp hn
  have he' : UpperHalfPlane.cuspFunction w f =ᶠ[𝓝 0] fun q ↦ q * g q := by
    filter_upwards [he] with q hq
    simpa only [sub_zero, pow_one, smul_eq_mul] using hq
  have hd : deriv (UpperHalfPlane.cuspFunction w f) 0 = g 0 := by
    rw [he'.deriv_eq]
    change deriv ((id : ℂ → ℂ) * g) 0 = g 0
    simpa using ((hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt).deriv
  rw [hd]
  refine (hg.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hw)).congr' ?_
  filter_upwards [(qParam_tendsto_atImInfty hw).eventually he'] with z hz
  change UpperHalfPlane.cuspFunction w f (qParam w z) = _ at hz
  rw [SlashInvariantFormClass.eq_cuspFunction f z hp hw.ne'] at hz
  change g (qParam w z) = _
  rw [hz, mul_div_cancel_left₀ _ (Function.Periodic.qParam_ne_zero _)]

private theorem eta_profile :
    ∃ u : ℂ, u ≠ 0 ∧ Tendsto (fun z : ℍ ↦ etaCuspForm z / qOne z ^ 2)
      atImInfty (𝓝 u) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero etaCuspForm one_pos period23
  have h1 := etaCusp_coeff etaCuspForm (fun _ ↦ rfl) 1
  have h2 := etaCusp_coeff etaCuspForm (fun _ ↦ rfl) 2
  rw [etaCoeff_values.1] at h1
  rw [etaCoeff_values.2.1] at h2
  simp [OMA.S_mo_131814.fourierCoeff, UpperHalfPlane.qExpansion_coeff] at h1 h2
  have hn : analyticOrderAt (UpperHalfPlane.cuspFunction 1 etaCuspForm) 0 = (2 : ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mpr
    refine ⟨fun i hi ↦ ?_, by intro hz; simp [hz] at h2⟩
    interval_cases i
    · simpa using CuspFormClass.cuspFunction_apply_zero etaCuspForm one_pos period23
    · simpa using h1
  obtain ⟨g, hg, hne, he⟩ := (ha.analyticOrderAt_eq_natCast).mp hn
  refine ⟨g 0, hne, (hg.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr' ?_⟩
  filter_upwards [(qParam_tendsto_atImInfty one_pos).eventually he] with z hz
  change UpperHalfPlane.cuspFunction 1 etaCuspForm (qOne z) = _ at hz
  rw [SlashInvariantFormClass.eq_cuspFunction etaCuspForm z period23 one_ne_zero,
    sub_zero, smul_eq_mul] at hz
  change g (qOne z) = _
  rw [hz]
  field_simp [Function.Periodic.qParam_ne_zero]

private theorem etaSquare_S_apply (z : ℍ) :
    etaSquare (ModularGroup.S • z) = (-Complex.I) * (z : ℂ) * etaSquare z := by
  have h := congrFun etaSquare_S z
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  simp only [Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one] at h
  calc
    _ = (etaSquare (ModularGroup.S • z) * (z : ℂ)⁻¹) * (z : ℂ) := by
      rw [mul_assoc, inv_mul_cancel₀ z.ne_zero, mul_one]
    _ = _ := by
      rw [h]
      ring

private theorem etaCusp_S_at_scaled (z : ℍ) :
    ((etaCuspForm : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) (etaD • z) =
      -(etaCuspForm z / 23) := by
  have hsz : 23 * ((ModularGroup.S • (etaD • z) : ℍ) : ℂ) =
      ((ModularGroup.S • z : ℍ) : ℂ) := by
    simp only [modular_S_smul, coe_mk, etaD_smul]
    field_simp [z.ne_zero]
  rw [SL_slash_apply, ModularGroup.denom_S, etaD_smul]
  change etaProduct (ModularGroup.S • (etaD • z)) *
    (23 * (z : ℂ)) ^ (-(2 : ℤ)) = -(etaProduct z / 23)
  have hprod (w : ℍ) : etaProduct w = etaSquare w * (ModularForm.eta (23 * (w : ℂ))) ^ 2 := by
    simp [etaProduct, etaSquare, mul_pow]
  rw [hprod, hsz, hprod, ← etaD_smul z]
  change (etaSquare (ModularGroup.S • (etaD • z)) * etaSquare (ModularGroup.S • z)) *
    (↑(etaD • z : ℍ) : ℂ) ^ (-(2 : ℤ)) = -(etaSquare z * etaSquare (etaD • z) / 23)
  rw [etaSquare_S_apply, etaSquare_S_apply, etaD_smul, _root_.zpow_neg, zpow_ofNat]
  field_simp [z.ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem etaD_inv_smul (z : ℍ) :
    ((etaD⁻¹ • z : ℍ) : ℂ) = (z : ℂ) / 23 := by
  have h := etaD_smul (etaD⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [eq_div_iff (by norm_num : (23 : ℂ) ≠ 0), mul_comm, ← h]

private theorem etaD_inv_tendsto :
    Tendsto (fun z : ℍ ↦ etaD⁻¹ • z) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h (z : ℍ) : (etaD⁻¹ • z).im = (23 : ℝ)⁻¹ * z.im := by
    change (((etaD⁻¹ • z : ℍ) : ℂ)).im = _
    rw [etaD_inv_smul, div_eq_inv_mul]
    simp [Complex.mul_im]
  simp only [Function.comp_def, h]
  exact tendsto_comap.const_mul_atTop (by positivity)

private theorem eta_profile_S :
    ∃ u : ℂ, u ≠ 0 ∧ Tendsto (fun z : ℍ ↦
      ((etaCuspForm : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) z / qParam 23 z ^ 2)
      atImInfty (𝓝 u) := by
  obtain ⟨u, hu, ht⟩ := eta_profile
  refine ⟨-(u / 23), neg_ne_zero.mpr (div_ne_zero hu (by norm_num)), ?_⟩
  refine ((ht.comp etaD_inv_tendsto).div_const 23).neg.congr ?_
  intro z
  change -(etaCuspForm (etaD⁻¹ • z) / qOne ((etaD⁻¹ • z : ℍ) : ℂ) ^ 2 / 23) = _
  have hl := etaCusp_S_at_scaled (etaD⁻¹ • z)
  rw [smul_inv_smul] at hl
  have hq : qOne ((etaD⁻¹ • z : ℍ) : ℂ) = qParam 23 z := by
    unfold qOne qParam Function.Periodic.qParam
    rw [etaD_inv_smul]
    push_cast
    ring_nf
  rw [hl, hq]
  ring

private theorem slR_mem_G0 (A : SLZ) : slR A ∈ G0 ↔ A ∈ Gamma0 23 := by
  constructor
  · rintro ⟨B, hB, h⟩
    rwa [← SpecialLinearGroup.mapGL_injective h]
  · exact fun h ↦ ⟨A, h, rfl⟩

-- Only the identity coset contributes the limit at infinity.
private theorem trace_cusp_limit (F : ModularForm G0 2)
    (hInf : Tendsto F atImInfty (𝓝 0)) {b : ℂ}
    (h0 : Tendsto ((F : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) atImInfty (𝓝 b)) :
    b = 0 := by
  classical
  let Q := 𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ
  letI : Fintype Q := Fintype.ofFinite Q
  let e : Q := QuotientGroup.mk 1
  let c : Q → ℂ := fun q ↦ if q = e then 0 else b
  have hmk (r : 𝒮ℒ) {A : SLZ} (hA : r.val = slR A) :
      (QuotientGroup.mk r : Q) = e ↔ A⁻¹ ∈ Gamma0 23 := by
    change (QuotientGroup.mk r : Q) = QuotientGroup.mk 1 ↔ _
    rw [QuotientGroup.eq]
    change (r.val⁻¹ * 1 ∈ G0) ↔ _
    rw [mul_one, hA, ← map_inv, slR_mem_G0]
  have ht (q : Q) :
      Tendsto (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) F q) atImInfty (𝓝 (c q)) := by
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨A, hA⟩ := r.property
      rw [SlashInvariantForm.quotientFunc_mk, ← hA, ← map_inv]
      simp only [c, hmk r hA.symm]
      exact tendsto_other_cusp (fun B hB ↦ F.slash_action_eq' _ (slR_mem_G0 B |>.mpr hB))
        hInf h0 A⁻¹
  have hs : Tendsto (ModularForm.trace 𝒮ℒ F) atImInfty (𝓝 (∑ q : Q, c q)) := by
    rw [ModularForm.coe_trace, Finset.sum_fn]
    exact tendsto_finsetSum _ (fun q _ ↦ ht q)
  have heq : ModularForm.trace 𝒮ℒ F = 0 :=
    rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero _
  have hsum : (∑ q : Q, c q) = 0 := by
    rw [heq] at hs
    exact tendsto_nhds_unique hs
      (show Tendsto (fun _ : ℍ ↦ (0 : ℂ)) atImInfty (𝓝 0) from tendsto_const_nhds)
  have hne : (Finset.univ.filter fun q : Q ↦ q ≠ e).Nonempty := by
    let r : 𝒮ℒ := ⟨slR ModularGroup.S⁻¹, ⟨ModularGroup.S⁻¹, rfl⟩⟩
    refine ⟨QuotientGroup.mk r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hr
    have hm := (hmk r (A := ModularGroup.S⁻¹) rfl).mp hr
    rw [inv_inv, Gamma0_mem] at hm
    exact (by decide : (ModularGroup.S.val 1 0 : ZMod 23) ≠ 0) hm
  have hpos := Finset.card_pos.mpr hne
  rw [show ∑ q : Q, c q = ∑ _q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ e), b by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : q = e <;> simp [c, h]] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hpos.ne')

private theorem iteratedDeriv_cusp_zero (f : S23) (n : ℕ)
    (hn : OMA.S_mo_131814.fourierCoeff f n = 0) :
    iteratedDeriv n (UpperHalfPlane.cuspFunction 1 f) 0 = 0 := by
  rw [OMA.S_mo_131814.fourierCoeff, UpperHalfPlane.qExpansion_coeff] at hn
  exact (mul_eq_zero.mp hn).resolve_left
    (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))

private theorem coeff_ext_zero (f : S23)
    (h₁ : OMA.S_mo_131814.fourierCoeff f 1 = 0)
    (h₂ : OMA.S_mo_131814.fourierCoeff f 2 = 0) : f = 0 := by
  let e : S23 := etaCuspForm
  let fS : CuspForm Sconj 2 := CuspForm.translate f (slR ModularGroup.S)
  let F : ℍ → ℂ := f
  let E : ℍ → ℂ := e
  let R : ℍ → ℂ := F / E
  let H : ℍ → ℂ := (F * F) / E
  have hE (z : ℍ) : E z ≠ 0 := etaProduct_ne_zero z
  have hF (A : SLZ) (hA : A ∈ Gamma0 23) : F ∣[(2 : ℤ)] A = F :=
    f.slash_action_eq' _ ((slR_mem_G0 A).mpr hA)
  have hEm (A : SLZ) (hA : A ∈ Gamma0 23) : E ∣[(2 : ℤ)] A = E :=
    e.slash_action_eq' _ ((slR_mem_G0 A).mpr hA)
  have hR (A : SLZ) : R ∣[(0 : ℤ)] A = (F ∣[(2 : ℤ)] A) / (E ∣[(2 : ℤ)] A) := by
    simpa only [show (2 : ℤ) - 2 = 0 by decide] using div_slash_SL2 2 2 A F E
  have hH (A : SLZ) : H ∣[(2 : ℤ)] A =
      ((F ∣[(2 : ℤ)] A) * (F ∣[(2 : ℤ)] A)) / (E ∣[(2 : ℤ)] A) := by
    have hh := div_slash_SL2 (2 + 2) 2 A (F * F) E
    simpa only [show (2 : ℤ) + 2 - 2 = 2 by decide, mul_slash_SL2] using hh
  have hRinv (A : SLZ) (hA : A ∈ Gamma0 23) : R ∣[(0 : ℤ)] A = R := by rw [hR, hF A hA, hEm A hA]
  have hHinv (A : SLZ) (hA : A ∈ Gamma0 23) : H ∣[(2 : ℤ)] A = H := by rw [hH, hF A hA, hEm A hA]
  have hsR : MDiff R := f.holo'.div e.holo' hE
  have hsH : MDiff H := (f.holo'.mul f.holo').div e.holo' hE
  obtain ⟨a, ha⟩ := cusp_profile f one_pos period23 3 (by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos period23)).mpr
    intro i hi
    apply iteratedDeriv_cusp_zero
    interval_cases i
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos period23
    · exact h₁
    · exact h₂)
  obtain ⟨u, hu, hU⟩ := eta_profile
  have hRInf : Tendsto R atImInfty (𝓝 0) := by
    have ht := ((qParam_tendsto_atImInfty one_pos).mul ha).div hU hu
    simp only [zero_mul, zero_div] at ht
    refine ht.congr fun z ↦ ?_
    change qOne z * (F z / qOne z ^ 3) / (E z / qOne z ^ 2) = F z / E z
    field_simp [Function.Periodic.qParam_ne_zero, hE]
  have hHInf : Tendsto H atImInfty (𝓝 0) := by
    letI : Fact (IsCusp OnePoint.infty G0) := ⟨G0.isCusp_of_mem_strictPeriods one_pos period23⟩
    have ht := (CuspFormClass.zero_at_infty f).mul hRInf
    simp only [mul_zero] at ht
    refine ht.congr fun z ↦ ?_
    change F z * (F z / E z) = F z * F z / E z
    rw [mul_div_assoc]
  have hw : (0 : ℝ) < 23 := by norm_num
  let b := deriv (UpperHalfPlane.cuspFunction 23 fS) 0
  have hb : Tendsto (fun z : ℍ ↦ fS z / qParam 23 z) atImInfty (𝓝 b) :=
    cusp_profile_one fS hw period_at_zero
  obtain ⟨v, hv, hV⟩ := eta_profile_S
  have hHS : Tendsto (H ∣[(2 : ℤ)] ModularGroup.S) atImInfty (𝓝 (b * b / v)) := by
    rw [hH]
    refine ((hb.mul hb).div hV hv).congr fun z ↦ ?_
    change (fS z / qParam 23 z) * (fS z / qParam 23 z) /
      ((E ∣[(2 : ℤ)] ModularGroup.S) z / qParam 23 z ^ 2) =
      fS z * fS z / (E ∣[(2 : ℤ)] ModularGroup.S) z
    rw [div_mul_div_comm, ← pow_two (qParam 23 z)]
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Function.Periodic.qParam_ne_zero _)) _ _
  let HF : ModularForm G0 2 :=
    { toFun := H
      slash_action_eq' := by
        rintro γ ⟨A, hA, rfl⟩
        exact hHinv A hA
      holo' := hsH
      bdd_at_cusps' := fun hc ↦ bdd_from_two_cusps hHinv hHInf hHS hc }
  -- The weight two trace forces the linear term at zero to vanish.
  have hb0 : b = 0 := by
    have ht := trace_cusp_limit HF hHInf hHS
    simpa [hv, mul_eq_zero] using (div_eq_zero_iff.mp ht)
  obtain ⟨c, hc⟩ := cusp_profile fS hw period_at_zero 2 (by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (ModularFormClass.analyticAt_cuspFunction_zero fS hw period_at_zero)).mpr
    intro i hi
    interval_cases i
    · simpa using CuspFormClass.cuspFunction_apply_zero fS hw period_at_zero
    · simpa [b] using hb0)
  have hRS : Tendsto (R ∣[(0 : ℤ)] ModularGroup.S) atImInfty (𝓝 (c / v)) := by
    rw [hR]
    refine (hc.div hV hv).congr fun z ↦ ?_
    change fS z / qParam 23 z ^ 2 / ((E ∣[(2 : ℤ)] ModularGroup.S) z / qParam 23 z ^ 2) =
      fS z / (E ∣[(2 : ℤ)] ModularGroup.S) z
    exact div_div_div_cancel_right₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)) _ _
  let RF : ModularForm G0 0 :=
    { toFun := R
      slash_action_eq' := by
        rintro γ ⟨A, hA, rfl⟩
        exact hRinv A hA
      holo' := hsR
      bdd_at_cusps' := fun hc ↦ bdd_from_two_cusps hRinv hRInf hRS hc }
  obtain ⟨d, hd⟩ := ModularForm.eq_const_of_weight_zero RF
  change R = Function.const ℍ d at hd
  have hd0 : d = 0 := tendsto_nhds_unique (hd.symm ▸
    (tendsto_const_nhds : Tendsto (Function.const ℍ d) atImInfty (𝓝 d))) hRInf
  apply DFunLike.ext
  intro z
  have hz : f z / E z = 0 := by
    simpa [hd0, R, F] using congrFun hd z
  simpa using (div_eq_zero_iff.mp hz).resolve_right (hE z)

end

private noncomputable def coeffMap : S23 →ₗ[ℂ] (ℕ → ℂ) where
  toFun f := fourierCoeff f
  map_add' f g := by
    funext n
    change (qExpansion 1 ((f : ℍ → ℂ) + (g : ℍ → ℂ))).coeff n = _
    rw [ModularForm.qExpansion_add one_pos period23]
    exact map_add (PowerSeries.coeff n) _ _
  map_smul' a f := by
    funext n
    change (qExpansion 1 (a • (f : ℍ → ℂ))).coeff n = _
    rw [ModularForm.qExpansion_smul one_pos period23 a f, PowerSeries.coeff_smul]
    rfl

private theorem coeff_add (f g : S23) (n : ℕ) :
    fourierCoeff (f + g : S23) n = fourierCoeff f n + fourierCoeff g n :=
  congr_fun (map_add coeffMap f g) n

private theorem coeff_smul (a : ℂ) (f : S23) (n : ℕ) :
    fourierCoeff (a • f : S23) n = a * fourierCoeff f n :=
  congr_fun (map_smul coeffMap a f) n

private theorem coeff_ext (f g : S23) (h₁ : fourierCoeff f 1 = fourierCoeff g 1)
    (h₂ : fourierCoeff f 2 = fourierCoeff g 2) : f = g := by
  apply sub_eq_zero.mp
  apply coeff_ext_zero
  · exact (congr_fun (map_sub coeffMap f g) 1).trans (sub_eq_zero.mpr h₁)
  · exact (congr_fun (map_sub coeffMap f g) 2).trans (sub_eq_zero.mpr h₂)

private theorem hecke_intCast (p : ℕ) (s : ℕ → ℤ) (n : ℕ) :
    ((hecke p s n : ℤ) : ℂ) = hecke p (fun m ↦ (s m : ℂ)) n := by
  by_cases hd : p ≠ 23 ∧ p ∣ n <;> simp [hecke, hd]

private noncomputable def jCoeff (n : ℕ) : ℤ := hecke 2 etaCoeff n + etaCoeff n

private theorem jCoeff_values : jCoeff 1 = 1 ∧ jCoeff 2 = 0 ∧ jCoeff 4 = -1 := by
  obtain ⟨h₁, h₂, h₄, h₈⟩ := etaCoeff_values
  norm_num [jCoeff, hecke, h₁, h₂, h₄, h₈]

private theorem prime_ne_two_not_dvd {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : ¬ 2 ∣ p := by
  intro hd
  exact hne ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm

private theorem eigen_example (t : ℂ) (ht : t ^ 2 + t - 1 = 0) :
    ∃ f : S23, (∀ n, fourierCoeff f n = (jCoeff n : ℂ) + t * (etaCoeff n : ℂ)) ∧
      (∀ p : ℕ, p.Prime → ∀ n, hecke p (fourierCoeff f) n =
        fourierCoeff f p * fourierCoeff f n) := by
  obtain ⟨h, _, hh⟩ := eta_cusp
  obtain ⟨v, hv⟩ := hecke_lift 2 Nat.prime_two h
  let j : S23 := v + h
  have hj : ∀ n, fourierCoeff j n = (jCoeff n : ℂ) := by
    intro n
    change fourierCoeff (v + h : S23) n = _
    rw [coeff_add, hv, jCoeff, Int.cast_add, hecke_intCast, hh]
    simp only [hecke, hh]
  let f : S23 := j + t • h
  have hf (n : ℕ) : fourierCoeff f n = (jCoeff n : ℂ) + t * (etaCoeff n : ℂ) := by
    change fourierCoeff (j + t • h : S23) n = _
    rw [coeff_add, coeff_smul, hj, hh]
  obtain ⟨h₁, h₂, h₄, h₈⟩ := etaCoeff_values
  obtain ⟨j₁, j₂, j₄⟩ := jCoeff_values
  have hf₁ : fourierCoeff f 1 = 1 := by simp [hf, h₁, j₁]
  have hf₂ : fourierCoeff f 2 = t := by simp [hf, h₂, j₂]
  obtain ⟨w, hw⟩ := hecke_lift 2 Nat.prime_two j
  have hwh : w = h := by
    apply coeff_ext
    · rw [hw, hh]
      norm_num [hecke, hj, j₂, h₁]
    · rw [hw, hh]
      norm_num [hecke, hj, j₄, j₁, h₂]
  have eig₂ (n : ℕ) : hecke 2 (fourierCoeff f) n = t * fourierCoeff f n := by
    have hw' := hw n
    rw [hwh] at hw'
    have hh' := hv n
    have hj' : fourierCoeff j n = fourierCoeff v n + fourierCoeff h n := coeff_add _ _ _
    have hf' (m : ℕ) : fourierCoeff f m = fourierCoeff j m + t * fourierCoeff h m := by
      change fourierCoeff (j + t • h : S23) m = _
      rw [coeff_add, coeff_smul]
    by_cases hd : 2 ∣ n <;>
      simp only [hecke, ne_eq, show (2 : ℕ) ≠ 23 by decide, not_false_eq_true, true_and,
        hd, if_true, if_false, Nat.cast_ofNat, hf'] at hw' hh' ⊢ <;>
      linear_combination -hw' - t * hh' - t * hj' - (fourierCoeff h n) * ht
  refine ⟨f, hf, fun p hp n ↦ ?_⟩
  by_cases hp₂ : p = 2
  · subst p
    simpa only [hf₂] using eig₂ n
  have hpodd := prime_ne_two_not_dvd hp hp₂
  obtain ⟨u, hu⟩ := hecke_lift p hp f
  have hu₁ : fourierCoeff u 1 = fourierCoeff f p := by
    rw [hu, hecke, if_neg (fun h ↦ hp.not_dvd_one h.2), add_zero, mul_one]
  have hnp : ¬ p ∣ 2 :=
    fun hd ↦ hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hu₂ : fourierCoeff u 2 = t * fourierCoeff f p := by
    rw [hu, hecke, if_neg (fun h ↦ hnp h.2), add_zero, mul_comm p 2]
    simpa [hecke, hpodd] using eig₂ p
  have huf : u = fourierCoeff f p • f := by
    apply coeff_ext
    · rw [hu₁, coeff_smul, hf₁, mul_one]
    · rw [hu₂, coeff_smul, hf₂, mul_comm]
  rw [← hu, huf, coeff_smul]

private theorem etaCoeff_mod_two (n : ℕ) (hn : ¬ 2 ∣ n) : (etaCoeff n : ZMod 2) = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  change (Int.castRingHom (ZMod 2)) ((etaTrunc n ^ 2).coeff n) = 0
  rw [← Polynomial.coeff_map, Polynomial.map_pow,
    ← ZMod.expand_card, Polynomial.coeff_expand (by decide : 0 < 2), if_neg hn]

private theorem two_prime_residue (K : Type) [Field K] [NumberField K] :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ (2 : 𝓞 K) ∈ P := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  letI : I.IsMaximal := hI
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  refine ⟨P, hP, ?_⟩
  have h : (2 : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
    change (2 : ℤ) ∈ P.under ℤ
    rw [← (Ideal.liesOver_iff P I).mp hPI]
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa using (show (algebraMap ℤ (𝓞 K)) (2 : ℤ) ∈ P from h)

private theorem proper_closure {F : Type*} [Field F] (htwo : (2 : F) = 0)
    (r : ℕ → F) (h₂ : (r 2)^2 + r 2 - 1 = 0)
    (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∃ c : ℤ, r ℓ = (c : F)) :
    Subfield.closure (r '' {ℓ | Nat.Prime ℓ ∧ ℓ ≠ 2}) <
      Subfield.closure (r '' {ℓ | Nat.Prime ℓ}) := by
  letI : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hsmall : Subfield.closure (r '' {ℓ | Nat.Prime ℓ ∧ ℓ ≠ 2}) ≤ ι.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨ℓ, ⟨hℓ, hne⟩, rfl⟩
    obtain ⟨c, rfl'⟩ := hodd ℓ hℓ hne
    exact RingHom.mem_fieldRange.mpr ⟨(c : ZMod 2), by rw [map_intCast, ← rfl']⟩
  refine lt_of_le_of_ne (Subfield.closure_mono (Set.image_mono fun _ h ↦ h.1)) ?_
  intro heq
  have hmem : r 2 ∈ ι.fieldRange := hsmall (heq ▸ Subfield.subset_closure
    ⟨2, (by decide : Nat.Prime 2), rfl⟩)
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hmem
  have hx' : x^2 + x - 1 = 0 := ι.injective (by
    rw [map_sub, map_add, map_pow, hx, map_one, map_zero]
    exact h₂)
  have hnone : ∀ x : ZMod 2, x^2 + x - 1 ≠ 0 := by decide
  exact hnone x hx'

private theorem gamma1_one_eq_SL :
    (↑(Gamma1 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have h : Gamma1 1 = ⊤ := by
    ext γ
    simp [eq_iff_true_of_subsingleton]
  change (Gamma1 1).map (Matrix.SpecialLinearGroup.mapGL ℝ) = _
  rw [h, ← MonoidHom.range_eq_map]

private theorem level_one_zero (f : LevelCuspForm 1 2) : f = 0 := by
  let g : ModularForm 𝒮ℒ 2 :=
    ModularFormClass.modularForm (f.copy f rfl gamma1_one_eq_SL.symm)
  have hg : g = 0 := rank_zero_iff_forall_zero.mp
    ModularForm.levelOne_weight_two_rank_zero g
  exact DFunLike.ext f 0 (fun z ↦ by
    change g z = 0
    rw [hg, zero_apply])

private theorem trivial_character (p : ℕ) (hp : p.Prime) :
    (1 : DirichletCharacter ℂ 23) (p : ZMod 23) = if p = 23 then 0 else 1 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  by_cases h : p = 23
  · subst p
    change (1 : DirichletCharacter ℂ 23) ((23 : ℕ) : ZMod 23) = _
    rw [ZMod.natCast_self, MulChar.map_zero, if_pos rfl]
  have hnz : (p : ZMod 23) ≠ 0 := by
    intro hz
    have hd : 23 ∣ p := (ZMod.natCast_eq_zero_iff p 23).mp hz
    exact h (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  exact (MulChar.one_apply hnz.isUnit).trans (if_neg h).symm

private noncomputable def restrictLevel (f : S23) : LevelCuspForm 23 2 where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (by
    obtain ⟨α, hα, rfl⟩ := hγ
    exact ⟨α, Gamma1_in_Gamma0 _ hα, rfl⟩)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono (Subgroup.map_mono (Gamma1_in_Gamma0 23)))

private theorem example_newform (t : ℂ) (ht : t ^ 2 + t - 1 = 0) :
    letI : NeZero 23 := ⟨by decide⟩
    ∃ f : LevelCuspForm 23 2, IsNormalizedNewform f ∧
      ∀ n, fourierCoeff f n = (jCoeff n : ℂ) + t * (etaCoeff n : ℂ) := by
  letI : NeZero 23 := ⟨by decide⟩
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨g, hg, heig⟩ := eigen_example t ht
  let f := restrictLevel g
  have hf (n : ℕ) : fourierCoeff f n = fourierCoeff g n := rfl
  refine ⟨f, ⟨?_, ⟨1, ?_, ?_⟩, ?_⟩, fun n ↦ (hf n).trans (hg n)⟩
  · rw [hf, hg, etaCoeff_values.1, jCoeff_values.1]
    simp
  · intro γ hγ
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hdet
    have hcast := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hdet
    push_cast at hcast
    rw [Gamma0_mem.mp hγ, mul_zero, sub_zero] at hcast
    have hunit : IsUnit (γ 1 1 : ZMod 23) := by
      apply Ne.isUnit
      intro hz
      rw [hz, mul_zero] at hcast
      exact zero_ne_one hcast
    rw [MulChar.one_apply hunit, one_smul]
    change ((g : ℍ → ℂ) ∣[(2 : ℤ)] γ) = (g : ℍ → ℂ)
    exact g.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  · intro p n hp hn
    simp only [hf, trivial_character p hp]
    have h := heig p hp n
    by_cases hd : p ∣ n <;> by_cases h23 : p = 23 <;>
      simpa [hecke, hd, h23] using h
  · intro M d hM hlt hd hdiv g'
    have hMdiv : M ∣ 23 := dvd_trans (dvd_mul_right M d) hdiv
    have hM1 : M = 1 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp hMdiv).resolve_right (by omega)
    subst M
    rw [level_one_zero g']
    simp [peterssonPairing, UpperHalfPlane.petersson]

private noncomputable def quadratic {R : Type*} [Ring R] : R[X] := X ^ 2 + X - 1

private theorem quadratic_monic : (quadratic : ℤ[X]).Monic := by
  unfold quadratic
  monicity <;> decide

private theorem quadratic_integral {R : Type*} [CommRing R] (x : R)
    (hx : x ^ 2 + x - 1 = 0) : IsIntegral ℤ x := by
  refine ⟨quadratic, quadratic_monic, ?_⟩
  simpa [quadratic] using hx

end OMA.Mo131814

open OMA.S_mo_131814 OMA.Mo131814 Polynomial
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_131814.main := by
  classical
  letI : NeZero 23 := ⟨by decide⟩
  let t : ℂ := ((Real.sqrt 5 : ℝ) - 1) / 2
  have ht : t ^ 2 + t - 1 = 0 := by
    have hs : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    dsimp [t]
    push_cast
    linear_combination hs / 4
  obtain ⟨f, hf, hcoef⟩ := example_newform t ht
  let K₀ := IntermediateField.adjoin ℚ ({t} : Set ℂ)
  letI : NumberField K₀ := {
    to_charZero := inferInstance
    to_finiteDimensional := IntermediateField.adjoin.finiteDimensional
      (quadratic_integral t ht |>.tower_top (A := ℚ)) }
  let u : K₀ := ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩
  let ι : K₀ →+* ℂ := K₀.val.toRingHom
  have hu : u ^ 2 + u - 1 = 0 := ι.injective (by
    rw [map_sub, map_add, map_pow, map_one, map_zero]
    exact ht)
  let v : 𝓞 K₀ := ⟨u, quadratic_integral u hu⟩
  let e : 𝓞 K₀ →+* ℂ := ι.comp (algebraMap _ _)
  have hev : e v = t := rfl
  let a (n : ℕ) : 𝓞 K₀ := (jCoeff n : 𝓞 K₀) + v * (etaCoeff n : 𝓞 K₀)
  obtain ⟨P, hP, hp⟩ := two_prime_residue K₀
  refine ⟨2, 23, 2, 2, by decide, by decide, Nat.prime_two, Nat.prime_two, f, hf,
    K₀, inferInstance, inferInstance, ι, a, P, hP, ?_, ?_, ?_⟩
  · intro n
    change e (a n) = fourierCoeff f n
    dsimp only [a]
    rw [hcoef, map_add, map_mul, map_intCast, map_intCast, hev]
  · simpa using hp
  letI : P.IsMaximal := hP
  letI : Field (𝓞 K₀ ⧸ P) := Ideal.Quotient.field P
  let r (n : ℕ) := Ideal.Quotient.mk P (a n)
  change Subfield.closure (r '' {ℓ | Nat.Prime ℓ ∧ ℓ ≠ 2}) <
    Subfield.closure (r '' {ℓ | Nat.Prime ℓ})
  have htwo : (2 : 𝓞 K₀ ⧸ P) = 0 := by
    have h := (Ideal.Quotient.eq_zero_iff_mem.mpr hp : Ideal.Quotient.mk P 2 = 0)
    rw [show (2 : 𝓞 K₀) = (2 : ℕ) by norm_num, map_natCast] at h
    exact h
  apply proper_closure htwo
  · have ha₂ : a 2 = v := by simp [a, jCoeff_values.2.1, etaCoeff_values.2.1]
    have he : Function.Injective e :=
      ι.injective.comp (NumberField.RingOfIntegers.coe_injective)
    have hv : v ^ 2 + v - 1 = 0 := he (by
      rw [map_sub, map_add, map_pow, map_one, map_zero, hev]
      exact ht)
    simpa [r, ha₂] using congrArg (Ideal.Quotient.mk P) hv
  · intro ℓ hℓ hne
    letI : CharP (𝓞 K₀ ⧸ P) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
    let φ : ZMod 2 →+* (𝓞 K₀ ⧸ P) := ZMod.castHom (dvd_refl 2) _
    have hz : (etaCoeff ℓ : 𝓞 K₀ ⧸ P) = 0 := by
      simpa only [map_intCast, map_zero] using
        congrArg φ (etaCoeff_mod_two ℓ (prime_ne_two_not_dvd hℓ hne))
    refine ⟨jCoeff ℓ, ?_⟩
    simp [r, a, hz]
