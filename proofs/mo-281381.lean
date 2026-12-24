import OMAStatements.S_mo_281381
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Quotient

namespace Mo281381Proof

noncomputable section

private abbrev Q2 : Type := ℚ_[2]
private abbrev Z2 : Type := ℤ_[2]
private abbrev Vec (m : ℕ) : Type := Fin m → Q2
private abbrev Mat (m : ℕ) : Type := Matrix (Fin m) (Fin m) Q2
private abbrev GLm (m : ℕ) : Type := Matrix.GeneralLinearGroup (Fin m) Q2

/-! ### Section 1: 2-adic ultrametric geometry and compact open subgroups of `GL_m(ℚ_[2])` -/

private lemma norm_two_q2 : ‖(2 : Q2)‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma norm_two_zpow (k : ℤ) : ‖(2 : Q2) ^ k‖ = (2 : ℝ) ^ (-k) := by
  rw [norm_zpow, norm_two_q2, inv_zpow', zpow_neg]

private lemma norm_two_pow (k : ℕ) : ‖(2 : Q2) ^ k‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  simpa using norm_two_zpow (k : ℤ)

private lemma norm_add_le_max_q2 (x y : Q2) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  by
  have h : (padicNormE (x + y) : ℝ) ≤ ((max (padicNormE x) (padicNormE y) : ℚ) : ℝ) :=
    Rat.cast_le.mpr (padicNormE.nonarchimedean' x y)
  rw [Rat.cast_max] at h
  exact h

private lemma norm_sub_le_max_q2 (x y : Q2) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max_q2 x (-y)

private lemma norm_add_eq_left_q2 {x y : Q2} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((norm_add_le_max_q2 x y).trans (max_le le_rfl (le_of_lt h))) ?_
  have hx : x = (x + y) - y := by ring
  have hle : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by simpa [← hx] using norm_sub_le_max_q2 (x + y) y
  exact (le_max_iff.mp hle).resolve_right (not_le_of_gt h)

private lemma norm_eq_zpow_q2 {x : Q2} (hx : x ≠ 0) : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
  simpa using Padic.norm_eq_zpow_neg_valuation hx

private lemma exists_two_zpow_unit {x : Q2} (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : Q2), ‖u‖ = 1 ∧ x = (2 : Q2) ^ k * u := by
  refine ⟨x.valuation, (2 : Q2) ^ (-x.valuation) * x, ?_, ?_⟩
  · rw [norm_mul, norm_two_zpow, neg_neg, norm_eq_zpow_q2 hx,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  · rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
    simp

private lemma norm_le_half_of_lt_one {x : Q2} (hx : ‖x‖ < 1) : ‖x‖ ≤ (2 : ℝ)⁻¹ := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [norm_eq_zpow_q2 h0] at hx ⊢
    have hv : (0 : ℤ) < x.valuation := by
      by_contra hle
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (-x.valuation) :=
        one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have hle : -x.valuation ≤ (-1 : ℤ) := by omega
    calc (2 : ℝ) ^ (-x.valuation) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = (2 : ℝ)⁻¹ := by norm_num

private lemma norm_natCast_le_one (n : ℕ) : ‖(n : Q2)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (norm_add_le_max_q2 _ _).trans (max_le ih (by simp))

private lemma norm_natCast_eq_one_of_odd {n : ℕ} (hn : n % 2 = 1) : ‖(n : Q2)‖ = 1 := by
  have hdecomp : (n : Q2) = 1 + 2 * (((n / 2 : ℕ) : Q2)) := by
    have hnat : n = 1 + 2 * (n / 2) := by omega
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [hdecomp, norm_add_eq_left_q2]
  · exact norm_one
  · rw [norm_one, norm_mul, norm_two_q2]
    have hle : ‖((n / 2 : ℕ) : Q2)‖ ≤ 1 := norm_natCast_le_one (n / 2)
    linarith

private lemma norm_natCast_le_half_of_even {n : ℕ} (hn : n % 2 = 0) :
    ‖(n : Q2)‖ ≤ (2 : ℝ)⁻¹ := by
  have hdecomp : (n : Q2) = 2 * (((n / 2 : ℕ) : Q2)) := by
    have hnat : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [hdecomp, norm_mul, norm_two_q2]
  have hle : ‖((n / 2 : ℕ) : Q2)‖ ≤ 1 := norm_natCast_le_one (n / 2)
  nlinarith

private lemma toZModPow_approx (k : ℕ) (z : Z2) :
    ‖(z : Q2) - (((PadicInt.toZModPow k z).val : ℕ) : Q2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  set c : ℕ := (PadicInt.toZModPow k z).val
  have hmap : PadicInt.toZModPow k (z - (c : Z2)) = 0 := by
    rw [map_sub, map_natCast]
    simp [c]
  have hmem : z - (c : Z2) ∈ RingHom.ker (PadicInt.toZModPow k) := hmap
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨w, hw⟩
  have hq : (z : Q2) - (c : Q2) = (2 : Q2) ^ k * (w : Q2) := by
    exact congrArg (Subtype.val : Z2 → Q2) hw
  rw [hq, norm_mul, norm_two_pow]
  exact mul_le_of_le_one_right (by positivity) w.2

private lemma norm_eq_one_iff_sub_one (x : Q2) :
    ‖x‖ = 1 ↔ ‖x - 1‖ ≤ (2 : ℝ)⁻¹ := by
  constructor
  · intro hx
    let z : Z2 := ⟨x, le_of_eq hx⟩
    have hz := toZModPow_approx 1 z
    have hlt : (PadicInt.toZModPow 1 z).val < 2 := ZMod.val_lt _
    have hval : (PadicInt.toZModPow 1 z).val = 0 ∨ (PadicInt.toZModPow 1 z).val = 1 := by omega
    rcases hval with h0 | h1
    · exfalso
      have hle : ‖x‖ ≤ (2 : ℝ)⁻¹ := by simpa [z, h0] using hz
      linarith
    · simpa [z, h1] using hz
  · intro hx
    have h : x = 1 + (x - 1) := by ring
    rw [h, norm_add_eq_left_q2]
    · exact norm_one
    · rw [norm_one]; linarith

private lemma norm_eq_half_iff_sub_two (x : Q2) :
    ‖x‖ = (2 : ℝ)⁻¹ ↔ ‖x - 2‖ ≤ (4 : ℝ)⁻¹ := by
  have hfactor : x - 2 = 2 * ((2 : Q2)⁻¹ * x - 1) := by
    field_simp
  have hnormx : ‖(2 : Q2)⁻¹ * x‖ = 2 * ‖x‖ := by
    rw [norm_mul, norm_inv, norm_two_q2, inv_inv]
  rw [hfactor, norm_mul, norm_two_q2]
  constructor
  · intro hx
    have h1 : ‖(2 : Q2)⁻¹ * x‖ = 1 := by linarith
    have h2 : ‖(2 : Q2)⁻¹ * x - 1‖ ≤ (2 : ℝ)⁻¹ := (norm_eq_one_iff_sub_one _).mp h1
    linarith
  · intro hx
    have h2 : ‖(2 : Q2)⁻¹ * x - 1‖ ≤ (2 : ℝ)⁻¹ := by linarith
    have h1 : ‖(2 : Q2)⁻¹ * x‖ = 1 := (norm_eq_one_iff_sub_one _).mpr h2
    linarith

private lemma norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → Q2) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max_q2 _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma vec_norm_add_le_max {m : ℕ} (u v : Vec m) : ‖u + v‖ ≤ max ‖u‖ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (norm_add_le_max_q2 (u i) (v i)).trans
    (max_le_max (norm_le_pi_norm u i) (norm_le_pi_norm v i))

private lemma vec_norm_sub_le_max {m : ℕ} (u v : Vec m) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  simpa [sub_eq_add_neg, norm_neg] using vec_norm_add_le_max u (-v)

private lemma vec_norm_exists_eq {m : ℕ} {v : Vec m} (hv : v ≠ 0) :
    ∃ i : Fin m, ‖v i‖ = ‖v‖ := by
  have hm : Nonempty (Fin m) := by
    by_contra hempty
    have : IsEmpty (Fin m) := not_nonempty_iff.mp hempty
    exact hv (Subsingleton.elim v 0)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m => ‖v j‖)
  refine ⟨i, le_antisymm (norm_le_pi_norm v i) ?_⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).mpr fun j => ?_
  rw [← hi]
  exact Finset.le_sup' (fun l : Fin m => ‖v l‖) (Finset.mem_univ j)

private lemma exists_two_zpow_sphere {m : ℕ} {v : Vec m} (hv : v ≠ 0) :
    ∃ k : ℤ, ‖v‖ = (2 : ℝ) ^ (-k) ∧ ‖((2 : Q2) ^ (-k)) • v‖ = 1 := by
  obtain ⟨i, hi⟩ := vec_norm_exists_eq hv
  have hvi : v i ≠ 0 := by
    intro h0
    have : ‖v‖ = 0 := by simpa [h0] using hi.symm
    exact hv (norm_eq_zero.mp this)
  refine ⟨(v i).valuation, ?_, ?_⟩
  · rw [← hi, norm_eq_zpow_q2 hvi]
  · rw [norm_smul, norm_two_zpow, neg_neg, ← hi, norm_eq_zpow_q2 hvi,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp

private lemma norm_det_le_one {m : ℕ} (A : Mat m) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_finset_sum_le _ _ (by norm_num) fun σ _ => ?_
  have hprod : ‖∏ i : Fin m, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hprod

private lemma norm_adjugate_le_one {m : ℕ} (A : Mat m) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (i j : Fin m) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_one
  intro a b
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = i <;> simp [Matrix.updateRow_apply, hb]
  · simpa [Matrix.updateRow_apply, ha] using hA a b

private def maxGrp (m : ℕ) : Subgroup (GLm m) where
  carrier := {g : GLm m | (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1}
  one_mem' := by
    refine ⟨fun i j => ?_, by simp⟩
    by_cases h : i = j <;> simp [h]
  mul_mem' := by
    rintro a b ⟨ha, had⟩ ⟨hb, hbd⟩
    refine ⟨fun i j => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      refine norm_finset_sum_le _ _ (by norm_num) fun l _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (ha i l) (norm_nonneg _) (hb l j)
    · rw [Units.val_mul, Matrix.det_mul, norm_mul, had, hbd, mul_one]
  inv_mem' := by
    rintro a ⟨ha, had⟩
    have hinv : (a⁻¹ : GLm m).val = a.val⁻¹ := by simp
    have hdet_ne : a.val.det ≠ 0 := fun h0 => by simp [h0] at had
    refine ⟨fun i j => ?_, ?_⟩
    · rw [hinv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        norm_mul, norm_inv, had, inv_one, one_mul]
      exact norm_adjugate_le_one a.val ha i j
    · rw [hinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, had, inv_one]

private lemma isOpen_maxGrp (m : ℕ) : IsOpen ((maxGrp m : Subgroup (GLm m)) : Set (GLm m)) := by
  have heq : ((maxGrp m : Subgroup (GLm m)) : Set (GLm m)) =
      (⋂ i : Fin m, ⋂ j : Fin m, {g : GLm m | ‖g.val i j‖ < (3 : ℝ) / 2}) ∩
        {g : GLm m | (3 : ℝ) / 4 < ‖g.val.det‖ ∧ ‖g.val.det‖ < (3 : ℝ) / 2} := by
    ext g
    have hmemL : g ∈ ((maxGrp m : Subgroup (GLm m)) : Set (GLm m)) ↔
        (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := Iff.rfl
    have hmemR : g ∈ (⋂ i : Fin m, ⋂ j : Fin m, {g : GLm m | ‖g.val i j‖ < (3 : ℝ) / 2}) ∩
        {g : GLm m | (3 : ℝ) / 4 < ‖g.val.det‖ ∧ ‖g.val.det‖ < (3 : ℝ) / 2} ↔
        (∀ i j, ‖g.val i j‖ < (3 : ℝ) / 2) ∧
          (3 : ℝ) / 4 < ‖g.val.det‖ ∧ ‖g.val.det‖ < (3 : ℝ) / 2 := by
      simp [Set.mem_inter_iff, Set.mem_iInter]
    rw [hmemL, hmemR]
    refine ⟨fun ⟨h1, h2⟩ => ⟨fun i j => by linarith [h1 i j], by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ => ⟨fun i j => ?_, ?_⟩⟩
    · by_contra hgt
      have hne : g.val i j ≠ 0 := fun h0 => hgt (by simp [h0])
      have hlt := h1 i j
      rw [norm_eq_zpow_q2 hne] at hgt hlt
      have hv : -(g.val i j).valuation ≥ 1 := by
        by_contra hle
        have : (2 : ℝ) ^ (-(g.val i j).valuation) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (-(g.val i j).valuation) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(g.val i j).valuation) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv
      linarith
    · have hne : g.val.det ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
      rw [norm_eq_zpow_q2 hne] at h2 h3 ⊢
      have hv0 : -g.val.det.valuation = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hle : (2 : ℝ) ^ (-g.val.det.valuation) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hle
          linarith
        · have hge : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (-g.val.det.valuation) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num] at hge
          linarith
      simp [hv0]
  rw [heq]
  have hval : Continuous (Units.val : GLm m → Mat m) := Units.continuous_val
  have hentry : ∀ i j : Fin m, Continuous (fun g : GLm m => ‖g.val i j‖) := fun i j =>
    continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp hval))
  have hdet : Continuous (fun g : GLm m => ‖g.val.det‖) :=
    continuous_norm.comp (Continuous.matrix_det hval)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (hentry i j) continuous_const
  · exact IsOpen.inter (isOpen_lt continuous_const hdet) (isOpen_lt hdet continuous_const)

private lemma isCompact_maxGrp (m : ℕ) :
    IsCompact ((maxGrp m : Subgroup (GLm m)) : Set (GLm m)) := by
  let box : Set (Mat m) := Set.pi Set.univ fun _ : Fin m =>
    Set.pi Set.univ fun _ : Fin m => Metric.closedBall (0 : Q2) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : Q2) 1
  let S : Set (Mat m) := box ∩ {A : Mat m | ‖A.det‖ = 1}
  have hS_comp : IsCompact S := hbox.inter_right
    (isClosed_eq (continuous_norm.comp (Continuous.matrix_det continuous_id)) continuous_const)
  have hS_mem : ∀ A : Mat m, A ∈ S ↔ (∀ i j, ‖A i j‖ ≤ 1) ∧ ‖A.det‖ = 1 := fun A =>
    ⟨fun ⟨h1, h2⟩ => ⟨fun i j => by simpa using h1 i trivial j trivial, h2⟩,
     fun ⟨h1, h2⟩ => ⟨fun i _ j _ => by simpa using h1 i j, h2⟩⟩
  let invMap : S → GLm m := fun A =>
    have hunit : IsUnit A.1.det := isUnit_iff_ne_zero.mpr fun h0 => by
      have := A.2.2; simp [h0] at this
    Matrix.GeneralLinearGroup.mk'' A.1 hunit
  have hcont : Continuous invMap := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have hfn : (fun A : S => ((invMap A)⁻¹ : GLm m).val) =
        fun A : S => (A.1.det)⁻¹ • A.1.adjugate := by
      funext A
      show (A.1)⁻¹ = (A.1.det)⁻¹ • A.1.adjugate
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    change Continuous fun A : S => ((invMap A)⁻¹ : GLm m).val
    rw [hfn]
    refine Continuous.smul (Continuous.inv₀ (Continuous.matrix_det continuous_subtype_val)
      fun A h0 => by have : ‖A.1.det‖ = 1 := A.2.2; simp [h0] at this) ?_
    · refine continuous_matrix fun i j => ?_
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
      by_cases ha : a = j
      · subst ha; simp [Matrix.updateRow_apply]; exact continuous_const
      · simp only [Matrix.updateRow_apply, ha, ↓reduceIte]
        exact (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  have himg : Set.range invMap = ((maxGrp m : Subgroup (GLm m)) : Set (GLm m)) := by
    ext g
    refine ⟨?_, fun hg => ⟨⟨g.val, (hS_mem g.val).mpr hg⟩, Units.ext rfl⟩⟩
    rintro ⟨A, rfl⟩
    exact (hS_mem A.1).mp A.2
  have hSuniv : IsCompact (Set.univ : Set S) := isCompact_iff_isCompact_univ.mp hS_comp
  rw [← himg, ← Set.image_univ]
  exact hSuniv.image hcont

private lemma vecMul_norm_le_of_maxGrp {m : ℕ} {k : GLm m} (hk : k ∈ maxGrp m) (v : Vec m) :
    ‖Matrix.vecMul v k.val‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_
  simp only [Matrix.vecMul, dotProduct]
  refine norm_finset_sum_le _ _ (norm_nonneg v) fun i _ => ?_
  rw [norm_mul]
  calc ‖v i‖ * ‖k.val i j‖ ≤ ‖v i‖ * 1 :=
        mul_le_mul_of_nonneg_left (hk.1 i j) (norm_nonneg _)
    _ = ‖v i‖ := mul_one _
    _ ≤ ‖v‖ := norm_le_pi_norm v i

private lemma vecMul_norm_eq_of_maxGrp {m : ℕ} {k : GLm m} (hk : k ∈ maxGrp m) (v : Vec m) :
    ‖Matrix.vecMul v k.val‖ = ‖v‖ := by
  refine le_antisymm (vecMul_norm_le_of_maxGrp hk v) ?_
  have h := vecMul_norm_le_of_maxGrp ((maxGrp m).inv_mem hk) (Matrix.vecMul v k.val)
  simpa [Matrix.vecMul_vecMul] using h

private def permGL {m : ℕ} (σ : Equiv.Perm (Fin m)) : GLm m where
  val := Matrix.of fun a b => if b = σ a then 1 else 0
  inv := Matrix.of fun a b => if a = σ b then 1 else 0
  val_inv := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  inv_val := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp
      · intro x _ hx
        have : a ≠ σ x := fun h => hx (σ.injective (by simpa using h.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : a = σ x
      · have : b ≠ σ x := fun hb => hab (hx.trans hb.symm)
        simp [hx, this]
      · simp [hx]

private lemma permGL_vecMul {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Vec m) (j : Fin m) :
    Matrix.vecMul v (permGL σ).val j = v (σ.symm j) := by
  simp only [Matrix.vecMul, dotProduct, permGL, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  have hiff : ∀ a : Fin m, (j = σ a) ↔ (a = σ.symm j) := fun a =>
    ⟨fun h => σ.injective (by simpa using h.symm), fun h => by simp [h]⟩
  simp [hiff]

private lemma permGL_det_norm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ‖(permGL σ).val.det‖ = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single σ.symm]
  · have hprod : (∏ i : Fin m, (permGL σ).val (σ.symm i) i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [permGL]
    rw [hprod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with hs | hs <;> simp [hs]
  · intro τ _ hτ
    have hex : ∃ i : Fin m, i ≠ σ (τ i) := by
      by_contra hall
      apply hτ; ext i
      have hi : i = σ (τ i) := by by_contra h; exact hall ⟨i, h⟩
      exact congrArg Fin.val (show τ i = σ.symm i from σ.injective (by simpa using hi.symm))
    rcases hex with ⟨i, hi⟩
    have hp0 : (∏ j : Fin m, (permGL σ).val (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permGL, hi])
    simp [hp0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permGL_mem_maxGrp {m : ℕ} (σ : Equiv.Perm (Fin m)) : permGL σ ∈ maxGrp m := by
  refine ⟨fun a b => ?_, permGL_det_norm σ⟩
  simp only [permGL, Matrix.of_apply]
  split_ifs <;> simp

private lemma maxGrp_transitive_sphere {m : ℕ} (hm : 0 < m) {v : Vec m} (hv : ‖v‖ = 1) :
    ∃ k ∈ maxGrp m, Matrix.vecMul (Pi.single ⟨0, hm⟩ (1 : Q2)) k.val = v := by
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨j, hj⟩ := vec_norm_exists_eq hv0
  rw [hv] at hj
  let e0 : Fin m := ⟨0, hm⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap e0 j
  let w : Vec m := Matrix.vecMul v (permGL σ).val
  have hw0 : ‖w e0‖ = 1 := by
    change ‖Matrix.vecMul v (permGL σ).val e0‖ = 1
    rw [permGL_vecMul]
    simpa [σ] using hj
  have hw_le : ∀ a : Fin m, ‖w a‖ ≤ 1 := fun a => by
    calc ‖w a‖ ≤ ‖w‖ := norm_le_pi_norm w a
      _ = ‖v‖ := vecMul_norm_eq_of_maxGrp (permGL_mem_maxGrp σ) v
      _ = 1 := hv
  let A : Mat m := Matrix.of fun a b => if a = e0 then w b else if a = b then 1 else 0
  have hAdet : A.det = w e0 := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_eq_single e0]
      · simp [A]
      · intro a _ ha; simp [A, ha]
      · intro h; exact absurd (Finset.mem_univ e0) h
    · intro a b hba
      have ha : a ≠ e0 := fun h => by subst h; exact Nat.not_lt_zero _ hba
      have hab : a ≠ b := ne_of_gt hba
      simp [A, ha, hab]
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 => by
    rw [hAdet] at h0; simp [h0] at hw0
  let kA : GLm m := Matrix.GeneralLinearGroup.mk'' A hAunit
  have hkA : kA ∈ maxGrp m := by
    refine ⟨fun a b => ?_, ?_⟩
    · change ‖A a b‖ ≤ 1
      simp only [A, Matrix.of_apply]
      split_ifs
      · exact hw_le b
      · simp
      · simp
    · change ‖A.det‖ = 1
      rw [hAdet, hw0]
  have hkA_e0 : Matrix.vecMul (Pi.single e0 (1 : Q2)) kA.val = w := by
    ext b
    change ∑ x : Fin m, (Pi.single e0 (1 : Q2) : Vec m) x * A x b = w b
    rw [Finset.sum_eq_single e0]
    · simp [A]
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ e0) h
  refine ⟨kA * (permGL σ)⁻¹, (maxGrp m).mul_mem hkA ((maxGrp m).inv_mem (permGL_mem_maxGrp σ)), ?_⟩
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, hkA_e0]
  simp [w, Matrix.vecMul_vecMul]

private lemma cong_subset_maxGrp {m : ℕ} {r : ℕ} (hr : 1 ≤ r) {g : GLm m}
    (hg : ∀ i j, ‖(g.val - 1) i j‖ ≤ (2 : ℝ) ^ (-(r : ℤ))) :
    g ∈ maxGrp m := by
  have hr1 : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ)⁻¹ := by
    calc (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = (2 : ℝ)⁻¹ := by norm_num
  have hentry : ∀ i j, ‖g.val i j‖ ≤ 1 := fun i j => by
    have h : g.val i j = (g.val - 1) i j + (1 : Mat m) i j := by simp
    rw [h]
    refine (norm_add_le_max_q2 _ _).trans (max_le ((hg i j).trans (by linarith)) ?_)
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  refine ⟨hentry, ?_⟩
  have hdet_diff : ‖g.val.det - 1‖ ≤ (2 : ℝ)⁻¹ := by
    rw [Matrix.det_apply]
    have h1 : (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, g.val (σ i) i) - 1 =
        ((∏ i : Fin m, g.val i i) - 1) +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
            Equiv.Perm.sign σ • ∏ i : Fin m, g.val (σ i) i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
      simp
    rw [h1]
    refine (norm_add_le_max_q2 _ _).trans (max_le ?_ ?_)
    · have hprod : ∀ s : Finset (Fin m),
          ‖(∏ i ∈ s, g.val i i) - 1‖ ≤ (2 : ℝ)⁻¹ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hsplit : g.val a a * (∏ i ∈ s, g.val i i) - 1 =
              (g.val a a - 1) * (∏ i ∈ s, g.val i i) + ((∏ i ∈ s, g.val i i) - 1) := by ring
          rw [hsplit]
          refine (norm_add_le_max_q2 _ _).trans (max_le ?_ ih)
          rw [norm_mul]
          have hp1 : ‖∏ i ∈ s, g.val i i‖ ≤ 1 := by
            rw [norm_prod]
            exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hentry i i)
          have ha1 : ‖g.val a a - 1‖ ≤ (2 : ℝ)⁻¹ := by
            simpa [Matrix.one_apply] using (hg a a).trans hr1
          calc ‖g.val a a - 1‖ * ‖∏ i ∈ s, g.val i i‖ ≤ (2 : ℝ)⁻¹ * 1 :=
                mul_le_mul ha1 hp1 (norm_nonneg _) (by positivity)
            _ = (2 : ℝ)⁻¹ := mul_one _
      exact hprod Finset.univ
    · refine norm_finset_sum_le _ _ (by positivity) fun σ hσ => ?_
      have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex : ∃ i0 : Fin m, σ i0 ≠ i0 := by
        by_contra hall
        apply hne; ext i
        have hi : σ i = i := by by_contra h; exact hall ⟨i, h⟩
        simp [hi]
      obtain ⟨i0, hi0⟩ := hex
      have hprod : ‖∏ i : Fin m, g.val (σ i) i‖ ≤ (2 : ℝ)⁻¹ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), norm_mul]
        have h0 : ‖g.val (σ i0) i0‖ ≤ (2 : ℝ)⁻¹ := by
          have := (hg (σ i0) i0).trans hr1
          simpa [Matrix.one_apply, hi0] using this
        have hrest : ‖∏ i ∈ Finset.univ.erase i0, g.val (σ i) i‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hentry (σ i) i)
        calc ‖g.val (σ i0) i0‖ * ‖∏ i ∈ Finset.univ.erase i0, g.val (σ i) i‖
            ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul h0 hrest (norm_nonneg _) (by positivity)
          _ = (2 : ℝ)⁻¹ := mul_one _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hprod
  exact (norm_eq_one_iff_sub_one g.val.det).mpr hdet_diff

/-! ### Section 2: Discrete 2-adic Schwartz integral, GL Jacobian, and Fourier transform -/

private def IsLevel {m : ℕ} (r : ℕ) (f : Vec m → ℂ) : Prop :=
  (∀ v : Vec m, (2 : ℝ) ^ (r : ℤ) < ‖v‖ → f v = 0) ∧
    (∀ u v : Vec m, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → f u = f v)

private def IsSchwartz {m : ℕ} (f : Vec m → ℂ) : Prop :=
  ∃ r : ℕ, IsLevel r f

private lemma isLevel_mono {m : ℕ} {r s : ℕ} (hrs : r ≤ s) {f : Vec m → ℂ}
    (hf : IsLevel r f) : IsLevel s f := by
  refine ⟨fun v hv => hf.1 v (lt_of_le_of_lt
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hv),
    fun u v huv => hf.2 u v (huv.trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)))⟩

private lemma isSchwartz_add {m : ℕ} {f g : Vec m → ℂ}
    (hf : IsSchwartz f) (hg : IsSchwartz g) : IsSchwartz (fun v => f v + g v) := by
  rcases hf with ⟨r, hr⟩; rcases hg with ⟨s, hs⟩
  have hr' := isLevel_mono (Nat.le_max_left r s) hr
  have hs' := isLevel_mono (Nat.le_max_right r s) hs
  exact ⟨max r s, fun v hv => by simp [hr'.1 v hv, hs'.1 v hv],
    fun u v huv => by simp [hr'.2 u v huv, hs'.2 u v huv]⟩

private lemma isSchwartz_smul {m : ℕ} (c : ℂ) {f : Vec m → ℂ}
    (hf : IsSchwartz f) : IsSchwartz (fun v => c * f v) := by
  rcases hf with ⟨r, hr⟩
  exact ⟨r, fun v hv => by simp [hr.1 v hv], fun u v huv => by simp [hr.2 u v huv]⟩

private lemma isSchwartz_of_locConst_bdd {m : ℕ} {f : Vec m → ℂ} (R : ℕ)
    (hsupp : ∀ v : Vec m, (2 : ℝ) ^ (R : ℤ) < ‖v‖ → f v = 0)
    (hloc : ∀ v : Vec m, ∃ r : ℕ, ∀ u : Vec m, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → f u = f v) :
    IsSchwartz f := by
  let B : Set (Vec m) := Metric.closedBall 0 ((2 : ℝ) ^ (R : ℤ))
  have hB : IsCompact B := isCompact_closedBall 0 _
  choose rfn hrfn using hloc
  have hopen : ∀ v : Vec m, IsOpen {u : Vec m | ‖u - v‖ < (2 : ℝ) ^ (-(rfn v : ℤ))} :=
    fun v => isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hcov : B ⊆ ⋃ v : Vec m, {u : Vec m | ‖u - v‖ < (2 : ℝ) ^ (-(rfn v : ℤ))} :=
    fun v _ => Set.mem_iUnion.mpr ⟨v, by change ‖v - v‖ < _; rw [sub_self, norm_zero]; positivity⟩
  obtain ⟨t, ht⟩ := hB.elim_finite_subcover _ hopen hcov
  let s : ℕ := max R (t.sup rfn)
  refine ⟨s, fun v hv => hsupp v (lt_of_le_of_lt
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_left R (t.sup rfn); omega)) hv),
    fun u v huv => ?_⟩
  by_cases hv : v ∈ B
  · have hmem := ht hv
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨w, hw, hvw⟩
    have hrw : rfn w ≤ s := le_trans (Finset.le_sup hw) (Nat.le_max_right _ _)
    have hle : (2 : ℝ) ^ (-(s : ℤ)) ≤ (2 : ℝ) ^ (-(rfn w : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have huw : ‖u - w‖ ≤ (2 : ℝ) ^ (-(rfn w : ℤ)) := by
      have : u - w = (u - v) + (v - w) := by abel
      rw [this]
      exact (vec_norm_add_le_max _ _).trans (max_le (huv.trans hle) (le_of_lt hvw))
    rw [hrfn w u huw, hrfn w v (le_of_lt hvw)]
  · have hvgt : (2 : ℝ) ^ (R : ℤ) < ‖v‖ := by
      simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hv; exact hv
    have hugt : (2 : ℝ) ^ (R : ℤ) < ‖u‖ := by
      have hle : ‖u - v‖ ≤ (2 : ℝ) ^ (R : ℤ) := huv.trans
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      by_contra hule
      have hveq : v = u - (u - v) := by abel
      have : ‖v‖ ≤ (2 : ℝ) ^ (R : ℤ) := by
        rw [hveq]
        exact (vec_norm_sub_le_max _ _).trans (max_le (le_of_not_gt hule) hle)
      linarith
    rw [hsupp u hugt, hsupp v hvgt]

private def cosetRep {m : ℕ} (r : ℕ) (a : Fin m → ZMod (2 ^ (2 * r))) : Vec m :=
  fun i => (2 : Q2) ^ (-(r : ℤ)) * (((a i).val : ℕ) : Q2)

private lemma exists_cosetRep_approx {m : ℕ} (r : ℕ) {v : Vec m}
    (hv : ‖v‖ ≤ (2 : ℝ) ^ (r : ℤ)) :
    ∃ a : Fin m → ZMod (2 ^ (2 * r)), ‖v - cosetRep r a‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have hz : ∀ i : Fin m, ‖(2 : Q2) ^ (r : ℤ) * v i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_two_zpow]
    calc (2 : ℝ) ^ (-(r : ℤ)) * ‖v i‖
        ≤ (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (r : ℤ) :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm v i).trans hv) (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  let a : Fin m → ZMod (2 ^ (2 * r)) := fun i =>
    PadicInt.toZModPow (2 * r) ⟨(2 : Q2) ^ (r : ℤ) * v i, hz i⟩
  refine ⟨a, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  have happ := toZModPow_approx (2 * r) ⟨(2 : Q2) ^ (r : ℤ) * v i, hz i⟩
  have hdiff : v i - cosetRep r a i =
      (2 : Q2) ^ (-(r : ℤ)) *
        ((2 : Q2) ^ (r : ℤ) * v i - (((a i).val : ℕ) : Q2)) := by
    simp only [cosetRep, mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
    simp
  rw [Pi.sub_apply, hdiff, norm_mul, norm_two_zpow, neg_neg]
  calc (2 : ℝ) ^ (r : ℤ) * ‖(2 : Q2) ^ (r : ℤ) * v i - (((a i).val : ℕ) : Q2)‖
      ≤ (2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left happ (by positivity)
    _ = (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring

private lemma cosetRep_unique {m : ℕ} (r : ℕ) (a b : Fin m → ZMod (2 ^ (2 * r)))
    (hab : ‖cosetRep r a - cosetRep r b‖ ≤ (2 : ℝ) ^ (-(r : ℤ))) : a = b := by
  funext i
  have hi : ‖cosetRep r a i - cosetRep r b i‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
    (norm_le_pi_norm (cosetRep r a - cosetRep r b) i).trans hab
  have hsub : ‖(((a i).val : ℕ) : Q2) - (((b i).val : ℕ) : Q2)‖ ≤
      (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) := by
    have heq : (((a i).val : ℕ) : Q2) - (((b i).val : ℕ) : Q2) =
        (2 : Q2) ^ (r : ℤ) * (cosetRep r a i - cosetRep r b i) := by
      simp only [cosetRep, mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
      simp
    rw [heq, norm_mul, norm_two_zpow]
    calc (2 : ℝ) ^ (-(r : ℤ)) * ‖cosetRep r a i - cosetRep r b i‖
        ≤ (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-(r : ℤ)) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
  let za : Z2 := ((a i).val : Z2)
  let zb : Z2 := ((b i).val : Z2)
  have hzsub : ‖(za : Q2) - (zb : Q2)‖ ≤ (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) := by
    change ‖(((a i).val : ℕ) : Q2) - (((b i).val : ℕ) : Q2)‖ ≤ _; exact hsub
  have hmem : za - zb ∈ RingHom.ker (PadicInt.toZModPow (2 * r)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have hnorm : ‖(2 : Q2) ^ (-((2 * r : ℕ) : ℤ)) * ((za : Q2) - (zb : Q2))‖ ≤ 1 := by
      rw [norm_mul, norm_two_zpow, neg_neg]
      calc (2 : ℝ) ^ ((2 * r : ℕ) : ℤ) * ‖(za : Q2) - (zb : Q2)‖
          ≤ (2 : ℝ) ^ ((2 * r : ℕ) : ℤ) * (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hzsub (by positivity)
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    refine ⟨⟨(2 : Q2) ^ (-((2 * r : ℕ) : ℤ)) * ((za : Q2) - (zb : Q2)), hnorm⟩, ?_⟩
    apply Subtype.ext
    change (za : Q2) - (zb : Q2) =
      (2 : Q2) ^ (2 * r) * ((2 : Q2) ^ (-((2 * r : ℕ) : ℤ)) * ((za : Q2) - (zb : Q2)))
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
    simp
  rw [RingHom.mem_ker, map_sub] at hmem
  have := sub_eq_zero.mp hmem
  simpa [za, zb] using this

private def levelSum {m : ℕ} (r : ℕ) (f : Vec m → ℂ) : ℂ :=
  (2 : ℂ) ^ (-((m : ℤ) * (r : ℤ))) *
    ∑ a : Fin m → ZMod (2 ^ (2 * r)), f (cosetRep r a)

private lemma zmod_pow_pos (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩

private lemma levelSum_succ {m : ℕ} (r : ℕ) {f : Vec m → ℂ} (hf : IsLevel r f) :
    levelSum (r + 1) f = levelSum r f := by
  let _ : NeZero (2 ^ (2 * r)) := zmod_pow_pos _
  let _ : NeZero (2 ^ (2 * (r + 1))) := zmod_pow_pos _
  let emb : (Fin m → ZMod (2 ^ (2 * r))) × (Fin m → Fin 2) →
      (Fin m → ZMod (2 ^ (2 * (r + 1)))) :=
    fun p i => (((2 * ((p.1 i).val + 2 ^ (2 * r) * (p.2 i).val) : ℕ) : ZMod (2 ^ (2 * (r + 1)))))
  have hemb_val : ∀ p i, (emb p i).val = 2 * ((p.1 i).val + 2 ^ (2 * r) * (p.2 i).val) := by
    intro p i
    have h1 : (p.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
    have h2 : (p.2 i).val < 2 := (p.2 i).isLt
    have hlt : 2 * ((p.1 i).val + 2 ^ (2 * r) * (p.2 i).val) < 2 ^ (2 * (r + 1)) := by
      have heq : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
      nlinarith
    exact ZMod.val_natCast_of_lt hlt
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have hval : ∀ i, 2 * ((p.1 i).val + 2 ^ (2 * r) * (p.2 i).val) =
        2 * ((q.1 i).val + 2 ^ (2 * r) * (q.2 i).val) := fun i => by
      rw [← hemb_val p i, ← hemb_val q i, hpq]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · apply ZMod.val_injective
      have h1 : (p.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
      have h2 : (q.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
      have h3 : (p.2 i).val < 2 := (p.2 i).isLt
      have h4 : (q.2 i).val < 2 := (q.2 i).isLt
      have hi := hval i
      have : (p.2 i).val = (q.2 i).val := by nlinarith
      rw [this] at hi; omega
    · apply Fin.ext
      have h1 : (p.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
      have h2 : (q.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
      have hi := hval i
      nlinarith
  have hemb_f : ∀ p, f (cosetRep (r + 1) (emb p)) = f (cosetRep r p.1) := by
    intro p
    apply hf.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hdiff : cosetRep (r + 1) (emb p) i - cosetRep r p.1 i =
        (2 : Q2) ^ (r : ℤ) * (((p.2 i).val : ℕ) : Q2) := by
      simp only [cosetRep, hemb_val]
      push_cast
      have h2 : (2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * 2 = (2 : Q2) ^ (-(r : ℤ)) := by
        have : (2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * (2 : Q2) ^ (1 : ℤ) = (2 : Q2) ^ (-(r : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; omega
        simpa using this
      have h3 : (2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r) = (2 : Q2) ^ (r : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
      calc (2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) *
            (2 * (↑(p.1 i).val + 2 ^ (2 * r) * ↑(p.2 i).val)) -
            (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 i).val
          = ((2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * 2) *
            (↑(p.1 i).val + 2 ^ (2 * r) * ↑(p.2 i).val) -
            (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 i).val := by ring
        _ = ((2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r)) * ↑(p.2 i).val := by rw [h2]; ring
        _ = (2 : Q2) ^ (r : ℤ) * ↑(p.2 i).val := by rw [h3]
    rw [Pi.sub_apply, hdiff, norm_mul, norm_two_zpow]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
  have hout : ∀ a : Fin m → ZMod (2 ^ (2 * (r + 1))),
      a ∉ Set.range emb → f (cosetRep (r + 1) a) = 0 := by
    intro a ha
    by_cases hall : ∀ i : Fin m, (a i).val % 2 = 0
    · exfalso; apply ha
      let c : Fin m → ZMod (2 ^ (2 * r)) := fun i => (((a i).val / 2) % 2 ^ (2 * r) : ℕ)
      let d : Fin m → Fin 2 := fun i => ⟨((a i).val / 2) / 2 ^ (2 * r), by
        have hlt : (a i).val < 2 ^ (2 * (r + 1)) := ZMod.val_lt _
        have heq : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      refine ⟨(c, d), funext fun i => ZMod.val_injective _ ?_⟩
      rw [hemb_val]
      have hc : (c i).val = ((a i).val / 2) % 2 ^ (2 * r) :=
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))
      have hd : (d i).val = ((a i).val / 2) / 2 ^ (2 * r) := rfl
      rw [hc, hd, Nat.mod_add_div]
      have hev := hall i
      omega
    · have hex : ∃ i : Fin m, (a i).val % 2 = 1 := by
        by_contra hno; apply hall; intro i
        by_contra hi; exact hno ⟨i, by omega⟩
      rcases hex with ⟨i, hi⟩
      apply hf.1
      have hni : ‖cosetRep (r + 1) a i‖ = (2 : ℝ) ^ ((r + 1 : ℕ) : ℤ) := by
        simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg,
          norm_natCast_eq_one_of_odd hi, mul_one]
      calc (2 : ℝ) ^ (r : ℤ) < (2 : ℝ) ^ ((r + 1 : ℕ) : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        _ = ‖cosetRep (r + 1) a i‖ := hni.symm
        _ ≤ ‖cosetRep (r + 1) a‖ := norm_le_pi_norm _ i
  have hsum : (∑ a : Fin m → ZMod (2 ^ (2 * (r + 1))), f (cosetRep (r + 1) a)) =
      (2 : ℂ) ^ m * ∑ c : Fin m → ZMod (2 ^ (2 * r)), f (cosetRep r c) := by
    classical
    have hsub : (∑ a : Fin m → ZMod (2 ^ (2 * (r + 1))), f (cosetRep (r + 1) a)) =
        ∑ p : (Fin m → ZMod (2 ^ (2 * r))) × (Fin m → Fin 2),
          f (cosetRep (r + 1) (emb p)) := by
      rw [← Finset.sum_image (f := fun a => f (cosetRep (r + 1) a)) (g := emb)
        (fun p _ q _ h => hemb_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hout a ?_
      rintro ⟨p, rfl⟩
      exact ha (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    rw [hsub]
    simp_rw [hemb_f]
    rw [Fintype.sum_prod_type]
    have hcard : Fintype.card (Fin m → Fin 2) = 2 ^ m := by simp
    simp [Finset.sum_const, hcard, Finset.mul_sum]
  simp only [levelSum, hsum, ← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1; push_cast; ring

private lemma levelSum_add_nat {m : ℕ} (r k : ℕ) {f : Vec m → ℂ} (hf : IsLevel r f) :
    levelSum (r + k) f = levelSum r f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, levelSum_succ (r + k) (isLevel_mono (Nat.le_add_right r k) hf), ih]

private lemma levelSum_eq {m : ℕ} {r s : ℕ} {f : Vec m → ℂ}
    (hr : IsLevel r f) (hs : IsLevel s f) : levelSum r f = levelSum s f := by
  have h1 : levelSum (r + s) f = levelSum r f := levelSum_add_nat r s hr
  have h2 : levelSum (s + r) f = levelSum s f := levelSum_add_nat s r hs
  rw [Nat.add_comm] at h2
  exact h1.symm.trans h2

private def discInt {m : ℕ} (f : Vec m → ℂ) : ℂ :=
  @dite ℂ (IsSchwartz f) (Classical.propDecidable _) (fun h => levelSum h.choose f) (fun _ => 0)

private lemma discInt_eq_levelSum {m : ℕ} {r : ℕ} {f : Vec m → ℂ} (hf : IsLevel r f) :
    discInt f = levelSum r f := by
  have hs : IsSchwartz f := ⟨r, hf⟩
  simp only [discInt, dif_pos hs]
  exact levelSum_eq hs.choose_spec hf

private lemma discInt_add {m : ℕ} {f g : Vec m → ℂ}
    (hf : IsSchwartz f) (hg : IsSchwartz g) :
    discInt (fun v => f v + g v) = discInt f + discInt g := by
  rcases hf with ⟨r, hr⟩; rcases hg with ⟨s, hs⟩
  have hr' := isLevel_mono (Nat.le_max_left r s) hr
  have hs' := isLevel_mono (Nat.le_max_right r s) hs
  have hfg : IsLevel (max r s) (fun v => f v + g v) :=
    ⟨fun v hv => by simp [hr'.1 v hv, hs'.1 v hv],
     fun u v huv => by simp [hr'.2 u v huv, hs'.2 u v huv]⟩
  rw [discInt_eq_levelSum hfg, discInt_eq_levelSum hr', discInt_eq_levelSum hs']
  simp only [levelSum, Finset.sum_add_distrib, mul_add]

private lemma discInt_smul {m : ℕ} (c : ℂ) {f : Vec m → ℂ} (hf : IsSchwartz f) :
    discInt (fun v => c * f v) = c * discInt f := by
  rcases hf with ⟨r, hr⟩
  have hcf : IsLevel r (fun v => c * f v) :=
    ⟨fun v hv => by simp [hr.1 v hv], fun u v huv => by simp [hr.2 u v huv]⟩
  rw [discInt_eq_levelSum hcf, discInt_eq_levelSum hr]
  simp only [levelSum, ← Finset.mul_sum]; ring

private lemma discInt_sub {m : ℕ} {f g : Vec m → ℂ}
    (hf : IsSchwartz f) (hg : IsSchwartz g) :
    discInt (fun v => f v - g v) = discInt f - discInt g := by
  have hsub : (fun v => f v - g v) = (fun v => f v + (-1 : ℂ) * g v) := by
    funext v; ring
  rw [hsub, discInt_add hf (isSchwartz_smul (-1) hg), discInt_smul (-1) hg]
  ring

private lemma discInt_finset_sum {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → Vec m → ℂ)
    (hf : ∀ i ∈ s, IsSchwartz (f i)) :
    discInt (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, discInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : IsLevel 0 (fun _ : Vec m => (0 : ℂ)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    simpa [levelSum] using discInt_eq_levelSum h0
  | @insert a s ha ih =>
    have hsum : ∀ (t : Finset ι), (∀ i ∈ t, IsSchwartz (f i)) →
        IsSchwartz (fun v => ∑ i ∈ t, f i v) := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact fun _ => ⟨0, fun _ _ => rfl, fun _ _ _ => rfl⟩
      | @insert b t hb iht =>
        intro ht
        simp_rw [Finset.sum_insert hb]
        exact isSchwartz_add (ht b (Finset.mem_insert_self b t))
          (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [discInt_add (hf a (Finset.mem_insert_self a s))
      (hsum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma isLevel_translate {m : ℕ} {r s : ℕ} (hrs : r ≤ s) {f : Vec m → ℂ}
    (hf : IsLevel r f) {y : Vec m} (hy : ‖y‖ ≤ (2 : ℝ) ^ (s : ℤ)) :
    IsLevel s (fun v => f (v + y)) := by
  refine ⟨fun v hv => hf.1 (v + y) ?_, fun u v huv => hf.2 (u + y) (v + y) ?_⟩
  · have hle : (2 : ℝ) ^ (r : ℤ) ≤ (2 : ℝ) ^ (s : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    by_contra hvy
    have hveq : v = (v + y) - y := by abel
    have : ‖v‖ ≤ (2 : ℝ) ^ (s : ℤ) := by
      rw [hveq]
      exact (vec_norm_sub_le_max _ _).trans (max_le ((le_of_not_gt hvy).trans hle) hy)
    linarith
  · have : (u + y) - (v + y) = u - v := by abel
    rw [this]
    exact huv.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))

private lemma exists_norm_le_two_pow {m : ℕ} (v : Vec m) :
    ∃ s : ℕ, ‖v‖ ≤ (2 : ℝ) ^ (s : ℤ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
  refine ⟨n, le_of_lt (hn.trans_le ?_)⟩
  rw [zpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self.le

private lemma discInt_translate {m : ℕ} {f : Vec m → ℂ} (hf : IsSchwartz f) (y : Vec m) :
    discInt (fun v => f (v + y)) = discInt f := by
  rcases hf with ⟨r, hr⟩
  obtain ⟨sy, hsy⟩ := exists_norm_le_two_pow y
  let s := max r sy
  have hrs : r ≤ s := Nat.le_max_left r sy
  have hy : ‖y‖ ≤ (2 : ℝ) ^ (s : ℤ) := hsy.trans
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_right r sy; omega))
  have hs := isLevel_mono hrs hr
  have htr := isLevel_translate hrs hr hy
  rw [discInt_eq_levelSum htr, discInt_eq_levelSum hs]
  simp only [levelSum]
  congr 1
  obtain ⟨b, hb⟩ := exists_cosetRep_approx s hy
  have hstep : ∀ a : Fin m → ZMod (2 ^ (2 * s)),
      f (cosetRep s a + y) = f (cosetRep s (a + b)) := by
    intro a
    apply hs.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hval : ∃ q : ℕ, (a i).val + (b i).val = (a i + b i).val + 2 ^ (2 * s) * q := by
      let _ : NeZero (2 ^ (2 * s)) := zmod_pow_pos _
      rw [ZMod.val_add]
      exact ⟨((a i).val + (b i).val) / 2 ^ (2 * s), (Nat.mod_add_div _ _).symm⟩
    rcases hval with ⟨q, hq⟩
    have hsplit : (cosetRep s a i + y i) - cosetRep s (a + b) i =
        (y i - cosetRep s b i) + (2 : Q2) ^ (s : ℤ) * (q : Q2) := by
      have hcast : (((a i).val : ℕ) : Q2) + (((b i).val : ℕ) : Q2) =
          (((a i + b i).val : ℕ) : Q2) + (2 : Q2) ^ (2 * s) * (q : Q2) := by
        exact_mod_cast hq
      have hpow : (2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (2 * s) = (2 : Q2) ^ (s : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
        congr 1; push_cast; ring
      simp only [cosetRep, Pi.add_apply]
      calc (2 : Q2) ^ (-(s : ℤ)) * ↑(a i).val + y i -
            (2 : Q2) ^ (-(s : ℤ)) * ↑(a i + b i).val
          = (y i - (2 : Q2) ^ (-(s : ℤ)) * ↑(b i).val) +
            (2 : Q2) ^ (-(s : ℤ)) * ((↑(a i).val + ↑(b i).val) - ↑(a i + b i).val) := by ring
        _ = (y i - (2 : Q2) ^ (-(s : ℤ)) * ↑(b i).val) +
            ((2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (2 * s)) * (q : Q2) := by rw [hcast]; ring
        _ = (y i - (2 : Q2) ^ (-(s : ℤ)) * ↑(b i).val) + (2 : Q2) ^ (s : ℤ) * (q : Q2) := by
            rw [hpow]
    rw [Pi.sub_apply, Pi.add_apply, hsplit]
    refine (norm_add_le_max_q2 _ _).trans (max_le ((norm_le_pi_norm _ i).trans hb) ?_)
    rw [norm_mul, norm_two_zpow]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one q)
  simp_rw [hstep]
  exact Equiv.sum_comp (Equiv.addRight b) (fun c => f (cosetRep s c))

private def ballInd {m : ℕ} (c : Vec m) (k : ℤ) (v : Vec m) : ℂ :=
  if ‖v - c‖ ≤ (2 : ℝ) ^ (-k) then 1 else 0

private lemma isLevel_ballInd {m : ℕ} (c : Vec m) (k : ℤ) (r : ℕ)
    (hc : ‖c‖ ≤ (2 : ℝ) ^ (r : ℤ)) (hk : |k| ≤ (r : ℤ)) :
    IsLevel r (ballInd c k) := by
  have hk1 : -k ≤ (r : ℤ) := by linarith [neg_abs_le k]
  have hk2 : -(r : ℤ) ≤ -k := by linarith [le_abs_self k]
  refine ⟨fun v hv => ?_, fun u v huv => ?_⟩
  · simp only [ballInd, ite_eq_right_iff]
    intro hvc
    exfalso
    have hveq : v = (v - c) + c := by abel
    have : ‖v‖ ≤ (2 : ℝ) ^ (r : ℤ) := by
      rw [hveq]
      exact (vec_norm_add_le_max _ _).trans (max_le
        (hvc.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1)) hc)
    linarith
  · have hstep : ‖u - v‖ ≤ (2 : ℝ) ^ (-k) :=
      huv.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2)
    have hiff : ‖u - c‖ ≤ (2 : ℝ) ^ (-k) ↔ ‖v - c‖ ≤ (2 : ℝ) ^ (-k) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : v - c = (u - c) - (u - v) := by abel
        rw [this]; exact (vec_norm_sub_le_max _ _).trans (max_le h hstep)
      · have : u - c = (u - v) + (v - c) := by abel
        rw [this]; exact (vec_norm_add_le_max _ _).trans (max_le hstep h)
    by_cases huc : ‖u - c‖ ≤ (2 : ℝ) ^ (-k)
    · rw [ballInd, if_pos huc, ballInd, if_pos (hiff.mp huc)]
    · rw [ballInd, if_neg huc, ballInd, if_neg (fun h => huc (hiff.mpr h))]

private lemma isSchwartz_ballInd {m : ℕ} (c : Vec m) (k : ℤ) :
    IsSchwartz (ballInd c k) := by
  obtain ⟨rc, hrc⟩ := exists_norm_le_two_pow c
  let r : ℕ := max rc k.natAbs
  refine ⟨r, isLevel_ballInd c k r
    (hrc.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_left rc k.natAbs; omega))) ?_⟩
  have := Nat.le_max_right rc k.natAbs
  rw [← Int.natCast_natAbs]; exact_mod_cast this

private lemma discInt_ballInd_nat {m : ℕ} (c : Vec m) (r : ℕ) :
    discInt (ballInd c (r : ℤ)) = (2 : ℂ) ^ (-((m : ℤ) * (r : ℤ))) := by
  have htr : (fun v => ballInd (0 : Vec m) (r : ℤ) (v + (-c))) = ballInd c (r : ℤ) := by
    funext v; simp [ballInd, sub_eq_add_neg]
  rw [← htr, discInt_translate (isSchwartz_ballInd 0 (r : ℤ)) (-c)]
  have h0 : IsLevel r (ballInd (0 : Vec m) (r : ℤ)) :=
    isLevel_ballInd 0 (r : ℤ) r (by rw [norm_zero]; positivity) (by simp)
  rw [discInt_eq_levelSum h0]
  simp only [levelSum]
  have hsum : (∑ a : Fin m → ZMod (2 ^ (2 * r)),
      ballInd (0 : Vec m) (r : ℤ) (cosetRep r a)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin m → ZMod (2 ^ (2 * r)))]
    · have : cosetRep r (0 : Fin m → ZMod (2 ^ (2 * r))) = 0 := by
        funext i; simp [cosetRep]
      simp [ballInd, this]
    · intro a _ ha
      simp only [ballInd, sub_zero, ite_eq_right_iff]
      intro hle
      refine absurd (cosetRep_unique r a 0 ?_) ha
      have h0rep : cosetRep r (0 : Fin m → ZMod (2 ^ (2 * r))) = 0 := by
        funext i; simp [cosetRep]
      simpa [h0rep] using hle
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one]

private lemma isSchwartz_comp_gl {m : ℕ} (g : GLm m) {f : Vec m → ℂ} (hf : IsSchwartz f) :
    IsSchwartz (fun v => f (Matrix.vecMul v g.val)) := by
  rcases hf with ⟨r, hr⟩
  have hbound : ∀ A : Mat m, ∃ C : ℕ, ∀ v : Vec m,
      ‖Matrix.vecMul v A‖ ≤ (2 : ℝ) ^ (C : ℤ) * ‖v‖ := by
    intro A
    obtain ⟨C, hC⟩ := exists_nat_gt (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖)
    refine ⟨C, fun v => ?_⟩
    have hCA : ∀ i j, ‖A i j‖ ≤ (2 : ℝ) ^ (C : ℤ) := fun i j => by
      have h1 : ‖A i j‖ ≤ ∑ b : Fin m, ‖A i b‖ :=
        Finset.single_le_sum (fun b _ => norm_nonneg (A i b)) (Finset.mem_univ j)
      have h2 : (∑ b : Fin m, ‖A i b‖) ≤ ∑ a : Fin m, ∑ b : Fin m, ‖A a b‖ :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg (A a b))
          (Finset.mem_univ i)
      calc ‖A i j‖ ≤ (C : ℝ) := le_of_lt ((h1.trans h2).trans_lt hC)
        _ ≤ (2 : ℝ) ^ (C : ℤ) := by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    simp only [Matrix.vecMul, dotProduct]
    refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hCA i j) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
  obtain ⟨C1, hC1⟩ := hbound g.val
  obtain ⟨C2, hC2⟩ := hbound g.inv
  let s : ℕ := r + max C1 C2
  refine ⟨s, fun v hv => hr.1 _ ?_, fun u v huv => hr.2 _ _ ?_⟩
  · have hveq : v = Matrix.vecMul (Matrix.vecMul v g.val) g.inv := by simp [Matrix.vecMul_vecMul]
    have hle := hC2 (Matrix.vecMul v g.val)
    rw [← hveq] at hle
    have hpow : (2 : ℝ) ^ (s : ℤ) ≥ (2 : ℝ) ^ (C2 : ℤ) * (2 : ℝ) ^ (r : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by have := Nat.le_max_right C1 C2; omega)
    by_contra hng
    have : ‖v‖ ≤ (2 : ℝ) ^ (s : ℤ) :=
      hle.trans ((mul_le_mul_of_nonneg_left (le_of_not_gt hng) (by positivity)).trans hpow)
    linarith
  · rw [← Matrix.sub_vecMul]
    calc ‖Matrix.vecMul (u - v) g.val‖
        ≤ (2 : ℝ) ^ (C1 : ℤ) * ‖u - v‖ := hC1 (u - v)
      _ ≤ (2 : ℝ) ^ (C1 : ℤ) * (2 : ℝ) ^ (-(s : ℤ)) :=
          mul_le_mul_of_nonneg_left huv (by positivity)
      _ = (2 : ℝ) ^ ((C1 : ℤ) - (s : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      _ ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by have := Nat.le_max_left C1 C2; omega)

private def jacobianSubmonoid (m : ℕ) : Submonoid (GLm m) where
  carrier := {g : GLm m | ∀ f : Vec m → ℂ, IsSchwartz f →
    discInt (fun v => f (Matrix.vecMul v g.val)) = ((‖g.val.det‖ : ℝ) : ℂ)⁻¹ * discInt f}
  one_mem' f _ := by simp [Matrix.vecMul_one]
  mul_mem' {a b} ha hb f hf := by
    have hcomp : (fun v => f (Matrix.vecMul v (a * b).val)) =
        (fun v => (fun w => f (Matrix.vecMul w b.val)) (Matrix.vecMul v a.val)) := by
      funext v; simp [Matrix.vecMul_vecMul]
    rw [hcomp, ha _ (isSchwartz_comp_gl b hf), hb f hf,
      Units.val_mul, Matrix.det_mul, norm_mul]
    push_cast; rw [mul_inv]; ring

private lemma permGL_mem_jacobian {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permGL σ ∈ jacobianSubmonoid m := by
  intro f hf
  rw [permGL_det_norm σ]; simp only [Complex.ofReal_one, inv_one, one_mul]
  rcases hf with ⟨r, hr⟩
  have hpr : IsLevel r (fun v => f (Matrix.vecMul v (permGL σ).val)) := by
    refine ⟨fun v hv => hr.1 _ ?_, fun u v huv => hr.2 _ _ ?_⟩
    · rwa [vecMul_norm_eq_of_maxGrp (permGL_mem_maxGrp σ)]
    · rw [← Matrix.sub_vecMul, vecMul_norm_eq_of_maxGrp (permGL_mem_maxGrp σ)]; exact huv
  rw [discInt_eq_levelSum hpr, discInt_eq_levelSum hr]
  simp only [levelSum]; congr 1
  let peqv : (Fin m → ZMod (2 ^ (2 * r))) ≃ (Fin m → ZMod (2 ^ (2 * r))) :=
    { toFun := fun a j => a (σ.symm j)
      invFun := fun a j => a (σ j)
      left_inv := fun a => by funext j; simp
      right_inv := fun a => by funext j; simp }
  have hrep : ∀ a : Fin m → ZMod (2 ^ (2 * r)),
      Matrix.vecMul (cosetRep r a) (permGL σ).val = cosetRep r (peqv a) := by
    intro a; funext j; rw [permGL_vecMul]; rfl
  simp_rw [hrep]
  exact Equiv.sum_comp peqv (fun b => f (cosetRep r b))

private def diagSingleGL {m : ℕ} (i : Fin m) (t : Q2) (ht : t ≠ 0) : GLm m where
  val := Matrix.diagonal (Function.update (1 : Fin m → Q2) i t)
  inv := Matrix.diagonal (Function.update (1 : Fin m → Q2) i t⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i <;> simp [Function.update_apply, hai, ht]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i <;> simp [Function.update_apply, hai, ht]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

private lemma diagSingleGL_det {m : ℕ} (i : Fin m) (t : Q2) (ht : t ≠ 0) :
    (diagSingleGL i t ht).val.det = t := by
  simp [diagSingleGL, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]

private lemma diagSingleGL_vecMul {m : ℕ} (i : Fin m) (t : Q2) (ht : t ≠ 0) (v : Vec m) :
    Matrix.vecMul v (diagSingleGL i t ht).val = Function.update v i (v i * t) := by
  funext j
  simp only [diagSingleGL, Matrix.vecMul_diagonal, Function.update_apply]
  split_ifs with h <;> simp [h]

private lemma diagUnit_mem_jacobian {m : ℕ} (i : Fin m) {u : Q2} (hu : ‖u‖ = 1) :
    diagSingleGL i u (fun h0 => by simp [h0] at hu) ∈ jacobianSubmonoid m := by
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  set g := diagSingleGL i u hu0
  have hgmax : g ∈ maxGrp m := by
    refine ⟨fun a b => ?_, by rw [diagSingleGL_det, hu]⟩
    simp only [g, diagSingleGL, Matrix.diagonal_apply, Function.update_apply]
    split_ifs <;> simp [hu]
  intro f hf
  rw [diagSingleGL_det, hu]; simp only [Complex.ofReal_one, inv_one, one_mul]
  rcases hf with ⟨r, hr⟩
  have hgr : IsLevel r (fun v => f (Matrix.vecMul v g.val)) := by
    refine ⟨fun v hv => hr.1 _ (by rwa [vecMul_norm_eq_of_maxGrp hgmax]),
      fun u1 v1 huv => hr.2 _ _
        (by rw [← Matrix.sub_vecMul, vecMul_norm_eq_of_maxGrp hgmax]; exact huv)⟩
  rw [discInt_eq_levelSum hgr, discInt_eq_levelSum hr]
  simp only [levelSum]; congr 1
  let uz : Z2 := ⟨u, le_of_eq hu⟩
  let uinvz : Z2 := ⟨u⁻¹, by rw [norm_inv, hu, inv_one]⟩
  let uc : ZMod (2 ^ (2 * r)) := PadicInt.toZModPow (2 * r) uz
  let uinvc : ZMod (2 ^ (2 * r)) := PadicInt.toZModPow (2 * r) uinvz
  have hmul1 : uc * uinvc = 1 := by
    rw [← map_mul]
    have : uz * uinvz = 1 := Subtype.ext (mul_inv_cancel₀ hu0)
    rw [this, map_one]
  let eqv : (Fin m → ZMod (2 ^ (2 * r))) ≃ (Fin m → ZMod (2 ^ (2 * r))) :=
    { toFun := fun a => Function.update a i (a i * uc)
      invFun := fun a => Function.update a i (a i * uinvc)
      left_inv := fun a => by ext j; by_cases hj : j = i <;> simp [hj, mul_assoc, hmul1]
      right_inv := fun a => by
        ext j; by_cases hj : j = i <;> simp [hj, mul_assoc, mul_comm uinvc uc, hmul1] }
  have hstep : ∀ a : Fin m → ZMod (2 ^ (2 * r)),
      f (Matrix.vecMul (cosetRep r a) g.val) = f (cosetRep r (eqv a)) := by
    intro a; apply hr.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Pi.sub_apply, diagSingleGL_vecMul]
    by_cases hj : j = i
    · subst hj
      simp only [eqv, Equiv.coe_fn_mk, Function.update_self, cosetRep]
      let _ : NeZero (2 ^ (2 * r)) := zmod_pow_pos _
      have hq : ∃ q : ℕ, (a j).val * uc.val = (a j * uc).val + 2 ^ (2 * r) * q := by
        rw [ZMod.val_mul]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
      rcases hq with ⟨q, hq⟩
      have hqcast : (((a j).val : ℕ) : Q2) * ((uc.val : ℕ) : Q2) =
          (((a j * uc).val : ℕ) : Q2) + (2 : Q2) ^ (2 * r) * (q : Q2) := by exact_mod_cast hq
      have hpow : (2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r) = (2 : Q2) ^ (r : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
      have hsplit : (2 : Q2) ^ (-(r : ℤ)) * ↑(a j).val * u -
          (2 : Q2) ^ (-(r : ℤ)) * ↑(a j * uc).val =
          (2 : Q2) ^ (-(r : ℤ)) * ↑(a j).val * (u - ↑uc.val) +
            (2 : Q2) ^ (r : ℤ) * (q : Q2) := by
        calc (2 : Q2) ^ (-(r : ℤ)) * ↑(a j).val * u -
              (2 : Q2) ^ (-(r : ℤ)) * ↑(a j * uc).val
            = (2 : Q2) ^ (-(r : ℤ)) * ↑(a j).val * (u - ↑uc.val) +
              (2 : Q2) ^ (-(r : ℤ)) * (↑(a j).val * ↑uc.val - ↑(a j * uc).val) := by ring
          _ = (2 : Q2) ^ (-(r : ℤ)) * ↑(a j).val * (u - ↑uc.val) +
              ((2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r)) * (q : Q2) := by rw [hqcast]; ring
          _ = _ := by rw [hpow]
      rw [hsplit]
      refine (norm_add_le_max_q2 _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_mul, norm_two_zpow, neg_neg]
        have huapp : ‖u - ((uc.val : ℕ) : Q2)‖ ≤ (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) :=
          toZModPow_approx (2 * r) uz
        calc (2 : ℝ) ^ (r : ℤ) * ‖(((a j).val : ℕ) : Q2)‖ * ‖u - ↑uc.val‖
            ≤ (2 : ℝ) ^ (r : ℤ) * 1 * (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (norm_natCast_le_one _) (by positivity))
                huapp (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(r : ℤ)) := by
              rw [mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      · rw [norm_mul, norm_two_zpow]
        exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one q)
    · simp only [eqv, Equiv.coe_fn_mk, Function.update_of_ne hj, cosetRep, sub_self, norm_zero]
      positivity
  simp_rw [hstep]
  exact Equiv.sum_comp eqv (fun b => f (cosetRep r b))

private lemma diagTwo_mem_jacobian {m : ℕ} (i : Fin m) :
    diagSingleGL i 2 (by norm_num) ∈ jacobianSubmonoid m := by
  set g := diagSingleGL i (2 : Q2) (by norm_num)
  intro f hf
  rw [diagSingleGL_det, norm_two_q2]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, inv_inv]
  rcases hf with ⟨r, hr⟩
  have hgr : IsLevel (r + 1) (fun v => f (Matrix.vecMul v g.val)) := by
    refine ⟨fun v hv => hr.1 _ ?_, fun u v huv => hr.2 _ _ ?_⟩
    · by_contra hle
      have : ‖v‖ ≤ (2 : ℝ) ^ ((r + 1 : ℕ) : ℤ) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        have hj : ‖Matrix.vecMul v g.val j‖ ≤ (2 : ℝ) ^ (r : ℤ) :=
          (norm_le_pi_norm _ j).trans (le_of_not_gt hle)
        rw [diagSingleGL_vecMul] at hj
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, norm_mul, norm_two_q2] at hj
          rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
          linarith
        · simp only [Function.update_of_ne hji] at hj
          exact hj.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      linarith
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have hj : ‖u j - v j‖ ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) :=
        (norm_le_pi_norm (u - v) j).trans huv
      rw [Pi.sub_apply, diagSingleGL_vecMul, diagSingleGL_vecMul]
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, ← sub_mul, norm_mul, norm_two_q2]
        exact (mul_le_of_le_one_right (norm_nonneg _) (by norm_num)).trans
          (hj.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)))
      · simp only [Function.update_of_ne hji]
        exact hj.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  rw [discInt_eq_levelSum hgr, discInt_eq_levelSum hr]
  let _ : NeZero (2 ^ (2 * r)) := zmod_pow_pos _
  let _ : NeZero (2 ^ (2 * (r + 1))) := zmod_pow_pos _
  let D : Type := (j : Fin m) → Fin (if j = i then 4 else 2)
  let emb : (Fin m → ZMod (2 ^ (2 * r))) × D → (Fin m → ZMod (2 ^ (2 * (r + 1)))) :=
    fun p j =>
      if j = i then
        (((p.1 j).val + 2 ^ (2 * r) * (p.2 j).val : ℕ) : ZMod (2 ^ (2 * (r + 1))))
      else
        ((2 * ((p.1 j).val + 2 ^ (2 * r) * (p.2 j).val) : ℕ) : ZMod (2 ^ (2 * (r + 1))))
  have hpow4 : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
  have hemb_val_i : ∀ p, (emb p i).val = (p.1 i).val + 2 ^ (2 * r) * (p.2 i).val := by
    intro p
    have h1 : (p.1 i).val < 2 ^ (2 * r) := ZMod.val_lt _
    have h2 : (p.2 i).val < 4 := by simpa using (p.2 i).isLt
    simp only [emb, ↓reduceIte]
    exact ZMod.val_natCast_of_lt (by nlinarith)
  have hemb_val_ne : ∀ p j, j ≠ i →
      (emb p j).val = 2 * ((p.1 j).val + 2 ^ (2 * r) * (p.2 j).val) := by
    intro p j h
    have h1 : (p.1 j).val < 2 ^ (2 * r) := ZMod.val_lt _
    have h2 : (p.2 j).val < 2 := by simpa [h] using (p.2 j).isLt
    simp only [emb, if_neg h]
    exact ZMod.val_natCast_of_lt (by nlinarith)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    refine Prod.ext (funext fun j => ZMod.val_injective _ ?_) (funext fun j => Fin.ext ?_)
    · have hEq : (emb p j).val = (emb q j).val := by rw [hpq]
      have := ZMod.val_lt (p.1 j); have := ZMod.val_lt (q.1 j)
      by_cases h : j = i
      · subst h; rw [hemb_val_i, hemb_val_i] at hEq
        have hd : (p.2 j).val = (q.2 j).val := by nlinarith
        rw [hd] at hEq; omega
      · rw [hemb_val_ne p j h, hemb_val_ne q j h] at hEq
        have hd : (p.2 j).val = (q.2 j).val := by nlinarith
        rw [hd] at hEq; omega
    · have hEq : (emb p j).val = (emb q j).val := by rw [hpq]
      have := ZMod.val_lt (p.1 j); have := ZMod.val_lt (q.1 j)
      by_cases h : j = i
      · subst h; rw [hemb_val_i, hemb_val_i] at hEq; nlinarith
      · rw [hemb_val_ne p j h, hemb_val_ne q j h] at hEq; nlinarith
  have h2a : (2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * 2 = (2 : Q2) ^ (-(r : ℤ)) := by
    have : (2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * (2 : Q2) ^ (1 : ℤ) = (2 : Q2) ^ (-(r : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; omega
    simpa using this
  have h3a : (2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r) = (2 : Q2) ^ (r : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
  have hemb_f : ∀ p, f (Matrix.vecMul (cosetRep (r + 1) (emb p)) g.val) = f (cosetRep r p.1) := by
    intro p; apply hr.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Pi.sub_apply, diagSingleGL_vecMul]
    by_cases h : j = i
    · subst h
      simp only [Function.update_self, cosetRep, hemb_val_i]
      push_cast
      have hdiff : (2 : Q2) ^ (-((r : ℤ) + 1)) *
          (↑(p.1 j).val + (2 : Q2) ^ (2 * r) * ↑(p.2 j).val) * 2 -
          (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 j).val = (2 : Q2) ^ (r : ℤ) * ↑(p.2 j).val := by
        rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl]
        calc _ = ((2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * 2) *
              (↑(p.1 j).val + (2 : Q2) ^ (2 * r) * ↑(p.2 j).val) -
              (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 j).val := by ring
          _ = ((2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r)) * ↑(p.2 j).val := by rw [h2a]; ring
          _ = _ := by rw [h3a]
      rw [hdiff, norm_mul, norm_two_zpow]
      exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
    · simp only [Function.update_of_ne h, cosetRep, hemb_val_ne p j h]
      push_cast
      have hdiff : (2 : Q2) ^ (-((r : ℤ) + 1)) *
          (2 * (↑(p.1 j).val + (2 : Q2) ^ (2 * r) * ↑(p.2 j).val)) -
          (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 j).val = (2 : Q2) ^ (r : ℤ) * ↑(p.2 j).val := by
        rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl]
        calc _ = ((2 : Q2) ^ (-((r + 1 : ℕ) : ℤ)) * 2) *
              (↑(p.1 j).val + (2 : Q2) ^ (2 * r) * ↑(p.2 j).val) -
              (2 : Q2) ^ (-(r : ℤ)) * ↑(p.1 j).val := by ring
          _ = ((2 : Q2) ^ (-(r : ℤ)) * (2 : Q2) ^ (2 * r)) * ↑(p.2 j).val := by rw [h2a]; ring
          _ = _ := by rw [h3a]
      rw [hdiff, norm_mul, norm_two_zpow]
      exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
  have hout : ∀ a : Fin m → ZMod (2 ^ (2 * (r + 1))),
      a ∉ Set.range emb → f (Matrix.vecMul (cosetRep (r + 1) a) g.val) = 0 := by
    intro a ha
    by_cases hall : ∀ j : Fin m, j ≠ i → (a j).val % 2 = 0
    · exfalso; apply ha
      let c : Fin m → ZMod (2 ^ (2 * r)) := fun j =>
        if j = i then ((a j).val % 2 ^ (2 * r) : ℕ)
        else (((a j).val / 2) % 2 ^ (2 * r) : ℕ)
      let d : D := fun j =>
        ⟨if j = i then (a j).val / 2 ^ (2 * r) else ((a j).val / 2) / 2 ^ (2 * r), by
          have hlt := ZMod.val_lt (a j)
          by_cases h : j = i
          · simp only [if_pos h]; exact Nat.div_lt_of_lt_mul (by omega)
          · simp only [if_neg h]; exact Nat.div_lt_of_lt_mul (by omega)⟩
      refine ⟨(c, d), funext fun j => ZMod.val_injective _ ?_⟩
      by_cases h : j = i
      · subst h
        rw [hemb_val_i]
        have hc : (c j).val = (a j).val % 2 ^ (2 * r) := by
          simp only [c, ↓reduceIte]; exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))
        have hd : (d j).val = (a j).val / 2 ^ (2 * r) := if_pos rfl
        rw [hc, hd, Nat.mod_add_div]
      · rw [hemb_val_ne _ j h]
        have hc : (c j).val = ((a j).val / 2) % 2 ^ (2 * r) := by
          simp only [c, if_neg h]; exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))
        have hd : (d j).val = ((a j).val / 2) / 2 ^ (2 * r) := if_neg h
        rw [hc, hd, Nat.mod_add_div]
        have hev := hall j h; omega
    · have hex : ∃ j : Fin m, j ≠ i ∧ (a j).val % 2 = 1 := by
        by_contra hno; apply hall; intro j hj
        by_contra h1; exact hno ⟨j, hj, by omega⟩
      rcases hex with ⟨j, hji, hjodd⟩
      apply hr.1
      have hnj : ‖Matrix.vecMul (cosetRep (r + 1) a) g.val j‖ = (2 : ℝ) ^ ((r + 1 : ℕ) : ℤ) := by
        rw [diagSingleGL_vecMul, Function.update_of_ne hji, cosetRep, norm_mul, norm_two_zpow,
          neg_neg, norm_natCast_eq_one_of_odd hjodd, mul_one]
      calc (2 : ℝ) ^ (r : ℤ) < (2 : ℝ) ^ ((r + 1 : ℕ) : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        _ = ‖Matrix.vecMul (cosetRep (r + 1) a) g.val j‖ := hnj.symm
        _ ≤ ‖Matrix.vecMul (cosetRep (r + 1) a) g.val‖ := norm_le_pi_norm _ j
  classical
  have hcardD : Fintype.card D = 2 * 2 ^ m := by
    dsimp only [D]
    rw [Fintype.card_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ x ∈ Finset.univ.erase i, Fintype.card (Fin (if x = i then 4 else 2))) =
        2 ^ (m - 1) := by
      calc _ = ∏ _x ∈ Finset.univ.erase i, 2 := by
            refine Finset.prod_congr rfl fun x hx => ?_
            simp [(Finset.mem_erase.mp hx).1]
        _ = 2 ^ (m - 1) := by simp [Finset.card_erase_of_mem]
    have hm1 : 1 ≤ m := by have := i.isLt; omega
    rw [if_pos rfl, Fintype.card_fin, hrest]
    calc 4 * 2 ^ (m - 1) = 2 * (2 ^ 1 * 2 ^ (m - 1)) := by ring
      _ = 2 * 2 ^ m := by rw [← pow_add, show 1 + (m - 1) = m by omega]
  have hsum : (∑ a : Fin m → ZMod (2 ^ (2 * (r + 1))),
      f (Matrix.vecMul (cosetRep (r + 1) a) g.val)) =
      (2 * (2 : ℂ) ^ m) * ∑ c : Fin m → ZMod (2 ^ (2 * r)), f (cosetRep r c) := by
    have hsub : (∑ a : Fin m → ZMod (2 ^ (2 * (r + 1))),
        f (Matrix.vecMul (cosetRep (r + 1) a) g.val)) =
        ∑ p : (Fin m → ZMod (2 ^ (2 * r))) × D,
          f (Matrix.vecMul (cosetRep (r + 1) (emb p)) g.val) := by
      rw [← Finset.sum_image (f := fun a => f (Matrix.vecMul (cosetRep (r + 1) a) g.val))
        (g := emb) (fun p _ q _ h => hemb_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hout a ?_
      rintro ⟨p, rfl⟩; exact ha (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    rw [hsub]; simp_rw [hemb_f]; rw [Fintype.sum_prod_type]
    have hcd : ((Fintype.card D : ℕ) : ℂ) = 2 * (2 : ℂ) ^ m := by rw [hcardD]; push_cast; ring
    simp [Finset.sum_const, hcd, Finset.mul_sum]
  have hpc : (2 : ℂ) ^ (-((m : ℤ) * ((r + 1 : ℕ) : ℤ))) * (2 * (2 : ℂ) ^ m) =
      2 * (2 : ℂ) ^ (-((m : ℤ) * (r : ℤ))) := by
    have h1 : (2 : ℂ) ^ (-((m : ℤ) * ((r + 1 : ℕ) : ℤ))) * (2 : ℂ) ^ m =
        (2 : ℂ) ^ (-((m : ℤ) * (r : ℤ))) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]; congr 1; push_cast; ring
    linear_combination 2 * h1
  simp only [levelSum, hsum]
  rw [← mul_assoc, hpc, mul_assoc]

private lemma mem_jacobian_inv {m : ℕ} {g : GLm m} (hg : g ∈ jacobianSubmonoid m) :
    g⁻¹ ∈ jacobianSubmonoid m := by
  intro f hf
  have h1 := hg (fun v => f (Matrix.vecMul v (g⁻¹ : GLm m).val)) (isSchwartz_comp_gl g⁻¹ hf)
  have hcomp : (fun v => f (Matrix.vecMul (Matrix.vecMul v g.val) (g⁻¹ : GLm m).val)) = f := by
    funext v; simp [Matrix.vecMul_vecMul]
  rw [hcomp] at h1
  have hdet : ‖(g⁻¹ : GLm m).val.det‖ = ‖g.val.det‖⁻¹ := by
    have : g.val.det * (g⁻¹ : GLm m).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hnorm : ‖g.val.det‖ * ‖(g⁻¹ : GLm m).val.det‖ = 1 := by
      rw [← norm_mul, this, norm_one]
    exact eq_inv_of_mul_eq_one_right hnorm
  have hne : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    have : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    exact_mod_cast norm_ne_zero_iff.mpr this
  rw [hdet, Complex.ofReal_inv, inv_inv, h1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma diagSingle_mem_jacobian {m : ℕ} (i : Fin m) (t : Q2) (ht : t ≠ 0) :
    diagSingleGL i t ht ∈ jacobianSubmonoid m := by
  obtain ⟨k, u, hu, rfl⟩ := exists_two_zpow_unit ht
  have h2ne : (2 : Q2) ≠ 0 := by norm_num
  have h2z : ∀ n : ℤ, diagSingleGL i ((2 : Q2) ^ n) (zpow_ne_zero n h2ne) ∈
      jacobianSubmonoid m := by
    have hnat : ∀ d : ℕ, diagSingleGL i ((2 : Q2) ^ (d : ℤ)) (zpow_ne_zero _ h2ne) ∈
        jacobianSubmonoid m := fun d => by
      induction d with
      | zero =>
        have h1 : diagSingleGL i ((2 : Q2) ^ ((0 : ℕ) : ℤ)) (zpow_ne_zero _ h2ne) = 1 := by
          apply Units.ext; ext a b
          by_cases hab : a = b
          · subst hab; by_cases hai : a = i <;> simp [diagSingleGL, hai]
          · simp [diagSingleGL, Matrix.one_apply_ne hab]
        rw [h1]; exact (jacobianSubmonoid m).one_mem
      | succ d ih =>
        have hs : diagSingleGL i ((2 : Q2) ^ ((d + 1 : ℕ) : ℤ)) (zpow_ne_zero _ h2ne) =
            diagSingleGL i ((2 : Q2) ^ (d : ℤ)) (zpow_ne_zero _ h2ne) *
              diagSingleGL i 2 h2ne := by
          apply Units.ext; simp only [diagSingleGL, Units.val_mul, Matrix.diagonal_mul_diagonal]
          congr 1; funext a
          by_cases hai : a = i
          · subst hai; simp only [Function.update_self]; push_cast
            exact zpow_add_one₀ h2ne (d : ℤ)
          · simp [Function.update_of_ne hai]
        rw [hs]; exact (jacobianSubmonoid m).mul_mem ih (diagTwo_mem_jacobian i)
    intro n
    cases n with
    | ofNat d => exact hnat d
    | negSucc d =>
      have hn : diagSingleGL i ((2 : Q2) ^ Int.negSucc d) (zpow_ne_zero _ h2ne) =
          (diagSingleGL i ((2 : Q2) ^ ((d + 1 : ℕ) : ℤ)) (zpow_ne_zero _ h2ne))⁻¹ := by
        apply Units.ext; rfl
      rw [hn]; exact mem_jacobian_inv (hnat (d + 1))
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hprod : diagSingleGL i ((2 : Q2) ^ k * u) ht =
      diagSingleGL i ((2 : Q2) ^ k) (zpow_ne_zero k h2ne) *
        diagSingleGL i u hu0 := by
    apply Units.ext; simp only [diagSingleGL, Units.val_mul, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; by_cases hai : a = i <;> simp [hai]
  rw [hprod]
  exact (jacobianSubmonoid m).mul_mem (h2z k) (diagUnit_mem_jacobian i hu)

private def transvGL {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : Q2) : GLm m where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j hij c (-c), add_neg_cancel,
      Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j hij (-c) c, neg_add_cancel,
      Matrix.transvection_zero]

private lemma transvection_mem_jacobian {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : Q2) :
    transvGL i j hij c ∈ jacobianSubmonoid m := by
  set g : GLm m := transvGL i j hij c
  have hdet : g.val.det = 1 := Matrix.det_transvection_of_ne i j hij c
  have hvm : ∀ v : Vec m, Matrix.vecMul v g.val = Function.update v j (v j + v i * c) := by
    intro v; funext l
    change Matrix.vecMul v (1 + Matrix.single i j c) l = Function.update v j (v j + v i * c) l
    rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply, Function.update_apply]
    by_cases hlj : l = j
    · subst hlj; rw [if_pos rfl]; congr 1
      change ∑ a : Fin m, v a * Matrix.single i l c a l = v i * c
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [Matrix.single, hai.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hlj]
      have hz : Matrix.vecMul v (Matrix.single i j c) l = 0 :=
        show ∑ a : Fin m, v a * Matrix.single i j c a l = 0 from
          Finset.sum_eq_zero fun a _ => by simp [Matrix.single, Ne.symm hlj]
      rw [hz, add_zero]
  intro f hf
  rw [hdet]; simp only [norm_one, Complex.ofReal_one, inv_one, one_mul]
  rcases hf with ⟨r, hr⟩
  obtain ⟨kc, hkc⟩ := exists_nat_gt ‖c‖
  have hcn : ‖c‖ ≤ (2 : ℝ) ^ (kc : ℤ) := le_of_lt (hkc.trans_le
    (by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le))
  let s : ℕ := r + kc
  have hs := isLevel_mono (Nat.le_add_right r kc) hr
  have hgs : IsLevel s (fun v => f (Matrix.vecMul v g.val)) := by
    refine ⟨fun v hv => hr.1 _ ?_, fun u v huv => hr.2 _ _ ?_⟩
    · by_contra hle
      have hvi : ‖v i‖ ≤ (2 : ℝ) ^ (r : ℤ) := by
        have := (norm_le_pi_norm _ i).trans (le_of_not_gt hle)
        rwa [hvm, Function.update_of_ne hij] at this
      have : ‖v‖ ≤ (2 : ℝ) ^ (s : ℤ) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
        have hl := (norm_le_pi_norm _ l).trans (le_of_not_gt hle)
        rw [hvm] at hl
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self] at hl
          have hveq : v l = (v l + v i * c) - v i * c := by ring
          rw [hveq]
          refine (norm_sub_le_max_q2 _ _).trans (max_le
            (hl.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) ?_)
          rw [norm_mul]
          calc ‖v i‖ * ‖c‖ ≤ (2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ (kc : ℤ) :=
                mul_le_mul hvi hcn (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ (s : ℤ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp [s]
        · simp only [Function.update_of_ne hlj] at hl
          exact hl.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      linarith
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
      rw [Pi.sub_apply, hvm, hvm]
      by_cases hlj : l = j
      · subst hlj; simp only [Function.update_self]
        have hsplit : (u l + u i * c) - (v l + v i * c) = (u l - v l) + (u i - v i) * c := by ring
        rw [hsplit]
        refine (norm_add_le_max_q2 _ _).trans (max_le
          (((norm_le_pi_norm (u - v) l).trans huv).trans
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) ?_)
        rw [norm_mul]
        calc ‖u i - v i‖ * ‖c‖
            ≤ (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (kc : ℤ) :=
              mul_le_mul ((norm_le_pi_norm (u - v) i).trans huv) hcn
                (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(r : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      · simp only [Function.update_of_ne hlj]
        exact ((norm_le_pi_norm (u - v) l).trans huv).trans
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  rw [discInt_eq_levelSum hgs, discInt_eq_levelSum hs]
  simp only [levelSum]; congr 1
  let shift : ZMod (2 ^ (2 * s)) → ZMod (2 ^ (2 * s)) := fun ai =>
    if h : ‖(2 : Q2) ^ (-(s : ℤ)) * ((ai.val : ℕ) : Q2)‖ ≤ (2 : ℝ) ^ (r : ℤ) then
      PadicInt.toZModPow (2 * s)
        ⟨(2 : Q2) ^ (s : ℤ) * ((2 : Q2) ^ (-(s : ℤ)) * ((ai.val : ℕ) : Q2) * c), by
          rw [norm_mul, norm_mul, norm_two_zpow]
          calc (2 : ℝ) ^ (-(s : ℤ)) * (‖(2 : Q2) ^ (-(s : ℤ)) * ↑ai.val‖ * ‖c‖)
              ≤ (2 : ℝ) ^ (-(s : ℤ)) * ((2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ (kc : ℤ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h hcn (norm_nonneg _) (by positivity))
                  (by positivity)
            _ = 1 := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                simp [s]⟩
    else 0
  let eqv : (Fin m → ZMod (2 ^ (2 * s))) ≃ (Fin m → ZMod (2 ^ (2 * s))) :=
    { toFun := fun a => Function.update a j (a j + shift (a i))
      invFun := fun a => Function.update a j (a j - shift (a i))
      left_inv := fun a => by ext l; by_cases hl : l = j <;> simp [hl, hij]
      right_inv := fun a => by ext l; by_cases hl : l = j <;> simp [hl, hij] }
  have hstep : ∀ a : Fin m → ZMod (2 ^ (2 * s)),
      f (Matrix.vecMul (cosetRep s a) g.val) = f (cosetRep s (eqv a)) := by
    intro a
    by_cases hai : ‖cosetRep s a i‖ ≤ (2 : ℝ) ^ (r : ℤ)
    · apply hs.2
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
      rw [Pi.sub_apply, hvm]
      by_cases hlj : l = j
      · subst hlj
        simp only [eqv, Equiv.coe_fn_mk, Function.update_self]
        have hsh : ‖cosetRep s a i * c - (2 : Q2) ^ (-(s : ℤ)) * (((shift (a i)).val : ℕ) : Q2)‖ ≤
            (2 : ℝ) ^ (-(s : ℤ)) := by
          have hai' : ‖(2 : Q2) ^ (-(s : ℤ)) * (((a i).val : ℕ) : Q2)‖ ≤ (2 : ℝ) ^ (r : ℤ) := hai
          have hsh_eq : shift (a i) = PadicInt.toZModPow (2 * s)
              ⟨(2 : Q2) ^ (s : ℤ) * (cosetRep s a i * c), _⟩ := dif_pos hai'
          have happ := toZModPow_approx (2 * s)
            ⟨(2 : Q2) ^ (s : ℤ) * (cosetRep s a i * c), by
              rw [norm_mul, norm_mul, norm_two_zpow]
              calc (2 : ℝ) ^ (-(s : ℤ)) * (‖cosetRep s a i‖ * ‖c‖)
                  ≤ (2 : ℝ) ^ (-(s : ℤ)) * ((2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ (kc : ℤ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul hai hcn (norm_nonneg _) (by positivity))
                      (by positivity)
                _ = 1 := by
                    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    simp [s]⟩
          rw [← hsh_eq] at happ
          have hfac : cosetRep s a i * c - (2 : Q2) ^ (-(s : ℤ)) * ↑(shift (a i)).val =
              (2 : Q2) ^ (-(s : ℤ)) *
                ((2 : Q2) ^ (s : ℤ) * (cosetRep s a i * c) - ↑(shift (a i)).val) := by
            rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
          rw [hfac, norm_mul, norm_two_zpow, neg_neg]
          calc (2 : ℝ) ^ (s : ℤ) * ‖(2 : Q2) ^ (s : ℤ) * (cosetRep s a i * c) - ↑(shift (a i)).val‖
              ≤ (2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (-((2 * s : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left happ (by positivity)
            _ = (2 : ℝ) ^ (-(s : ℤ)) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
        let _ : NeZero (2 ^ (2 * s)) := zmod_pow_pos _
        obtain ⟨q, hq⟩ : ∃ q : ℕ,
            (a l).val + (shift (a i)).val = (a l + shift (a i)).val + 2 ^ (2 * s) * q := by
          rw [ZMod.val_add]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
        have hqc : (((a l).val : ℕ) : Q2) + ↑(shift (a i)).val =
            ↑(a l + shift (a i)).val + (2 : Q2) ^ (2 * s) * (q : Q2) := by exact_mod_cast hq
        have hpow : (2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (2 * s) = (2 : Q2) ^ (s : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
        have hsplit : (cosetRep s a l + cosetRep s a i * c) -
            cosetRep s (Function.update a l (a l + shift (a i))) l =
            (cosetRep s a i * c - (2 : Q2) ^ (-(s : ℤ)) * (((shift (a i)).val : ℕ) : Q2)) +
              (2 : Q2) ^ (s : ℤ) * (q : Q2) := by
          have hcl : cosetRep s (Function.update a l (a l + shift (a i))) l =
              (2 : Q2) ^ (-(s : ℤ)) * (((a l + shift (a i)).val : ℕ) : Q2) := by
            simp [cosetRep]
          rw [hcl]
          calc (cosetRep s a l + cosetRep s a i * c) -
                (2 : Q2) ^ (-(s : ℤ)) * (((a l + shift (a i)).val : ℕ) : Q2)
              = (cosetRep s a i * c - (2 : Q2) ^ (-(s : ℤ)) * ↑(shift (a i)).val) +
                (2 : Q2) ^ (-(s : ℤ)) *
                  ((↑(a l).val + ↑(shift (a i)).val) - ↑(a l + shift (a i)).val) := by
                change ((2 : Q2) ^ (-(s : ℤ)) * ↑(a l).val + cosetRep s a i * c) - _ = _; ring
            _ = (cosetRep s a i * c - (2 : Q2) ^ (-(s : ℤ)) * ↑(shift (a i)).val) +
                ((2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (2 * s)) * (q : Q2) := by rw [hqc]; ring
            _ = _ := by rw [hpow]
        rw [hsplit]
        refine (norm_add_le_max_q2 _ _).trans (max_le hsh ?_)
        rw [norm_mul, norm_two_zpow]
        exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one q)
      · have h1 : Function.update (cosetRep s a) j
            (cosetRep s a j + cosetRep s a i * c) l = cosetRep s a l :=
          Function.update_of_ne hlj _ _
        have h2 : cosetRep s (eqv a) l = cosetRep s a l := by
          simp [cosetRep, eqv, Function.update_of_ne hlj]
        rw [h1, h2, sub_self, norm_zero]; positivity
    · have hgt : (2 : ℝ) ^ (r : ℤ) < ‖cosetRep s a i‖ := lt_of_not_ge hai
      have h1 : f (Matrix.vecMul (cosetRep s a) g.val) = 0 := hr.1 _ (by
        calc (2 : ℝ) ^ (r : ℤ) < ‖cosetRep s a i‖ := hgt
          _ = ‖Matrix.vecMul (cosetRep s a) g.val i‖ := by rw [hvm, Function.update_of_ne hij]
          _ ≤ ‖Matrix.vecMul (cosetRep s a) g.val‖ := norm_le_pi_norm _ i)
      have h2 : f (cosetRep s (eqv a)) = 0 := hr.1 _ (by
        calc (2 : ℝ) ^ (r : ℤ) < ‖cosetRep s a i‖ := hgt
          _ = ‖cosetRep s (eqv a) i‖ := by simp [cosetRep, eqv, Function.update_of_ne hij]
          _ ≤ ‖cosetRep s (eqv a)‖ := norm_le_pi_norm _ i)
      rw [h1, h2]
  simp_rw [hstep]
  exact Equiv.sum_comp eqv (fun b => f (cosetRep s b))

private lemma discInt_comp_gl {m : ℕ} (g : GLm m) {f : Vec m → ℂ} (hf : IsSchwartz f) :
    discInt (fun v => f (Matrix.vecMul v g.val)) =
      ((‖g.val.det‖ : ℝ) : ℂ)⁻¹ * discInt f := by
  suffices hall : ∀ (k : ℕ) (h : GLm m),
      (∀ a b : Fin m, k ≤ a.val → a ≠ b → h.val a b = 0) →
      (∀ a : Fin m, k ≤ a.val → h.val a a = 1) →
      h ∈ jacobianSubmonoid m from
    hall m g (fun a _ ha _ => absurd a.isLt (not_lt_of_ge ha))
      (fun a ha => absurd a.isLt (not_lt_of_ge ha)) f hf
  intro k
  induction k with
  | zero =>
    intro h hoff hdiag
    have hone : h = 1 := by
      apply Units.ext; ext a b
      by_cases hab : a = b
      · subst hab; simpa using hdiag a (Nat.zero_le _)
      · simpa [Matrix.one_apply_ne hab] using hoff a b (Nat.zero_le _) hab
    rw [hone]; exact (jacobianSubmonoid m).one_mem
  | succ k ih =>
    intro h hoff hdiag
    by_cases hkm : k < m
    · let pk : Fin m := ⟨k, hkm⟩
      have hpiv : ∃ r : Fin m, r.val ≤ k ∧ h.val r pk ≠ 0 := by
        by_contra hno
        have hcol : ∀ r : Fin m, h.val r pk = 0 := fun r => by
          by_cases hrk : r.val ≤ k
          · by_contra hne; exact hno ⟨r, hrk, hne⟩
          · exact hoff r pk (by omega)
              (fun heq => by have : r.val = k := congrArg Fin.val heq; omega)
        have hdet0 : h.val.det = 0 := Matrix.det_eq_zero_of_column_eq_zero pk hcol
        exact Matrix.GeneralLinearGroup.det_ne_zero h hdet0
      rcases hpiv with ⟨r, hrk, hrne⟩
      let σ : Equiv.Perm (Fin m) := Equiv.swap r pk
      let h1 : GLm m := permGL σ * h
      have h1_row : ∀ a b : Fin m, k + 1 ≤ a.val → a ≠ b → h1.val a b = 0 := by
        intro a b ha hab
        have hfix : σ a = a := Equiv.swap_apply_of_ne_of_ne
          (fun heq => by subst heq; omega)
          (fun heq => by have : a.val = k := congrArg Fin.val heq; omega)
        have : h1.val a b = h.val (σ a) b := by
          simp [h1, permGL, Matrix.mul_apply]
        rw [this, hfix]; exact hoff a b ha hab
      have h1_diag : ∀ a : Fin m, k + 1 ≤ a.val → h1.val a a = 1 := by
        intro a ha
        have hfix : σ a = a := Equiv.swap_apply_of_ne_of_ne
          (fun heq => by subst heq; omega)
          (fun heq => by have : a.val = k := congrArg Fin.val heq; omega)
        have : h1.val a a = h.val (σ a) a := by simp [h1, permGL, Matrix.mul_apply]
        rw [this, hfix]; exact hdiag a ha
      have h1_pk : h1.val pk pk ≠ 0 := by
        have : h1.val pk pk = h.val r pk := by
          simp [h1, permGL, Matrix.mul_apply, σ, eq_comm]
        rwa [this]
      let d : GLm m := diagSingleGL pk (h1.val pk pk)⁻¹ (inv_ne_zero h1_pk)
      let h2 : GLm m := d * h1
      have h2_pk : h2.val pk pk = 1 := by
        simp [h2, d, diagSingleGL, Matrix.diagonal_mul, inv_mul_cancel₀ h1_pk]
      have h2_row : ∀ a b : Fin m, k + 1 ≤ a.val → a ≠ b → h2.val a b = 0 := by
        intro a b ha hab
        have hne : a ≠ pk := fun heq => by subst heq; change k + 1 ≤ k at ha; omega
        simp [h2, d, diagSingleGL, Matrix.diagonal_mul, Function.update_of_ne hne,
          h1_row a b ha hab]
      have h2_diag : ∀ a : Fin m, k + 1 ≤ a.val → h2.val a a = 1 := by
        intro a ha
        have hne : a ≠ pk := fun heq => by subst heq; change k + 1 ≤ k at ha; omega
        simp [h2, d, diagSingleGL, Matrix.diagonal_mul, Function.update_of_ne hne,
          h1_diag a ha]
      let trGL : ∀ (i j : Fin m), i ≠ j → Q2 → GLm m := fun i j hij c => transvGL i j hij c
      have htr_mem : ∀ i j hij c, trGL i j hij c ∈ jacobianSubmonoid m :=
        fun i j hij c => transvection_mem_jacobian i j hij c
      have hclear_col : ∀ (s : Finset (Fin m)), (∀ j ∈ s, j ≠ pk) →
          ∃ u ∈ jacobianSubmonoid m,
            (let h3 := h2 * u
             h3.val pk pk = 1 ∧
             (∀ j ∈ s, h3.val pk j = 0) ∧
             (∀ a b : Fin m, k + 1 ≤ a.val → a ≠ b → h3.val a b = 0) ∧
             (∀ a : Fin m, k + 1 ≤ a.val → h3.val a a = 1)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => exact fun _ => ⟨1, (jacobianSubmonoid m).one_mem, by
            simp [h2_pk]; exact ⟨h2_row, h2_diag⟩⟩
        | @insert j s hjs ihs =>
          intro hne
          have hjpk : pk ≠ j := (hne j (Finset.mem_insert_self j s)).symm
          obtain ⟨u, hu, hpk1, hsz, hr3, hd3⟩ :=
            ihs fun x hx => hne x (Finset.mem_insert_of_mem hx)
          let h3 := h2 * u
          let t := trGL pk j hjpk (-h3.val pk j)
          refine ⟨u * t, (jacobianSubmonoid m).mul_mem hu (htr_mem _ _ _ _), ?_⟩
          have hmul : ∀ a b : Fin m, (h3 * t).val a b =
              h3.val a b + if b = j then h3.val a pk * (-h3.val pk j) else 0 := by
            intro a b
            change (h3.val * (1 + Matrix.single pk j (-h3.val pk j))) a b = _
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
            congr 1
            by_cases hbj : b = j
            · subst hbj; rw [if_pos rfl]
              change ∑ x : Fin m, h3.val a x * Matrix.single pk b (-h3.val pk b) x b = _
              rw [Finset.sum_eq_single pk]
              · simp
              · intro x _ hx; simp [Matrix.single, hx.symm]
              · intro hf; exact absurd (Finset.mem_univ pk) hf
            · rw [if_neg hbj]
              change ∑ x : Fin m, h3.val a x * Matrix.single pk j (-h3.val pk j) x b = 0
              exact Finset.sum_eq_zero fun x _ => by simp [Matrix.single, Ne.symm hbj]
          have heq : h2 * (u * t) = h3 * t := (mul_assoc h2 u t).symm
          dsimp only; rw [heq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hmul, if_neg hjpk, add_zero]; exact hpk1
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · rw [hmul, if_pos rfl, hpk1]; ring
            · have hxj : x ≠ j := fun h => by subst h; exact hjs hxs
              rw [hmul, if_neg hxj, add_zero]; exact hsz x hxs
          · intro a b ha hab
            have hapk : a ≠ pk := fun h => by subst h; change k + 1 ≤ k at ha; omega
            rw [hmul, hr3 a b ha hab, hr3 a pk ha hapk]; simp
          · intro a ha
            have hapk : a ≠ pk := fun h => by subst h; change k + 1 ≤ k at ha; omega
            rw [hmul, hd3 a ha, hr3 a pk ha hapk]; simp
      classical
      obtain ⟨u, hu, h3pk, h3col, h3row, h3diag⟩ :=
        hclear_col (Finset.univ.erase pk) (fun j hj => (Finset.mem_erase.mp hj).1)
      let h3 : GLm m := h2 * u
      have h3_mem : h3 ∈ jacobianSubmonoid m := by
        refine ih h3 (fun a b ha hab => ?_) (fun a ha => ?_)
        · by_cases hak : a.val = k
          · have hapk : a = pk := Fin.ext hak
            subst hapk
            exact h3col b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
          · exact h3row a b (by omega) hab
        · by_cases hak : a.val = k
          · have hapk : a = pk := Fin.ext hak; subst hapk; exact h3pk
          · exact h3diag a (by omega)
      have hh : h = (permGL σ)⁻¹ * (d⁻¹ * (h3 * u⁻¹)) := by
        simp [h3, h2, h1, mul_assoc]
      rw [hh]
      exact (jacobianSubmonoid m).mul_mem (mem_jacobian_inv (permGL_mem_jacobian σ))
        ((jacobianSubmonoid m).mul_mem
          (mem_jacobian_inv (diagSingle_mem_jacobian pk _ (inv_ne_zero h1_pk)))
          ((jacobianSubmonoid m).mul_mem h3_mem (mem_jacobian_inv hu)))
    · exact ih h (fun a b ha => hoff a b (by have := a.isLt; omega))
        (fun a ha => hdiag a (by have := a.isLt; omega))

/-! ### Additive character `ψ₂ : ℚ_[2] → ℂ` and finite-level 2-adic Fourier transform -/

private def psi2At (k : ℕ) (x : Q2) (hx : ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ)) : ℂ :=
  let z : Z2 := ⟨(2 : Q2) ^ k * x, by
    rw [norm_mul, norm_two_pow]
    calc (2 : ℝ) ^ (-(k : ℤ)) * ‖x‖
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
  Complex.exp (2 * Real.pi * Complex.I *
    (((PadicInt.toZModPow k z).val : ℝ) / ((2 : ℝ) ^ k)))

private lemma psi2At_succ (k : ℕ) (x : Q2) (hx : ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ)) :
    psi2At (k + 1) x (hx.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) =
      psi2At k x hx := by
  let zk : Z2 := ⟨(2 : Q2) ^ k * x, by
    rw [norm_mul, norm_two_pow]
    calc (2 : ℝ) ^ (-(k : ℤ)) * ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
  let zk1 : Z2 := ⟨(2 : Q2) ^ (k + 1) * x, by
    rw [norm_mul, norm_two_pow]
    calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖x‖
        ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left
            (hx.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)))
            (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
  set c : ℕ := (PadicInt.toZModPow k zk).val
  have hmem : zk - (c : Z2) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast]; simp [c]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨w, hw⟩
  have hmem1 : zk1 - ((2 * c : ℕ) : Z2) ∈ RingHom.ker (PadicInt.toZModPow (k + 1)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    refine ⟨w, Subtype.ext ?_⟩
    have hwq := congrArg (Subtype.val : Z2 → Q2) hw
    change (2 : Q2) ^ (k + 1) * x - ((2 * c : ℕ) : Q2) = (2 : Q2) ^ (k + 1) * (w : Q2)
    change (2 : Q2) ^ k * x - (c : Q2) = (2 : Q2) ^ k * (w : Q2) at hwq
    push_cast [pow_succ]
    linear_combination 2 * hwq
  rw [RingHom.mem_ker, map_sub, map_natCast] at hmem1
  have heq : PadicInt.toZModPow (k + 1) zk1 = ((2 * c : ℕ) : ZMod (2 ^ (k + 1))) :=
    sub_eq_zero.mp hmem1
  have hval : (PadicInt.toZModPow (k + 1) zk1).val = 2 * c := by
    let _ : NeZero (2 ^ (k + 1)) := zmod_pow_pos _
    rw [heq]
    have hc : c < 2 ^ k := ZMod.val_lt _
    exact ZMod.val_natCast_of_lt (by rw [pow_succ]; omega)
  have hrat : (((PadicInt.toZModPow (k + 1) zk1).val : ℂ) / (2 : ℂ) ^ (k + 1)) =
      ((c : ℂ) / (2 : ℂ) ^ k) := by
    rw [hval, pow_succ]; push_cast
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  unfold psi2At
  exact congrArg (fun z : ℂ => Complex.exp (2 * ↑Real.pi * Complex.I * z)) hrat

private lemma psi2At_eq (k l : ℕ) (x : Q2)
    (hk : ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ)) (hl : ‖x‖ ≤ (2 : ℝ) ^ (l : ℤ)) :
    psi2At k x hk = psi2At l x hl := by
  have hle : ∀ (a b : ℕ), a ≤ b → ∀ (ha : ‖x‖ ≤ (2 : ℝ) ^ (a : ℤ))
      (hb : ‖x‖ ≤ (2 : ℝ) ^ (b : ℤ)), psi2At b x hb = psi2At a x ha := by
    intro a b hab
    induction hab with
    | refl => intro _ _; rfl
    | @step m hle_am ih =>
      intro ha hms
      have hm : ‖x‖ ≤ (2 : ℝ) ^ (m : ℤ) :=
        ha.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast hle_am))
      exact (psi2At_succ m x hm).trans (ih ha hm)
  have hmax : ‖x‖ ≤ (2 : ℝ) ^ ((max k l : ℕ) : ℤ) :=
    hk.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_left k l; omega))
  exact (hle k (max k l) (Nat.le_max_left k l) hk hmax).symm.trans
    (hle l (max k l) (Nat.le_max_right k l) hl hmax)

private def psi2 (x : Q2) : ℂ :=
  let h : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, le_of_lt (hk.trans_le (by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le))⟩
  psi2At h.choose x h.choose_spec

private lemma psi2_eq_at (k : ℕ) (x : Q2) (hx : ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ)) :
    psi2 x = psi2At k x hx := by
  unfold psi2; exact psi2At_eq _ k x _ hx

private lemma psi2_of_norm_le_one {x : Q2} (hx : ‖x‖ ≤ 1) : psi2 x = 1 := by
  rw [psi2_eq_at 0 x (by simpa using hx)]
  have h0 : ∀ a : ZMod (2 ^ 0), a.val = 0 := fun a => by
    have := ZMod.val_lt a; omega
  simp [psi2At, h0]

private lemma psi2_add (x y : Q2) : psi2 (x + y) = psi2 x * psi2 y := by
  obtain ⟨kx, hkx⟩ := exists_nat_gt ‖x‖
  obtain ⟨ky, hky⟩ := exists_nat_gt ‖y‖
  let k := max kx ky
  have hx : ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ) := le_of_lt (hkx.trans_le (by
    calc (kx : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_max_left kx ky
      _ ≤ (2 : ℝ) ^ (k : ℤ) := by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le))
  have hy : ‖y‖ ≤ (2 : ℝ) ^ (k : ℤ) := le_of_lt (hky.trans_le (by
    calc (ky : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_max_right kx ky
      _ ≤ (2 : ℝ) ^ (k : ℤ) := by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le))
  have hxy : ‖x + y‖ ≤ (2 : ℝ) ^ (k : ℤ) := (norm_add_le_max_q2 x y).trans (max_le hx hy)
  rw [psi2_eq_at k (x + y) hxy, psi2_eq_at k x hx, psi2_eq_at k y hy]
  simp only [psi2At, ← Complex.exp_add]
  let zx : Z2 := ⟨(2 : Q2) ^ k * x, by
    rw [norm_mul, norm_two_pow]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp)⟩
  let zy : Z2 := ⟨(2 : Q2) ^ k * y, by
    rw [norm_mul, norm_two_pow]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans
      (by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp)⟩
  have hmap : PadicInt.toZModPow k ⟨(2 : Q2) ^ k * (x + y), by
    rw [norm_mul, norm_two_pow]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans
      (by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp)⟩ =
      PadicInt.toZModPow k zx + PadicInt.toZModPow k zy := by
    rw [← map_add]; congr 1; apply Subtype.ext
    change (2 : Q2) ^ k * (x + y) = (2 : Q2) ^ k * x + (2 : Q2) ^ k * y; ring
  rw [hmap]
  set ax := PadicInt.toZModPow k zx
  set ay := PadicInt.toZModPow k zy
  let _ : NeZero (2 ^ k) := zmod_pow_pos _
  obtain ⟨q, hq⟩ : ∃ q : ℕ, ax.val + ay.val = (ax + ay).val + 2 ^ k * q := by
    rw [ZMod.val_add]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
  have hqr : (ax.val : ℝ) + (ay.val : ℝ) = ((ax + ay).val : ℝ) + (2 : ℝ) ^ k * (q : ℝ) := by
    exact_mod_cast hq
  have hsplit : 2 * ↑Real.pi * Complex.I * (↑ax.val / 2 ^ k) +
      2 * ↑Real.pi * Complex.I * (↑ay.val / 2 ^ k) =
      2 * ↑Real.pi * Complex.I * (↑(ax + ay).val / 2 ^ k) +
        ((q : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hcr : (ax.val : ℂ) + (ay.val : ℂ) = ((ax + ay).val : ℂ) + (2 : ℂ) ^ k * (q : ℂ) := by
      exact_mod_cast hq
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hdiv : ((ax.val : ℂ) / (2 : ℂ) ^ k) + ((ay.val : ℂ) / (2 : ℂ) ^ k) =
        (((ax + ay).val : ℂ) / (2 : ℂ) ^ k) + (q : ℂ) := by
      rw [← add_div, hcr, add_div, mul_div_cancel_left₀ _ h2ne]
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hdiv
  push_cast
  rw [hsplit, Complex.exp_add]
  have hper : Complex.exp (((q : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 := by
    simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (q : ℤ)
  rw [hper, mul_one]

private lemma psi2_half : psi2 ((2 : Q2)⁻¹) = -1 := by
  have h : ‖(2 : Q2)⁻¹‖ ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [norm_inv, norm_two_q2]; norm_num
  rw [psi2_eq_at 1 ((2 : Q2)⁻¹) h]
  simp only [psi2At]
  have hz : (⟨(2 : Q2) ^ 1 * (2 : Q2)⁻¹,
      by rw [pow_one, mul_inv_cancel₀ (by norm_num : (2 : Q2) ≠ 0), norm_one]⟩ :
      Z2) = (1 : Z2) := Subtype.ext (show (2 : Q2) ^ 1 * (2 : Q2)⁻¹ = 1 by
        rw [pow_one, mul_inv_cancel₀ (by norm_num)])
  rw [hz, map_one]
  have hv : (1 : ZMod (2 ^ 1)).val = 1 := rfl
  rw [hv]
  push_cast
  have hexp : (2 : ℂ) * ↑Real.pi * Complex.I * (1 / 2 ^ 1) = ↑Real.pi * Complex.I := by ring
  rw [hexp]; exact Complex.exp_pi_mul_I

private lemma psi2_zmod_orthog (n : ℕ) (d : ZMod (2 ^ n)) :
    (∑ c : ZMod (2 ^ n),
      psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((c.val : ℕ) : Q2) * ((d.val : ℕ) : Q2))) =
      if d = 0 then (2 : ℂ) ^ n else 0 := by
  let _ : NeZero (2 ^ n) := zmod_pow_pos n
  have hterm : ∀ c : ZMod (2 ^ n),
      psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((c.val : ℕ) : Q2) * ((d.val : ℕ) : Q2)) =
        psi2 ((2 : Q2) ^ (-(n : ℤ)) * (((c * d).val : ℕ) : Q2)) := by
    intro c
    obtain ⟨q, hq⟩ : ∃ q : ℕ, c.val * d.val = (c * d).val + 2 ^ n * q := by
      rw [ZMod.val_mul]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
    have hqc : ((c.val : ℕ) : Q2) * ((d.val : ℕ) : Q2) =
        (((c * d).val : ℕ) : Q2) + (2 : Q2) ^ n * (q : Q2) := by exact_mod_cast hq
    have hsplit : (2 : Q2) ^ (-(n : ℤ)) * ↑c.val * ↑d.val =
        (2 : Q2) ^ (-(n : ℤ)) * ↑(c * d).val + (q : Q2) := by
      rw [mul_assoc, hqc, mul_add, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
      simp
    rw [hsplit, psi2_add, psi2_of_norm_le_one (norm_natCast_le_one q), mul_one]
  by_cases hd : d = 0
  · subst hd
    have h0 : (0 : ZMod (2 ^ n)).val = 0 := ZMod.val_zero
    simp [h0, psi2_of_norm_le_one]
  · rw [if_neg hd]
    have hdpos : 0 < d.val := Nat.pos_of_ne_zero fun h0 =>
      hd (ZMod.val_injective _ (by simpa using h0))
    have hdlt : d.val < 2 ^ n := ZMod.val_lt d
    have hpow2 : ∃ (v q : ℕ), v < n ∧ q % 2 = 1 ∧ d.val = 2 ^ v * q := by
      have hgen : ∀ m : ℕ, 0 < m → ∃ v q : ℕ, q % 2 = 1 ∧ m = 2 ^ v * q := fun m => by
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          by_cases hev : m % 2 = 0
          · obtain ⟨v, q, hq, hmq⟩ := ih (m / 2) (Nat.div_lt_self hm (by norm_num)) (by omega)
            exact ⟨v + 1, q, hq, by rw [pow_succ']; nlinarith [show m = 2 * (m / 2) by omega]⟩
          · exact ⟨0, m, by omega, by simp⟩
      obtain ⟨v, q, hq, hdq⟩ := hgen d.val hdpos
      refine ⟨v, q, ?_, hq, hdq⟩
      by_contra hge
      have hq1 : 1 ≤ q := by omega
      have : 2 ^ n ≤ d.val := by
        rw [hdq]
        calc 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 2 ^ v * q := Nat.le_mul_of_pos_right _ hq1
      omega
    rcases hpow2 with ⟨v, q, hvn, hqodd, hdq⟩
    let sh : ZMod (2 ^ n) := ((2 ^ (n - 1 - v) : ℕ) : ZMod (2 ^ n))
    have hsh_mul : psi2 ((2 : Q2) ^ (-(n : ℤ)) * (((sh * d).val : ℕ) : Q2)) = -1 := by
      rw [← hterm sh]
      have hsh_val : sh.val = 2 ^ (n - 1 - v) :=
        ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [hsh_val, hdq]
      have hprod : (2 : Q2) ^ (-(n : ℤ)) * ((2 ^ (n - 1 - v) : ℕ) : Q2) *
          ((2 ^ v * q : ℕ) : Q2) = (2 : Q2)⁻¹ + ((q / 2 : ℕ) : Q2) := by
        have hq2 : (q : Q2) = 1 + 2 * ((q / 2 : ℕ) : Q2) := by
          have : q = 1 + 2 * (q / 2) := by omega
          conv_lhs => rw [this]
          push_cast; ring
        have hpow : (2 : Q2) ^ (-(n : ℤ)) * (2 : Q2) ^ (n - 1 - v) * (2 : Q2) ^ v =
            (2 : Q2)⁻¹ := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0), ← zpow_neg_one]
          congr 1; omega
        calc (2 : Q2) ^ (-(n : ℤ)) * ((2 ^ (n - 1 - v) : ℕ) : Q2) * ((2 ^ v * q : ℕ) : Q2)
            = ((2 : Q2) ^ (-(n : ℤ)) * (2 : Q2) ^ (n - 1 - v) * (2 : Q2) ^ v) * (q : Q2) := by
              push_cast; ring
          _ = (2 : Q2)⁻¹ * (1 + 2 * ((q / 2 : ℕ) : Q2)) := by rw [hpow, hq2]
          _ = (2 : Q2)⁻¹ + ((q / 2 : ℕ) : Q2) := by
              rw [mul_add, mul_one, ← mul_assoc,
                inv_mul_cancel₀ (by norm_num : (2 : Q2) ≠ 0), one_mul]
      rw [hprod, psi2_add, psi2_half, psi2_of_norm_le_one (norm_natCast_le_one _), mul_one]
    set S : ℂ := ∑ c : ZMod (2 ^ n),
      psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((c.val : ℕ) : Q2) * ((d.val : ℕ) : Q2))
    have hS : S = -S := by
      have h1 : S = ∑ c : ZMod (2 ^ n),
          psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((((c + sh) * d).val : ℕ) : Q2)) := by
        calc S = ∑ c : ZMod (2 ^ n),
              psi2 ((2 : Q2) ^ (-(n : ℤ)) * (((c * d).val : ℕ) : Q2)) := by
              simp_rw [← hterm]; rfl
          _ = _ := (Equiv.sum_comp (Equiv.addRight sh)
              (fun c => psi2 ((2 : Q2) ^ (-(n : ℤ)) * (((c * d).val : ℕ) : Q2)))).symm
      have hadd : ∀ c : ZMod (2 ^ n),
          psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((((c + sh) * d).val : ℕ) : Q2)) =
            -psi2 ((2 : Q2) ^ (-(n : ℤ)) * ((c.val : ℕ) : Q2) * ((d.val : ℕ) : Q2)) := by
        intro c
        rw [add_mul]
        obtain ⟨t, ht⟩ : ∃ t : ℕ,
            (c * d).val + (sh * d).val = (c * d + sh * d).val + 2 ^ n * t := by
          rw [ZMod.val_add]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
        have htc : (((c * d).val : ℕ) : Q2) + ↑(sh * d).val =
            ↑(c * d + sh * d).val + (2 : Q2) ^ n * (t : Q2) := by exact_mod_cast ht
        have heq : (2 : Q2) ^ (-(n : ℤ)) * ↑(c * d).val +
            (2 : Q2) ^ (-(n : ℤ)) * ↑(sh * d).val =
            (2 : Q2) ^ (-(n : ℤ)) * ↑(c * d + sh * d).val + (t : Q2) := by
          rw [← mul_add, htc, mul_add, ← mul_assoc, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
        have hmul := psi2_add ((2 : Q2) ^ (-(n : ℤ)) * ↑(c * d).val)
          ((2 : Q2) ^ (-(n : ℤ)) * ↑(sh * d).val)
        rw [heq, psi2_add, psi2_of_norm_le_one (norm_natCast_le_one t), mul_one,
          hsh_mul, ← hterm c] at hmul
        simpa using hmul
      conv_lhs => rw [h1]
      simp_rw [hadd]; rw [Finset.sum_neg_distrib]
    have h2S : (2 : ℂ) * S = 0 := by linear_combination hS
    exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

private def vecPair {m : ℕ} (x y : Vec m) : Q2 :=
  ∑ i : Fin m, x i * y i

private lemma isLevel_mul_psi2 {m : ℕ} {r : ℕ} {f : Vec m → ℂ} (hf : IsLevel r f)
    {ξ : Vec m} (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ (r : ℤ)) :
    IsLevel r (fun x => f x * psi2 (vecPair x ξ)) := by
  refine ⟨fun x hx => by simp [hf.1 x hx], fun u v huv => ?_⟩
  by_cases hv : (2 : ℝ) ^ (r : ℤ) < ‖v‖
  · have hu : (2 : ℝ) ^ (r : ℤ) < ‖u‖ := by
      by_contra hle
      have hveq : v = u - (u - v) := by abel
      have : ‖v‖ ≤ (2 : ℝ) ^ (r : ℤ) := by
        rw [hveq]; exact (vec_norm_sub_le_max _ _).trans (max_le (le_of_not_gt hle)
          (huv.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))))
      linarith
    simp [hf.1 u hu, hf.1 v hv]
  · dsimp only
    rw [hf.2 u v huv]
    have hpair : vecPair u ξ = vecPair v ξ + vecPair (u - v) ξ := by
      simp only [vecPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    have hle1 : ‖vecPair (u - v) ξ‖ ≤ 1 := by
      refine norm_finset_sum_le _ _ (by norm_num) fun i _ => ?_
      rw [norm_mul]
      calc ‖(u - v) i‖ * ‖ξ i‖
          ≤ (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (r : ℤ) :=
            mul_le_mul ((norm_le_pi_norm _ i).trans huv) ((norm_le_pi_norm _ i).trans hξ)
              (norm_nonneg _) (by positivity)
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    rw [hpair, psi2_add, psi2_of_norm_le_one hle1, mul_one]

private lemma isSchwartz_mul_psi2 {m : ℕ} {f : Vec m → ℂ} (hf : IsSchwartz f) (ξ : Vec m) :
    IsSchwartz (fun x => f x * psi2 (vecPair x ξ)) := by
  rcases hf with ⟨r, hr⟩
  obtain ⟨sξ, hsξ⟩ := exists_norm_le_two_pow ξ
  let s := max r sξ
  exact ⟨s, isLevel_mul_psi2 (isLevel_mono (Nat.le_max_left r sξ) hr)
    (hsξ.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_right r sξ; omega)))⟩

private def fourier {m : ℕ} (f : Vec m → ℂ) (ξ : Vec m) : ℂ :=
  discInt (fun x => f x * psi2 (vecPair x ξ))

private lemma isLevel_fourier {m : ℕ} {r : ℕ} {f : Vec m → ℂ} (hf : IsLevel r f) :
    IsLevel r (fourier f) := by
  refine ⟨fun ξ hξ => ?_, fun ξ η hξη => ?_⟩
  · have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (r : ℤ) := by positivity
    obtain ⟨i, hi⟩ := vec_norm_exists_eq (fun h0 : ξ = 0 => by rw [h0, norm_zero] at hξ; linarith)
    have hξi : (2 : ℝ) ^ (r : ℤ) < ‖ξ i‖ := by rwa [hi]
    have hne : ξ i ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξi; linarith
    rw [norm_eq_zpow_q2 hne] at hξi
    have hv : -(ξ i).valuation ≥ (r : ℤ) + 1 := by
      by_contra hlt
      have : (2 : ℝ) ^ (-(ξ i).valuation) ≤ (2 : ℝ) ^ (r : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    obtain ⟨u, hu, hξeq⟩ : ∃ u : Q2, ‖u‖ = 1 ∧ ξ i = (2 : Q2) ^ (ξ i).valuation * u := by
      refine ⟨(2 : Q2) ^ (-(ξ i).valuation) * ξ i, ?_, ?_⟩
      · rw [norm_mul, norm_two_zpow, neg_neg, norm_eq_zpow_q2 hne,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      · rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
    let y : Vec m := Pi.single i ((2 : Q2) ^ (-(ξ i).valuation - 1) * u⁻¹)
    have hynorm : ‖y‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      by_cases hji : j = i
      · subst hji; simp only [y, Pi.single_eq_same, norm_mul, norm_two_zpow,
          norm_inv, hu, inv_one, mul_one]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      · simp [y, hji]
    have hyξ : psi2 (vecPair y ξ) = -1 := by
      have hp : vecPair y ξ = (2 : Q2)⁻¹ := by
        simp only [vecPair, y, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        set vi : ℤ := (ξ i).valuation
        rw [hξeq]
        calc (2 : Q2) ^ (-vi - 1) * u⁻¹ * ((2 : Q2) ^ vi * u)
            = ((2 : Q2) ^ (-(ξ i).valuation - 1) * (2 : Q2) ^ (ξ i).valuation) *
              (u⁻¹ * u) := by ring
          _ = (2 : Q2) ^ (-1 : ℤ) := by
              rw [inv_mul_cancel₀ hu0, mul_one, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
              congr 1; ring
          _ = (2 : Q2)⁻¹ := zpow_neg_one 2
      rw [hp, psi2_half]
    have htr := discInt_translate (isSchwartz_mul_psi2 ⟨r, hf⟩ ξ) y
    have hfunc : (fun x => f (x + y) * psi2 (vecPair (x + y) ξ)) =
        (fun x => (-1 : ℂ) * (f x * psi2 (vecPair x ξ))) := by
      funext x
      have hfx : f (x + y) = f x := hf.2 (x + y) x (by simpa using hynorm)
      have hp : vecPair (x + y) ξ = vecPair x ξ + vecPair y ξ := by
        simp [vecPair, add_mul, Finset.sum_add_distrib]
      rw [hfx, hp, psi2_add, hyξ]; ring
    rw [hfunc, discInt_smul (-1) (isSchwartz_mul_psi2 ⟨r, hf⟩ ξ)] at htr
    change (-1 : ℂ) * fourier f ξ = fourier f ξ at htr
    have h2 : (2 : ℂ) * fourier f ξ = 0 := by linear_combination -htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have heq : (fun x => f x * psi2 (vecPair x ξ)) = (fun x => f x * psi2 (vecPair x η)) := by
      funext x
      by_cases hx : (2 : ℝ) ^ (r : ℤ) < ‖x‖
      · simp [hf.1 x hx]
      · have hp : vecPair x ξ = vecPair x η + vecPair x (ξ - η) := by
          simp only [vecPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
        have hle1 : ‖vecPair x (ξ - η)‖ ≤ 1 := by
          refine norm_finset_sum_le _ _ (by norm_num) fun i _ => ?_
          rw [norm_mul]
          calc ‖x i‖ * ‖(ξ - η) i‖
              ≤ (2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ (-(r : ℤ)) :=
                mul_le_mul ((norm_le_pi_norm _ i).trans (le_of_not_gt hx))
                  ((norm_le_pi_norm _ i).trans hξη) (norm_nonneg _) (by positivity)
            _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        rw [hp, psi2_add, psi2_of_norm_le_one hle1, mul_one]
    simp only [fourier, heq]

private lemma fourier_inversion {m : ℕ} {f : Vec m → ℂ} (hf : IsSchwartz f) (x : Vec m) :
    fourier (fourier f) x = f (-x) := by
  rcases hf with ⟨r, hr⟩
  obtain ⟨sx, hsx⟩ := exists_norm_le_two_pow x
  let s := max r sx
  have hs := isLevel_mono (Nat.le_max_left r sx) hr
  have hx : ‖x‖ ≤ (2 : ℝ) ^ (s : ℤ) := hsx.trans
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_right r sx; omega))
  have hfs := isLevel_fourier hs
  rw [fourier, discInt_eq_levelSum (isLevel_mul_psi2 hfs hx)]
  obtain ⟨c, hc⟩ := exists_cosetRep_approx s (by simpa using hx : ‖-x‖ ≤ (2 : ℝ) ^ (s : ℤ))
  have hrepl : ∀ b : Fin m → ZMod (2 ^ (2 * s)),
      psi2 (vecPair (cosetRep s b) x) = psi2 (vecPair (cosetRep s b) (-cosetRep s c)) := by
    intro b
    have hp : vecPair (cosetRep s b) x =
        vecPair (cosetRep s b) (-cosetRep s c) + vecPair (cosetRep s b) (x + cosetRep s c) := by
      simp only [vecPair, Pi.add_apply, Pi.neg_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hle1 : ‖vecPair (cosetRep s b) (x + cosetRep s c)‖ ≤ 1 := by
      refine norm_finset_sum_le _ _ (by norm_num) fun i _ => ?_
      rw [norm_mul]
      have hb : ‖cosetRep s b i‖ ≤ (2 : ℝ) ^ (s : ℤ) := by
        simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
        exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
      have hxc : ‖(x + cosetRep s c) i‖ ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
        have : (x + cosetRep s c) i = -((-x - cosetRep s c) i) := by simp; ring
        rw [this, norm_neg]; exact (norm_le_pi_norm _ i).trans hc
      calc ‖cosetRep s b i‖ * ‖(x + cosetRep s c) i‖
          ≤ (2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (-(s : ℤ)) :=
            mul_le_mul hb hxc (norm_nonneg _) (by positivity)
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    rw [hp, psi2_add, psi2_of_norm_le_one hle1, mul_one]
  have hfexp : ∀ b : Fin m → ZMod (2 ^ (2 * s)),
      fourier f (cosetRep s b) =
        (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) *
          ∑ a : Fin m → ZMod (2 ^ (2 * s)),
            f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b)) := by
    intro b
    have hb : ‖cosetRep s b‖ ≤ (2 : ℝ) ^ (s : ℤ) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
        exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
    rw [fourier, discInt_eq_levelSum (isLevel_mul_psi2 hs hb), levelSum]
  rw [levelSum]
  have hsum_eq : (∑ a : Fin m → ZMod (2 ^ (2 * s)),
      fourier f (cosetRep s a) * psi2 (vecPair (cosetRep s a) x)) =
      ∑ b : Fin m → ZMod (2 ^ (2 * s)),
        ((2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) * ∑ a : Fin m → ZMod (2 ^ (2 * s)),
          f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b))) *
          psi2 (vecPair (cosetRep s b) (-cosetRep s c)) :=
    Finset.sum_congr rfl fun b _ => by rw [hrepl b, hfexp b]
  rw [hsum_eq]
  have hswap : (∑ b : Fin m → ZMod (2 ^ (2 * s)),
      ((2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) * ∑ a : Fin m → ZMod (2 ^ (2 * s)),
        f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b))) *
        psi2 (vecPair (cosetRep s b) (-cosetRep s c))) =
      ∑ a : Fin m → ZMod (2 ^ (2 * s)), ∑ b : Fin m → ZMod (2 ^ (2 * s)),
        (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) *
          (f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b)) *
            psi2 (vecPair (cosetRep s b) (-cosetRep s c))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hswap]
  have hinner : ∀ a : Fin m → ZMod (2 ^ (2 * s)),
      (∑ b : Fin m → ZMod (2 ^ (2 * s)),
        (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) *
          (f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b)) *
            psi2 (vecPair (cosetRep s b) (-cosetRep s c)))) =
        if a = c then (2 : ℂ) ^ ((m : ℤ) * (s : ℤ)) * f (cosetRep s c) else 0 := by
    intro a
    have hprod_psi : ∀ b : Fin m → ZMod (2 ^ (2 * s)),
        psi2 (vecPair (cosetRep s a) (cosetRep s b)) *
          psi2 (vecPair (cosetRep s b) (-cosetRep s c)) =
          ∏ i : Fin m, psi2 ((2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * (((b i).val : ℕ) : Q2) *
            (((a i - c i).val : ℕ) : Q2)) := by
      intro b
      rw [← psi2_add]
      have hsum_psi : ∀ (t : Finset (Fin m)) (g : Fin m → Q2),
          psi2 (∑ i ∈ t, g i) = ∏ i ∈ t, psi2 (g i) := by
        intro t g
        classical
        induction t using Finset.induction_on with
        | empty => simpa using psi2_of_norm_le_one (by simp : ‖(0 : Q2)‖ ≤ 1)
        | @insert i t hi ih => rw [Finset.sum_insert hi, psi2_add, ih, Finset.prod_insert hi]
      have hvp : vecPair (cosetRep s a) (cosetRep s b) +
          vecPair (cosetRep s b) (-cosetRep s c) =
          ∑ i : Fin m, (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * (((b i).val : ℕ) : Q2) *
            ((((a i).val : ℕ) : Q2) - (((c i).val : ℕ) : Q2)) := by
        simp only [vecPair, cosetRep, Pi.neg_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpow : (2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (-(s : ℤ)) =
            (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
        calc (2 : Q2) ^ (-(s : ℤ)) * ↑(a i).val * ((2 : Q2) ^ (-(s : ℤ)) * ↑(b i).val) +
              (2 : Q2) ^ (-(s : ℤ)) * ↑(b i).val * -((2 : Q2) ^ (-(s : ℤ)) * ↑(c i).val)
            = ((2 : Q2) ^ (-(s : ℤ)) * (2 : Q2) ^ (-(s : ℤ))) * ↑(b i).val *
              (↑(a i).val - ↑(c i).val) := by ring
          _ = _ := by rw [hpow]
      rw [hvp, hsum_psi]
      refine Finset.prod_congr rfl fun i _ => ?_
      let _ : NeZero (2 ^ (2 * s)) := zmod_pow_pos _
      obtain ⟨q, hq⟩ : ∃ q : ℕ,
          (a i - c i).val + (c i).val = (a i).val + 2 ^ (2 * s) * q := by
        have := ZMod.val_add (a i - c i) (c i)
        rw [sub_add_cancel] at this
        rw [this]; exact ⟨_, (Nat.mod_add_div _ _).symm⟩
      have hqc : (((a i).val : ℕ) : Q2) - (((c i).val : ℕ) : Q2) =
          (((a i - c i).val : ℕ) : Q2) - (2 : Q2) ^ (2 * s) * (q : Q2) := by
        have : (((a i - c i).val : ℕ) : Q2) + ↑(c i).val =
            ↑(a i).val + (2 : Q2) ^ (2 * s) * (q : Q2) := by exact_mod_cast hq
        linear_combination -this
      have hterm : (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * ↑(b i).val *
          (↑(a i).val - ↑(c i).val) =
          (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * ↑(b i).val * ↑(a i - c i).val +
            (-(((b i).val * q : ℕ) : Q2)) := by
        have hp : (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * (2 : Q2) ^ (2 * s) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
        rw [hqc]
        calc (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * ↑(b i).val *
              (↑(a i - c i).val - (2 : Q2) ^ (2 * s) * ↑q)
            = (2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * ↑(b i).val * ↑(a i - c i).val -
              ((2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * (2 : Q2) ^ (2 * s)) * (↑(b i).val * ↑q) := by ring
          _ = _ := by rw [hp]; push_cast; ring
      have hqn : ‖-(((b i).val * q : ℕ) : Q2)‖ ≤ 1 := by
        rw [norm_neg]; exact norm_natCast_le_one _
      rw [hterm, psi2_add, psi2_of_norm_le_one hqn, mul_one]
    have hfactor : (∑ b : Fin m → ZMod (2 ^ (2 * s)),
        (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) *
          (f (cosetRep s a) * psi2 (vecPair (cosetRep s a) (cosetRep s b)) *
            psi2 (vecPair (cosetRep s b) (-cosetRep s c)))) =
        (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) * f (cosetRep s a) *
          ∏ i : Fin m, ∑ bi : ZMod (2 ^ (2 * s)),
            psi2 ((2 : Q2) ^ (-((2 * s : ℕ) : ℤ)) * ((bi.val : ℕ) : Q2) *
              (((a i - c i).val : ℕ) : Q2)) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hprod_psi b]; ring
    rw [hfactor]
    simp_rw [psi2_zmod_orthog (2 * s), sub_eq_zero]
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow : (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) * ((2 : ℂ) ^ (2 * s)) ^ m =
          (2 : ℂ) ^ ((m : ℤ) * (s : ℤ)) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        congr 1; push_cast; ring
      calc (2 : ℂ) ^ (-((m : ℤ) * ↑s)) * f (cosetRep s a) * ((2 : ℂ) ^ (2 * s)) ^ m
          = ((2 : ℂ) ^ (-((m : ℤ) * ↑s)) * ((2 : ℂ) ^ (2 * s)) ^ m) * f (cosetRep s a) := by ring
        _ = _ := by rw [hpow]
    · rw [if_neg hac]
      have hex : ∃ i : Fin m, a i ≠ c i := by
        by_contra hall; apply hac; funext i; by_contra hi; exact hall ⟨i, hi⟩
      rcases hex with ⟨i, hi⟩
      have hp0 : (∏ j : Fin m, if a j = c j then (2 : ℂ) ^ (2 * s) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      rw [hp0, mul_zero]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← mul_assoc]
  have hcancel : (2 : ℂ) ^ (-((m : ℤ) * (s : ℤ))) * (2 : ℂ) ^ ((m : ℤ) * (s : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]; simp
  rw [hcancel, one_mul]
  exact (hs.2 (-x) (cosetRep s c) hc).symm

private lemma fourier_translate {m : ℕ} {f : Vec m → ℂ} (hf : IsSchwartz f) (y ξ : Vec m) :
    fourier (fun x => f (x + y)) ξ = psi2 (-vecPair y ξ) * fourier f ξ := by
  have heq : (fun x => f (x + y) * psi2 (vecPair x ξ)) =
      (fun x => psi2 (-vecPair y ξ) * (f (x + y) * psi2 (vecPair (x + y) ξ))) := by
    funext x
    have : vecPair x ξ = -vecPair y ξ + vecPair (x + y) ξ := by
      simp only [vecPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [this, psi2_add]; ring
  simp only [fourier]
  rw [heq]
  have htr : IsSchwartz (fun x => f (x + y) * psi2 (vecPair (x + y) ξ)) := by
    rcases isSchwartz_mul_psi2 hf ξ with ⟨r, hr⟩
    obtain ⟨sy, hsy⟩ := exists_norm_le_two_pow y
    exact ⟨max r sy, isLevel_translate (Nat.le_max_left r sy) hr
      (hsy.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by have := Nat.le_max_right r sy; omega)))⟩
  rw [discInt_smul _ htr, discInt_translate (isSchwartz_mul_psi2 hf ξ) y]

private lemma fourier_comp_gl {m : ℕ} (B : GLm m) {f : Vec m → ℂ} (hf : IsSchwartz f)
    (ξ : Vec m) :
    fourier (fun x => f (Matrix.vecMul x B.val)) ξ =
      ((‖B.val.det‖ : ℝ) : ℂ)⁻¹ * fourier f (Matrix.vecMul ξ B.inv.transpose) := by
  have hpair : ∀ x : Vec m,
      vecPair x ξ = vecPair (Matrix.vecMul x B.val) (Matrix.vecMul ξ B.inv.transpose) := by
    intro x
    have hx : x = Matrix.vecMul (Matrix.vecMul x B.val) B.inv := by simp [Matrix.vecMul_vecMul]
    conv_lhs => rw [hx]
    simp only [vecPair, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    calc ∑ b : Fin m, (∑ a : Fin m, (∑ l : Fin m, x l * B.val l a) * B.inv a b) * ξ b
        = ∑ b : Fin m, ∑ a : Fin m, (∑ l : Fin m, x l * B.val l a) * (ξ b * B.inv a b) := by
          refine Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin m, (∑ l : Fin m, x l * B.val l a) * ∑ b : Fin m, ξ b * B.inv a b := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have heq : (fun x => f (Matrix.vecMul x B.val) * psi2 (vecPair x ξ)) =
      (fun x => (fun w => f w * psi2 (vecPair w (Matrix.vecMul ξ B.inv.transpose)))
        (Matrix.vecMul x B.val)) := by
    funext x; rw [hpair x]
  simp only [fourier]
  rw [heq, discInt_comp_gl B (isSchwartz_mul_psi2 hf _)]

private lemma fourier_zero {m : ℕ} (f : Vec m → ℂ) :
    fourier f 0 = discInt f := by
  have heq : (fun x => f x * psi2 (vecPair x 0)) = f := by
    funext x
    have : vecPair x 0 = 0 := by simp [vecPair]
    rw [this, psi2_of_norm_le_one (by simp), mul_one]
  simp only [fourier, heq]

/-! ### Section 3: Degenerate principal series `(RepV, repPi)` of `GL_4(ℚ_[2])` -/

private def e0Four : Vec 4 := Pi.single 0 1

private def IsHomogVec (φ : Vec 4 → ℂ) : Prop :=
  φ 0 = 0 ∧
    (∀ t : Q2, t ≠ 0 → ∀ v : Vec 4,
      φ (t • v) = ((‖t‖ : ℝ) : ℂ) ^ (-8 : ℤ) * φ v) ∧
    (∀ v : Vec 4, v ≠ 0 →
      ∃ r : ℕ, ∀ u : Vec 4, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → φ u = φ v)

private def repSub : Submodule ℂ (Vec 4 → ℂ) where
  carrier := {φ : Vec 4 → ℂ | IsHomogVec φ}
  zero_mem' := ⟨rfl, fun _ _ _ => by simp, fun _ _ => ⟨0, fun _ _ => rfl⟩⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    refine ⟨by simp [h₁.1, h₂.1], fun t ht v => ?_, fun v hv => ?_⟩
    · simp only [Pi.add_apply, h₁.2.1 t ht v, h₂.2.1 t ht v, mul_add]
    · obtain ⟨r₁, hr₁⟩ := h₁.2.2 v hv
      obtain ⟨r₂, hr₂⟩ := h₂.2.2 v hv
      refine ⟨max r₁ r₂, fun u hu => ?_⟩
      have hu₁ : ‖u - v‖ ≤ (2 : ℝ) ^ (-(r₁ : ℤ)) := hu.trans
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_left r₁ r₂; omega))
      have hu₂ : ‖u - v‖ ≤ (2 : ℝ) ^ (-(r₂ : ℤ)) := hu.trans
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_right r₁ r₂; omega))
      simp only [Pi.add_apply, hr₁ u hu₁, hr₂ u hu₂]
  smul_mem' c {φ} hφ := by
    refine ⟨by simp [hφ.1], fun t ht v => ?_, fun v hv => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hφ.2.1 t ht v]; ring
    · obtain ⟨r, hr⟩ := hφ.2.2 v hv
      exact ⟨r, fun u hu => by simp only [Pi.smul_apply, smul_eq_mul, hr u hu]⟩

private abbrev RepV : Type := ↥repSub

private lemma repV_zero (φ : RepV) : φ.1 0 = 0 := φ.2.1

private lemma repV_smul (φ : RepV) {t : Q2} (ht : t ≠ 0) (v : Vec 4) :
    φ.1 (t • v) = ((‖t‖ : ℝ) : ℂ) ^ (-8 : ℤ) * φ.1 v := φ.2.2.1 t ht v

private lemma repV_loc (φ : RepV) {v : Vec 4} (hv : v ≠ 0) :
    ∃ r : ℕ, ∀ u : Vec 4, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → φ.1 u = φ.1 v := φ.2.2.2 v hv

private lemma repAction_mem (g : GLm 4) (φ : RepV) :
    IsHomogVec (fun v : Vec 4 => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
      φ.1 (Matrix.vecMul v g.val)) := by
  refine ⟨by simp [φ.2.1], fun t ht v => ?_, fun v hv => ?_⟩
  · have hsm : Matrix.vecMul (t • v) g.val = t • Matrix.vecMul v g.val :=
      Matrix.smul_vecMul t v g.val
    dsimp only; rw [hsm, repV_smul φ ht]; ring
  · have hgv : Matrix.vecMul v g.val ≠ 0 := fun h0 => hv (by
      have := congrArg (fun w => Matrix.vecMul w g.inv) h0
      simpa [Matrix.vecMul_vecMul] using this)
    obtain ⟨r, hr⟩ := φ.2.2.2 _ hgv
    obtain ⟨C, hC⟩ := exists_nat_gt (∑ i : Fin 4, ∑ j : Fin 4, ‖g.val i j‖)
    have hCA : ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ (C : ℤ) := fun i j => by
      have h1 : ‖g.val i j‖ ≤ ∑ b : Fin 4, ‖g.val i b‖ :=
        Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : Fin 4, ‖g.val i b‖) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.val a b‖ :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _)
          (Finset.mem_univ i)
      calc ‖g.val i j‖ ≤ (C : ℝ) := le_of_lt ((h1.trans h2).trans_lt hC)
        _ ≤ (2 : ℝ) ^ (C : ℤ) := by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    refine ⟨r + C, fun u hu => ?_⟩
    dsimp only; congr 1; apply hr
    rw [← Matrix.sub_vecMul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    simp only [Matrix.vecMul, dotProduct]
    refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
    rw [norm_mul]
    calc ‖(u - v) i‖ * ‖g.val i j‖
        ≤ (2 : ℝ) ^ (-((r + C : ℕ) : ℤ)) * (2 : ℝ) ^ (C : ℤ) :=
          mul_le_mul ((norm_le_pi_norm _ i).trans hu) (hCA i j) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring

private def repPi : GLm 4 →* (RepV →ₗ[ℂ] RepV) where
  toFun g :=
    { toFun := fun φ => ⟨fun v : Vec 4 =>
        ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v g.val), repAction_mem g φ⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (funext fun v => mul_add _ (φ₁.1 _) (φ₂.1 _))
      map_smul' := fun c φ => Subtype.ext (funext fun v => by
        change _ * (c * φ.1 _) = c * (_ * φ.1 _); ring) }
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change ((‖(1 : GLm 4).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v 1) = φ.1 v
    simp [Matrix.vecMul_one])
  map_mul' g₁ g₂ := LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change ((‖(g₁ * g₂).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v (g₁ * g₂).val) =
      ((‖g₁.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
        (((‖g₂.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul (Matrix.vecMul v g₁.val) g₂.val))
    rw [Units.val_mul, Matrix.det_mul, norm_mul, Matrix.vecMul_vecMul]
    push_cast; ring)

private lemma vec_norm_eq_of_sub_lt {m : ℕ} {u v : Vec m} (h : ‖u - v‖ < ‖v‖) :
    ‖u‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · have hu : u = v + (u - v) := by abel
    rw [hu]; exact (vec_norm_add_le_max _ _).trans (max_le le_rfl (le_of_lt h))
  · have hv : v = u - (u - v) := by abel
    have hle : ‖v‖ ≤ max ‖u‖ ‖u - v‖ := by simpa [← hv] using vec_norm_sub_le_max u (u - v)
    exact (le_max_iff.mp hle).resolve_right (not_le_of_gt h)

private lemma repPi_apply (g : GLm 4) (φ : RepV) (v : Vec 4) :
    (repPi g φ).1 v = ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v g.val) := rfl

private def sphVec : RepV :=
  ⟨fun v : Vec 4 => @ite ℂ (v = 0) (Classical.propDecidable _) 0 (((‖v‖ : ℝ) : ℂ) ^ (-8 : ℤ)), by
    refine ⟨by simp, fun t ht v => ?_, fun v hv => ?_⟩
    · by_cases hv : v = 0
      · simp [hv]
      · have htv : t • v ≠ 0 := smul_ne_zero ht hv
        simp only [if_neg hv, if_neg htv, norm_smul, Complex.ofReal_mul]
        rw [mul_zpow]
    · obtain ⟨k, hk, _⟩ := exists_two_zpow_sphere hv
      refine ⟨k.natAbs + 1, fun u hu => ?_⟩
      have hlt : ‖u - v‖ < ‖v‖ := by
        rw [hk]
        refine hu.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
        have := le_abs_self k
        rw [← Int.natCast_natAbs] at this
        omega
      have hun : ‖u‖ = ‖v‖ := vec_norm_eq_of_sub_lt hlt
      have hu0 : u ≠ 0 := fun h0 => hv (norm_eq_zero.mp (by simpa [h0] using hun.symm))
      simp [if_neg hu0, if_neg hv, hun]⟩

private lemma sphVec_e0 : sphVec.1 e0Four = 1 := by
  have he0 : e0Four ≠ 0 := fun h => by
    have := congrFun h 0; simp [e0Four] at this
  have hnorm : ‖e0Four‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_
    · by_cases hi : i = 0 <;> simp [e0Four, hi]
    · simpa [e0Four] using norm_le_pi_norm e0Four 0
  simp [sphVec, if_neg he0, hnorm]

private lemma repPi_sphVec_fixed {k : GLm 4} (hk : k ∈ maxGrp 4) :
    repPi k sphVec = sphVec := by
  apply Subtype.ext; funext v
  change ((‖k.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * sphVec.1 (Matrix.vecMul v k.val) = sphVec.1 v
  rw [hk.2]; simp only [Complex.ofReal_one, one_pow, one_mul, sphVec]
  have hnorm := vecMul_norm_eq_of_maxGrp hk v
  by_cases hv : v = 0
  · simp [hv]
  · have hkv : Matrix.vecMul v k.val ≠ 0 := fun h0 =>
      hv (norm_eq_zero.mp (by simpa [h0] using hnorm.symm))
    simp [if_neg hv, if_neg hkv, hnorm]

private lemma repV_sphere_uniform (φ : RepV) :
    ∃ r : ℕ, 1 ≤ r ∧
      (∀ u v : Vec 4, ‖v‖ = 1 → ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → φ.1 u = φ.1 v) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec 4, ‖v‖ = 1 → ‖φ.1 v‖ ≤ C := by
  let S : Set (Vec 4) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hloc : ∀ v : S, ∃ r : ℕ, ∀ u : Vec 4, ‖u - v.1‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) →
      φ.1 u = φ.1 v.1 := fun v =>
    φ.2.2.2 v.1 (fun h0 => by have := v.2; simp [S, h0] at this)
  choose rfn hrfn using hloc
  have hopen : ∀ v : S, IsOpen {u : Vec 4 | ‖u - v.1‖ < (2 : ℝ) ^ (-(rfn v : ℤ))} :=
    fun v => isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hcov : S ⊆ ⋃ v : S, {u : Vec 4 | ‖u - v.1‖ < (2 : ℝ) ^ (-(rfn v : ℤ))} :=
    fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, by
      change ‖v - v‖ < _; rw [sub_self, norm_zero]; positivity⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover _ hopen hcov
  let r : ℕ := max 1 (t.sup rfn)
  refine ⟨r, Nat.le_max_left _ _, fun u v hv huv => ?_,
    ∑ w ∈ t, ‖φ.1 w.1‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun v hv => ?_⟩
  · have hmem : v ∈ S := by simp [S, hv]
    obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (ht hmem)
    have hrw : rfn w ≤ r := le_trans (Finset.le_sup hw) (Nat.le_max_right _ _)
    have hle : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-(rfn w : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have huw : ‖u - w.1‖ ≤ (2 : ℝ) ^ (-(rfn w : ℤ)) := by
      have : u - w.1 = (u - v) + (v - w.1) := by abel
      rw [this]; exact (vec_norm_add_le_max _ _).trans (max_le (huv.trans hle) (le_of_lt hvw))
    rw [hrfn w u huw, hrfn w v (le_of_lt hvw)]
  · have hmem : v ∈ S := by simp [S, hv]
    obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (ht hmem)
    rw [hrfn w v (le_of_lt hvw)]
    exact Finset.single_le_sum (fun x _ => norm_nonneg (φ.1 x.1)) hw

private lemma repV_bound_sphVec (φ : RepV) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec 4, ‖φ.1 v‖ ≤ C * ‖sphVec.1 v‖ := by
  obtain ⟨_, _, _, C, hC, hCb⟩ := repV_sphere_uniform φ
  refine ⟨C, hC, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, φ.2.1, sphVec]
  · obtain ⟨k, hk, hw⟩ := exists_two_zpow_sphere hv
    let w : Vec 4 := ((2 : Q2) ^ (-k)) • v
    have hveq : v = ((2 : Q2) ^ k) • w := by
      dsimp only [w]; rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    have hφv : ‖φ.1 v‖ = (2 : ℝ) ^ (8 * k) * ‖φ.1 w‖ := by
      rw [hveq, φ.2.2.1 _ (zpow_ne_zero k (by norm_num)), norm_mul, norm_zpow,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_two_zpow, ← zpow_mul]
      congr 2; ring
    have hsv : ‖sphVec.1 v‖ = (2 : ℝ) ^ (8 * k) := by
      have hval : sphVec.1 v = (((2 : ℝ) ^ (-k) : ℝ) : ℂ) ^ (-8 : ℤ) := by
        simp [sphVec, if_neg hv, hk]
      rw [hval, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-k)), ← zpow_mul]
      congr 1; ring
    rw [hφv, hsv, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hCb w hw) (by positivity)

private lemma repPi_isSmooth : OMA.S_mo_281381.IsSmoothRep repPi := by
  intro φ
  obtain ⟨r, hr1, hrunif, _⟩ := repV_sphere_uniform φ
  let U : Set (GLm 4) := {g : GLm 4 | ∀ i j : Fin 4,
    ‖(g.val - 1) i j‖ < (3 : ℝ) / 2 * (2 : ℝ) ^ (-(r : ℤ))}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin 4, ⋂ j : Fin 4,
        {g : GLm 4 | ‖g.val i j - (1 : Mat 4) i j‖ < (3 : ℝ) / 2 * (2 : ℝ) ^ (-(r : ℤ))} := by
      ext g; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_norm.comp
        (Continuous.sub (Units.continuous_val.matrix_elem i j) continuous_const)) continuous_const
  have hU_one : (1 : GLm 4) ∈ U := fun i j => by
    change ‖((1 : Mat 4) - 1) i j‖ < _; rw [sub_self, Matrix.zero_apply, norm_zero]; positivity
  have hU_le : ∀ g ∈ U, ∀ i j : Fin 4, ‖(g.val - 1) i j‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
    intro g hg i j
    have hlt := hg i j
    by_cases h0 : (g.val - 1) i j = 0
    · rw [h0, norm_zero]; positivity
    · rw [norm_eq_zpow_q2 h0] at hlt ⊢
      refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
      by_contra hgt
      have hge : (2 : ℝ) ^ (1 - (r : ℤ)) ≤ (2 : ℝ) ^ (-((g.val - 1) i j).valuation) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have h2 : (2 : ℝ) ^ (1 - (r : ℤ)) = 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [show (1 : ℤ) - (r : ℤ) = 1 + -(r : ℤ) by ring, zpow_add₀ (by norm_num), zpow_one]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(r : ℤ)) := by positivity
      linarith
  have hU_fix : ∀ g ∈ U, repPi g φ = φ := by
    intro g hg
    have hgmax : g ∈ maxGrp 4 := cong_subset_maxGrp hr1 (hU_le g hg)
    apply Subtype.ext; funext v
    change ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v g.val) = φ.1 v
    rw [hgmax.2]; simp only [Complex.ofReal_one, one_pow, one_mul]
    by_cases hv : v = 0
    · simp [hv, repV_zero φ]
    · obtain ⟨k, _, hw⟩ := exists_two_zpow_sphere hv
      let w : Vec 4 := ((2 : Q2) ^ (-k)) • v
      have hveq : v = ((2 : Q2) ^ k) • w := by
        dsimp only [w]; rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
      have hdiff : ‖Matrix.vecMul w g.val - w‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
        have : Matrix.vecMul w g.val - w = Matrix.vecMul w (g.val - 1) := by
          rw [Matrix.vecMul_sub, Matrix.vecMul_one]
        rw [this]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        simp only [Matrix.vecMul, dotProduct]
        refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
        rw [norm_mul]
        calc ‖w i‖ * ‖(g.val - 1) i j‖
            ≤ 1 * (2 : ℝ) ^ (-(r : ℤ)) :=
              mul_le_mul ((norm_le_pi_norm w i).trans (le_of_eq hw))
                (hU_le g hg i j) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(r : ℤ)) := one_mul _
      rw [hveq, Matrix.smul_vecMul, φ.2.2.1 _ (zpow_ne_zero k (by norm_num)),
        φ.2.2.1 _ (zpow_ne_zero k (by norm_num)), hrunif _ w hw hdiff]
  refine isOpen_iff_forall_mem_open.mpr fun s hs =>
    ⟨(s * ·) '' U, ?_, isOpenMap_mul_left s U hU_open, ⟨1, hU_one, mul_one s⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  change repPi (s * u) φ = φ
  rw [repPi.map_mul, Module.End.mul_apply, hU_fix u hu]
  exact hs

private lemma repPi_k4_fixed {φ : RepV} (hφ : ∀ k ∈ maxGrp 4, repPi k φ = φ) :
    φ = φ.1 e0Four • sphVec := by
  apply Subtype.ext; funext v
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v = 0
  · simp [hv, φ.2.1, sphVec]
  · obtain ⟨k, hk, hw⟩ := exists_two_zpow_sphere hv
    let w : Vec 4 := ((2 : Q2) ^ (-k)) • v
    have hveq : v = ((2 : Q2) ^ k) • w := by
      dsimp only [w]; rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    obtain ⟨g, hg, hgw⟩ := maxGrp_transitive_sphere (by norm_num : 0 < 4) hw
    have hφw : φ.1 w = φ.1 e0Four := by
      have hev := congrFun (congrArg Subtype.val (hφ g hg)) e0Four
      change ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
        φ.1 (Matrix.vecMul e0Four g.val) = φ.1 e0Four at hev
      rw [hg.2] at hev
      have hgw' : Matrix.vecMul e0Four g.val = w := hgw
      rw [hgw'] at hev; simpa using hev
    rw [hveq, φ.2.2.1 _ (zpow_ne_zero k (by norm_num)), hφw]
    have hsv : sphVec.1 (((2 : Q2) ^ k) • w) = ((‖(2 : Q2) ^ k‖ : ℝ) : ℂ) ^ (-8 : ℤ) := by
      have hw0 : w ≠ 0 := fun h0 => by
        have hwn : ‖w‖ = 1 := hw; rw [h0, norm_zero] at hwn; norm_num at hwn
      have hsw1 : sphVec.1 w = 1 := by
        change @ite ℂ (w = 0) (Classical.propDecidable _) 0 (((‖w‖ : ℝ) : ℂ) ^ (-8 : ℤ)) = 1
        rw [if_neg hw0, hw]; simp
      rw [repV_smul sphVec (zpow_ne_zero k (by norm_num)), hsw1, mul_one]
    rw [hsv, mul_comm]

private def homogFun (f : Vec 3 → ℂ) (v : Vec 4) : ℂ :=
  @ite ℂ (v 0 = 0) (Classical.propDecidable _) 0
    (((‖v 0‖ : ℝ) : ℂ) ^ (-8 : ℤ) * f (fun i : Fin 3 => (v 0)⁻¹ * v i.succ))

private lemma homogFun_mem {f : Vec 3 → ℂ} (hf : IsSchwartz f) : IsHomogVec (homogFun f) := by
  rcases hf with ⟨r, hr⟩
  refine ⟨by simp [homogFun], fun t ht v => ?_, fun v hv => ?_⟩
  · by_cases hv0 : v 0 = 0
    · simp [homogFun, hv0]
    · have htv0 : t * v 0 ≠ 0 := mul_ne_zero ht hv0
      have harg : (fun i : Fin 3 => (t * v 0)⁻¹ * (t * v i.succ)) =
          (fun i : Fin 3 => (v 0)⁻¹ * v i.succ) := by
        funext i; field_simp
      simp only [homogFun, Pi.smul_apply, smul_eq_mul, if_neg hv0, if_neg htv0, harg,
        norm_mul, Complex.ofReal_mul, mul_zpow, mul_assoc]
  · by_cases hv0 : v 0 = 0
    · obtain ⟨j, hj⟩ := vec_norm_exists_eq hv
      have hj0 : j ≠ 0 := fun h => hv (norm_eq_zero.mp (by simpa [h, hv0] using hj.symm))
      have hvj : v j ≠ 0 := fun h => hv (norm_eq_zero.mp (by simpa [h] using hj.symm))
      let i0 : Fin 3 := j.pred hj0
      have hi0 : i0.succ = j := Fin.succ_pred j hj0
      rw [norm_eq_zpow_q2 hvj] at hj
      let k : ℤ := (v j).valuation
      let s : ℕ := (r + k.natAbs + 1)
      refine ⟨s, fun u hu => ?_⟩
      simp only [homogFun, if_pos hv0]
      by_cases hu0 : u 0 = 0
      · simp [hu0]
      · rw [if_neg hu0]
        have hu0_le : ‖u 0‖ ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
          simpa [hv0] using (norm_le_pi_norm (u - v) 0).trans hu
        have huj_eq : ‖u j‖ = (2 : ℝ) ^ (-k) := by
          have hsub : ‖u j - v j‖ < ‖v j‖ := by
            rw [norm_eq_zpow_q2 hvj]
            refine ((norm_le_pi_norm (u - v) j).trans hu).trans_lt
              (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
            have : k ≤ ((k).natAbs : ℤ) := Int.le_natAbs; dsimp only [s]; omega
          have heq : u j = v j + (u j - v j) := by ring
          rw [heq, norm_add_eq_left_q2 hsub, norm_eq_zpow_q2 hvj]
        have hbig : (2 : ℝ) ^ (r : ℤ) < ‖(fun i : Fin 3 => (u 0)⁻¹ * u i.succ)‖ := by
          have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
          have h1 : (2 : ℝ) ^ (r : ℤ) < ‖(u 0)⁻¹ * u j‖ := by
            rw [norm_mul, norm_inv, huj_eq]
            have hinv : (2 : ℝ) ^ (s : ℤ) ≤ ‖u 0‖⁻¹ := by
              have : ((2 : ℝ) ^ (-(s : ℤ)))⁻¹ ≤ ‖u 0‖⁻¹ := inv_anti₀ hpos hu0_le
              rwa [← zpow_neg, neg_neg] at this
            calc (2 : ℝ) ^ (r : ℤ) < (2 : ℝ) ^ ((s : ℤ) - k) :=
                  zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by
                    have : -((k).natAbs : ℤ) ≤ k := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
                    dsimp only [s]; omega)
              _ = (2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (-k) := by
                  rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
              _ ≤ ‖u 0‖⁻¹ * (2 : ℝ) ^ (-k) :=
                  mul_le_mul_of_nonneg_right hinv (by positivity)
          exact h1.trans_le (by
            simpa [hi0] using norm_le_pi_norm (fun i : Fin 3 => (u 0)⁻¹ * u i.succ) i0)
        rw [hr.1 _ hbig, mul_zero]
    · have hk0 := norm_eq_zpow_q2 hv0
      set k0 : ℤ := (v 0).valuation
      obtain ⟨kv, hkv, _⟩ := exists_two_zpow_sphere hv
      let s : ℕ := r + 2 * k0.natAbs + kv.natAbs + 1
      refine ⟨s, fun u hu => ?_⟩
      have hlt0 : ‖u 0 - v 0‖ < ‖v 0‖ := by
        rw [hk0]
        refine ((norm_le_pi_norm (u - v) 0).trans hu).trans_lt
          (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
        have : k0 ≤ ((k0).natAbs : ℤ) := Int.le_natAbs; dsimp only [s]; omega
      have hun0 : ‖u 0‖ = ‖v 0‖ := by
        have : u 0 = v 0 + (u 0 - v 0) := by ring
        rw [this, norm_add_eq_left_q2 hlt0]
      have hu0 : u 0 ≠ 0 := fun h0 => hv0 (norm_eq_zero.mp (by simpa [h0] using hun0.symm))
      simp only [homogFun, if_neg hu0, if_neg hv0, hun0]
      congr 1; apply hr.2
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hsplit : (u 0)⁻¹ * u i.succ - (v 0)⁻¹ * v i.succ =
          (u 0)⁻¹ * (u i.succ - v i.succ) - (u 0)⁻¹ * (v 0)⁻¹ * (u 0 - v 0) * v i.succ := by
        field_simp; ring
      rw [Pi.sub_apply, hsplit]
      refine (norm_sub_le_max_q2 _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_inv, hun0, hk0, ← zpow_neg, neg_neg]
        calc (2 : ℝ) ^ k0 * ‖u i.succ - v i.succ‖
            ≤ (2 : ℝ) ^ k0 * (2 : ℝ) ^ (-(s : ℤ)) :=
              mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u - v) i.succ).trans hu) (by positivity)
          _ = (2 : ℝ) ^ (k0 - (s : ℤ)) := by
              rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
          _ ≤ (2 : ℝ) ^ (-(r : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
              have : k0 ≤ ((k0).natAbs : ℤ) := Int.le_natAbs
              dsimp only [s]; omega)
      · rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hun0, hk0, ← zpow_neg, neg_neg]
        have hvi : ‖v i.succ‖ ≤ (2 : ℝ) ^ (-kv) := by rw [← hkv]; exact norm_le_pi_norm v i.succ
        calc (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ‖u 0 - v 0‖ * ‖v i.succ‖
            ≤ (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (-kv) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u - v) 0).trans hu) (by positivity))
                hvi (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * k0 - (s : ℤ) - kv) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(r : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
              have h1 : k0 ≤ ((k0).natAbs : ℤ) := Int.le_natAbs
              have h2 : -((kv).natAbs : ℤ) ≤ kv := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
              dsimp only [s]; omega)

private def homogV (f : Vec 3 → ℂ) (hf : IsSchwartz f) : RepV :=
  ⟨homogFun f, homogFun_mem hf⟩

private def dehom (φ : RepV) (x : Vec 3) : ℂ :=
  φ.1 (Fin.cons 1 x)

private lemma dehom_homogV {f : Vec 3 → ℂ} (hf : IsSchwartz f) :
    dehom (homogV f hf) = f := by
  funext x
  simp [dehom, homogV, homogFun]

private lemma homogFun_dehom {φ : RepV} (h0 : ∀ v : Vec 4, v 0 = 0 → φ.1 v = 0) :
    homogFun (dehom φ) = φ.1 := by
  funext v
  by_cases hv0 : v 0 = 0
  · simp [homogFun, hv0, h0 v hv0]
  · simp only [homogFun, if_neg hv0, dehom]
    have hcons : v = v 0 • Fin.cons 1 (fun i : Fin 3 => (v 0)⁻¹ * v i.succ) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro i; simp [mul_inv_cancel_left₀ hv0]
    conv_rhs => rw [hcons, φ.2.2.1 (v 0) hv0]

private lemma isSchwartz_dehom {φ : RepV} (h0 : ∀ v : Vec 4, v 0 = 0 → φ.1 v = 0) :
    IsSchwartz (dehom φ) := by
  obtain ⟨r, _, hrunif, _⟩ := repV_sphere_uniform φ
  refine isSchwartz_of_locConst_bdd r (fun x hx => ?_) (fun x => ?_)
  · have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (r : ℤ) := by positivity
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; linarith
    obtain ⟨k, hk, hwx⟩ := exists_two_zpow_sphere hx0
    have hkr : -k ≥ (r : ℤ) + 1 := by
      rw [hk] at hx
      by_contra hlt
      have : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (r : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    let t : Q2 := (2 : Q2) ^ (-k)
    have ht : t ≠ 0 := zpow_ne_zero _ (by norm_num)
    let w : Vec 4 := t • Fin.cons 1 x
    let w0 : Vec 4 := Fin.cons 0 (t • x)
    have hw0_norm : ‖w0‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_) ?_
      · refine Fin.cases (by simp [w0]) (fun i => ?_) j
        simpa [w0] using (norm_le_pi_norm (t • x) i).trans (le_of_eq hwx)
      · obtain ⟨i, hi⟩ := vec_norm_exists_eq (smul_ne_zero ht hx0)
        rw [hwx] at hi
        have hle := norm_le_pi_norm w0 i.succ
        have hw0i : w0 i.succ = (t • x) i := rfl
        rwa [hw0i, hi] at hle
    have hdiff : ‖w - w0‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      refine Fin.cases ?_ (fun i => by simp [w, w0]) j
      simp only [w, w0, Pi.sub_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one,
        sub_zero, t, norm_two_zpow, neg_neg]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hφw : φ.1 w = 0 := (hrunif w w0 hw0_norm hdiff).trans (h0 w0 rfl)
    rw [φ.2.2.1 t ht] at hφw
    have hne : ((‖t‖ : ℝ) : ℂ) ^ (-8 : ℤ) ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr ht)
    exact (mul_eq_zero.mp hφw).resolve_left hne
  · have hne : (Fin.cons 1 x : Vec 4) ≠ 0 := fun h => by
      have := congrFun h 0; simp at this
    obtain ⟨s, hs⟩ := φ.2.2.2 (Fin.cons 1 x) hne
    refine ⟨s, fun y hy => hs (Fin.cons 1 y) ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    refine Fin.cases (by simp) (fun i => by simpa using (norm_le_pi_norm (y - x) i).trans hy) j

private def unipNil (y : Vec 3) : Mat 4 :=
  Matrix.of fun a b : Fin 4 => if a = 0 then Fin.cases (0 : Q2) y b else 0

private lemma unipNil_mul (u v : Vec 3) : unipNil u * unipNil v = 0 := by
  ext a b; simp only [unipNil, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = 0 <;> simp [hc]

private def unipMat (y : Vec 3) : Mat 4 := 1 + unipNil y

private lemma unipMat_add (u v : Vec 3) : unipMat u * unipMat v = unipMat (u + v) := by
  simp only [unipMat, add_mul, mul_add, mul_one, one_mul, unipNil_mul, add_zero, add_assoc]
  congr 1; ext a b; by_cases ha : a = 0
  · subst ha; refine Fin.cases (by simp [unipNil]) (fun i => by simp [unipNil]) b
  · simp [unipNil, ha]

private def unipGL (y : Vec 3) : GLm 4 where
  val := unipMat y
  inv := unipMat (-y)
  val_inv := by rw [unipMat_add, add_neg_cancel]; ext a b; by_cases ha : a = 0
                · subst ha
                  exact Fin.cases (by simp [unipMat, unipNil])
                    (fun _ => by simp [unipMat, unipNil]) b
                · simp [unipMat, unipNil, ha]
  inv_val := by rw [unipMat_add, neg_add_cancel]; ext a b; by_cases ha : a = 0
                · subst ha
                  exact Fin.cases (by simp [unipMat, unipNil])
                    (fun _ => by simp [unipMat, unipNil]) b
                · simp [unipMat, unipNil, ha]

private lemma repPi_unipGL (y : Vec 3) {f : Vec 3 → ℂ} (hf : IsSchwartz f)
    (hfy : IsSchwartz (fun x => f (x + y))) :
    repPi (unipGL y) (homogV f hf) = homogV (fun x => f (x + y)) hfy := by
  have hdet : (unipGL y).val.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun a _ => ?_
      by_cases ha : a = 0 <;> simp [unipGL, unipMat, unipNil, ha]
    · intro a b hba
      have ha : a ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hba
      have hab : a ≠ b := ne_of_gt hba
      simp [unipGL, unipMat, unipNil, ha, Matrix.one_apply_ne hab]
  have hvm0 : ∀ v : Vec 4, Matrix.vecMul v (unipGL y).val 0 = v 0 := fun v => by
    simp [unipGL, unipMat, unipNil, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hvms : ∀ (v : Vec 4) (i : Fin 3),
      Matrix.vecMul v (unipGL y).val i.succ = v i.succ + v 0 * y i := fun v i => by
    change Matrix.vecMul v (1 + unipNil y) i.succ = _
    rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
    congr 1; simp [unipNil, Matrix.vecMul, dotProduct]
  apply Subtype.ext; funext v
  change ((‖(unipGL y).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * homogFun f (Matrix.vecMul v (unipGL y).val) =
    homogFun (fun x => f (x + y)) v
  rw [hdet]; simp only [norm_one, Complex.ofReal_one, one_pow, one_mul]
  by_cases hv0 : v 0 = 0
  · unfold homogFun; rw [hvm0, if_pos hv0, if_pos hv0]
  · have hif1 : homogFun f (Matrix.vecMul v (unipGL y).val) =
        ((‖v 0‖ : ℝ) : ℂ) ^ (-8 : ℤ) * f (fun i : Fin 3 => (v 0)⁻¹ * (v i.succ + v 0 * y i)) := by
      unfold homogFun; rw [hvm0, if_neg hv0]; simp only [hvms]
    have hif2 : homogFun (fun x => f (x + y)) v =
        ((‖v 0‖ : ℝ) : ℂ) ^ (-8 : ℤ) * f ((fun i : Fin 3 => (v 0)⁻¹ * v i.succ) + y) := by
      unfold homogFun; rw [if_neg hv0]
    have hgoal : homogFun f (Matrix.vecMul v (unipGL y).val) =
        homogFun (fun x => f (x + y)) v := by
      rw [hif1, hif2]; congr 2; funext i
      rw [Pi.add_apply, mul_add, inv_mul_cancel_left₀ hv0]
    exact hgoal

private def leviMat (A : Mat 3) : Mat 4 :=
  Matrix.of fun a b : Fin 4 =>
    Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun j => A i j) b) a

private lemma leviMat_mul (A B : Mat 3) : leviMat A * leviMat B = leviMat (A * B) := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp [leviMat, Matrix.mul_apply]

private def leviGL (B : GLm 3) : GLm 4 where
  val := leviMat B.val
  inv := leviMat B.inv
  val_inv := by
    rw [leviMat_mul, B.val_inv]
    ext a b; refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp [leviMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  inv_val := by
    rw [leviMat_mul, B.inv_val]
    ext a b; refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp [leviMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma leviGL_det (B : GLm 3) : (leviGL B).val.det = B.val.det := by
  change (leviMat B.val).det = B.val.det
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · have hsub : (leviMat B.val).submatrix Fin.succ (Fin.succAbove 0) = B.val := by
      ext i j; rfl
    have h00 : leviMat B.val 0 0 = 1 := rfl
    rw [Fin.succAbove_zero] at hsub
    simp [h00, hsub]
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    simp [leviMat]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma repPi_leviGL (B : GLm 3) {f : Vec 3 → ℂ} (hf : IsSchwartz f) :
    repPi (leviGL B) (homogV f hf) =
      ((‖B.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) •
        homogV (fun x => f (Matrix.vecMul x B.val)) (isSchwartz_comp_gl B hf) := by
  have hvm0 : ∀ v : Vec 4, Matrix.vecMul v (leviGL B).val 0 = v 0 := fun v => by
    simp [leviGL, leviMat, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hvms : ∀ (v : Vec 4) (j : Fin 3),
      Matrix.vecMul v (leviGL B).val j.succ =
        Matrix.vecMul (fun i : Fin 3 => v i.succ) B.val j := fun v j => by
    simp [leviGL, leviMat, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  apply Subtype.ext; funext v
  change ((‖(leviGL B).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * homogFun f (Matrix.vecMul v (leviGL B).val) =
    ((‖B.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * homogFun (fun x => f (Matrix.vecMul x B.val)) v
  rw [leviGL_det]; congr 1
  unfold homogFun
  rw [hvm0]
  by_cases hv0 : v 0 = 0
  · rw [if_pos hv0, if_pos hv0]
  · rw [if_neg hv0, if_neg hv0]; congr 2; funext j
    rw [hvms]; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private def invFourier {m : ℕ} (h : Vec m → ℂ) (x : Vec m) : ℂ :=
  fourier h (-x)

private lemma isSchwartz_invFourier {m : ℕ} {h : Vec m → ℂ} (hh : IsSchwartz h) :
    IsSchwartz (invFourier h) := by
  rcases hh with ⟨r, hr⟩
  have hf := isLevel_fourier hr
  exact ⟨r, fun x hx => hf.1 (-x) (by simpa using hx),
    fun u v huv => hf.2 (-u) (-v) (by
      have : -u - -v = -(u - v) := by abel
      rw [this, norm_neg]; exact huv)⟩

private lemma fourier_invFourier {m : ℕ} {h : Vec m → ℂ} (hh : IsSchwartz h) :
    fourier (invFourier h) = h := by
  rcases hh with ⟨r, hr⟩
  have h1 : ∀ ξ : Vec m, invFourier h ξ = fourier (fun y => h (-y)) ξ := fun ξ => by
    simp only [invFourier, fourier]
    let hneg : GLm m :=
      { val := -1, inv := -1, val_inv := by simp, inv_val := by simp }
    have hdet : ‖hneg.val.det‖ = 1 := by
      simp only [hneg, Matrix.det_neg, Matrix.det_one, mul_one]
      rcases neg_one_pow_eq_or Q2 m with hs | hs <;> simp [hs]
    have heq : (fun x => h (-x) * psi2 (vecPair x ξ)) =
        (fun x => (fun w => h w * psi2 (vecPair w (-ξ))) (Matrix.vecMul x hneg.val)) := by
      funext x
      have hvm : Matrix.vecMul x hneg.val = -x := by
        change Matrix.vecMul x (-1) = -x; rw [Matrix.vecMul_neg, Matrix.vecMul_one]
      have hvp : vecPair (-x) (-ξ) = vecPair x ξ := by simp [vecPair]
      dsimp only; rw [hvm, hvp]
    rw [heq, discInt_comp_gl hneg (isSchwartz_mul_psi2 ⟨r, hr⟩ (-ξ)), hdet]
    simp
  have hnegS : IsSchwartz (fun y => h (-y)) :=
    ⟨r, fun y hy => hr.1 (-y) (by simpa using hy),
     fun u v huv => hr.2 (-u) (-v) (by
       have : -u - -v = -(u - v) := by abel
       rw [this, norm_neg]; exact huv)⟩
  funext ξ
  rw [show invFourier h = fourier (fun y => h (-y)) from funext h1,
    fourier_inversion hnegS ξ, neg_neg]

private lemma invFourier_fourier {m : ℕ} {f : Vec m → ℂ} (hf : IsSchwartz f) :
    invFourier (fourier f) = f := by
  funext x; simp [invFourier, fourier_inversion hf (-x)]

private lemma level_decomp_ballInd {m : ℕ} {r : ℕ} {h : Vec m → ℂ} (hh : IsLevel r h) :
    h = fun v => ∑ a : Fin m → ZMod (2 ^ (2 * r)),
      h (cosetRep r a) * ballInd (cosetRep r a) (r : ℤ) v := by
  funext v
  by_cases hv : ‖v‖ ≤ (2 : ℝ) ^ (r : ℤ)
  · obtain ⟨a0, ha0⟩ := exists_cosetRep_approx r hv
    rw [Finset.sum_eq_single a0]
    · rw [ballInd, if_pos ha0, mul_one]; exact hh.2 v (cosetRep r a0) ha0
    · intro a _ ha
      have hnot : ¬ (‖v - cosetRep r a‖ ≤ (2 : ℝ) ^ (-(r : ℤ))) := fun hle => by
        refine ha (cosetRep_unique r a a0 ?_)
        have : cosetRep r a - cosetRep r a0 = (v - cosetRep r a0) - (v - cosetRep r a) := by abel
        rw [this]; exact (vec_norm_sub_le_max _ _).trans (max_le ha0 hle)
      rw [ballInd, if_neg hnot, mul_zero]
    · intro hf; exact absurd (Finset.mem_univ _) hf
  · have hgt : (2 : ℝ) ^ (r : ℤ) < ‖v‖ := lt_of_not_ge hv
    rw [hh.1 v hgt]; symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : ‖cosetRep r a‖ ≤ (2 : ℝ) ^ (r : ℤ) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
        exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
    have hnot : ¬ (‖v - cosetRep r a‖ ≤ (2 : ℝ) ^ (-(r : ℤ))) := fun hle => by
      have hveq : v = (v - cosetRep r a) + cosetRep r a := by abel
      have : ‖v‖ ≤ (2 : ℝ) ^ (r : ℤ) := by
        rw [hveq]; exact (vec_norm_add_le_max _ _).trans (max_le
          (hle.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) ha)
      linarith
    rw [ballInd, if_neg hnot, mul_zero]

private lemma repPi_isIrreducible : OMA.S_mo_281381.IsIrreducibleRep repPi := by
  refine ⟨⟨⟨0, sphVec, fun h => by
    have := congrFun (congrArg Subtype.val h) e0Four
    rw [sphVec_e0] at this; exact zero_ne_one this⟩⟩, fun W hWinv => ?_⟩
  rw [or_iff_not_imp_left]
  intro hWne
  obtain ⟨φinit, hφinitW, hφinit0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let inM : (Vec 3 → ℂ) → Prop := fun f => ∃ hf : IsSchwartz f, homogV f hf ∈ W
  have hM_zero : inM 0 := by
    refine ⟨⟨0, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    have : homogV 0 ⟨0, fun _ _ => rfl, fun _ _ _ => rfl⟩ = 0 := by
      apply Subtype.ext; funext v; simp [homogV, homogFun]
    rw [this]; exact W.zero_mem
  have hM_add : ∀ {f g}, inM f → inM g → inM (fun x => f x + g x) := by
    rintro f g ⟨hf, hfW⟩ ⟨hg, hgW⟩
    refine ⟨isSchwartz_add hf hg, ?_⟩
    have : homogV (fun x => f x + g x) (isSchwartz_add hf hg) = homogV f hf + homogV g hg := by
      apply Subtype.ext; funext v; simp [homogV, homogFun]; split_ifs <;> ring
    rw [this]; exact W.add_mem hfW hgW
  have hM_smul : ∀ (c : ℂ) {f}, inM f → inM (fun x => c * f x) := by
    rintro c f ⟨hf, hfW⟩
    refine ⟨isSchwartz_smul c hf, ?_⟩
    have : homogV (fun x => c * f x) (isSchwartz_smul c hf) = c • homogV f hf := by
      apply Subtype.ext; funext v; simp [homogV, homogFun]; split_ifs <;> ring
    rw [this]; exact W.smul_mem c hfW
  have hM_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Vec 3 → ℂ),
      (∀ i ∈ s, inM (F i)) → inM (fun x => ∑ i ∈ s, F i x) := by
    intro ι s F
    classical
    induction s using Finset.induction_on with
    | empty => intro _; exact hM_zero
    | @insert a s ha ih =>
      intro hs
      simp_rw [Finset.sum_insert ha]
      exact hM_add (hs a (Finset.mem_insert_self a s))
        (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
  have hM_tr : ∀ {f} (y : Vec 3), inM f → inM (fun x => f (x + y)) := by
    rintro f y ⟨hf, hfW⟩
    have hfy : IsSchwartz (fun x => f (x + y)) := by
      rcases hf with ⟨r, hr⟩
      obtain ⟨sy, hsy⟩ := exists_norm_le_two_pow y
      exact ⟨max r sy, isLevel_translate (Nat.le_max_left r sy) hr
        (hsy.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_right r sy; omega)))⟩
    refine ⟨hfy, ?_⟩
    rw [← repPi_unipGL y hf hfy]
    exact hWinv (unipGL y) _ hfW
  have hM_gl : ∀ {f} (B : GLm 3), inM f → inM (fun x => f (Matrix.vecMul x B.val)) := by
    rintro f B ⟨hf, hfW⟩
    have hBdet : ((‖B.val.det‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero B))
    have hBne : ((‖B.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hBdet
    have hmem := hWinv (leviGL B) _ hfW
    rw [repPi_leviGL B hf] at hmem
    have hsm := W.smul_mem (((‖B.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ))⁻¹ hmem
    rw [inv_smul_smul₀ hBne] at hsm
    exact ⟨isSchwartz_comp_gl B hf, hsm⟩
  -- Step A: obtain a nonzero f0 with inM f0
  have hStepA : ∃ f0 : Vec 3 → ℂ, inM f0 ∧ f0 ≠ 0 := by
    have hexv : ∃ v : Vec 4, φinit.1 v ≠ 0 := by
      by_contra hall; apply hφinit0; apply Subtype.ext; funext v
      by_contra hv; exact hall ⟨v, hv⟩
    rcases hexv with ⟨v, hφv⟩
    have hv0 : v ≠ 0 := fun h => hφv (by rw [h, φinit.2.1])
    obtain ⟨k, _, hw⟩ := exists_two_zpow_sphere hv0
    let w : Vec 4 := ((2 : Q2) ^ (-k)) • v
    have hφw : φinit.1 w ≠ 0 := by
      rw [φinit.2.2.1 _ (zpow_ne_zero (-k) (by norm_num))]
      exact mul_ne_zero (zpow_ne_zero _ (by
        exact_mod_cast norm_ne_zero_iff.mpr (zpow_ne_zero (-k) (by norm_num : (2 : Q2) ≠ 0)))) hφv
    obtain ⟨g, hg, hgw⟩ := maxGrp_transitive_sphere (by norm_num : 0 < 4) hw
    let φ1 : RepV := repPi g φinit
    have hφ1W : φ1 ∈ W := hWinv g φinit hφinitW
    have hφ1e : φ1.1 e0Four ≠ 0 := by
      rw [repPi_apply, hg.2, show Matrix.vecMul e0Four g.val = w from hgw]
      simpa using hφw
    let d0 : GLm 4 := diagSingleGL 0 2 (by norm_num)
    let ψ : RepV := repPi d0 φ1 - (4 : ℂ)⁻¹ • φ1
    have hψW : ψ ∈ W := W.sub_mem (hWinv d0 φ1 hφ1W) (W.smul_mem _ hφ1W)
    have hψ0 : ∀ u : Vec 4, u 0 = 0 → ψ.1 u = 0 := by
      intro u hu0
      have hvm : Matrix.vecMul u d0.val = u := by
        rw [diagSingleGL_vecMul]
        funext j; by_cases hj : j = 0
        · subst hj; simp [hu0]
        · simp [hj]
      change ((‖d0.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
        φ1.1 (Matrix.vecMul u d0.val) - (4 : ℂ)⁻¹ * φ1.1 u = 0
      rw [diagSingleGL_det, norm_two_q2, hvm]
      push_cast; ring
    have hψe : ψ.1 e0Four ≠ 0 := by
      have hvm : Matrix.vecMul e0Four d0.val = (2 : Q2) • e0Four := by
        rw [diagSingleGL_vecMul]; funext j; by_cases hj : j = 0 <;> simp [e0Four, hj]
      change ((‖d0.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ1.1 (Matrix.vecMul e0Four d0.val) -
        (4 : ℂ)⁻¹ * φ1.1 e0Four ≠ 0
      rw [diagSingleGL_det, norm_two_q2, hvm, φ1.2.2.1 2 (by norm_num), norm_two_q2]
      have hval : (((2 : ℝ)⁻¹ : ℂ) ^ 2 * (((2 : ℝ)⁻¹ : ℂ) ^ (-8 : ℤ) * φ1.1 e0Four) -
          (4 : ℂ)⁻¹ * φ1.1 e0Four) = ((255 : ℂ) / 4) * φ1.1 e0Four := by norm_num; ring
      push_cast at hval ⊢; rw [hval]
      exact mul_ne_zero (by norm_num) hφ1e
    have hsψ : IsSchwartz (dehom ψ) := isSchwartz_dehom hψ0
    have heqψ : homogV (dehom ψ) hsψ = ψ := Subtype.ext (homogFun_dehom hψ0)
    refine ⟨dehom ψ, ⟨hsψ, by rwa [heqψ]⟩, fun h0 => hψe ?_⟩
    have he0 : e0Four = Fin.cons 1 (0 : Vec 3) := by
      funext j; refine Fin.cases (by simp [e0Four]) (fun i => by simp [e0Four]) j
    rw [he0]; exact congrFun h0 0
  -- Step B: every g with IsSchwartz g and discInt g = 0 lies in inM
  obtain ⟨f0, ⟨⟨rf, hrf⟩, hf0W⟩, hf0ne⟩ := hStepA
  have hf0M : inM f0 := ⟨⟨rf, hrf⟩, hf0W⟩
  have hexξ : ∃ ξ0 : Vec 3, ξ0 ≠ 0 ∧ fourier f0 ξ0 ≠ 0 := by
    have hff : fourier f0 ≠ 0 := fun h0 => hf0ne (by
      rw [← invFourier_fourier ⟨rf, hrf⟩, h0]; funext x; simp [invFourier, fourier,
        discInt_eq_levelSum (⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ : IsLevel 0 _), levelSum])
    have hex : ∃ η : Vec 3, fourier f0 η ≠ 0 := by
      by_contra hall; apply hff; funext η; by_contra h; exact hall ⟨η, h⟩
    rcases hex with ⟨η, hη⟩
    by_cases hη0 : η = 0
    · subst hη0
      let ξ1 : Vec 3 := Pi.single 0 ((2 : Q2) ^ (rf : ℤ))
      have hξ1ne : ξ1 ≠ 0 := fun h => by
        have := congrFun h 0; simp [ξ1] at this
      have hξ1n : ‖ξ1 - 0‖ ≤ (2 : ℝ) ^ (-(rf : ℤ)) := by
        rw [sub_zero]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        by_cases hi : i = 0
        · subst hi; change ‖(2 : Q2) ^ (rf : ℤ)‖ ≤ _; rw [norm_two_zpow]
        · simp [ξ1, hi]
      exact ⟨ξ1, hξ1ne, by rwa [(isLevel_fourier hrf).2 ξ1 0 hξ1n]⟩
    · exact ⟨η, hη0, hη⟩
  obtain ⟨ξ0, hξ0ne, hfξ0⟩ := hexξ
  obtain ⟨a0, ha0, hξ0u⟩ := exists_two_zpow_sphere hξ0ne
  let r0 : ℕ := max rf (a0.natAbs + 1)
  have hproj : ∀ rp : ℕ, r0 ≤ rp → inM (invFourier (ballInd ξ0 (rp : ℤ))) := by
    intro rp hrp
    have hrfp : rf ≤ rp := le_trans (Nat.le_max_left _ _) hrp
    have ha0p : |a0| < (rp : ℤ) := by
      have : a0.natAbs + 1 ≤ rp := le_trans (Nat.le_max_right _ _) hrp
      rw [← Int.natCast_natAbs]; omega
    have hξ0_le : ‖ξ0‖ ≤ (2 : ℝ) ^ (rp : ℤ) := by
      rw [ha0]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith [neg_abs_le a0])
    let P : Vec 3 → ℂ := fun x =>
      ∑ c : Fin 3 → ZMod (2 ^ (2 * rp)),
        psi2 (vecPair (cosetRep rp c) ξ0) * f0 (x + cosetRep rp c)
    have hPM : inM P := hM_sum Finset.univ _ fun c _ => hM_smul _ (hM_tr _ hf0M)
    have hPS : IsSchwartz P := hPM.1
    have hfP : fourier P = fun ξ =>
        ((2 : ℂ) ^ (6 * rp) * fourier f0 ξ0) * ballInd ξ0 (rp : ℤ) ξ := by
      funext ξ
      have htermS : ∀ c : Fin 3 → ZMod (2 ^ (2 * rp)),
          IsSchwartz (fun x => psi2 (vecPair (cosetRep rp c) ξ0) * f0 (x + cosetRep rp c)) := by
        intro c
        have hcr : ‖cosetRep rp c‖ ≤ (2 : ℝ) ^ (rp : ℤ) :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
            simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
            exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
        exact isSchwartz_smul _ ⟨rp, isLevel_translate hrfp hrf hcr⟩
      have hfsum : fourier P ξ = ∑ c : Fin 3 → ZMod (2 ^ (2 * rp)),
          psi2 (vecPair (cosetRep rp c) (ξ0 - ξ)) * fourier f0 ξ := by
        simp only [fourier, P, Finset.sum_mul]
        rw [discInt_finset_sum Finset.univ _ fun c _ => isSchwartz_mul_psi2 (htermS c) ξ]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcr : ‖cosetRep rp c‖ ≤ (2 : ℝ) ^ (rp : ℤ) :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
            simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
            exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
        have htrS : IsSchwartz (fun x => f0 (x + cosetRep rp c)) :=
          ⟨rp, isLevel_translate hrfp hrf hcr⟩
        have hassoc : (fun x => psi2 (vecPair (cosetRep rp c) ξ0) *
            f0 (x + cosetRep rp c) * psi2 (vecPair x ξ)) =
            (fun x => psi2 (vecPair (cosetRep rp c) ξ0) *
              (f0 (x + cosetRep rp c) * psi2 (vecPair x ξ))) := by funext x; ring
        rw [hassoc, discInt_smul _ (isSchwartz_mul_psi2 htrS ξ)]
        change psi2 (vecPair (cosetRep rp c) ξ0) *
          fourier (fun x => f0 (x + cosetRep rp c)) ξ = _
        rw [fourier_translate ⟨rf, hrf⟩ (cosetRep rp c) ξ, ← mul_assoc, ← psi2_add]
        congr 2; simp only [vecPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hfsum, ← Finset.sum_mul]
      have hffp : IsLevel rp (fourier f0) := isLevel_fourier (isLevel_mono hrfp hrf)
      by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ (rp : ℤ)
      · have hdiff_le : ‖ξ0 - ξ‖ ≤ (2 : ℝ) ^ (rp : ℤ) :=
          (vec_norm_sub_le_max _ _).trans (max_le hξ0_le hξ)
        obtain ⟨d, hd⟩ := exists_cosetRep_approx rp hdiff_le
        have hrepl : ∀ c : Fin 3 → ZMod (2 ^ (2 * rp)),
            psi2 (vecPair (cosetRep rp c) (ξ0 - ξ)) =
              ∏ i : Fin 3, psi2 ((2 : Q2) ^ (-((2 * rp : ℕ) : ℤ)) *
                (((c i).val : ℕ) : Q2) * (((d i).val : ℕ) : Q2)) := by
          intro c
          have hp1 : vecPair (cosetRep rp c) (ξ0 - ξ) =
              vecPair (cosetRep rp c) (cosetRep rp d) +
                vecPair (cosetRep rp c) ((ξ0 - ξ) - cosetRep rp d) := by
            simp only [vecPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
          have hle1 : ‖vecPair (cosetRep rp c) ((ξ0 - ξ) - cosetRep rp d)‖ ≤ 1 := by
            refine norm_finset_sum_le _ _ (by norm_num) fun i _ => ?_
            rw [norm_mul]
            have hci : ‖cosetRep rp c i‖ ≤ (2 : ℝ) ^ (rp : ℤ) := by
              simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
              exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
            calc ‖cosetRep rp c i‖ * ‖((ξ0 - ξ) - cosetRep rp d) i‖
                ≤ (2 : ℝ) ^ (rp : ℤ) * (2 : ℝ) ^ (-(rp : ℤ)) :=
                  mul_le_mul hci ((norm_le_pi_norm _ i).trans hd) (norm_nonneg _) (by positivity)
              _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          rw [hp1, psi2_add, psi2_of_norm_le_one hle1, mul_one]
          have hprod : vecPair (cosetRep rp c) (cosetRep rp d) =
              ∑ i : Fin 3, (2 : Q2) ^ (-((2 * rp : ℕ) : ℤ)) *
                (((c i).val : ℕ) : Q2) * (((d i).val : ℕ) : Q2) := by
            simp only [vecPair, cosetRep]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hp : (2 : Q2) ^ (-(rp : ℤ)) * (2 : Q2) ^ (-(rp : ℤ)) =
                (2 : Q2) ^ (-((2 * rp : ℕ) : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; congr 1; push_cast; ring
            calc _ = ((2 : Q2) ^ (-(rp : ℤ)) * (2 : Q2) ^ (-(rp : ℤ))) *
                  ↑(c i).val * ↑(d i).val := by ring
              _ = _ := by rw [hp]
          rw [hprod, Fin.sum_univ_three, Fin.prod_univ_three, psi2_add, psi2_add]
        simp_rw [hrepl]
        rw [← Fintype.prod_sum (fun i (ci : ZMod (2 ^ (2 * rp))) =>
          psi2 ((2 : Q2) ^ (-((2 * rp : ℕ) : ℤ)) * ((ci.val : ℕ) : Q2) * (((d i).val : ℕ) : Q2)))]
        simp_rw [psi2_zmod_orthog (2 * rp)]
        by_cases hd0 : d = 0
        · subst hd0
          have hcr0 : cosetRep rp (0 : Fin 3 → ZMod (2 ^ (2 * rp))) = 0 := by
            funext i; simp [cosetRep]
          have hclose : ‖ξ - ξ0‖ ≤ (2 : ℝ) ^ (-(rp : ℤ)) := by
            rw [norm_sub_rev]; simpa [hcr0] using hd
          rw [hffp.2 ξ ξ0 hclose, ballInd, if_pos hclose]
          have hprod6 : (∏ _i : Fin 3, if (0 : ZMod (2 ^ (2 * rp))) = 0 then
              (2 : ℂ) ^ (2 * rp) else 0) = (2 : ℂ) ^ (6 * rp) := by
            simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul]
            congr 1; ring
          change (∏ _i : Fin 3, if (0 : ZMod (2 ^ (2 * rp))) = 0 then
              (2 : ℂ) ^ (2 * rp) else 0) * fourier f0 ξ0 = _
          rw [hprod6, mul_one]
        · have hex : ∃ i : Fin 3, d i ≠ 0 := by
            by_contra hall; apply hd0; funext i; by_contra hi; exact hall ⟨i, hi⟩
          rcases hex with ⟨i, hi⟩
          have hp0 : (∏ j : Fin 3, if d j = 0 then (2 : ℂ) ^ (2 * rp) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
          have hfar : ¬ (‖ξ - ξ0‖ ≤ (2 : ℝ) ^ (-(rp : ℤ))) := fun hcl => by
            refine hd0 (cosetRep_unique rp d 0 ?_)
            have hcr0 : cosetRep rp (0 : Fin 3 → ZMod (2 ^ (2 * rp))) = 0 := by
              funext j; simp [cosetRep]
            rw [hcr0, sub_zero]
            have : cosetRep rp d = (ξ0 - ξ) - ((ξ0 - ξ) - cosetRep rp d) := by abel
            rw [this]; exact (vec_norm_sub_le_max _ _).trans
              (max_le (by rwa [norm_sub_rev]) hd)
          rw [hp0, zero_mul, ballInd, if_neg hfar, mul_zero]
      · have hgt : (2 : ℝ) ^ (rp : ℤ) < ‖ξ‖ := lt_of_not_ge hξ
        have hbl : IsLevel rp (ballInd ξ0 (rp : ℤ)) :=
          isLevel_ballInd ξ0 (rp : ℤ) rp hξ0_le (by simp)
        rw [hffp.1 ξ hgt, hbl.1 ξ hgt, mul_zero, mul_zero]
    let coef : ℂ := (2 : ℂ) ^ (6 * rp) * fourier f0 ξ0
    have hcoef : coef ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hfξ0
    have heq : invFourier (ballInd ξ0 (rp : ℤ)) = fun x => coef⁻¹ * P x := by
      have h1 : ballInd ξ0 (rp : ℤ) = fun ξ => coef⁻¹ * fourier P ξ := by
        funext ξ; rw [hfP]; change _ = coef⁻¹ * (coef * _); rw [inv_mul_cancel_left₀ hcoef]
      have h2 : fourier (fun x => coef⁻¹ * P x) = fun ξ => coef⁻¹ * fourier P ξ := by
        funext ξ; simp only [fourier]
        have : (fun x => coef⁻¹ * P x * psi2 (vecPair x ξ)) =
            (fun x => coef⁻¹ * (P x * psi2 (vecPair x ξ))) := by funext x; ring
        rw [this, discInt_smul _ (isSchwartz_mul_psi2 hPS ξ)]
      rw [h1, ← h2, invFourier_fourier (isSchwartz_smul coef⁻¹ hPS)]
    rw [heq]; exact hM_smul coef⁻¹ hPM
  have horbit : ∀ (η : Vec 3) (b : ℤ) (rp : ℕ),
      ‖η‖ = (2 : ℝ) ^ (-b) → r0 ≤ rp →
      inM (invFourier (ballInd η (b + ((rp : ℤ) - a0)))) := by
    intro η b rp hη hrp
    have hηu : ‖((2 : Q2) ^ (-b)) • η‖ = 1 := by
      rw [norm_smul, norm_two_zpow, neg_neg, hη, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    obtain ⟨k1, hk1, hk1eq⟩ := maxGrp_transitive_sphere (by norm_num : 0 < 3) hξ0u
    obtain ⟨k2, hk2, hk2eq⟩ := maxGrp_transitive_sphere (by norm_num : 0 < 3) hηu
    let K : GLm 3 := k2⁻¹ * k1
    have hKm : K ∈ maxGrp 3 := (maxGrp 3).mul_mem ((maxGrp 3).inv_mem hk2) hk1
    have hKmap : Matrix.vecMul (((2 : Q2) ^ (-b)) • η) K.val = ((2 : Q2) ^ (-a0)) • ξ0 := by
      have h2inv : Matrix.vecMul (((2 : Q2) ^ (-b)) • η) (k2⁻¹ : GLm 3).val =
          Pi.single ⟨0, by norm_num⟩ (1 : Q2) := by
        rw [← hk2eq, Matrix.vecMul_vecMul, show k2.val * (k2⁻¹ : GLm 3).val = 1 from k2.val_inv,
          Matrix.vecMul_one]
      simp only [K, Units.val_mul, ← Matrix.vecMul_vecMul, h2inv]; exact hk1eq
    let sc : GLm 3 :=
      { val := ((2 : Q2) ^ (a0 - b)) • (1 : Mat 3)
        inv := ((2 : Q2) ^ (b - a0)) • (1 : Mat 3)
        val_inv := by
          simp [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
        inv_val := by
          simp [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)] }
    let M0 : GLm 3 := sc * K
    let B : GLm 3 :=
      { val := M0.inv.transpose
        inv := M0.val.transpose
        val_inv := by rw [← Matrix.transpose_mul, M0.val_inv, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, M0.inv_val, Matrix.transpose_one] }
    have hBit : B.inv.transpose = M0.val := Matrix.transpose_transpose M0.val
    have hM0η : Matrix.vecMul η M0.val = ξ0 := by
      have : Matrix.vecMul η M0.val =
          ((2 : Q2) ^ a0) • Matrix.vecMul (((2 : Q2) ^ (-b)) • η) K.val := by
        simp only [M0, sc, Units.val_mul, ← Matrix.vecMul_vecMul, Matrix.vecMul_smul,
          Matrix.vecMul_one, Matrix.smul_vecMul, smul_smul,
          ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]
        congr 2
      rw [this, hKmap, smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    have hM0norm : ∀ z : Vec 3, ‖Matrix.vecMul z M0.val‖ = (2 : ℝ) ^ (b - a0) * ‖z‖ := by
      intro z
      simp only [M0, sc, Units.val_mul, ← Matrix.vecMul_vecMul, Matrix.vecMul_smul,
        Matrix.vecMul_one, Matrix.smul_vecMul, norm_smul,
        vecMul_norm_eq_of_maxGrp hKm, norm_two_zpow, neg_sub]
    let h := invFourier (ballInd ξ0 (rp : ℤ))
    have hhM : inM h := hproj rp hrp
    have hhS : IsSchwartz h := isSchwartz_invFourier (isSchwartz_ballInd ξ0 (rp : ℤ))
    have hfB : fourier (fun x => h (Matrix.vecMul x B.val)) =
        fun ξ => ((‖B.val.det‖ : ℝ) : ℂ)⁻¹ * ballInd η (b + ((rp : ℤ) - a0)) ξ := by
      funext ξ
      rw [fourier_comp_gl B hhS ξ, fourier_invFourier (isSchwartz_ballInd ξ0 (rp : ℤ)), hBit]
      congr 1
      have hsub : Matrix.vecMul ξ M0.val - ξ0 = Matrix.vecMul (ξ - η) M0.val := by
        rw [Matrix.sub_vecMul, hM0η]
      have hiff : ‖Matrix.vecMul ξ M0.val - ξ0‖ ≤ (2 : ℝ) ^ (-(rp : ℤ)) ↔
          ‖ξ - η‖ ≤ (2 : ℝ) ^ (-(b + ((rp : ℤ) - a0))) := by
        rw [hsub, hM0norm]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (b - a0) := by positivity
        have hpow : (2 : ℝ) ^ (-(rp : ℤ)) =
            (2 : ℝ) ^ (b - a0) * (2 : ℝ) ^ (-(b + ((rp : ℤ) - a0))) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        rw [hpow, mul_le_mul_iff_right₀ hpos]
      by_cases hc : ‖Matrix.vecMul ξ M0.val - ξ0‖ ≤ (2 : ℝ) ^ (-(rp : ℤ))
      · rw [ballInd, if_pos hc, ballInd, if_pos (hiff.mp hc)]
      · rw [ballInd, if_neg hc, ballInd, if_neg (fun h' => hc (hiff.mpr h'))]
    let cB : ℂ := ((‖B.val.det‖ : ℝ) : ℂ)
    have hcB : cB ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero B))
    have heq : invFourier (ballInd η (b + ((rp : ℤ) - a0))) =
        fun x => cB * h (Matrix.vecMul x B.val) := by
      have hBS : IsSchwartz (fun x => cB * h (Matrix.vecMul x B.val)) :=
        isSchwartz_smul cB (isSchwartz_comp_gl B hhS)
      have hfsc : fourier (fun x => cB * h (Matrix.vecMul x B.val)) =
          ballInd η (b + ((rp : ℤ) - a0)) := by
        funext ξ; simp only [fourier]
        have : (fun x => cB * h (Matrix.vecMul x B.val) * psi2 (vecPair x ξ)) =
            (fun x => cB * (h (Matrix.vecMul x B.val) * psi2 (vecPair x ξ))) := by funext x; ring
        rw [this, discInt_smul cB (isSchwartz_mul_psi2 (isSchwartz_comp_gl B hhS) ξ)]
        change cB * fourier (fun x => h (Matrix.vecMul x B.val)) ξ = _
        rw [hfB, mul_inv_cancel_left₀ hcB]
      rw [← hfsc, invFourier_fourier hBS]
    rw [heq]; exact hM_smul cB (hM_gl B hhM)
  have hinvF_lin : ∀ {ι : Type} (t : Finset ι) (c : ι → ℂ) (H : ι → Vec 3 → ℂ),
      (∀ i ∈ t, IsSchwartz (H i)) →
      (fun x => invFourier (fun ξ => ∑ i ∈ t, c i * H i ξ) x) =
        (fun x => ∑ i ∈ t, c i * invFourier (H i) x) := by
    intro ι t c H hH; funext x
    simp only [invFourier, fourier, Finset.sum_mul]
    rw [discInt_finset_sum t _ fun i hi =>
      isSchwartz_mul_psi2 (isSchwartz_smul (c i) (hH i hi)) (-x)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (fun y => c i * H i y * psi2 (vecPair y (-x))) =
        (fun y => c i * (H i y * psi2 (vecPair y (-x)))) := by funext y; ring
    rw [this, discInt_smul _ (isSchwartz_mul_psi2 (hH i hi) (-x))]
  have hballM : ∀ (s : ℕ) (η : Vec 3),
      ‖η‖ ≤ (2 : ℝ) ^ (s : ℤ) → (2 : ℝ) ^ (-(s : ℤ)) < ‖η‖ →
      inM (invFourier (ballInd η (s : ℤ))) := by
    intro s η hηle hηgt
    have hηne : η ≠ 0 := fun h0 => by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := by positivity
      rw [h0, norm_zero] at hηgt; linarith
    obtain ⟨b, hb, _⟩ := exists_two_zpow_sphere hηne
    have hbs1 : b < (s : ℤ) := by
      rw [hb] at hηgt
      by_contra hge
      have : (2 : ℝ) ^ (-b) ≤ (2 : ℝ) ^ (-(s : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have hbs2 : -b ≤ (s : ℤ) := by
      rw [hb] at hηle
      by_contra hlt
      have : (2 : ℝ) ^ (s : ℤ) < (2 : ℝ) ^ (-b) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      linarith
    let rp : ℕ := max r0 (a0 + ((s : ℤ) - b)).toNat
    have hrp0 : r0 ≤ rp := Nat.le_max_left _ _
    have hsp_ge : (s : ℤ) ≤ b + ((rp : ℤ) - a0) := by
      have : (a0 + ((s : ℤ) - b)).toNat ≤ rp := Nat.le_max_right _ _
      omega
    let sn : ℕ := (b + ((rp : ℤ) - a0)).toNat
    have hsn_eq : (sn : ℤ) = b + ((rp : ℤ) - a0) := Int.toNat_of_nonneg (by omega)
    have hssn : s ≤ sn := by omega
    have hlev : IsLevel sn (ballInd η (s : ℤ)) :=
      isLevel_mono hssn (isLevel_ballInd η (s : ℤ) s hηle (by simp))
    have hdec := level_decomp_ballInd hlev
    have hinv_eq : invFourier (ballInd η (s : ℤ)) = fun x =>
        ∑ c : Fin 3 → ZMod (2 ^ (2 * sn)),
          ballInd η (s : ℤ) (cosetRep sn c) *
            invFourier (ballInd (cosetRep sn c) (sn : ℤ)) x := by
      conv_lhs => rw [hdec]
      exact hinvF_lin Finset.univ _ _ fun c _ => isSchwartz_ballInd _ _
    rw [hinv_eq]
    refine hM_sum Finset.univ _ fun c _ => ?_
    by_cases hcl : ‖cosetRep sn c - η‖ ≤ (2 : ℝ) ^ (-(s : ℤ))
    · have hcn : ‖cosetRep sn c‖ = (2 : ℝ) ^ (-b) := by
        rw [vec_norm_eq_of_sub_lt (by
          rw [hb]; exact hcl.trans_lt
            (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))), hb]
      refine hM_smul _ ?_
      rw [hsn_eq]; exact horbit (cosetRep sn c) b rp hcn hrp0
    · have hzero : (fun x => ballInd η (s : ℤ) (cosetRep sn c) *
          invFourier (ballInd (cosetRep sn c) (sn : ℤ)) x) = 0 := by
        funext x; dsimp only [ballInd]; rw [if_neg hcl, zero_mul]; rfl
      rw [hzero]; exact hM_zero
  have hStepB : ∀ g : Vec 3 → ℂ, IsSchwartz g → discInt g = 0 → inM g := by
    intro g hg hIg
    rcases hg with ⟨s, hs⟩
    have hfs : IsLevel s (fourier g) := isLevel_fourier hs
    have hfg0 : fourier g 0 = 0 := by rw [fourier_zero g, hIg]
    have hdec := level_decomp_ballInd hfs
    have hgeq : g = fun x => ∑ c : Fin 3 → ZMod (2 ^ (2 * s)),
        fourier g (cosetRep s c) * invFourier (ballInd (cosetRep s c) (s : ℤ)) x := by
      calc g = invFourier (fourier g) := (invFourier_fourier ⟨s, hs⟩).symm
        _ = _ := by
            conv_lhs => rw [hdec]
            exact hinvF_lin Finset.univ _ _ fun c _ => isSchwartz_ballInd _ _
    rw [hgeq]
    refine hM_sum Finset.univ _ fun c _ => ?_
    by_cases hc0 : c = 0
    · subst hc0
      have hcr0 : cosetRep s (0 : Fin 3 → ZMod (2 ^ (2 * s))) = 0 := by
        funext i; simp [cosetRep]
      have hz : (fun x : Vec 3 => fourier g (cosetRep s (0 : Fin 3 → ZMod (2 ^ (2 * s)))) *
          invFourier (ballInd (cosetRep s (0 : Fin 3 → ZMod (2 ^ (2 * s)))) (s : ℤ)) x) = 0 := by
        funext x; rw [hcr0, hfg0, zero_mul]; rfl
      rw [hz]; exact hM_zero
    · have hle : ‖cosetRep s c‖ ≤ (2 : ℝ) ^ (s : ℤ) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
          simp only [cosetRep, norm_mul, norm_two_zpow, neg_neg]
          exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _)
      have hgt : (2 : ℝ) ^ (-(s : ℤ)) < ‖cosetRep s c‖ := by
        by_contra hng
        refine hc0 (cosetRep_unique s c 0 ?_)
        have hcr0 : cosetRep s (0 : Fin 3 → ZMod (2 ^ (2 * s))) = 0 := by
          funext i; simp [cosetRep]
        simpa [hcr0] using le_of_not_gt hng
      exact hM_smul _ (hballM s (cosetRep s c) hle hgt)
  -- Step C: produce f2 in inM with discInt f2 ≠ 0, hence all of RepV lies in W
  let c1 : Vec 3 := Pi.single 0 1
  let c2 : Vec 3 := Pi.single 0 2
  let f1 : Vec 3 → ℂ := fun x => ballInd c1 2 x - ballInd c2 2 x
  have hf1S : IsSchwartz f1 := by
    have : f1 = fun x => ballInd c1 2 x + (-1 : ℂ) * ballInd c2 2 x := by funext x; simp [f1]; ring
    rw [this]; exact isSchwartz_add (isSchwartz_ballInd c1 2)
      (isSchwartz_smul (-1) (isSchwartz_ballInd c2 2))
  have hf1I : discInt f1 = 0 := by
    dsimp only [f1]
    rw [discInt_sub (isSchwartz_ballInd c1 2) (isSchwartz_ballInd c2 2),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      discInt_ballInd_nat c1 2, discInt_ballInd_nat c2 2, sub_self]
  obtain ⟨hf1S', hf1W⟩ := hStepB f1 hf1S hf1I
  let τ : GLm 4 := permGL (Equiv.swap (0 : Fin 4) 1)
  let ψ2 : RepV := repPi τ (homogV f1 hf1S')
  have hψ2W : ψ2 ∈ W := hWinv τ _ hf1W
  have hτvm : ∀ v : Vec 4, Matrix.vecMul v τ.val =
      fun j : Fin 4 => v (Equiv.swap (0 : Fin 4) 1 j) := fun v => by
    funext j; rw [permGL_vecMul]; simp
  have hψ2_zero : ∀ v : Vec 4, v 0 = 0 → ψ2.1 v = 0 := by
    intro v hv0
    change ((‖τ.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * homogFun f1 (Matrix.vecMul v τ.val) = 0
    simp only [homogFun, hτvm]
    have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := rfl
    have hs1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := rfl
    rw [hs0]
    by_cases hv1 : v 1 = 0
    · simp [hv1]
    · have hτ0 : Matrix.vecMul v τ.val 0 ≠ 0 := by rw [hτvm]; exact hv1
      rw [if_neg hτ0]
      have hnb1 : ¬ (‖(fun i : Fin 3 => (v 1)⁻¹ * v (Equiv.swap (0 : Fin 4) 1 i.succ)) - c1‖ ≤
          (2 : ℝ) ^ (-2 : ℤ)) := fun h => by
        have h0 := (norm_le_pi_norm _ 0).trans h
        simp only [Pi.sub_apply, Fin.succ_zero_eq_one, hs1, hv0, mul_zero, c1,
          Pi.single_eq_same, zero_sub, norm_neg, norm_one] at h0
        norm_num at h0
      have hnb2 : ¬ (‖(fun i : Fin 3 => (v 1)⁻¹ * v (Equiv.swap (0 : Fin 4) 1 i.succ)) - c2‖ ≤
          (2 : ℝ) ^ (-2 : ℤ)) := fun h => by
        have h0 := (norm_le_pi_norm _ 0).trans h
        simp only [Pi.sub_apply, Fin.succ_zero_eq_one, hs1, hv0, mul_zero, c2,
          Pi.single_eq_same, zero_sub, norm_neg, norm_two_q2] at h0
        norm_num at h0
      dsimp only [f1, ballInd]; rw [if_neg hnb1, if_neg hnb2, sub_self, mul_zero, mul_zero]
  let f2 : Vec 3 → ℂ := dehom ψ2
  have hf2S : IsSchwartz f2 := isSchwartz_dehom hψ2_zero
  have hf2eq : homogV f2 hf2S = ψ2 := Subtype.ext (homogFun_dehom hψ2_zero)
  have hf2M : inM f2 := ⟨hf2S, by rwa [hf2eq]⟩
  let d1 : Vec 3 := Pi.single 0 ((2 : Q2)⁻¹)
  let d2 : Vec 3 := Pi.single 0 ((3 : Q2) * (2 : Q2)⁻¹)
  have hf2_eq : f2 = fun x =>
      ballInd c1 2 x - (256 : ℂ)⁻¹ * (ballInd d1 1 x + ballInd d2 1 x) := by
    funext x
    change ((‖τ.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * homogFun f1 (Matrix.vecMul (Fin.cons 1 x) τ.val) = _
    rw [permGL_det_norm]; simp only [Complex.ofReal_one, one_pow, one_mul, homogFun, hτvm]
    have hswap0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := rfl
    have harg : (fun i : Fin 3 => (x 0)⁻¹ *
        (Fin.cons (1 : Q2) x : Vec 4) (Equiv.swap (0 : Fin 4) 1 i.succ)) =
        fun i : Fin 3 => if i = 0 then (x 0)⁻¹ else (x 0)⁻¹ * x i := by
      funext i
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => simp
      | 1 => rfl
      | 2 => rfl
    simp only [hswap0, Fin.cons_one]
    by_cases hx0 : x 0 = 0
    · have hnc1 : ¬ (‖x - c1‖ ≤ (2 : ℝ) ^ (-2 : ℤ)) := fun h => by
        have := (norm_le_pi_norm _ 0).trans h
        simp [hx0, c1] at this; norm_num at this
      have hnd1 : ¬ (‖x - d1‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h => by
        have := (norm_le_pi_norm _ 0).trans h
        simp [hx0, d1, norm_two_q2] at this; norm_num at this
      have hnd2 : ¬ (‖x - d2‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h => by
        have := (norm_le_pi_norm _ 0).trans h
        have h3 : ‖(3 : Q2)‖ = 1 := norm_natCast_eq_one_of_odd (by norm_num)
        simp [hx0, d2, h3, norm_two_q2] at this; norm_num at this
      have hτ0 : Matrix.vecMul (Fin.cons 1 x) τ.val 0 = 0 := by rw [hτvm]; exact hx0
      rw [if_pos hτ0]; dsimp only [ballInd]
      rw [if_neg hnc1, if_neg hnd1, if_neg hnd2]; norm_num
    · have hτ0 : Matrix.vecMul (Fin.cons 1 x) τ.val 0 ≠ 0 := by rw [hτvm]; exact hx0
      rw [if_neg hτ0]; simp only [harg, f1]
      -- First term: ballInd c1 2
      have hiff1 : ‖(fun i : Fin 3 => if i = 0 then (x 0)⁻¹ else (x 0)⁻¹ * x i) - c1‖ ≤
          (2 : ℝ) ^ (-2 : ℤ) ↔ ‖x - c1‖ ≤ (2 : ℝ) ^ (-2 : ℤ) := by
        have hp2 : (2 : ℝ) ^ (-2 : ℤ) = (4 : ℝ)⁻¹ := by norm_num
        rw [hp2, pi_norm_le_iff_of_nonneg (by positivity),
          pi_norm_le_iff_of_nonneg (by positivity)]
        have h0iff : ‖(x 0)⁻¹ - 1‖ ≤ (4 : ℝ)⁻¹ ↔ ‖x 0 - 1‖ ≤ (4 : ℝ)⁻¹ := by
          constructor <;> intro hh
          · have hn1 : ‖(x 0)⁻¹‖ = 1 :=
              (norm_eq_one_iff_sub_one _).mpr (hh.trans (by norm_num))
            have hxn : ‖x 0‖ = 1 := by rw [norm_inv] at hn1; exact inv_eq_one.mp hn1
            have : x 0 - 1 = -x 0 * ((x 0)⁻¹ - 1) := by field_simp; ring
            rw [this, norm_mul, norm_neg, hxn, one_mul]; exact hh
          · have hxn : ‖x 0‖ = 1 :=
              (norm_eq_one_iff_sub_one _).mpr (hh.trans (by norm_num))
            have : (x 0)⁻¹ - 1 = -(x 0)⁻¹ * (x 0 - 1) := by field_simp; ring
            rw [this, norm_mul, norm_neg, norm_inv, hxn, inv_one, one_mul]; exact hh
        refine ⟨fun hall i => ?_, fun hall i => ?_⟩
        · by_cases hi : i = 0
          · subst hi; simpa [c1] using h0iff.mp (by simpa [c1] using hall 0)
          · have hxn : ‖x 0‖ = 1 := (norm_eq_one_iff_sub_one _).mpr
              ((h0iff.mp (by simpa [c1] using hall 0)).trans (by norm_num))
            have hhi := hall i
            simp only [Pi.sub_apply, if_neg hi, c1, Pi.single_eq_of_ne hi, sub_zero,
              norm_mul, norm_inv, hxn, inv_one, one_mul] at hhi ⊢
            exact hhi
        · by_cases hi : i = 0
          · subst hi; simpa [c1] using h0iff.mpr (by simpa [c1] using hall 0)
          · have hxn : ‖x 0‖ = 1 := (norm_eq_one_iff_sub_one _).mpr
              ((by simpa [c1] using hall 0 : ‖x 0 - 1‖ ≤ (4 : ℝ)⁻¹).trans (by norm_num))
            have hhi := hall i
            simp only [Pi.sub_apply, if_neg hi, c1, Pi.single_eq_of_ne hi, sub_zero,
              norm_mul, norm_inv, hxn, inv_one, one_mul] at hhi ⊢
            exact hhi
      -- Second term: ballInd c2 2 ↔ norm (x 0) = 2 ∧ ‖x 1‖ ≤ 1/2 ∧ ‖x 2‖ ≤ 1/2
      have h0split : ‖(x 0)⁻¹ - 2‖ ≤ (4 : ℝ)⁻¹ ↔
          (‖x 0 - (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹ ∨ ‖x 0 - 3 * (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹) := by
        rw [← norm_eq_half_iff_sub_two, norm_inv]
        have hinv2 : (‖x 0‖⁻¹ = (2 : ℝ)⁻¹) ↔ (‖x 0‖ = 2) :=
          ⟨fun h => inv_injective (by simpa using h), fun h => by rw [h]⟩
        rw [hinv2]
        constructor
        · intro hxn
          have hz1 : ‖(2 : Q2) * x 0‖ = 1 := by rw [norm_mul, norm_two_q2, hxn]; norm_num
          let z : Z2 := ⟨2 * x 0, le_of_eq hz1⟩
          have happ := toZModPow_approx 2 z
          have hlt : (PadicInt.toZModPow 2 z).val < 4 := ZMod.val_lt _
          set cv := (PadicInt.toZModPow 2 z).val
          have hcases : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 := by omega
          rcases hcases with hc | hc | hc | hc
          · exfalso
            have : ‖(2 : Q2) * x 0‖ ≤ (4 : ℝ)⁻¹ := by
              have h0 : ‖(z : Q2) - ((0 : ℕ) : Q2)‖ ≤ (4 : ℝ)⁻¹ := by
                rw [← hc]; exact happ.trans (by norm_num)
              simpa [z] using h0
            linarith
          · left
            have h1 : ‖(2 : Q2) * x 0 - 1‖ ≤ (4 : ℝ)⁻¹ := by
              change ‖(z : Q2) - ((1 : ℕ) : Q2)‖ ≤ _; rw [← hc]
              exact happ.trans (by norm_num)
            have hfac : x 0 - (2 : Q2)⁻¹ = (2 : Q2)⁻¹ * (2 * x 0 - 1) := by field_simp
            rw [hfac, norm_mul, norm_inv, norm_two_q2]; linarith
          · exfalso
            have h1 : ‖(2 : Q2) * x 0 - 2‖ ≤ (4 : ℝ)⁻¹ := by
              have h2c : ((cv : ℕ) : Q2) = 2 := by rw [hc]; norm_num
              have h2a := happ.trans (by norm_num : (2 : ℝ) ^ (-(2 : ℤ)) ≤ (4 : ℝ)⁻¹)
              rwa [h2c] at h2a
            have : ‖(2 : Q2) * x 0‖ = (2 : ℝ)⁻¹ := (norm_eq_half_iff_sub_two _).mpr h1
            linarith
          · right
            have h1 : ‖(2 : Q2) * x 0 - 3‖ ≤ (4 : ℝ)⁻¹ := by
              have h3c : ((cv : ℕ) : Q2) = 3 := by rw [hc]; norm_num
              have h3a := happ.trans (by norm_num : (2 : ℝ) ^ (-(2 : ℤ)) ≤ (4 : ℝ)⁻¹)
              rwa [h3c] at h3a
            have hfac : x 0 - 3 * (2 : Q2)⁻¹ = (2 : Q2)⁻¹ * (2 * x 0 - 3) := by field_simp
            rw [hfac, norm_mul, norm_inv, norm_two_q2]; linarith
        · rintro (hd | hd)
          · have : x 0 = (2 : Q2)⁻¹ + (x 0 - (2 : Q2)⁻¹) := by ring
            have hn : ‖(2 : Q2)⁻¹‖ = 2 := by rw [norm_inv, norm_two_q2]; norm_num
            rw [this, norm_add_eq_left_q2 (by linarith), hn]
          · have : x 0 = 3 * (2 : Q2)⁻¹ + (x 0 - 3 * (2 : Q2)⁻¹) := by ring
            have h3 : ‖(3 : Q2)‖ = 1 := norm_natCast_eq_one_of_odd (by norm_num)
            have hn : ‖(3 : Q2) * (2 : Q2)⁻¹‖ = 2 := by
              rw [norm_mul, h3, norm_inv, norm_two_q2]; norm_num
            rw [this, norm_add_eq_left_q2 (by linarith), hn]
      have hdisj : ¬ (‖x 0 - (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹ ∧ ‖x 0 - 3 * (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹) := by
        rintro ⟨ha, hb⟩
        have hdiff : (1 : Q2) = (x 0 - (2 : Q2)⁻¹) - (x 0 - 3 * (2 : Q2)⁻¹) := by field_simp; ring
        have : ‖(1 : Q2)‖ ≤ (2 : ℝ)⁻¹ := by
          rw [hdiff]; exact (norm_sub_le_max_q2 _ _).trans (max_le ha hb)
        rw [norm_one] at this; norm_num at this
      have hp2 : (2 : ℝ) ^ (-2 : ℤ) = (4 : ℝ)⁻¹ := by norm_num
      have hp1 : (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ := by norm_num
      have hterm1 : ((‖x 0‖ : ℝ) : ℂ) ^ (-8 : ℤ) *
          ballInd c1 2 (fun i : Fin 3 => if i = 0 then (x 0)⁻¹ else (x 0)⁻¹ * x i) =
          ballInd c1 2 x := by
        by_cases hc : ‖x - c1‖ ≤ (2 : ℝ) ^ (-2 : ℤ)
        · have hx01 : ‖x 0‖ = 1 := (norm_eq_one_iff_sub_one _).mpr
            (((norm_le_pi_norm _ 0).trans hc).trans (by norm_num))
          dsimp only [ballInd]; rw [if_pos hc, if_pos (hiff1.mpr hc), hx01]; simp
        · dsimp only [ballInd]; rw [if_neg hc, if_neg (fun h => hc (hiff1.mp h)), mul_zero]
      have hterm2 : ((‖x 0‖ : ℝ) : ℂ) ^ (-8 : ℤ) *
          ballInd c2 2 (fun i : Fin 3 => if i = 0 then (x 0)⁻¹ else (x 0)⁻¹ * x i) =
          (256 : ℂ)⁻¹ * (ballInd d1 1 x + ballInd d2 1 x) := by
        by_cases hc : ‖(fun i : Fin 3 => if i = 0 then (x 0)⁻¹ else (x 0)⁻¹ * x i) - c2‖ ≤
            (2 : ℝ) ^ (-2 : ℤ)
        · have hc0 : ‖(x 0)⁻¹ - 2‖ ≤ (4 : ℝ)⁻¹ := by
            simpa [c2, hp2] using (norm_le_pi_norm _ 0).trans hc
          have hx02 : ‖x 0‖ = 2 := by
            have := (norm_eq_half_iff_sub_two _).mpr hc0
            rw [norm_inv] at this; exact inv_injective (by simpa using this)
          have hrest : ∀ i : Fin 3, i ≠ 0 → ‖x i‖ ≤ (2 : ℝ)⁻¹ := fun i hi => by
            have hhi := (norm_le_pi_norm _ i).trans hc
            simp only [Pi.sub_apply, if_neg hi, c2, Pi.single_eq_of_ne hi, sub_zero,
              norm_mul, norm_inv, hx02, hp2] at hhi
            linarith
          have hpow8 : ((2 : ℝ) : ℂ) ^ (-8 : ℤ) = (256 : ℂ)⁻¹ := by push_cast; norm_num
          rw [ballInd, if_pos hc, hx02, hpow8, mul_one]
          rcases h0split.mp hc0 with hd | hd
          · have hd1x : ‖x - d1‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
              rw [hp1]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
              by_cases hi : i = 0
              · subst hi; simpa [d1] using hd
              · simpa [d1, hi] using hrest i hi
            have hnd2x : ¬ (‖x - d2‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h2 =>
              hdisj ⟨hd, by simpa [d2, hp1] using (norm_le_pi_norm _ 0).trans h2⟩
            dsimp only [ballInd]; rw [if_pos hd1x, if_neg hnd2x]; ring
          · have hd2x : ‖x - d2‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
              rw [hp1]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
              by_cases hi : i = 0
              · subst hi; simpa [d2] using hd
              · simpa [d2, hi] using hrest i hi
            have hnd1x : ¬ (‖x - d1‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h1 =>
              hdisj ⟨by simpa [d1, hp1] using (norm_le_pi_norm _ 0).trans h1, hd⟩
            dsimp only [ballInd]; rw [if_neg hnd1x, if_pos hd2x]; ring
        · have hnd1x : ¬ (‖x - d1‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h1 => hc (by
            have hd : ‖x 0 - (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹ := by
              simpa [d1, hp1] using (norm_le_pi_norm _ 0).trans h1
            have hc0 : ‖(x 0)⁻¹ - 2‖ ≤ (4 : ℝ)⁻¹ := h0split.mpr (Or.inl hd)
            have hx02 : ‖x 0‖ = 2 := by
              have := (norm_eq_half_iff_sub_two _).mpr hc0
              rw [norm_inv] at this; exact inv_injective (by simpa using this)
            rw [hp2]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
            by_cases hi : i = 0
            · subst hi; simpa [c2] using hc0
            · have hxi : ‖x i‖ ≤ (2 : ℝ)⁻¹ := by
                simpa [d1, hi, hp1] using (norm_le_pi_norm _ i).trans h1
              simp only [Pi.sub_apply, if_neg hi, c2, Pi.single_eq_of_ne hi, sub_zero,
                norm_mul, norm_inv, hx02]; linarith)
          have hnd2x : ¬ (‖x - d2‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h2 => hc (by
            have hd : ‖x 0 - 3 * (2 : Q2)⁻¹‖ ≤ (2 : ℝ)⁻¹ := by
              simpa [d2, hp1] using (norm_le_pi_norm _ 0).trans h2
            have hc0 : ‖(x 0)⁻¹ - 2‖ ≤ (4 : ℝ)⁻¹ := h0split.mpr (Or.inr hd)
            have hx02 : ‖x 0‖ = 2 := by
              have := (norm_eq_half_iff_sub_two _).mpr hc0
              rw [norm_inv] at this; exact inv_injective (by simpa using this)
            rw [hp2]; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
            by_cases hi : i = 0
            · subst hi; simpa [c2] using hc0
            · have hxi : ‖x i‖ ≤ (2 : ℝ)⁻¹ := by
                simpa [d2, hi, hp1] using (norm_le_pi_norm _ i).trans h2
              simp only [Pi.sub_apply, if_neg hi, c2, Pi.single_eq_of_ne hi, sub_zero,
                norm_mul, norm_inv, hx02]; linarith)
          dsimp only [ballInd]; rw [if_neg hc, if_neg hnd1x, if_neg hnd2x]; ring
      rw [mul_sub, hterm1, hterm2]
  have hf2I : discInt f2 ≠ 0 := by
    rw [hf2_eq, discInt_sub (isSchwartz_ballInd c1 2)
      (isSchwartz_smul _ (isSchwartz_add (isSchwartz_ballInd d1 1) (isSchwartz_ballInd d2 1))),
      discInt_smul _ (isSchwartz_add (isSchwartz_ballInd d1 1) (isSchwartz_ballInd d2 1)),
      discInt_add (isSchwartz_ballInd d1 1) (isSchwartz_ballInd d2 1),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, discInt_ballInd_nat c1 2,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, discInt_ballInd_nat d1 1, discInt_ballInd_nat d2 1]
    norm_num
  have hallM : ∀ g : Vec 3 → ℂ, IsSchwartz g → inM g := by
    intro g hg
    let q : ℂ := discInt g * (discInt f2)⁻¹
    let g0 : Vec 3 → ℂ := fun x => g x + (-q) * f2 x
    have hg0S : IsSchwartz g0 := isSchwartz_add hg (isSchwartz_smul (-q) hf2S)
    have hg0I : discInt g0 = 0 := by
      rw [discInt_add hg (isSchwartz_smul (-q) hf2S), discInt_smul (-q) hf2S]
      simp [q, mul_assoc, inv_mul_cancel₀ hf2I]
    have hg_eq : g = fun x => g0 x + q * f2 x := by funext x; simp [g0]
    rw [hg_eq]
    exact hM_add (hStepB g0 hg0S hg0I) (hM_smul q hf2M)
  have hV0W : ∀ φ : RepV, (∀ v : Vec 4, v 0 = 0 → φ.1 v = 0) → φ ∈ W := by
    intro φ hφ0
    obtain ⟨hs, hW⟩ := hallM (dehom φ) (isSchwartz_dehom hφ0)
    have : homogV (dehom φ) hs = φ := Subtype.ext (homogFun_dehom hφ0)
    rwa [this] at hW
  -- Partition any φ ∈ RepV into 4 clopen sector pieces
  rw [eq_top_iff]
  intro φ _
  let secCond : Fin 4 → Vec 4 → Prop := fun j v =>
    v ≠ 0 ∧ (∀ i : Fin 4, i < j → ‖v i‖ < ‖v j‖) ∧ (∀ i : Fin 4, j < i → ‖v i‖ ≤ ‖v j‖)
  let piece : Fin 4 → RepV := fun j =>
    ⟨fun v => @ite ℂ (secCond j v) (Classical.propDecidable _) (φ.1 v) 0, by
      refine ⟨by have : ¬ secCond j 0 := fun h => h.1 rfl; simp [this],
        fun t ht v => ?_, fun v hv => ?_⟩
      · have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht
        have hiff : secCond j (t • v) ↔ secCond j v := by
          simp only [secCond, ne_eq, smul_eq_zero, ht, false_or, Pi.smul_apply, smul_eq_mul,
            norm_mul, mul_lt_mul_iff_right₀ htp, mul_le_mul_iff_right₀ htp]
        dsimp only
        by_cases hc : secCond j v
        · rw [if_pos (hiff.mpr hc), if_pos hc, repV_smul φ ht v]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
      · obtain ⟨rφ, hrφ⟩ := φ.2.2.2 v hv
        classical
        obtain ⟨kv, hkv, _⟩ := exists_two_zpow_sphere hv
        let rall : ℕ := Finset.univ.sup fun i : Fin 4 =>
          if v i = 0 then kv.natAbs + 1 else (v i).valuation.natAbs + 1
        let r : ℕ := max rφ rall
        refine ⟨r, fun u hu => ?_⟩
        have hφeq : φ.1 u = φ.1 v := hrφ u (hu.trans
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by have := Nat.le_max_left rφ rall; omega)))
        have hnorm_i : ∀ i : Fin 4,
            (v i ≠ 0 → ‖u i‖ = ‖v i‖) ∧ (v i = 0 → ‖u i‖ < ‖v‖) := fun i => by
          have hui : ‖u i - v i‖ ≤ (2 : ℝ) ^ (-(rall : ℤ)) :=
            ((norm_le_pi_norm (u - v) i).trans hu).trans
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (by have := Nat.le_max_right rφ rall; omega))
          have hsup : (if v i = 0 then kv.natAbs + 1 else (v i).valuation.natAbs + 1) ≤ rall :=
            Finset.le_sup (f := fun l : Fin 4 =>
              if v l = 0 then kv.natAbs + 1 else (v l).valuation.natAbs + 1)
              (Finset.mem_univ i)
          refine ⟨fun hvi => ?_, fun hvi => ?_⟩
          · simp only [if_neg hvi] at hsup
            have hlt : ‖u i - v i‖ < ‖v i‖ := by
              rw [norm_eq_zpow_q2 hvi]
              refine hui.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
              have : (v i).valuation ≤ (((v i).valuation).natAbs : ℤ) := Int.le_natAbs
              omega
            have : u i = v i + (u i - v i) := by ring
            rw [this, norm_add_eq_left_q2 hlt]
          · simp only [if_pos hvi] at hsup
            rw [hkv]
            have hui0 : ‖u i‖ ≤ (2 : ℝ) ^ (-(rall : ℤ)) := by simpa [hvi] using hui
            refine hui0.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
            have : kv ≤ ((kv).natAbs : ℤ) := Int.le_natAbs; omega
        have hvn_eq : ‖u‖ = ‖v‖ := by
          obtain ⟨i0, hi0⟩ := vec_norm_exists_eq hv
          have hvi0 : v i0 ≠ 0 := fun h0 => hv (norm_eq_zero.mp (by simpa [h0] using hi0.symm))
          refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_) ?_
          · by_cases hvi : v i = 0
            · exact le_of_lt ((hnorm_i i).2 hvi)
            · rw [(hnorm_i i).1 hvi]; exact norm_le_pi_norm v i
          · rw [← hi0, ← (hnorm_i i0).1 hvi0]; exact norm_le_pi_norm u i0
        have hu0 : u ≠ 0 := fun h0 => hv (norm_eq_zero.mp (by simpa [h0] using hvn_eq.symm))
        have hjmax : ∀ w : Vec 4, secCond j w → ‖w j‖ = ‖w‖ := fun w hw => by
          refine le_antisymm (norm_le_pi_norm w j)
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
          rcases lt_trichotomy i j with hij | rfl | hij
          · exact le_of_lt (hw.2.1 i hij)
          · exact le_rfl
          · exact hw.2.2 i hij
        have hiff : secCond j u ↔ secCond j v := by
          refine ⟨fun hsu => ⟨hv, fun i hij => ?_, fun i hij => ?_⟩,
            fun hsv => ⟨hu0, fun i hij => ?_, fun i hij => ?_⟩⟩
          · have hvj : v j ≠ 0 := fun h0 =>
              not_lt_of_ge (le_of_eq ((hjmax u hsu).trans hvn_eq).symm) ((hnorm_i j).2 h0)
            rw [← (hnorm_i j).1 hvj]
            by_cases hvi : v i = 0
            · rw [hvi, norm_zero, (hnorm_i j).1 hvj]; exact norm_pos_iff.mpr hvj
            · rw [← (hnorm_i i).1 hvi]; exact hsu.2.1 i hij
          · have hvj : v j ≠ 0 := fun h0 =>
              not_lt_of_ge (le_of_eq ((hjmax u hsu).trans hvn_eq).symm) ((hnorm_i j).2 h0)
            rw [← (hnorm_i j).1 hvj]
            by_cases hvi : v i = 0
            · rw [hvi, norm_zero]; exact norm_nonneg _
            · rw [← (hnorm_i i).1 hvi]; exact hsu.2.2 i hij
          · have hvj_eq : ‖v j‖ = ‖v‖ := hjmax v hsv
            have hvj : v j ≠ 0 := fun h0 => hv (norm_eq_zero.mp (by simpa [h0] using hvj_eq.symm))
            rw [(hnorm_i j).1 hvj]
            by_cases hvi : v i = 0
            · rw [hvj_eq]; exact (hnorm_i i).2 hvi
            · rw [(hnorm_i i).1 hvi]; exact hsv.2.1 i hij
          · have hvj_eq : ‖v j‖ = ‖v‖ := hjmax v hsv
            have hvj : v j ≠ 0 := fun h0 => hv (norm_eq_zero.mp (by simpa [h0] using hvj_eq.symm))
            rw [(hnorm_i j).1 hvj]
            by_cases hvi : v i = 0
            · rw [hvj_eq]; exact le_of_lt ((hnorm_i i).2 hvi)
            · rw [(hnorm_i i).1 hvi]; exact hsv.2.2 i hij
        dsimp only
        by_cases hc : secCond j v
        · rw [if_pos (hiff.mpr hc), if_pos hc, hφeq]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]⟩
  have hpieceW : ∀ j : Fin 4, piece j ∈ W := by
    intro j
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 j
    have hvan : ∀ w : Vec 4, w 0 = 0 → (repPi (permGL σ) (piece j)).1 w = 0 := by
      intro w hw0
      change ((‖(permGL σ).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
        (piece j).1 (Matrix.vecMul w (permGL σ).val) = 0
      have h0j : Matrix.vecMul w (permGL σ).val j = 0 := by
        rw [permGL_vecMul]; simpa [σ] using hw0
      have hnot : ¬ secCond j (Matrix.vecMul w (permGL σ).val) := by
        rintro ⟨hne, hlt, hle⟩
        obtain ⟨i, hi⟩ := vec_norm_exists_eq hne
        have hpos : 0 < ‖Matrix.vecMul w (permGL σ).val i‖ := by
          rw [hi]; exact norm_pos_iff.mpr hne
        rcases lt_trichotomy i j with hij | rfl | hij
        · linarith [hlt i hij, show ‖Matrix.vecMul w (permGL σ).val j‖ = 0 by simp [h0j]]
        · simp [h0j] at hpos
        · linarith [hle i hij, show ‖Matrix.vecMul w (permGL σ).val j‖ = 0 by simp [h0j]]
      have hp0 : (piece j).1 (Matrix.vecMul w (permGL σ).val) = 0 := if_neg hnot
      rw [hp0, mul_zero]
    have hmem := hWinv (permGL σ)⁻¹ _ (hV0W _ hvan)
    rw [← Module.End.mul_apply, ← repPi.map_mul, inv_mul_cancel, repPi.map_one,
      Module.End.one_apply] at hmem
    exact hmem
  have hsum_eq : φ = ∑ j : Fin 4, piece j := by
    apply Subtype.ext; funext v
    have hval : (∑ j : Fin 4, piece j).1 v = ∑ j : Fin 4, (piece j).1 v := by
      simp [Fin.sum_univ_four]
    rw [hval]
    by_cases hv : v = 0
    · have hall0 : ∀ j : Fin 4, (piece j).1 0 = 0 := fun j => if_neg (fun h => h.1 rfl)
      simp [hv, φ.2.1, hall0]
    · classical
      let Smax : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 => ‖v i‖ = ‖v‖
      have hSne : Smax.Nonempty := by
        obtain ⟨i, hi⟩ := vec_norm_exists_eq hv
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let j0 : Fin 4 := Smax.min' hSne
      have hj0m : ‖v j0‖ = ‖v‖ := (Finset.mem_filter.mp (Finset.min'_mem Smax hSne)).2
      have hj0c : secCond j0 v := by
        refine ⟨hv, fun i hij => ?_, fun i _ => by rw [hj0m]; exact norm_le_pi_norm v i⟩
        rw [hj0m]
        refine lt_of_le_of_ne (norm_le_pi_norm v i) fun heq => ?_
        exact not_le_of_gt hij
          (Finset.min'_le Smax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))
      rw [Finset.sum_eq_single j0]
      · exact (if_pos hj0c).symm
      · intro j _ hjj0
        refine if_neg fun hc => ?_
        rcases lt_trichotomy j j0 with hlt | heq | hgt
        · linarith [hc.2.2 j0 hlt, hj0c.2.1 j hlt]
        · exact hjj0 heq
        · linarith [hc.2.1 j0 hgt, hj0c.2.2 j hgt]
      · intro hf; exact absurd (Finset.mem_univ _) hf
  rw [hsum_eq]
  exact Submodule.sum_mem W fun j _ => hpieceW j

/-! ### Section 4: Nonzero `H_0`-invariant linear form via Haar integration on `PGL_2(ℚ_[2])` -/

private def scalarGL2 : Q2ˣ →* GLm 2 where
  toFun t :=
    { val := t.val • (1 : Mat 2)
      inv := t.inv • (1 : Mat 2)
      val_inv := by simp [smul_smul]
      inv_val := by simp [smul_smul] }
  map_one' := by apply Units.ext; simp
  map_mul' a b := by apply Units.ext; simp [smul_smul, mul_comm]

private def centerGL2 : Subgroup (GLm 2) := scalarGL2.range

private lemma centerGL2_normal : centerGL2.Normal := by
  refine ⟨fun z hz g => ?_⟩
  rcases hz with ⟨t, rfl⟩
  refine ⟨t, Units.ext ?_⟩
  simp [scalarGL2]

private lemma centerGL2_isClosed : IsClosed ((centerGL2 : Subgroup (GLm 2)) : Set (GLm 2)) := by
  have heq : ((centerGL2 : Subgroup (GLm 2)) : Set (GLm 2)) =
      {g : GLm 2 | g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1} := by
    ext g
    refine ⟨?_, fun ⟨h01, h10, h00⟩ => ?_⟩
    · rintro ⟨t, rfl⟩; simp [scalarGL2]
    · have hne : g.val 0 0 ≠ 0 := fun h0 => by
        have hdet : g.val.det = 0 := by
          rw [Matrix.det_fin_two, h0, h01, zero_mul, zero_mul, sub_zero]
        exact Matrix.GeneralLinearGroup.det_ne_zero g hdet
      refine ⟨Units.mk0 (g.val 0 0) hne, Units.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalarGL2, h01, h10, h00]
  rw [heq]
  have hent : ∀ i j : Fin 2, Continuous (fun g : GLm 2 => g.val i j) := fun i j =>
    Units.continuous_val.matrix_elem i j
  exact (isClosed_eq (hent 0 1) continuous_const).inter
    ((isClosed_eq (hent 1 0) continuous_const).inter (isClosed_eq (hent 0 0) (hent 1 1)))

private abbrev PGL2 : Type := GLm 2 ⧸ centerGL2

private def vecOfGL2 (a : GLm 2) : Vec 4 :=
  ![a.val 0 0, a.val 0 1, a.val 1 0, a.val 1 1]

private lemma vecOfGL2_ne_zero (a : GLm 2) : vecOfGL2 a ≠ 0 := fun h => by
  have h00 : a.val 0 0 = 0 := congrFun h 0
  have h01 : a.val 0 1 = 0 := congrFun h 1
  have hdet : a.val.det = 0 := by rw [Matrix.det_fin_two, h00, h01]; ring
  exact Matrix.GeneralLinearGroup.det_ne_zero a hdet

private lemma vecOfGL2_diagEmbed (a b : GLm 2) :
    Matrix.vecMul (vecOfGL2 a) (OMA.S_mo_281381.diagEmbed Q2 2 b).val = vecOfGL2 (a * b) := by
  have hent : ∀ i j : Fin 4, (OMA.S_mo_281381.diagEmbed Q2 2 b).val i j =
      OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val i j := fun _ _ => rfl
  funext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hent, vecOfGL2, Units.val_mul]
  have hblk : ∀ x y : Fin 2 ⊕ Fin 2,
      OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val
        (OMA.S_mo_281381.blockIndexEquiv 2 x) (OMA.S_mo_281381.blockIndexEquiv 2 y) =
        Matrix.fromBlocks b.val 0 0 b.val x y := fun x y => by
    simp [OMA.S_mo_281381.diagBlockMatrix]
  have h00 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 0 0 = b.val 0 0 :=
    hblk (Sum.inl 0) (Sum.inl 0)
  have h01 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 0 1 = b.val 0 1 :=
    hblk (Sum.inl 0) (Sum.inl 1)
  have h02 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 0 2 = 0 := hblk (Sum.inl 0) (Sum.inr 0)
  have h03 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 0 3 = 0 := hblk (Sum.inl 0) (Sum.inr 1)
  have h10 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 1 0 = b.val 1 0 :=
    hblk (Sum.inl 1) (Sum.inl 0)
  have h11 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 1 1 = b.val 1 1 :=
    hblk (Sum.inl 1) (Sum.inl 1)
  have h12 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 1 2 = 0 := hblk (Sum.inl 1) (Sum.inr 0)
  have h13 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 1 3 = 0 := hblk (Sum.inl 1) (Sum.inr 1)
  have h20 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 2 0 = 0 := hblk (Sum.inr 0) (Sum.inl 0)
  have h21 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 2 1 = 0 := hblk (Sum.inr 0) (Sum.inl 1)
  have h22 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 2 2 = b.val 0 0 :=
    hblk (Sum.inr 0) (Sum.inr 0)
  have h23 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 2 3 = b.val 0 1 :=
    hblk (Sum.inr 0) (Sum.inr 1)
  have h30 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 3 0 = 0 := hblk (Sum.inr 1) (Sum.inl 0)
  have h31 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 3 1 = 0 := hblk (Sum.inr 1) (Sum.inl 1)
  have h32 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 3 2 = b.val 1 0 :=
    hblk (Sum.inr 1) (Sum.inr 0)
  have h33 : OMA.S_mo_281381.diagBlockMatrix Q2 2 b.val 3 3 = b.val 1 1 :=
    hblk (Sum.inr 1) (Sum.inr 1)
  fin_cases j <;> simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
    h30, h31, h32, h33, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_diagEmbed_two (b : GLm 2) :
    (OMA.S_mo_281381.diagEmbed Q2 2 b).val.det = b.val.det ^ (2 : ℕ) := by
  change (Matrix.reindex (OMA.S_mo_281381.blockIndexEquiv 2)
    (OMA.S_mo_281381.blockIndexEquiv 2) (Matrix.fromBlocks b.val 0 0 b.val)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, sq]

private def phiGL2 (φ : RepV) (a : GLm 2) : ℂ :=
  ((‖a.val.det‖ : ℝ) : ℂ) ^ (4 : ℕ) * φ.1 (vecOfGL2 a)

private lemma phiGL2_center (φ : RepV) (a : GLm 2) (t : Q2ˣ) :
    phiGL2 φ (a * scalarGL2 t) = phiGL2 φ a := by
  have ht : (t : Q2) ≠ 0 := t.ne_zero
  have hv : vecOfGL2 (a * scalarGL2 t) = (t : Q2) • vecOfGL2 a := by
    funext j; fin_cases j <;> simp [vecOfGL2, scalarGL2]
  have hd : (a * scalarGL2 t).val.det = (t : Q2) ^ (2 : ℕ) * a.val.det := by
    simp [scalarGL2]
  simp only [phiGL2, hv, hd, φ.2.2.1 (t : Q2) ht, norm_mul, norm_pow, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have htn : ((‖(t : Q2)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
  have hcancel : (((‖(t : Q2)‖ : ℝ) : ℂ) ^ (2 : ℕ)) ^ (4 : ℕ) *
      ((‖(t : Q2)‖ : ℝ) : ℂ) ^ (-8 : ℤ) = 1 := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ htn]; simp
  calc ((((‖(t : Q2)‖ : ℝ) : ℂ) ^ 2 * ↑‖a.val.det‖) ^ 4) *
        (↑‖(t : Q2)‖ ^ (-8 : ℤ) * φ.1 (vecOfGL2 a))
      = ((↑‖(t : Q2)‖ ^ 2) ^ 4 * ↑‖(t : Q2)‖ ^ (-8 : ℤ)) *
        (↑‖a.val.det‖ ^ 4 * φ.1 (vecOfGL2 a)) := by ring
    _ = _ := by rw [hcancel, one_mul]

private lemma phiGL2_continuous (φ : RepV) : Continuous (phiGL2 φ) := by
  refine Continuous.mul ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      (continuous_norm.comp (Continuous.matrix_det Units.continuous_val))).pow 4)
  · have hvcont : Continuous vecOfGL2 := by
      rw [continuous_pi_iff]; intro j
      have hent : ∀ a b : Fin 2, Continuous (fun g : GLm 2 => g.val a b) := fun a b =>
        Units.continuous_val.matrix_elem a b
      fin_cases j <;> simpa [vecOfGL2] using hent _ _
    rw [continuous_iff_continuousAt]; intro a
    obtain ⟨r, hr⟩ := φ.2.2.2 (vecOfGL2 a) (vecOfGL2_ne_zero a)
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    have hopen : IsOpen {g : GLm 2 | ‖vecOfGL2 g - vecOfGL2 a‖ < (2 : ℝ) ^ (-(r : ℤ))} :=
      isOpen_lt (continuous_norm.comp (hvcont.sub continuous_const)) continuous_const
    have ha_mem : a ∈ {g : GLm 2 | ‖vecOfGL2 g - vecOfGL2 a‖ < (2 : ℝ) ^ (-(r : ℤ))} := by
      change ‖vecOfGL2 a - vecOfGL2 a‖ < _; rw [sub_self, norm_zero]; positivity
    filter_upwards [hopen.mem_nhds ha_mem] with g hg
    exact (hr (vecOfGL2 g) (le_of_lt hg)).symm

private lemma phiGL2_diagEmbed (φ : RepV) (b a : GLm 2) :
    phiGL2 (repPi (OMA.S_mo_281381.diagEmbed Q2 2 b) φ) a = phiGL2 φ (a * b) := by
  change ((‖a.val.det‖ : ℝ) : ℂ) ^ (4 : ℕ) *
    (((‖(OMA.S_mo_281381.diagEmbed Q2 2 b).val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) *
      φ.1 (Matrix.vecMul (vecOfGL2 a) (OMA.S_mo_281381.diagEmbed Q2 2 b).val)) =
    ((‖(a * b).val.det‖ : ℝ) : ℂ) ^ (4 : ℕ) * φ.1 (vecOfGL2 (a * b))
  rw [det_diagEmbed_two, vecOfGL2_diagEmbed, Units.val_mul, Matrix.det_mul, norm_mul, norm_pow]
  push_cast; ring

private lemma phiGL2_sphVec_left_k2 {k : GLm 2} (hk : k ∈ maxGrp 2) (a : GLm 2) :
    phiGL2 sphVec (k * a) = phiGL2 sphVec a := by
  have hnorm_le : ∀ {k' : GLm 2}, k' ∈ maxGrp 2 → ∀ g : GLm 2,
      ‖vecOfGL2 (k' * g)‖ ≤ ‖vecOfGL2 g‖ := by
    intro k' hk' g
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have hbd : ∀ r c : Fin 2, ‖(k' * g).val r c‖ ≤ ‖vecOfGL2 g‖ := fun r c => by
      simp only [Units.val_mul, Matrix.mul_apply]
      refine norm_finset_sum_le _ _ (norm_nonneg _) fun l _ => ?_
      rw [norm_mul]
      have hgl : ‖g.val l c‖ ≤ ‖vecOfGL2 g‖ := by
        fin_cases l <;> fin_cases c
        · simpa [vecOfGL2] using norm_le_pi_norm (vecOfGL2 g) 0
        · simpa [vecOfGL2] using norm_le_pi_norm (vecOfGL2 g) 1
        · simpa [vecOfGL2] using norm_le_pi_norm (vecOfGL2 g) 2
        · simpa [vecOfGL2] using norm_le_pi_norm (vecOfGL2 g) 3
      calc ‖k'.val r l‖ * ‖g.val l c‖ ≤ 1 * ‖vecOfGL2 g‖ :=
            mul_le_mul (hk'.1 r l) hgl (norm_nonneg _) (by norm_num)
        _ = ‖vecOfGL2 g‖ := one_mul _
    fin_cases j <;> simpa [vecOfGL2] using hbd _ _
  have hveq : ‖vecOfGL2 (k * a)‖ = ‖vecOfGL2 a‖ :=
    le_antisymm (hnorm_le hk a) (by
      simpa using hnorm_le ((maxGrp 2).inv_mem hk) (k * a))
  simp only [phiGL2, Units.val_mul, Matrix.det_mul, norm_mul, hk.2, one_mul,
    sphVec, if_neg (vecOfGL2_ne_zero (k * a)), if_neg (vecOfGL2_ne_zero a), hveq]

private def phiBar (φ : RepV) : PGL2 → ℂ :=
  Quotient.lift (phiGL2 φ) fun a b hab => by
    have hmem : a⁻¹ * b ∈ centerGL2 := QuotientGroup.leftRel_apply.mp hab
    rcases hmem with ⟨t, ht⟩
    have hb : b = a * scalarGL2 t := by rw [ht, mul_inv_cancel_left]
    rw [hb, phiGL2_center]

private lemma phiBar_continuous (φ : RepV) : Continuous (phiBar φ) :=
  continuous_quot_lift _ (phiGL2_continuous φ)

private def upperGL2 (d : ℤ) (w : Q2) : GLm 2 where
  val := !![(2 : Q2) ^ d, w; 0, 1]
  inv := !![(2 : Q2) ^ (-d), -((2 : Q2) ^ (-d)) * w; 0, 1]
  val_inv := by
    ext i j
    have h1 : (2 : Q2) ^ d * (2 : Q2) ^ (-d) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    have h01 : (2 : Q2) ^ d * (-((2 : Q2) ^ (-d)) * w) + w = 0 := by
      linear_combination -w * h1
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply]
    · simpa using h1
    · simpa using h01
    · simp
    · simp
  inv_val := by
    ext i j
    have h1 : (2 : Q2) ^ (-d) * (2 : Q2) ^ d = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply]
    · simpa using h1
    · simp
    · simp
    · simp

private def repW (m : ℕ) (c : Fin (2 ^ m)) : Q2 :=
  if m = 0 then 0
  else if c.val % 2 = 1 then (2 : Q2) ^ (-(m : ℤ)) * ((c.val : ℕ) : Q2)
  else (2 : Q2) ^ (-(m : ℤ))

private lemma repW_norm (m : ℕ) (c : Fin (2 ^ m)) :
    (m = 0 → ‖repW m c‖ = 0) ∧ (m ≠ 0 → ‖repW m c‖ = (2 : ℝ) ^ (m : ℤ)) := by
  refine ⟨fun hm => by simp [repW, hm], fun hm => ?_⟩
  simp only [repW, if_neg hm]
  split_ifs with hodd
  · rw [norm_mul, norm_two_zpow, neg_neg, norm_natCast_eq_one_of_odd hodd, mul_one]
  · rw [norm_two_zpow, neg_neg]

private lemma gl2_iwasawa_cover (g : GLm 2) :
    ∃ (d : ℤ) (m : ℕ) (c : Fin (2 ^ m)) (k : GLm 2) (t : Q2ˣ),
      k ∈ maxGrp 2 ∧ g = k * upperGL2 d (repW m c) * scalarGL2 t := by
  -- First find k1 ∈ maxGrp 2 with (k1 * g) lower-left entry = 0
  have hcol0 : g.val 0 0 ≠ 0 ∨ g.val 1 0 ≠ 0 := by
    by_contra hno
    have h0 : g.val 0 0 = 0 := by tauto
    have h1 : g.val 1 0 = 0 := by tauto
    have hdet : g.val.det = 0 := by rw [Matrix.det_fin_two, h0, h1]; ring
    exact Matrix.GeneralLinearGroup.det_ne_zero g hdet
  have htri : ∃ k1 ∈ maxGrp 2, (k1 * g).val 1 0 = 0 := by
    by_cases hle : ‖g.val 1 0‖ ≤ ‖g.val 0 0‖
    · by_cases h10 : g.val 1 0 = 0
      · exact ⟨1, (maxGrp 2).one_mem, by simp [h10]⟩
      · have h00 : g.val 0 0 ≠ 0 := fun h => h10 (norm_eq_zero.mp (by simpa [h] using hle))
        let q : Q2 := -(g.val 1 0 * (g.val 0 0)⁻¹)
        have hq : ‖q‖ ≤ 1 := by
          rw [norm_neg, norm_mul, norm_inv]
          exact mul_inv_le_one_of_le₀ hle (norm_nonneg _)
        let k1 : GLm 2 :=
          { val := !![1, 0; q, 1], inv := !![1, 0; -q, 1],
            val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp,
            inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp }
        have hk1 : k1 ∈ maxGrp 2 := by
          refine ⟨fun i j => ?_, by simp [k1, Matrix.det_fin_two]⟩
          fin_cases i <;> fin_cases j <;> simp [k1, hq]
        refine ⟨k1, hk1, ?_⟩
        change (!![1, 0; q, 1] * g.val) 1 0 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, q, inv_mul_cancel_right₀ h00]
    · have hlt : ‖g.val 0 0‖ < ‖g.val 1 0‖ := lt_of_not_ge hle
      have h10 : g.val 1 0 ≠ 0 := fun h => by simp [h] at hlt; linarith [norm_nonneg (g.val 0 0)]
      let q : Q2 := -(g.val 0 0 * (g.val 1 0)⁻¹)
      have hq : ‖q‖ ≤ 1 := by
        rw [norm_neg, norm_mul, norm_inv]
        exact mul_inv_le_one_of_le₀ (le_of_lt hlt) (norm_nonneg _)
      let k1 : GLm 2 :=
        { val := !![0, 1; 1, q], inv := !![-q, 1; 1, 0],
          val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp,
          inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp }
      have hk1 : k1 ∈ maxGrp 2 := by
        refine ⟨fun i j => ?_, by simp [k1, Matrix.det_fin_two]⟩
        fin_cases i <;> fin_cases j <;> simp [k1, hq]
      refine ⟨k1, hk1, ?_⟩
      change (!![0, 1; 1, q] * g.val) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, q, inv_mul_cancel_right₀ h10]
  obtain ⟨k1, hk1, h10⟩ := htri
  set b := k1 * g
  have hbdet : b.val.det = b.val 0 0 * b.val 1 1 := by
    rw [Matrix.det_fin_two, h10]; ring
  have hb00 : b.val 0 0 ≠ 0 := fun h0 =>
    Matrix.GeneralLinearGroup.det_ne_zero b (by rw [hbdet, h0, zero_mul])
  have hb11 : b.val 1 1 ≠ 0 := fun h0 =>
    Matrix.GeneralLinearGroup.det_ne_zero b (by rw [hbdet, h0, mul_zero])
  let t : Q2ˣ := Units.mk0 (b.val 1 1) hb11
  obtain ⟨d, u, hu, hratio⟩ := exists_two_zpow_unit (mul_ne_zero hb00 (inv_ne_zero hb11))
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  let w : Q2 := u⁻¹ * (b.val 0 1 * (b.val 1 1)⁻¹)
  -- Approximate w mod Z2 by repW m c
  have hwrep : ∃ (m : ℕ) (c : Fin (2 ^ m)), ‖w - repW m c‖ ≤ 1 := by
    by_cases hw1 : ‖w‖ ≤ 1
    · exact ⟨0, ⟨0, by norm_num⟩, by simpa [repW] using hw1⟩
    · have hwgt : 1 < ‖w‖ := lt_of_not_ge hw1
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hwgt; linarith
      have hwn := norm_eq_zpow_q2 hw0
      have hvneg : -w.valuation ≥ 1 := by
        rw [hwn] at hwgt
        by_contra hle
        have : (2 : ℝ) ^ (-w.valuation) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      let m : ℕ := (-w.valuation).toNat
      have hm_eq : (m : ℤ) = -w.valuation := Int.toNat_of_nonneg (by omega)
      have hm_ne : m ≠ 0 := by omega
      have hzun : ‖(2 : Q2) ^ (m : ℤ) * w‖ = 1 := by
        rw [norm_mul, norm_two_zpow, hwn, hm_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      let z : Z2 := ⟨(2 : Q2) ^ (m : ℤ) * w, le_of_eq hzun⟩
      let cz := PadicInt.toZModPow m z
      have happ := toZModPow_approx m z
      have hodd : cz.val % 2 = 1 := by
        by_contra hne
        have hev : cz.val % 2 = 0 := by omega
        have hcz : ‖((cz.val : ℕ) : Q2)‖ ≤ (2 : ℝ)⁻¹ := norm_natCast_le_half_of_even hev
        have hhalf : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ)⁻¹ := by
          calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            _ = (2 : ℝ)⁻¹ := by norm_num
        have heq : (z : Q2) = ((z : Q2) - ↑cz.val) + ↑cz.val := by ring
        have : ‖(z : Q2)‖ ≤ (2 : ℝ)⁻¹ := by
          rw [heq]; exact (norm_add_le_max_q2 _ _).trans (max_le (happ.trans hhalf) hcz)
        change ‖(2 : Q2) ^ (m : ℤ) * w‖ ≤ (2 : ℝ)⁻¹ at this
        linarith
      let c : Fin (2 ^ m) := ⟨cz.val, ZMod.val_lt cz⟩
      refine ⟨m, c, ?_⟩
      have hrep : repW m c = (2 : Q2) ^ (-(m : ℤ)) * ((cz.val : ℕ) : Q2) := by
        simp [repW, hm_ne, c, hodd]
      have hfac : w - repW m c = (2 : Q2) ^ (-(m : ℤ)) * ((z : Q2) - ((cz.val : ℕ) : Q2)) := by
        rw [hrep]; change _ = (2 : Q2) ^ (-(m : ℤ)) * ((2 : Q2) ^ (m : ℤ) * w - ↑cz.val)
        rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
      rw [hfac, norm_mul, norm_two_zpow, neg_neg]
      calc (2 : ℝ) ^ (m : ℤ) * ‖(z : Q2) - ↑cz.val‖
          ≤ (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left happ (by positivity)
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  obtain ⟨m, c, hwc⟩ := hwrep
  set z0 : Q2 := w - repW m c
  let k2 : GLm 2 :=
    { val := !![u, u * z0; 0, 1]
      inv := !![u⁻¹, -z0; 0, 1]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hu0]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hu0, ← mul_assoc] }
  have hk2 : k2 ∈ maxGrp 2 := by
    refine ⟨fun i j => ?_, by simp [k2, Matrix.det_fin_two, hu]⟩
    fin_cases i <;> fin_cases j <;> simp [k2, hu, hwc]
  refine ⟨d, m, c, k1⁻¹ * k2, t,
    (maxGrp 2).mul_mem ((maxGrp 2).inv_mem hk1) hk2, ?_⟩
  have hbeq : b = k2 * upperGL2 d (repW m c) * scalarGL2 t := by
    apply Units.ext; ext i j
    have h00 : u * (2 : Q2) ^ d * b.val 1 1 = b.val 0 0 := by
      rw [mul_comm u, ← hratio, inv_mul_cancel_right₀ hb11]
    have h01 : (u * repW m c + u * z0) * b.val 1 1 = b.val 0 1 := by
      have : u * repW m c + u * z0 = u * w := by simp [z0]; ring
      rw [this]; simp [w, mul_inv_cancel_left₀ hu0, inv_mul_cancel_right₀ hb11]
    fin_cases i <;> fin_cases j <;>
      simp [k2, upperGL2, scalarGL2, t, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10]
  calc g = k1⁻¹ * b := by simp [b]
    _ = k1⁻¹ * k2 * upperGL2 d (repW m c) * scalarGL2 t := by rw [hbeq]; group

private lemma phiGL2_sphVec_upper_le (d : ℤ) (m : ℕ) (c : Fin (2 ^ m)) :
    ‖phiGL2 sphVec (upperGL2 d (repW m c))‖ ≤
      (2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ)) := by
  have hdet : ‖(upperGL2 d (repW m c)).val.det‖ = (2 : ℝ) ^ (-d) := by
    have hd : (upperGL2 d (repW m c)).val.det = (2 : Q2) ^ d := by
      simp [upperGL2, Matrix.det_fin_two]
    rw [hd, norm_two_zpow]
  set v := vecOfGL2 (upperGL2 d (repW m c))
  have hv_ge1 : (2 : ℝ) ^ (-d) ≤ ‖v‖ := by
    have h0 := norm_le_pi_norm v 0
    have hv0 : v 0 = (2 : Q2) ^ d := rfl
    rwa [hv0, norm_two_zpow] at h0
  have hv_ge2 : (2 : ℝ) ^ (m : ℤ) ≤ ‖v‖ := by
    by_cases hm : m = 0
    · subst hm; simpa [v, vecOfGL2, upperGL2] using norm_le_pi_norm v 3
    · have := (repW_norm m c).2 hm
      simpa [v, vecOfGL2, upperGL2, this] using norm_le_pi_norm v 1
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_ge1
  have hval : ‖phiGL2 sphVec (upperGL2 d (repW m c))‖ =
      (2 : ℝ) ^ (-4 * d) * ‖v‖ ^ (-8 : ℤ) := by
    unfold phiGL2
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hdet]
    have hsv : ‖sphVec.1 v‖ = ‖v‖ ^ (-8 : ℤ) := by
      change ‖@ite ℂ (v = 0) (Classical.propDecidable _) 0 (((‖v‖ : ℝ) : ℂ) ^ (-8 : ℤ))‖ = _
      rw [if_neg (vecOfGL2_ne_zero _), norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    rw [hsv]; congr 1
    rw [← zpow_natCast ((2 : ℝ) ^ (-d)), ← zpow_mul]; congr 1; ring
  rw [hval]
  have hmax : max ((2 : ℝ) ^ (-d)) ((2 : ℝ) ^ (m : ℤ)) ≤ ‖v‖ := max_le hv_ge1 hv_ge2
  by_cases hdm : -d ≤ (m : ℤ)
  · have hv8 : ‖v‖ ^ (-8 : ℤ) ≤ (2 : ℝ) ^ (-8 * (m : ℤ)) := by
      have h1 : ((2 : ℝ) ^ (m : ℤ)) ^ (8 : ℕ) ≤ ‖v‖ ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hv_ge2 8
      have h2 : (‖v‖ ^ (8 : ℕ))⁻¹ ≤ (((2 : ℝ) ^ (m : ℤ)) ^ (8 : ℕ))⁻¹ :=
        inv_anti₀ (by positivity) h1
      calc ‖v‖ ^ (-8 : ℤ) = (‖v‖ ^ (8 : ℕ))⁻¹ := by simp
        _ ≤ (((2 : ℝ) ^ (m : ℤ)) ^ (8 : ℕ))⁻¹ := h2
        _ = (2 : ℝ) ^ (-8 * (m : ℤ)) := by
            rw [← zpow_natCast ((2 : ℝ) ^ (m : ℤ)), ← zpow_mul, ← zpow_neg]; congr 1; ring
    calc (2 : ℝ) ^ (-4 * d) * ‖v‖ ^ (-8 : ℤ)
        ≤ (2 : ℝ) ^ (-4 * d) * (2 : ℝ) ^ (-8 * (m : ℤ)) :=
          mul_le_mul_of_nonneg_left hv8 (by positivity)
      _ = (2 : ℝ) ^ (-4 * d - 8 * (m : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      _ ≤ (2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
            rcases le_total 0 d with hd | hd
            · rw [abs_of_nonneg hd]; omega
            · rw [abs_of_nonpos hd]; omega)
  · have hv8 : ‖v‖ ^ (-8 : ℤ) ≤ (2 : ℝ) ^ (8 * d) := by
      have h1 : ((2 : ℝ) ^ (-d)) ^ (8 : ℕ) ≤ ‖v‖ ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hv_ge1 8
      have h2 : (‖v‖ ^ (8 : ℕ))⁻¹ ≤ (((2 : ℝ) ^ (-d)) ^ (8 : ℕ))⁻¹ :=
        inv_anti₀ (by positivity) h1
      calc ‖v‖ ^ (-8 : ℤ) = (‖v‖ ^ (8 : ℕ))⁻¹ := by simp
        _ ≤ (((2 : ℝ) ^ (-d)) ^ (8 : ℕ))⁻¹ := h2
        _ = (2 : ℝ) ^ (8 * d) := by
            rw [← zpow_natCast ((2 : ℝ) ^ (-d)), ← zpow_mul, ← zpow_neg]; congr 1; ring
    calc (2 : ℝ) ^ (-4 * d) * ‖v‖ ^ (-8 : ℤ)
        ≤ (2 : ℝ) ^ (-4 * d) * (2 : ℝ) ^ (8 * d) :=
          mul_le_mul_of_nonneg_left hv8 (by positivity)
      _ = (2 : ℝ) ^ (4 * d) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
            have hd : d < 0 := by omega
            rw [abs_of_neg hd]; omega)

private lemma gl2_secondCountable : SecondCountableTopology (GLm 2) := by
  have _ : SecondCountableTopology (Mat 2) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → Q2); infer_instance
  have _ : SecondCountableTopology (Mat 2)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

private lemma repPi_hasDiagPeriod :
    Nontrivial (OMA.S_mo_281381.invariantLinearForms
      (OMA.S_mo_281381.diagSubgroup Q2 2) repPi) := by
  let _ : centerGL2.Normal := centerGL2_normal
  have _ : IsClosed ((centerGL2 : Subgroup (GLm 2)) : Set (GLm 2)) := centerGL2_isClosed
  have _ : T3Space PGL2 := inferInstance
  have _ : SecondCountableTopology (GLm 2) := gl2_secondCountable
  have hopen_mk : IsOpenMap (QuotientGroup.mk : GLm 2 → PGL2) :=
    QuotientGroup.isOpenMap_coe
  have hqmap : IsOpenQuotientMap (QuotientGroup.mk : GLm 2 → PGL2) :=
    ⟨QuotientGroup.mk_surjective, continuous_quot_mk, hopen_mk⟩
  have _ : SecondCountableTopology PGL2 := by
    obtain ⟨B, hBcnt, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis (GLm 2)
    refine ⟨⟨(Set.image (QuotientGroup.mk : GLm 2 → PGL2)) '' B, hBcnt.image _,
      (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
    · rintro _ ⟨U, hUB, rfl⟩; exact hopen_mk U (hBbasis.isOpen hUB)
    · intro q V hqV hVopen
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      obtain ⟨U, hUB, hgU, hUV⟩ :=
        hBbasis.exists_subset_of_mem_open hqV (hVopen.preimage continuous_quot_mk)
      exact ⟨_, ⟨U, hUB, rfl⟩, ⟨g, hgU, rfl⟩, Set.image_subset_iff.mpr hUV⟩
  have _ : WeaklyLocallyCompactSpace (GLm 2) := by
    refine ⟨fun g => ?_⟩
    refine ⟨(g * ·) '' ((maxGrp 2 : Subgroup (GLm 2)) : Set (GLm 2)),
      (isCompact_maxGrp 2).image (continuous_const_mul g), ?_⟩
    exact (isOpenMap_mul_left g _ (isOpen_maxGrp 2)).mem_nhds
      ⟨1, (maxGrp 2).one_mem, mul_one g⟩
  have _ : WeaklyLocallyCompactSpace PGL2 := hqmap.weaklyLocallyCompactSpace
  have _ : LocallyCompactSpace PGL2 := inferInstance
  let _ : MeasurableSpace PGL2 := borel PGL2
  have _ : BorelSpace PGL2 := ⟨rfl⟩
  let Kset : Set PGL2 := QuotientGroup.mk '' ((maxGrp 2 : Subgroup (GLm 2)) : Set (GLm 2))
  have hK_comp : IsCompact Kset := (isCompact_maxGrp 2).image QuotientGroup.continuous_mk
  have hK_open : IsOpen Kset := hopen_mk _ (isOpen_maxGrp 2)
  have hK_one : (1 : PGL2) ∈ Kset := ⟨1, (maxGrp 2).one_mem, rfl⟩
  let Kpos : TopologicalSpace.PositiveCompacts PGL2 :=
    ⟨⟨Kset, hK_comp⟩, by rw [hK_open.interior_eq]; exact ⟨1, hK_one⟩⟩
  let μ : MeasureTheory.Measure PGL2 := MeasureTheory.Measure.haarMeasure Kpos
  have _ : MeasureTheory.Measure.IsHaarMeasure μ :=
    MeasureTheory.Measure.isHaarMeasure_haarMeasure Kpos
  have hμK : μ Kset = 1 := MeasureTheory.Measure.haarMeasure_self
  -- Prove Integrable (fun y : PGL2 => phiBar sphVec y⁻¹) μ
  have hint_sph : MeasureTheory.Integrable (fun y : PGL2 => phiBar sphVec y⁻¹) μ := by
    have hcont : Continuous (fun y : PGL2 => phiBar sphVec y⁻¹) :=
      (phiBar_continuous sphVec).comp continuous_inv
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    change (∫⁻ y : PGL2, ‖phiBar sphVec y⁻¹‖ₑ ∂μ) < ⊤
    let Idx : Type := Σ (d : ℤ) (m : ℕ), Fin (2 ^ m)
    have _ : Countable Idx := inferInstance
    let cell : Idx → Set PGL2 := fun idx =>
      ((QuotientGroup.mk (upperGL2 idx.1 (repW idx.2.1 idx.2.2)) : PGL2)⁻¹ * ·) '' Kset
    have hcov : (Set.univ : Set PGL2) ⊆ ⋃ idx : Idx, cell idx := by
      intro y _
      obtain ⟨g, hg_rep⟩ := Quotient.exists_rep (y⁻¹ : PGL2)
      obtain ⟨d, m, c, k, t, hk, hg⟩ := gl2_iwasawa_cover g
      refine Set.mem_iUnion.mpr ⟨⟨d, m, c⟩, ?_⟩
      have hyinv : (y⁻¹ : PGL2) =
          (QuotientGroup.mk k : PGL2) * QuotientGroup.mk (upperGL2 d (repW m c)) := by
        rw [← hg_rep]; change (QuotientGroup.mk g : PGL2) = _
        rw [hg]
        let proj : GLm 2 →* PGL2 := QuotientGroup.mk' centerGL2
        change proj (k * upperGL2 d (repW m c) * scalarGL2 t) =
          proj k * proj (upperGL2 d (repW m c))
        have ht1 : proj (scalarGL2 t) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩
        rw [map_mul, map_mul, ht1, mul_one]
      have hy : y = (QuotientGroup.mk (upperGL2 d (repW m c)) : PGL2)⁻¹ *
          QuotientGroup.mk k⁻¹ := by
        have := congrArg Inv.inv hyinv
        rw [inv_inv, mul_inv_rev] at this
        exact this
      exact ⟨QuotientGroup.mk k⁻¹, ⟨k⁻¹, (maxGrp 2).inv_mem hk, rfl⟩, hy.symm⟩
    have hcell_meas : ∀ idx : Idx, μ (cell idx) = 1 := fun idx => by
      have hpre : cell idx =
          ((QuotientGroup.mk (upperGL2 idx.1 (repW idx.2.1 idx.2.2)) : PGL2) * ·) ⁻¹' Kset := by
        ext y; simp [cell]
      rw [hpre, MeasureTheory.measure_preimage_mul, hμK]
    have hcell_bound : ∀ (idx : Idx),
        ∫⁻ y in cell idx, ‖phiBar sphVec y⁻¹‖ₑ ∂μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-2 * |idx.1| - 2 * (idx.2.1 : ℤ))) := by
      intro ⟨d, m, c⟩
      have hpt : ∀ y ∈ cell ⟨d, m, c⟩,
          ‖phiBar sphVec y⁻¹‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ))) := by
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        have hinv : (((QuotientGroup.mk (upperGL2 d (repW m c)) : PGL2)⁻¹ *
            QuotientGroup.mk k)⁻¹) =
            QuotientGroup.mk (k⁻¹ * upperGL2 d (repW m c)) := by
          rw [mul_inv_rev, inv_inv]; rfl
        rw [hinv]
        change ‖phiGL2 sphVec (k⁻¹ * upperGL2 d (repW m c))‖ₑ ≤ _
        rw [phiGL2_sphVec_left_k2 ((maxGrp 2).inv_mem hk), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (phiGL2_sphVec_upper_le d m c)
      calc ∫⁻ y in cell ⟨d, m, c⟩, ‖phiBar sphVec y⁻¹‖ₑ ∂μ
          ≤ ∫⁻ _y in cell ⟨d, m, c⟩,
              ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ))) ∂μ :=
            MeasureTheory.setLIntegral_mono'
              (isOpenMap_mul_left _ _ hK_open).measurableSet hpt
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ))) * μ (cell ⟨d, m, c⟩) := by
            rw [MeasureTheory.setLIntegral_const]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ))) := by
            rw [hcell_meas, mul_one]
    have hsum_fin : (∑' idx : Idx,
        ENNReal.ofReal ((2 : ℝ) ^ (-2 * |idx.1| - 2 * (idx.2.1 : ℤ)))) < ⊤ := by
      have hsumm_m : Summable (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have hsumm_d : Summable (fun d : ℤ => ((4 : ℝ)⁻¹) ^ d.natAbs) := by
        have hg : Summable (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨hg, hg.congr fun n => by simp⟩
      rw [ENNReal.tsum_sigma']; simp_rw [ENNReal.tsum_sigma']
      have hinner : ∀ (d : ℤ) (m : ℕ),
          (∑' _c : Fin (2 ^ m), ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ)))) =
            ENNReal.ofReal (((4 : ℝ)⁻¹) ^ d.natAbs) * ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m) := by
        intro d m
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnat : ((2 ^ m : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
        rw [hnat, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hdabs : (2 : ℝ) ^ (-2 * |d|) = ((4 : ℝ)⁻¹) ^ d.natAbs := by
          rw [← Int.natCast_natAbs,
            show (-2 : ℤ) * (d.natAbs : ℤ) = (-2 : ℤ) * (d.natAbs : ℤ) from rfl,
            zpow_mul, zpow_natCast]
          congr 1; norm_num
        have hm2 : (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-2 * (m : ℤ)) = ((2 : ℝ)⁻¹) ^ m := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (m : ℤ) + -2 * (m : ℤ) = -(m : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
        calc (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ))
            = (2 : ℝ) ^ (-2 * |d|) * ((2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-2 * (m : ℤ))) := by
              rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]; ring
          _ = ((4 : ℝ)⁻¹) ^ d.natAbs * ((2 : ℝ)⁻¹) ^ m := by rw [hdabs, hm2]
      have h1 : (∑' d : ℤ, ∑' m : ℕ, ∑' c : Fin (2 ^ m),
          ENNReal.ofReal ((2 : ℝ) ^ (-2 * |d| - 2 * (m : ℤ)))) =
          (∑' d : ℤ, ENNReal.ofReal (((4 : ℝ)⁻¹) ^ d.natAbs)) *
            (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m)) := by
        simp_rw [hinner, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_d,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_m]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    calc ∫⁻ y : PGL2, ‖phiBar sphVec y⁻¹‖ₑ ∂μ
        = ∫⁻ y in Set.univ, ‖phiBar sphVec y⁻¹‖ₑ ∂μ := (MeasureTheory.setLIntegral_univ _).symm
      _ ≤ ∫⁻ y in ⋃ idx : Idx, cell idx, ‖phiBar sphVec y⁻¹‖ₑ ∂μ :=
          MeasureTheory.lintegral_mono_set hcov
      _ ≤ ∑' idx : Idx, ∫⁻ y in cell idx, ‖phiBar sphVec y⁻¹‖ₑ ∂μ :=
          MeasureTheory.lintegral_iUnion_le _ _
      _ ≤ ∑' idx : Idx, ENNReal.ofReal ((2 : ℝ) ^ (-2 * |idx.1| - 2 * (idx.2.1 : ℤ))) :=
          ENNReal.tsum_le_tsum hcell_bound
      _ < ⊤ := hsum_fin
  have hint : ∀ φ : RepV, MeasureTheory.Integrable (fun y : PGL2 => phiBar φ y⁻¹) μ := by
    intro φ
    obtain ⟨C, _, hCb⟩ := repV_bound_sphVec φ
    have hcont : Continuous (fun y : PGL2 => phiBar φ y⁻¹) :=
      (phiBar_continuous φ).comp continuous_inv
    refine (hint_sph.norm.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    obtain ⟨a, ha⟩ := Quotient.exists_rep (y⁻¹ : PGL2); rw [← ha]
    change ‖phiGL2 φ a‖ ≤ C * ‖phiGL2 sphVec a‖
    simp only [phiGL2, norm_mul]
    calc ‖((‖a.val.det‖ : ℝ) : ℂ) ^ (4 : ℕ)‖ * ‖φ.1 (vecOfGL2 a)‖
        ≤ ‖((‖a.val.det‖ : ℝ) : ℂ) ^ (4 : ℕ)‖ * (C * ‖sphVec.1 (vecOfGL2 a)‖) :=
          mul_le_mul_of_nonneg_left (hCb (vecOfGL2 a)) (norm_nonneg _)
      _ = C * (‖((‖a.val.det‖ : ℝ) : ℂ) ^ (4 : ℕ)‖ * ‖sphVec.1 (vecOfGL2 a)‖) := by ring
  let Λ : RepV →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ y : PGL2, phiBar φ y⁻¹ ∂μ
      map_add' := fun φ₁ φ₂ => by
        have heq : (fun y : PGL2 => phiBar (φ₁ + φ₂) y⁻¹) =
            (fun y : PGL2 => phiBar φ₁ y⁻¹ + phiBar φ₂ y⁻¹) := by
          funext y; obtain ⟨a, ha⟩ := Quotient.exists_rep (y⁻¹ : PGL2); rw [← ha]
          change phiGL2 (φ₁ + φ₂) a = phiGL2 φ₁ a + phiGL2 φ₂ a
          simp [phiGL2, mul_add]
        rw [heq, MeasureTheory.integral_add (hint φ₁) (hint φ₂)]
      map_smul' := fun c φ => by
        have heq : (fun y : PGL2 => phiBar (c • φ) y⁻¹) =
            (fun y : PGL2 => c * phiBar φ y⁻¹) := by
          funext y; obtain ⟨a, ha⟩ := Quotient.exists_rep (y⁻¹ : PGL2); rw [← ha]
          change phiGL2 (c • φ) a = c * phiGL2 φ a
          simp [phiGL2]; ring
        simp only [RingHom.id_apply, smul_eq_mul, heq, MeasureTheory.integral_const_mul] }
  have hΛ_inv : Λ ∈ OMA.S_mo_281381.invariantLinearForms
      (OMA.S_mo_281381.diagSubgroup Q2 2) repPi := by
    rintro _ ⟨b, rfl⟩ φ
    change (∫ y : PGL2, phiBar (repPi (OMA.S_mo_281381.diagEmbed Q2 2 b) φ) y⁻¹ ∂μ) =
      ∫ y : PGL2, phiBar φ y⁻¹ ∂μ
    have heq : (fun y : PGL2 => phiBar (repPi (OMA.S_mo_281381.diagEmbed Q2 2 b) φ) y⁻¹) =
        (fun y : PGL2 => (fun z : PGL2 => phiBar φ z⁻¹)
          ((QuotientGroup.mk b : PGL2)⁻¹ * y)) := by
      funext y
      obtain ⟨a, ha⟩ := Quotient.exists_rep y
      rw [← ha]
      have h1 : ((QuotientGroup.mk a : PGL2)⁻¹) = QuotientGroup.mk a⁻¹ := rfl
      have h2 : (((QuotientGroup.mk b : PGL2)⁻¹ * QuotientGroup.mk a)⁻¹) =
          QuotientGroup.mk (a⁻¹ * b) := by
        rw [mul_inv_rev, inv_inv]; rfl
      exact phiGL2_diagEmbed φ b a⁻¹
    rw [heq, MeasureTheory.integral_mul_left_eq_self (fun z : PGL2 => phiBar φ z⁻¹)
      (QuotientGroup.mk b : PGL2)⁻¹]
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have hev : Λ sphVec = 0 := by rw [h0]; rfl
    let freal : PGL2 → ℝ := fun y => (phiBar sphVec y⁻¹).re
    have hre_int : MeasureTheory.Integrable freal μ := Complex.reCLM.integrable_comp (hint sphVec)
    have hre_zero : ∫ y : PGL2, freal y ∂μ = 0 := by
      have : (∫ y : PGL2, freal y ∂μ) = (Λ sphVec).re :=
        Complex.reCLM.integral_comp_comm (hint sphVec)
      rw [this, hev]; simp
    have hre_nonneg : ∀ y : PGL2, 0 ≤ freal y := fun y => by
      dsimp [freal]; obtain ⟨a, ha⟩ := Quotient.exists_rep (y⁻¹ : PGL2); rw [← ha]
      change 0 ≤ (phiGL2 sphVec a).re
      have hr : phiGL2 sphVec a =
          (((‖a.val.det‖ ^ (4 : ℕ) * ‖vecOfGL2 a‖ ^ (-8 : ℤ)) : ℝ) : ℂ) := by
        simp [phiGL2, sphVec, if_neg (vecOfGL2_ne_zero a)]
      rw [hr, Complex.ofReal_re]; positivity
    have hre_K : ∀ y ∈ Kset, (1 : ℝ) ≤ freal y := by
      rintro _ ⟨k, hk, rfl⟩
      dsimp [freal]
      have : ((QuotientGroup.mk k : PGL2)⁻¹) = QuotientGroup.mk k⁻¹ := rfl
      rw [this]; change 1 ≤ (phiGL2 sphVec k⁻¹).re
      have h1 : phiGL2 sphVec k⁻¹ = phiGL2 sphVec 1 := by
        simpa using phiGL2_sphVec_left_k2 ((maxGrp 2).inv_mem hk) 1
      have h1val : phiGL2 sphVec 1 = 1 := by
        have hvn : ‖vecOfGL2 1‖ = 1 := by
          refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_) ?_
          · fin_cases j <;> simp [vecOfGL2]
          · simpa [vecOfGL2] using norm_le_pi_norm (vecOfGL2 1) 0
        simp [phiGL2, sphVec, if_neg (vecOfGL2_ne_zero 1), hvn]
      rw [h1, h1val]; simp
    have hge1 : (1 : ℝ) ≤ ∫ y : PGL2, freal y ∂μ := by
      calc (1 : ℝ) = (μ Kset).toReal * 1 := by rw [hμK]; simp
        _ = ∫ _y in Kset, (1 : ℝ) ∂μ := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def]
        _ ≤ ∫ y in Kset, freal y ∂μ :=
            MeasureTheory.setIntegral_mono_on
              (MeasureTheory.integrableOn_const (by rw [hμK]; simp))
              hre_int.integrableOn hK_open.measurableSet hre_K
        _ ≤ ∫ y : PGL2, freal y ∂μ :=
            MeasureTheory.setIntegral_le_integral hre_int (Filter.Eventually.of_forall hre_nonneg)
    linarith
  exact ⟨⟨0, ⟨Λ, hΛ_inv⟩, fun h => hΛ_ne (congrArg Subtype.val h).symm⟩⟩

/-! ### Section 5: Non-self-contragredience of `repPi` and `OMA.disproof` -/

private def IsDualHomog (ψ : Vec 4 → ℂ) : Prop :=
  ψ 0 = 0 ∧
    (∀ t : Q2, t ≠ 0 → ∀ v : Vec 4,
      ψ (t • v) = ((‖t‖ : ℝ) : ℂ) ^ (4 : ℕ) * ψ v) ∧
    (∀ v : Vec 4, v ≠ 0 →
      ∃ r : ℕ, ∀ u : Vec 4, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → ψ u = ψ v)

private def dualAct (g : GLm 4) (ψ : Vec 4 → ℂ) (v : Vec 4) : ℂ :=
  ((‖g.val.det‖ : ℝ) : ℂ)⁻¹ * ψ (Matrix.vecMul v g.val)

private lemma isDualHomog_dualAct (g : GLm 4) {ψ : Vec 4 → ℂ} (hψ : IsDualHomog ψ) :
    IsDualHomog (dualAct g ψ) := by
  refine ⟨by simp [dualAct, hψ.1], fun t ht v => ?_, fun v hv => ?_⟩
  · simp only [dualAct, Matrix.smul_vecMul, hψ.2.1 t ht]; ring
  · have hgv : Matrix.vecMul v g.val ≠ 0 := fun h0 => hv (by
      have := congrArg (fun w => Matrix.vecMul w g.inv) h0
      simpa [Matrix.vecMul_vecMul] using this)
    obtain ⟨r, hr⟩ := hψ.2.2 _ hgv
    obtain ⟨C, hC⟩ := exists_nat_gt (∑ i : Fin 4, ∑ j : Fin 4, ‖g.val i j‖)
    have hCA : ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ (C : ℤ) := fun i j => by
      have h1 : ‖g.val i j‖ ≤ ∑ b : Fin 4, ‖g.val i b‖ :=
        Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : Fin 4, ‖g.val i b‖) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.val a b‖ :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _)
          (Finset.mem_univ i)
      calc ‖g.val i j‖ ≤ (C : ℝ) := le_of_lt ((h1.trans h2).trans_lt hC)
        _ ≤ (2 : ℝ) ^ (C : ℤ) := by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    refine ⟨r + C, fun u hu => ?_⟩
    simp only [dualAct]; congr 1; apply hr
    rw [← Matrix.sub_vecMul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    simp only [Matrix.vecMul, dotProduct]
    refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
    rw [norm_mul]
    calc ‖(u - v) i‖ * ‖g.val i j‖
        ≤ (2 : ℝ) ^ (-((r + C : ℕ) : ℤ)) * (2 : ℝ) ^ (C : ℤ) :=
          mul_le_mul ((norm_le_pi_norm _ i).trans hu) (hCA i j) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring

private lemma isSchwartz_sphere_cutoff {F : Vec 4 → ℂ} [∀ v : Vec 4, Decidable (‖v‖ = 1)]
    (hloc : ∀ v : Vec 4, v ≠ 0 → ∃ r : ℕ, ∀ u : Vec 4, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) →
      F u = F v) :
    IsSchwartz (fun v : Vec 4 => if ‖v‖ = 1 then F v else 0) := by
  refine isSchwartz_of_locConst_bdd 0 (fun v hv => ?_) (fun v => ?_)
  · simp at hv; exact if_neg (ne_of_gt hv)
  · by_cases hv : v = 0
    · subst hv
      refine ⟨1, fun u hu => ?_⟩
      have hun : ‖u‖ ≤ (2 : ℝ)⁻¹ := by simpa using hu
      simp [if_neg (by linarith : ‖u‖ ≠ 1)]
    · obtain ⟨rf, hrf⟩ := hloc v hv
      obtain ⟨kv, hkv, _⟩ := exists_two_zpow_sphere hv
      let r : ℕ := max rf (kv.natAbs + 1)
      refine ⟨r, fun u hu => ?_⟩
      have hlt : ‖u - v‖ < ‖v‖ := by
        rw [hkv]
        refine hu.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
        have h1 : kv ≤ ((kv).natAbs : ℤ) := Int.le_natAbs
        have h2 := Nat.le_max_right rf (kv.natAbs + 1); omega
      have hun : ‖u‖ = ‖v‖ := vec_norm_eq_of_sub_lt hlt
      have hfu : F u = F v := hrf u (hu.trans
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_left rf (kv.natAbs + 1); omega)))
      simp [hun, hfu]

private def pairL (φ : RepV) (ψ : Vec 4 → ℂ) : ℂ :=
  discInt (fun v : Vec 4 => @ite ℂ (‖v‖ = 1) (Classical.propDecidable _) (φ.1 v * ψ v) 0)

private lemma pairL_invariant (g : GLm 4) (φ : RepV) {ψ : Vec 4 → ℂ} (hψ : IsDualHomog ψ) :
    pairL (repPi g φ) (dualAct g ψ) = pairL φ ψ := by
  classical
  let F : Vec 4 → ℂ := fun v => φ.1 v * ψ v
  have hFloc : ∀ v : Vec 4, v ≠ 0 →
      ∃ r : ℕ, ∀ u : Vec 4, ‖u - v‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) → F u = F v := fun v hv => by
    obtain ⟨r1, hr1⟩ := φ.2.2.2 v hv
    obtain ⟨r2, hr2⟩ := hψ.2.2 v hv
    refine ⟨max r1 r2, fun u hu => ?_⟩
    dsimp [F]
    rw [hr1 u (hu.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_left r1 r2; omega))),
      hr2 u (hu.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by have := Nat.le_max_right r1 r2; omega)))]
  have hFhom : ∀ (t : Q2), t ≠ 0 → ∀ v : Vec 4,
      F (t • v) = ((‖t‖ : ℝ) : ℂ) ^ (-4 : ℤ) * F v := fun t ht v => by
    have htn : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
    dsimp [F]
    rw [φ.2.2.1 t ht v, hψ.2.1 t ht v]
    have hpow : ((‖t‖ : ℝ) : ℂ) ^ (-8 : ℤ) * ((‖t‖ : ℝ) : ℂ) ^ (4 : ℕ) =
        ((‖t‖ : ℝ) : ℂ) ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ htn]; rfl
    calc _ = (↑‖t‖ ^ (-8 : ℤ) * ↑‖t‖ ^ (4 : ℕ)) * (φ.1 v * ψ v) := by ring
      _ = _ := by rw [hpow]
  have hdet_ne : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)
  let H : Vec 4 → ℂ := fun u =>
    @ite ℂ (‖Matrix.vecMul u g.inv‖ = 1) (Classical.propDecidable _) (F u) 0
  have hHS : IsSchwartz H := by
    have hbound : ∀ A : Mat 4, ∃ C : ℕ, ∀ v : Vec 4,
        ‖Matrix.vecMul v A‖ ≤ (2 : ℝ) ^ (C : ℤ) * ‖v‖ := fun A => by
      obtain ⟨C, hC⟩ := exists_nat_gt (∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖)
      refine ⟨C, fun v => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_⟩
      simp only [Matrix.vecMul, dotProduct]
      refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
      rw [norm_mul, mul_comm]
      have h1 : ‖A i j‖ ≤ ∑ b : Fin 4, ‖A i b‖ :=
        Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : Fin 4, ‖A i b‖) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖A a b‖ :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _)
          (Finset.mem_univ i)
      exact mul_le_mul ((le_of_lt ((h1.trans h2).trans_lt hC)).trans
        (by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le))
        (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
    have hcomp : H = fun u =>
        (fun v => if ‖v‖ = 1 then F (Matrix.vecMul v g.val) else 0)
          (Matrix.vecMul u (g⁻¹ : GLm 4).val) := by
      funext u; simp [H, Matrix.vecMul_vecMul]
    rw [hcomp]
    refine isSchwartz_comp_gl g⁻¹ (@isSchwartz_sphere_cutoff
      (fun v => F (Matrix.vecMul v g.val)) (fun v => Classical.propDecidable _) fun v hv => ?_)
    have hgv : Matrix.vecMul v g.val ≠ 0 := fun h0 => hv (by
      have := congrArg (fun w => Matrix.vecMul w g.inv) h0
      simpa [Matrix.vecMul_vecMul] using this)
    obtain ⟨r, hr⟩ := hFloc _ hgv
    obtain ⟨C, hC⟩ := hbound g.val
    refine ⟨r + C, fun u hu => hr _ ?_⟩
    rw [← Matrix.sub_vecMul]
    calc ‖Matrix.vecMul (u - v) g.val‖
        ≤ (2 : ℝ) ^ (C : ℤ) * (2 : ℝ) ^ (-((r + C : ℕ) : ℤ)) :=
          (hC (u - v)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  have hlhs : pairL (repPi g φ) (dualAct g ψ) = discInt H := by
    have hfn : (fun v : Vec 4 => if ‖v‖ = 1 then (repPi g φ).1 v * dualAct g ψ v else 0) =
        (fun v : Vec 4 => ((‖g.val.det‖ : ℝ) : ℂ) * H (Matrix.vecMul v g.val)) := by
      funext v
      have hvinv : Matrix.vecMul (Matrix.vecMul v g.val) g.inv = v := by
        simp [Matrix.vecMul_vecMul]
      change (if ‖v‖ = 1 then
        (((‖g.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * φ.1 (Matrix.vecMul v g.val)) *
          (((‖g.val.det‖ : ℝ) : ℂ)⁻¹ * ψ (Matrix.vecMul v g.val)) else 0) = _
      simp only [H, hvinv, F]
      split_ifs
      · rw [sq, mul_assoc]; field_simp [hdet_ne]
      · simp
    simp only [pairL]
    rw [hfn, discInt_smul _ (isSchwartz_comp_gl g hHS), discInt_comp_gl g hHS,
      mul_inv_cancel_left₀ hdet_ne]
  rw [hlhs]
  -- Choose M : ℕ so that H u ≠ 0 → 2^{-M} ≤ ‖u‖ ≤ 2^M and also ‖w‖ = 1 → 2^{-M} ≤ ‖w g⁻¹‖ ≤ 2^M
  obtain ⟨rH, hrH⟩ := hHS
  obtain ⟨Cg, hCg⟩ := exists_nat_gt (∑ i : Fin 4, ∑ j : Fin 4, ‖g.val i j‖ +
    ∑ i : Fin 4, ∑ j : Fin 4, ‖g.inv i j‖)
  have hmul_bd : ∀ (A : Mat 4),
      (∀ i j, ‖A i j‖ ≤ (2 : ℝ) ^ (Cg : ℤ)) →
      ∀ v : Vec 4, ‖Matrix.vecMul v A‖ ≤ (2 : ℝ) ^ (Cg : ℤ) * ‖v‖ := fun A hA v => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    simp only [Matrix.vecMul, dotProduct]
    refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hA i j) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
  have hAg : ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ (Cg : ℤ) := fun i j => by
    have h1 : ‖g.val i j‖ ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.val a b‖ :=
      (Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))
    have h2 : (0 : ℝ) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.inv a b‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (by linarith : ‖g.val i j‖ ≤ Cg).trans
      (by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le)
  have hAinv : ∀ i j, ‖g.inv i j‖ ≤ (2 : ℝ) ^ (Cg : ℤ) := fun i j => by
    have h1 : ‖g.inv i j‖ ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.inv a b‖ :=
      (Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))
    have h2 : (0 : ℝ) ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖g.val a b‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (by linarith : ‖g.inv i j‖ ≤ Cg).trans
      (by rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le)
  let I : Finset ℤ := Finset.Icc (-(Cg : ℤ)) (Cg : ℤ)
  let Hm : ℤ → Vec 4 → ℂ := fun m u =>
    @ite ℂ (‖u‖ = (2 : ℝ) ^ (-m)) (Classical.propDecidable _) (H u) 0
  let Gm : ℤ → Vec 4 → ℂ := fun m w =>
    if ‖w‖ = 1 then (if ‖Matrix.vecMul w g.inv‖ = (2 : ℝ) ^ m then F w else 0) else 0
  have hHmS : ∀ m : ℤ, IsSchwartz (Hm m) := fun m => by
    let hsc : GLm 4 :=
      { val := ((2 : Q2) ^ (-m)) • (1 : Mat 4)
        inv := ((2 : Q2) ^ m) • (1 : Mat 4)
        val_inv := by
          rw [smul_mul_smul_comm, mul_one, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
        inv_val := by
          rw [smul_mul_smul_comm, mul_one, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp }
    have heq : Hm m = fun u =>
        (fun w => if ‖w‖ = 1 then H (((2 : Q2) ^ m) • w) else 0) (Matrix.vecMul u hsc.val) := by
      funext u
      have hvm : Matrix.vecMul u hsc.val = ((2 : Q2) ^ (-m)) • u := by
        change Matrix.vecMul u (((2 : Q2) ^ (-m)) • (1 : Mat 4)) = _
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
      have hn : ‖((2 : Q2) ^ (-m)) • u‖ = 1 ↔ ‖u‖ = (2 : ℝ) ^ (-m) := by
        rw [norm_smul, norm_two_zpow, neg_neg]
        refine ⟨fun h => ?_, fun h => by
          rw [h, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
        calc ‖u‖ = (2 : ℝ) ^ (-m) * ((2 : ℝ) ^ m * ‖u‖) := by
              rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          _ = (2 : ℝ) ^ (-m) := by rw [h, mul_one]
      have hsm : ((2 : Q2) ^ m) • (((2 : Q2) ^ (-m)) • u) = u := by
        rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
      simp only [Hm, hvm, hsm]
      by_cases hc : ‖u‖ = (2 : ℝ) ^ (-m)
      · rw [if_pos hc, if_pos (hn.mpr hc)]
      · rw [if_neg hc, if_neg (fun h => hc (hn.mp h))]
    rw [heq]
    refine isSchwartz_comp_gl hsc (@isSchwartz_sphere_cutoff
      (fun w => H (((2 : Q2) ^ m) • w)) (fun v => Classical.propDecidable _) fun w _ => ?_)
    refine ⟨rH + m.natAbs, fun u hu => hrH.2 _ _ ?_⟩
    rw [← smul_sub, norm_smul, norm_two_zpow]
    calc (2 : ℝ) ^ (-m) * ‖u - w‖
        ≤ (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-((rH + m.natAbs : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (2 : ℝ) ^ (-m - ((rH + m.natAbs : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(rH : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
          have : -((m).natAbs : ℤ) ≤ m := neg_le_of_abs_le (by rw [← Int.natCast_natAbs]); omega)
  have hGmS : ∀ m : ℤ, IsSchwartz (Gm m) := fun m => by
    refine isSchwartz_sphere_cutoff fun w hw => ?_
    obtain ⟨rf, hrf⟩ := hFloc w hw
    have hwinv : Matrix.vecMul w g.inv ≠ 0 := fun h0 => hw (by
      have := congrArg (fun z => Matrix.vecMul z g.val) h0
      simpa [Matrix.vecMul_vecMul] using this)
    obtain ⟨kw, hkw, _⟩ := exists_two_zpow_sphere hwinv
    let r : ℕ := max rf (kw.natAbs + Cg + 1)
    refine ⟨r, fun u hu => ?_⟩
    have hfu : F u = F w := hrf u (hu.trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by have := Nat.le_max_left rf (kw.natAbs + Cg + 1); omega)))
    have hlt : ‖Matrix.vecMul u g.inv - Matrix.vecMul w g.inv‖ < ‖Matrix.vecMul w g.inv‖ := by
      rw [← Matrix.sub_vecMul, hkw]
      calc ‖Matrix.vecMul (u - w) g.inv‖
          ≤ (2 : ℝ) ^ (Cg : ℤ) * (2 : ℝ) ^ (-(r : ℤ)) :=
            (hmul_bd g.inv hAinv (u - w)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
        _ = (2 : ℝ) ^ ((Cg : ℤ) - (r : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
        _ < (2 : ℝ) ^ (-kw) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by
            have h1 : kw ≤ ((kw).natAbs : ℤ) := Int.le_natAbs
            have h2 := Nat.le_max_right rf (kw.natAbs + Cg + 1); omega)
    rw [vec_norm_eq_of_sub_lt hlt, hfu]
  have hHm_eq_Gm : ∀ m : ℤ, discInt (Hm m) = discInt (Gm m) := fun m => by
    let sm : GLm 4 :=
      { val := ((2 : Q2) ^ m) • (1 : Mat 4)
        inv := ((2 : Q2) ^ (-m)) • (1 : Mat 4)
        val_inv := by
          rw [smul_mul_smul_comm, mul_one, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp
        inv_val := by
          rw [smul_mul_smul_comm, mul_one, ← zpow_add₀ (by norm_num : (2 : Q2) ≠ 0)]; simp }
    have hsmdet : ((‖sm.val.det‖ : ℝ) : ℂ) = (2 : ℂ) ^ (-4 * m) := by
      simp only [sm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        norm_pow, norm_two_zpow, Complex.ofReal_pow]
      have : (((2 : ℝ) ^ (-m) : ℝ) : ℂ) = (2 : ℂ) ^ (-m) := by push_cast; rfl
      rw [this, ← zpow_natCast ((2 : ℂ) ^ (-m)), ← zpow_mul]; congr 1; ring
    have hcomp := discInt_comp_gl sm (hHmS m)
    rw [hsmdet, ← zpow_neg, show -(-4 * m) = 4 * m by ring] at hcomp
    have hfn : (fun w : Vec 4 => Hm m (Matrix.vecMul w sm.val)) =
        (fun w : Vec 4 => (2 : ℂ) ^ (4 * m) * Gm m w) := by
      funext w
      have hvm : Matrix.vecMul w sm.val = ((2 : Q2) ^ m) • w := by
        change Matrix.vecMul w (((2 : Q2) ^ m) • (1 : Mat 4)) = _
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
      have hn1 : ‖((2 : Q2) ^ m) • w‖ = (2 : ℝ) ^ (-m) ↔ ‖w‖ = 1 := by
        rw [norm_smul, norm_two_zpow]
        exact ⟨fun h => mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (-m) ≠ 0) (by simpa using h),
          fun h => by rw [h, mul_one]⟩
      have hn2 : ‖Matrix.vecMul (((2 : Q2) ^ m) • w) g.inv‖ = 1 ↔
          ‖Matrix.vecMul w g.inv‖ = (2 : ℝ) ^ m := by
        rw [Matrix.smul_vecMul, norm_smul, norm_two_zpow]
        refine ⟨fun h => ?_, fun h => by
          rw [h, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
        calc ‖Matrix.vecMul w g.inv‖
            = (2 : ℝ) ^ m * ((2 : ℝ) ^ (-m) * ‖Matrix.vecMul w g.inv‖) := by
              rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          _ = (2 : ℝ) ^ m := by rw [h, mul_one]
      have hfsc : F (((2 : Q2) ^ m) • w) = (2 : ℂ) ^ (4 * m) * F w := by
        rw [hFhom _ (zpow_ne_zero m (by norm_num)), norm_two_zpow]
        congr 1
        have : (((2 : ℝ) ^ (-m) : ℝ) : ℂ) = (2 : ℂ) ^ (-m) := by push_cast; rfl
        rw [this, ← zpow_mul]; congr 1; ring
      simp only [Hm, H, Gm, hvm, hfsc]
      by_cases hw1 : ‖w‖ = 1
      · rw [if_pos (hn1.mpr hw1), if_pos hw1]
        by_cases hw2 : ‖Matrix.vecMul w g.inv‖ = (2 : ℝ) ^ m
        · rw [if_pos (hn2.mpr hw2), if_pos hw2]
        · rw [if_neg (fun h => hw2 (hn2.mp h)), if_neg hw2, mul_zero]
      · rw [if_neg (fun h => hw1 (hn1.mp h)), if_neg hw1, mul_zero]
    rw [hfn, discInt_smul _ (hGmS m)] at hcomp
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hcomp.symm
  have hH_sum : H = fun u => ∑ m ∈ I, Hm m u := by
    funext u
    by_cases h1 : ‖Matrix.vecMul u g.inv‖ = 1
    · have hu0 : u ≠ 0 := fun h0 => by simp [h0] at h1
      obtain ⟨m, hm, _⟩ := exists_two_zpow_sphere hu0
      have hmI : m ∈ I := by
        have hup : ‖u‖ ≤ (2 : ℝ) ^ (Cg : ℤ) := by
          have : u = Matrix.vecMul (Matrix.vecMul u g.inv) g.val := by simp [Matrix.vecMul_vecMul]
          conv_lhs => rw [this]
          have hbd := hmul_bd g.val hAg (Matrix.vecMul u g.inv)
          rwa [h1, mul_one] at hbd
        have hlo : (2 : ℝ) ^ (-(Cg : ℤ)) ≤ ‖u‖ := by
          have := hmul_bd g.inv hAinv u
          rw [h1] at this
          calc (2 : ℝ) ^ (-(Cg : ℤ)) = (2 : ℝ) ^ (-(Cg : ℤ)) * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ (-(Cg : ℤ)) * ((2 : ℝ) ^ (Cg : ℤ) * ‖u‖) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = ‖u‖ := by
                rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        rw [hm] at hup hlo
        have h1' : -m ≤ (Cg : ℤ) := by
          by_contra h; linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
            (show (Cg : ℤ) < -m by omega)]
        have h2' : -(Cg : ℤ) ≤ -m := by
          by_contra h; linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
            (show -m < -(Cg : ℤ) by omega)]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single m]
      · dsimp only [Hm]; rw [if_pos hm]
      · intro m' _ hmm'
        have hne : ‖u‖ ≠ (2 : ℝ) ^ (-m') := by
          rw [hm]; intro heq
          rcases lt_or_gt_of_ne hmm' with hlt | hgt
          · linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (show -m < -m' by omega)]
          · linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (show -m' < -m by omega)]
        dsimp only [Hm]; rw [if_neg hne]
      · intro hf; exact absurd hmI hf
    · have h0 : H u = 0 := if_neg h1
      simp [Hm, h0]
  have hG_sum : (fun w : Vec 4 => if ‖w‖ = 1 then F w else 0) = fun w => ∑ m ∈ I, Gm m w := by
    funext w
    by_cases hw1 : ‖w‖ = 1
    · have hwinv0 : Matrix.vecMul w g.inv ≠ 0 := fun h0 => by
        have hw0 : w = 0 := by
          have := congrArg (fun z => Matrix.vecMul z g.val) h0
          simpa [Matrix.vecMul_vecMul] using this
        simp [hw0] at hw1
      obtain ⟨k, hk, _⟩ := exists_two_zpow_sphere hwinv0
      let m : ℤ := -k
      have hm : ‖Matrix.vecMul w g.inv‖ = (2 : ℝ) ^ m := by simpa [m] using hk
      have hmI : m ∈ I := by
        have hup : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (Cg : ℤ) := by
          rw [← hm]; simpa [hw1] using hmul_bd g.inv hAinv w
        have hlo : (2 : ℝ) ^ (-(Cg : ℤ)) ≤ (2 : ℝ) ^ m := by
          have : ‖w‖ ≤ (2 : ℝ) ^ (Cg : ℤ) * ‖Matrix.vecMul w g.inv‖ := by
            have hweq : w = Matrix.vecMul (Matrix.vecMul w g.inv) g.val := by
              simp [Matrix.vecMul_vecMul]
            calc ‖w‖ = ‖Matrix.vecMul (Matrix.vecMul w g.inv) g.val‖ := congrArg norm hweq
              _ ≤ _ := hmul_bd g.val hAg _
          rw [hw1, hm] at this
          calc (2 : ℝ) ^ (-(Cg : ℤ)) = (2 : ℝ) ^ (-(Cg : ℤ)) * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ (-(Cg : ℤ)) * ((2 : ℝ) ^ (Cg : ℤ) * (2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = (2 : ℝ) ^ m := by
                rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        have h1' : m ≤ (Cg : ℤ) := by
          by_contra h; linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
            (show (Cg : ℤ) < m by omega)]
        have h2' : -(Cg : ℤ) ≤ m := by
          by_contra h; linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
            (show m < -(Cg : ℤ) by omega)]
        exact Finset.mem_Icc.mpr ⟨h2', h1'⟩
      rw [if_pos hw1, Finset.sum_eq_single m]
      · dsimp only [Gm]; rw [if_pos hw1, if_pos hm]
      · intro m' _ hmm'
        have hne : (2 : ℝ) ^ m ≠ (2 : ℝ) ^ m' := by
          intro heq
          rcases lt_or_gt_of_ne hmm' with hlt | hgt
          · linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt]
          · linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt]
        dsimp only [Gm]; rw [if_pos hw1, hm, if_neg hne]
      · intro hf; exact absurd hmI hf
    · simp [Gm, if_neg hw1]
  rw [hH_sum, discInt_finset_sum I Hm (fun m _ => hHmS m)]
  simp only [pairL, F] at *
  rw [hG_sum, discInt_finset_sum I Gm (fun m _ => hGmS m)]
  exact Finset.sum_congr rfl fun m _ => hHm_eq_Gm m

private def sphDual (v : Vec 4) : ℂ :=
  ((‖v‖ : ℝ) : ℂ) ^ (4 : ℕ)

private lemma isDualHomog_sphDual : IsDualHomog sphDual := by
  refine ⟨by simp [sphDual], fun t ht v => ?_, fun v hv => ?_⟩
  · simp [sphDual, norm_smul, mul_pow]
  · obtain ⟨k, hk, _⟩ := exists_two_zpow_sphere hv
    refine ⟨k.natAbs + 1, fun u hu => ?_⟩
    have hlt : ‖u - v‖ < ‖v‖ := by
      rw [hk]; refine hu.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
      have : k ≤ ((k).natAbs : ℤ) := Int.le_natAbs; omega
    simp [sphDual, vec_norm_eq_of_sub_lt hlt]

private def formJ0Lin : RepV →ₗ[ℂ] ℂ where
  toFun φ := pairL φ sphDual
  map_add' φ₁ φ₂ := by
    classical
    have hS : ∀ φ : RepV, IsSchwartz (fun v : Vec 4 => if ‖v‖ = 1 then φ.1 v * sphDual v else 0) :=
      fun φ => isSchwartz_sphere_cutoff fun v hv => by
        obtain ⟨r, hr⟩ := φ.2.2.2 v hv
        obtain ⟨k, hk, _⟩ := exists_two_zpow_sphere hv
        refine ⟨max r (k.natAbs + 1), fun u hu => ?_⟩
        have h1 := hr u (hu.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_left r (k.natAbs + 1); omega)))
        have h2 : ‖u‖ = ‖v‖ := vec_norm_eq_of_sub_lt (by
          rw [hk]; refine hu.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
          have ha : k ≤ ((k).natAbs : ℤ) := Int.le_natAbs
          have hb := Nat.le_max_right r (k.natAbs + 1); omega)
        simp [sphDual, h1, h2]
    have heq : (fun v : Vec 4 => if ‖v‖ = 1 then (φ₁ + φ₂).1 v * sphDual v else 0) =
        (fun v : Vec 4 => (if ‖v‖ = 1 then φ₁.1 v * sphDual v else 0) +
          (if ‖v‖ = 1 then φ₂.1 v * sphDual v else 0)) := by
      funext v; split_ifs <;> simp [add_mul]
    simp only [pairL]; rw [heq, discInt_add (hS φ₁) (hS φ₂)]
  map_smul' c φ := by
    classical
    have hS : IsSchwartz (fun v : Vec 4 => if ‖v‖ = 1 then φ.1 v * sphDual v else 0) :=
      isSchwartz_sphere_cutoff fun v hv => by
        obtain ⟨r, hr⟩ := φ.2.2.2 v hv
        obtain ⟨k, hk, _⟩ := exists_two_zpow_sphere hv
        refine ⟨max r (k.natAbs + 1), fun u hu => ?_⟩
        have h1 := hr u (hu.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by have := Nat.le_max_left r (k.natAbs + 1); omega)))
        have h2 : ‖u‖ = ‖v‖ := vec_norm_eq_of_sub_lt (by
          rw [hk]; refine hu.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_)
          have ha : k ≤ ((k).natAbs : ℤ) := Int.le_natAbs
          have hb := Nat.le_max_right r (k.natAbs + 1); omega)
        simp [sphDual, h1, h2]
    have heq : (fun v : Vec 4 => if ‖v‖ = 1 then (c • φ).1 v * sphDual v else 0) =
        (fun v : Vec 4 => c * (if ‖v‖ = 1 then φ.1 v * sphDual v else 0)) := by
      funext v; split_ifs <;> simp [mul_assoc]
    simp only [pairL, RingHom.id_apply, smul_eq_mul]; rw [heq, discInt_smul c hS]

private lemma formJ0_k4_fixed {k : GLm 4} (hk : k ∈ maxGrp 4) :
    OMA.S_mo_281381.dualRep repPi k formJ0Lin = formJ0Lin := by
  apply LinearMap.ext; intro φ
  change pairL (repPi k⁻¹ φ) sphDual = pairL φ sphDual
  have hd : dualAct k⁻¹ sphDual = sphDual := by
    have hki : k⁻¹ ∈ maxGrp 4 := (maxGrp 4).inv_mem hk
    have hkd : ‖(k⁻¹ : GLm 4).val.det‖ = 1 := hki.2
    funext v; rw [dualAct, hkd, sphDual, vecMul_norm_eq_of_maxGrp hki]; simp [sphDual]
  conv_lhs => rw [← hd]
  exact pairL_invariant k⁻¹ φ isDualHomog_sphDual

private def formJ0 : OMA.S_mo_281381.smoothDual repPi :=
  ⟨formJ0Lin, isOpen_iff_forall_mem_open.mpr fun s hs =>
    ⟨(s * ·) '' ((maxGrp 4 : Subgroup (GLm 4)) : Set (GLm 4)),
      fun _ ⟨k, hk, hsk⟩ => hsk ▸ by
        change OMA.S_mo_281381.dualRep repPi (s * k) formJ0Lin = formJ0Lin
        rw [map_mul, Module.End.mul_apply, formJ0_k4_fixed hk]; exact hs,
      isOpenMap_mul_left s _ (isOpen_maxGrp 4),
      ⟨1, (maxGrp 4).one_mem, mul_one s⟩⟩⟩

private lemma discInt_sphere4 [∀ v : Vec 4, Decidable (‖v‖ = 1)] :
    discInt (fun v : Vec 4 => if ‖v‖ = 1 then (1 : ℂ) else 0) = (15 : ℂ) / 16 := by
  have heq : (fun v : Vec 4 => if ‖v‖ = 1 then (1 : ℂ) else 0) =
      (fun v : Vec 4 => ballInd (0 : Vec 4) 0 v - ballInd (0 : Vec 4) 1 v) := by
    funext v
    have hp0 : (2 : ℝ) ^ (-(0 : ℤ)) = 1 := by norm_num
    have hp1 : (2 : ℝ) ^ (-(1 : ℤ)) = (2 : ℝ)⁻¹ := by norm_num
    simp only [ballInd, sub_zero, hp0, hp1]
    by_cases h1 : ‖v‖ = 1
    · simp [h1, show ¬ ((1 : ℝ) ≤ (2 : ℝ)⁻¹) by norm_num]
    · rw [if_neg h1]
      by_cases hle : ‖v‖ ≤ 1
      · have hhalf : ‖v‖ ≤ (2 : ℝ)⁻¹ := by
          have hlt : ‖v‖ < 1 := lt_of_le_of_ne hle h1
          exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
            norm_le_half_of_lt_one ((norm_le_pi_norm v i).trans_lt hlt)
        simp [hle, hhalf]
      · have hnh : ¬ (‖v‖ ≤ (2 : ℝ)⁻¹) := fun h => hle (h.trans (by norm_num))
        simp [hle, hnh]
  rw [heq, discInt_sub (isSchwartz_ballInd 0 0) (isSchwartz_ballInd 0 1),
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, discInt_ballInd_nat (0 : Vec 4) 0,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, discInt_ballInd_nat (0 : Vec 4) 1]
  norm_num

private lemma formJ0_sphVec : formJ0.1 sphVec = (15 : ℂ) / 16 := by
  classical
  change pairL sphVec sphDual = _
  have heq : (fun v : Vec 4 => if ‖v‖ = 1 then sphVec.1 v * sphDual v else 0) =
      (fun v : Vec 4 => if ‖v‖ = 1 then (1 : ℂ) else 0) := by
    funext v
    by_cases h : ‖v‖ = 1
    · have hv0 : v ≠ 0 := fun h0 => by simp [h0] at h
      simp [h, sphVec, sphDual, if_neg hv0]
    · simp [h]
  simp only [pairL, heq, discInt_sphere4]

private def alpha1 : GLm 4 := diagSingleGL 0 2 (by norm_num)

private lemma sphere4_alpha1_integral (cA cB : ℂ) [∀ v : Vec 4, Decidable (‖v‖ = 1)]
    [∀ v : Vec 4, Decidable (‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹)] :
    discInt (fun v : Vec 4 => if ‖v‖ = 1 then
      (if ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹ then cA else cB) else 0) =
      cA * ((1 : ℂ) / 16) + cB * ((14 : ℂ) / 16) := by
  let indS : Vec 4 → ℂ := fun v => if ‖v‖ = 1 then 1 else 0
  let indA : Vec 4 → ℂ := ballInd (Pi.single 0 1 : Vec 4) 1
  have hindS : IsSchwartz indS := isSchwartz_sphere_cutoff fun _ _ => ⟨0, fun _ _ => rfl⟩
  have hindA : IsSchwartz indA := isSchwartz_ballInd _ 1
  have hA_iff : ∀ v : Vec 4,
      (‖v‖ = 1 ∧ ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹) ↔
        ‖v - Pi.single 0 1‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
    intro v
    have hp1 : (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hp1, pi_norm_le_iff_of_nonneg (by positivity)]
    have hvm : ∀ j : Fin 4, ‖Matrix.vecMul v alpha1.val j‖ =
        if j = 0 then (2 : ℝ)⁻¹ * ‖v 0‖ else ‖v j‖ := fun j => by
      simp only [alpha1, diagSingleGL_vecMul]
      by_cases hj : j = 0
      · subst hj; simp [norm_mul, norm_two_q2, mul_comm]
      · simp [hj]
    constructor
    · rintro ⟨hv1, hvm1⟩ j
      have hjle : ‖Matrix.vecMul v alpha1.val j‖ ≤ (2 : ℝ)⁻¹ := by
        rw [← hvm1]; exact norm_le_pi_norm _ j
      rw [hvm j] at hjle
      by_cases hj : j = 0
      · subst hj
        have hv01 : ‖v 0‖ = 1 := by
          refine le_antisymm (by rw [← hv1]; exact norm_le_pi_norm v 0) ?_
          by_contra hlt
          have hhalf : ‖v 0‖ ≤ (2 : ℝ)⁻¹ := norm_le_half_of_lt_one (lt_of_not_ge hlt)
          have hrest : ∀ i : Fin 4, i ≠ 0 → ‖v i‖ ≤ (2 : ℝ)⁻¹ := fun i hi => by
            have := (norm_le_pi_norm _ i).trans (le_of_eq hvm1)
            simpa [hvm i, hi] using this
          have : ‖v‖ ≤ (2 : ℝ)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
            by_cases hi : i = 0
            · subst hi; exact hhalf
            · exact hrest i hi
          linarith
        simpa using (norm_eq_one_iff_sub_one (v 0)).mp hv01
      · simpa [if_neg hj, Pi.single_eq_of_ne hj] using hjle
    · intro hall
      have hv01 : ‖v 0‖ = 1 := (norm_eq_one_iff_sub_one (v 0)).mpr (by simpa using hall 0)
      have hrest : ∀ j : Fin 4, j ≠ 0 → ‖v j‖ ≤ (2 : ℝ)⁻¹ := fun j hj => by
        simpa [Pi.single_eq_of_ne hj] using hall j
      refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_)
        (by rw [← hv01]; exact norm_le_pi_norm v 0),
        le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_) ?_⟩
      · by_cases hj : j = 0
        · subst hj; exact le_of_eq hv01
        · exact (hrest j hj).trans (by norm_num)
      · rw [hvm j]; split_ifs with hj
        · subst hj; rw [hv01, mul_one]
        · exact hrest j hj
      · have := norm_le_pi_norm (Matrix.vecMul v alpha1.val) 0
        rw [hvm 0, if_pos rfl, hv01, mul_one] at this; exact this
  have hfn : (fun v : Vec 4 => if ‖v‖ = 1 then
      (if ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹ then cA else cB) else 0) =
      (fun v : Vec 4 => (cA - cB) * indA v + cB * indS v) := by
    funext v
    by_cases hv1 : ‖v‖ = 1
    · by_cases hvm1 : ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹
      · have ha : ‖v - Pi.single 0 1‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := (hA_iff v).mp ⟨hv1, hvm1⟩
        simp only [indA, indS, ballInd, if_pos hv1, if_pos hvm1, if_pos ha]; ring
      · have hna : ¬ (‖v - Pi.single 0 1‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h =>
          hvm1 ((hA_iff v).mpr h).2
        simp only [indA, indS, ballInd, if_pos hv1, if_neg hvm1, if_neg hna]; ring
    · have hna : ¬ (‖v - Pi.single 0 1‖ ≤ (2 : ℝ) ^ (-1 : ℤ)) := fun h =>
        hv1 ((hA_iff v).mpr h).1
      simp only [indA, indS, ballInd, if_neg hv1, if_neg hna, mul_zero, add_zero]
  rw [hfn, discInt_add (isSchwartz_smul _ hindA) (isSchwartz_smul _ hindS),
    discInt_smul _ hindA, discInt_smul _ hindS, discInt_sphere4,
    show discInt indA = (1 : ℂ) / 16 from by
      dsimp [indA]; rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, discInt_ballInd_nat]; norm_num]
  ring

private lemma sphere4_alpha1_dichotomy {v : Vec 4} (hv : ‖v‖ = 1) :
    ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹ ∨ ‖Matrix.vecMul v alpha1.val‖ = 1 := by
  have hvm : ∀ j : Fin 4, ‖Matrix.vecMul v alpha1.val j‖ =
      if j = 0 then (2 : ℝ)⁻¹ * ‖v 0‖ else ‖v j‖ := fun j => by
    simp only [alpha1, diagSingleGL_vecMul]
    by_cases hj : j = 0
    · subst hj; simp [norm_mul, norm_two_q2, mul_comm]
    · simp [hj]
  by_cases hex : ∃ j : Fin 4, j ≠ 0 ∧ ‖v j‖ = 1
  · right
    rcases hex with ⟨j, hj0, hvj⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_
    · rw [hvm i]; split_ifs with hi
      · have : ‖v 0‖ ≤ 1 := by rw [← hv]; exact norm_le_pi_norm v 0
        linarith
      · rw [← hv]; exact norm_le_pi_norm v i
    · have := norm_le_pi_norm (Matrix.vecMul v alpha1.val) j
      rwa [hvm j, if_neg hj0, hvj] at this
  · left
    have hrest : ∀ j : Fin 4, j ≠ 0 → ‖v j‖ ≤ (2 : ℝ)⁻¹ := fun j hj => by
      have hle : ‖v j‖ ≤ 1 := by rw [← hv]; exact norm_le_pi_norm v j
      have hne : ‖v j‖ ≠ 1 := fun h => hex ⟨j, hj, h⟩
      exact norm_le_half_of_lt_one (lt_of_le_of_ne hle hne)
    have hv0 : ‖v 0‖ = 1 := by
      have hv00 : v ≠ 0 := fun h0 => by simp [h0] at hv
      obtain ⟨j, hj⟩ := vec_norm_exists_eq hv00
      rw [hv] at hj
      by_cases hj0 : j = 0
      · rwa [← hj0]
      · exfalso; exact hex ⟨j, hj0, hj⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_) ?_
    · rw [hvm j]; split_ifs with hj
      · rw [hv0, mul_one]
      · exact hrest j hj
    · have := norm_le_pi_norm (Matrix.vecMul v alpha1.val) 0
      rwa [hvm 0, if_pos rfl, hv0, mul_one] at this

private lemma formJ0_alpha1 : formJ0.1 (repPi alpha1 sphVec) = (135 : ℂ) / 32 := by
  classical
  change pairL (repPi alpha1 sphVec) sphDual = _
  have heq : (fun v : Vec 4 => if ‖v‖ = 1 then (repPi alpha1 sphVec).1 v * sphDual v else 0) =
      (fun v : Vec 4 => if ‖v‖ = 1 then
        (if ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹ then (64 : ℂ) else (4 : ℂ)⁻¹) else 0) := by
    funext v
    by_cases hv : ‖v‖ = 1
    · rw [if_pos hv, if_pos hv]
      have hsd : sphDual v = 1 := by simp [sphDual, hv]
      change (((‖alpha1.val.det‖ : ℝ) : ℂ) ^ (2 : ℕ) * sphVec.1 (Matrix.vecMul v alpha1.val)) *
        sphDual v = _
      have hdet : ‖alpha1.val.det‖ = (2 : ℝ)⁻¹ := by
        simp [alpha1, diagSingleGL_det, norm_two_q2]
      have hne : Matrix.vecMul v alpha1.val ≠ 0 := fun h0 => by
        have hv0 : v = 0 := by
          have := congrArg (fun w => Matrix.vecMul w alpha1.inv) h0
          simpa [Matrix.vecMul_vecMul] using this
        simp [hv0] at hv
      rw [hsd, mul_one, hdet]
      simp only [sphVec, if_neg hne]
      rcases sphere4_alpha1_dichotomy hv with hh | h1
      · rw [hh, if_pos rfl]; push_cast; norm_num
      · rw [h1, if_neg (by norm_num)]; push_cast; norm_num
    · simp [if_neg hv]
  simp only [pairL, heq]
  rw [sphere4_alpha1_integral 64 (4 : ℂ)⁻¹]
  norm_num

private lemma formJ0_alpha1_inv : formJ0.1 (repPi alpha1⁻¹ sphVec) = (225 : ℂ) / 128 := by
  classical
  change pairL (repPi alpha1⁻¹ sphVec) sphDual = _
  have hinv := pairL_invariant alpha1 (repPi alpha1⁻¹ sphVec) isDualHomog_sphDual
  rw [← Module.End.mul_apply, ← repPi.map_mul, mul_inv_cancel, repPi.map_one,
    Module.End.one_apply] at hinv
  rw [← hinv]
  have heq : (fun v : Vec 4 => if ‖v‖ = 1 then sphVec.1 v * dualAct alpha1 sphDual v else 0) =
      (fun v : Vec 4 => if ‖v‖ = 1 then
        (if ‖Matrix.vecMul v alpha1.val‖ = (2 : ℝ)⁻¹ then (8 : ℂ)⁻¹ else (2 : ℂ)) else 0) := by
    funext v
    by_cases hv : ‖v‖ = 1
    · rw [if_pos hv, if_pos hv]
      have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
      have hsv : sphVec.1 v = 1 := by simp [sphVec, if_neg hv0, hv]
      have hdet : ‖alpha1.val.det‖ = (2 : ℝ)⁻¹ := by
        simp [alpha1, diagSingleGL_det, norm_two_q2]
      rw [hsv, one_mul]; simp only [dualAct, hdet, sphDual]
      rcases sphere4_alpha1_dichotomy hv with hh | h1
      · rw [hh, if_pos rfl]; push_cast; norm_num
      · rw [h1, if_neg (by norm_num)]; push_cast; norm_num
    · simp [if_neg hv]
  simp only [pairL, heq]
  rw [sphere4_alpha1_integral (8 : ℂ)⁻¹ 2]
  norm_num

private lemma repPi_not_selfContragredient :
    ¬ OMA.S_mo_281381.IsSelfContragredient repPi := by
  rintro ⟨T, hT⟩
  -- T sphVec = c • formJ0 for some c ≠ 0
  let v0 : RepV := T.symm formJ0
  have hv0_fix : ∀ k ∈ maxGrp 4, repPi k v0 = v0 := by
    intro k hk
    apply T.injective
    rw [hT, T.apply_symm_apply]
    exact Subtype.ext (formJ0_k4_fixed hk)
  have hv0_eq : v0 = v0.1 e0Four • sphVec := repPi_k4_fixed hv0_fix
  have hd_ne : v0.1 e0Four ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hv0_eq
    have hj0 : formJ0 = 0 := by
      calc formJ0 = T v0 := (T.apply_symm_apply formJ0).symm
        _ = 0 := by rw [hv0_eq, map_zero]
    have := congrArg (fun φ : OMA.S_mo_281381.smoothDual repPi => φ.1 sphVec) hj0
    rw [formJ0_sphVec] at this
    norm_num at this
  let c : ℂ := (v0.1 e0Four)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hd_ne
  have hTsph : T sphVec = c • formJ0 := by
    have : formJ0 = v0.1 e0Four • T sphVec := by
      calc formJ0 = T v0 := (T.apply_symm_apply formJ0).symm
        _ = v0.1 e0Four • T sphVec := by conv_lhs => rw [hv0_eq]; rw [map_smul]
    rw [this, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  -- Finite coset representatives of K' = K_4 ∩ α₁ K_4 α₁⁻¹ in K_4
  let K' : Subgroup (maxGrp 4) :=
    { carrier := {k : maxGrp 4 | alpha1⁻¹ * k.1 * alpha1 ∈ maxGrp 4}
      one_mem' := by simp [(maxGrp 4).one_mem]
      mul_mem' := fun {a b} ha hb => by
        have : alpha1⁻¹ * (a.1 * b.1) * alpha1 =
            (alpha1⁻¹ * a.1 * alpha1) * (alpha1⁻¹ * b.1 * alpha1) := by group
        change alpha1⁻¹ * (a.1 * b.1) * alpha1 ∈ maxGrp 4
        rw [this]; exact (maxGrp 4).mul_mem ha hb
      inv_mem' := fun {a} ha => by
        have : alpha1⁻¹ * a.1⁻¹ * alpha1 = (alpha1⁻¹ * a.1 * alpha1)⁻¹ := by group
        change alpha1⁻¹ * a.1⁻¹ * alpha1 ∈ maxGrp 4
        rw [this]; exact (maxGrp 4).inv_mem ha }
  have hK'_open : IsOpen ((K' : Subgroup (maxGrp 4)) : Set (maxGrp 4)) :=
    (isOpen_maxGrp 4).preimage
      (((continuous_const.mul continuous_subtype_val).mul continuous_const))
  have _ : CompactSpace (maxGrp 4) := isCompact_iff_compactSpace.mp (isCompact_maxGrp 4)
  have hquot_open : ∀ q : maxGrp 4 ⧸ K', IsOpen ({q} : Set (maxGrp 4 ⧸ K')) := by
    intro q
    obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    have : ({(QuotientGroup.mk k : maxGrp 4 ⧸ K')} : Set (maxGrp 4 ⧸ K')) =
        QuotientGroup.mk '' ((k * ·) '' ((K' : Subgroup (maxGrp 4)) : Set (maxGrp 4))) := by
      ext q'; obtain ⟨k', rfl⟩ := Quotient.exists_rep q'
      simp only [Set.mem_singleton_iff, Set.mem_image]
      refine ⟨fun h => ?_, ?_⟩
      · have hmem : k⁻¹ * k' ∈ K' := QuotientGroup.leftRel_apply.mp (Quotient.exact h.symm)
        exact ⟨k', ⟨k⁻¹ * k', hmem, mul_inv_cancel_left k k'⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
        refine heq.symm.trans (Quotient.sound ?_)
        refine QuotientGroup.leftRel_apply.mpr ?_
        rw [show (k * u)⁻¹ * k = u⁻¹ by group]; exact K'.inv_mem hu
    rw [this]
    exact QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_left k _ hK'_open)
  have _ : DiscreteTopology (maxGrp 4 ⧸ K') :=
    discreteTopology_iff_isOpen_singleton.mpr hquot_open
  have _ : Finite (maxGrp 4 ⧸ K') := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let ft : Fintype (maxGrp 4 ⧸ K') := Fintype.ofFinite (maxGrp 4 ⧸ K')
  let rep : maxGrp 4 ⧸ K' → maxGrp 4 := fun q => q.out
  have hrep : ∀ q : maxGrp 4 ⧸ K', (QuotientGroup.mk (rep q) : maxGrp 4 ⧸ K') = q :=
    Quotient.out_eq
  let Hvec : RepV := @Finset.sum (maxGrp 4 ⧸ K') RepV _ (@Finset.univ _ ft) fun q =>
    repPi ((rep q).1 * alpha1) sphVec
  have hH_fix : ∀ k ∈ maxGrp 4, repPi k Hvec = Hvec := by
    intro k hk
    let km : maxGrp 4 := ⟨k, hk⟩
    dsimp only [Hvec]
    rw [map_sum]
    have hterm : ∀ q : maxGrp 4 ⧸ K',
        repPi k (repPi ((rep q).1 * alpha1) sphVec) =
          repPi ((rep (QuotientGroup.mk (km * rep q))).1 * alpha1) sphVec := by
      intro q
      let q' : maxGrp 4 ⧸ K' := QuotientGroup.mk (km * rep q)
      have heq : (QuotientGroup.mk (rep q') : maxGrp 4 ⧸ K') = QuotientGroup.mk (km * rep q) :=
        hrep q'
      have hu : (rep q')⁻¹ * (km * rep q) ∈ K' :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
      set k'' : GLm 4 := alpha1⁻¹ * ((rep q')⁻¹ * (km * rep q)).1 * alpha1
      have hk'' : k'' ∈ maxGrp 4 := hu
      have hgrp : k * ((rep q).1 * alpha1) = ((rep q').1 * alpha1) * k'' := by
        change km.1 * ((rep q).1 * alpha1) =
          ((rep q').1 * alpha1) * (alpha1⁻¹ * ((rep q').1⁻¹ * (km.1 * (rep q).1)) * alpha1)
        group
      rw [← Module.End.mul_apply, ← repPi.map_mul, hgrp, repPi.map_mul, Module.End.mul_apply,
        repPi_sphVec_fixed hk'']
    simp_rw [hterm]
    let eqv : maxGrp 4 ⧸ K' ≃ maxGrp 4 ⧸ K' :=
      { toFun := fun q => Quotient.liftOn q (fun x => (QuotientGroup.mk (km * x) : maxGrp 4 ⧸ K'))
          fun a b hab => Quotient.sound (by
            have hab' : a⁻¹ * b ∈ K' := QuotientGroup.leftRel_apply.mp hab
            refine QuotientGroup.leftRel_apply.mpr ?_
            have : (km * a)⁻¹ * (km * b) = a⁻¹ * b := by group
            rwa [this])
        invFun := fun q => Quotient.liftOn q
          (fun x => (QuotientGroup.mk (km⁻¹ * x) : maxGrp 4 ⧸ K'))
          fun a b hab => Quotient.sound (by
            have hab' : a⁻¹ * b ∈ K' := QuotientGroup.leftRel_apply.mp hab
            refine QuotientGroup.leftRel_apply.mpr ?_
            have : (km⁻¹ * a)⁻¹ * (km⁻¹ * b) = a⁻¹ * b := by group
            rwa [this])
        left_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; simp
        right_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; simp }
    have heqv : ∀ q : maxGrp 4 ⧸ K',
        (QuotientGroup.mk (km * rep q) : maxGrp 4 ⧸ K') = eqv q := fun q => by
      have h1 : eqv (QuotientGroup.mk (rep q)) = QuotientGroup.mk (km * rep q) := rfl
      rw [hrep q] at h1; exact h1.symm
    simp_rw [heqv]
    let _ : Fintype (maxGrp 4 ⧸ K') := ft
    exact Equiv.sum_comp eqv (fun q => repPi ((rep q).1 * alpha1) sphVec)
  set μ0 : ℂ := Hvec.1 e0Four
  have hH_eq : Hvec = μ0 • sphVec := repPi_k4_fixed hH_fix
  let M : ℕ := @Fintype.card (maxGrp 4 ⧸ K') ft
  have hM_pos : 0 < M := @Fintype.card_pos (maxGrp 4 ⧸ K') ft ⟨QuotientGroup.mk 1⟩
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
  -- Way 1: evaluate formJ0 on Hvec
  have hway1 : μ0 * ((15 : ℂ) / 16) = (M : ℂ) * ((135 : ℂ) / 32) := by
    have h1 : formJ0.1 Hvec = μ0 * ((15 : ℂ) / 16) := by
      rw [hH_eq, map_smul, smul_eq_mul, formJ0_sphVec]
    have h2 : formJ0.1 Hvec = (M : ℂ) * ((135 : ℂ) / 32) := by
      dsimp only [Hvec]
      rw [map_sum]
      have hterm : ∀ q : maxGrp 4 ⧸ K',
          formJ0.1 (repPi ((rep q).1 * alpha1) sphVec) = (135 : ℂ) / 32 := fun q => by
        rw [repPi.map_mul, Module.End.mul_apply]
        have hfix := LinearMap.congr_fun
          (formJ0_k4_fixed ((maxGrp 4).inv_mem (rep q).2)) (repPi alpha1 sphVec)
        change formJ0.1 (repPi ((rep q).1⁻¹)⁻¹ (repPi alpha1 sphVec)) =
          formJ0.1 (repPi alpha1 sphVec) at hfix
        rw [inv_inv] at hfix
        rw [hfix, formJ0_alpha1]
      simp_rw [hterm]
      simp [Finset.sum_const, M]
    exact h1.symm.trans h2
  -- Way 2: evaluate (T Hvec) on sphVec
  have hway2 : c * (μ0 * ((15 : ℂ) / 16)) = c * ((M : ℂ) * ((225 : ℂ) / 128)) := by
    have h1 : (T Hvec).1 sphVec = c * (μ0 * ((15 : ℂ) / 16)) := by
      rw [hH_eq, map_smul, hTsph]
      simp only [SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, formJ0_sphVec]
      ring
    have h2 : (T Hvec).1 sphVec = c * ((M : ℂ) * ((225 : ℂ) / 128)) := by
      dsimp only [Hvec]
      rw [map_sum]
      have hsum_eval : ∀ (s : Finset (maxGrp 4 ⧸ K'))
          (G : maxGrp 4 ⧸ K' → OMA.S_mo_281381.smoothDual repPi),
          (∑ q ∈ s, G q).1 sphVec = ∑ q ∈ s, (G q).1 sphVec := by
        intro s G
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hsum_eval]
      have hterm : ∀ q : maxGrp 4 ⧸ K',
          (T (repPi ((rep q).1 * alpha1) sphVec)).1 sphVec = c * ((225 : ℂ) / 128) := fun q => by
        rw [hT, hTsph, map_smul]
        change c * formJ0.1 (repPi ((rep q).1 * alpha1)⁻¹ sphVec) = _
        rw [mul_inv_rev, repPi.map_mul, Module.End.mul_apply,
          repPi_sphVec_fixed ((maxGrp 4).inv_mem (rep q).2), formJ0_alpha1_inv]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (M : ℂ) * (c * ((225 : ℂ) / 128)) = _; ring
    exact h1.symm.trans h2
  rw [hway1] at hway2
  have hM_eq := mul_left_cancel₀ hc_ne hway2
  have hnum := mul_left_cancel₀ hM_ne hM_eq
  norm_num at hnum

end

end Mo281381Proof

/-- Counterexample to the question of Jacquet and Rallis (1996, p. 67): for `F = ℚ_[2]` and
`n = 2`, the irreducible smooth degenerate principal series representation `repPi` of
`GL_4(ℚ_[2])` admits a nonzero `H_0`-invariant linear form yet is not self-contragredient. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281381.main) := by
  intro hmain
  exact Mo281381Proof.repPi_not_selfContragredient
    (hmain 2 ℚ_[2] 2 (by norm_num) Mo281381Proof.RepV Mo281381Proof.repPi
      Mo281381Proof.repPi_isSmooth
      Mo281381Proof.repPi_isIrreducible
      Mo281381Proof.repPi_hasDiagPeriod)
