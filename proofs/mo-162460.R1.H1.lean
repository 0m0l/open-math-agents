import OMAReductions.R_mo_162460_R1
import Mathlib

section

open OMA.S_mo_162460
open scoped BigOperators TensorProduct

noncomputable section

private def pSet (E F : BanachSpace) (u : TensorProduct ℝ E F) : Set ℝ :=
  {r : ℝ | ∃ (f : StrongDual ℝ E) (g : StrongDual ℝ F),
    ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ |dualPair f g u| = r}

private def pNorm (E F : BanachSpace) (u : TensorProduct ℝ E F) : ℝ :=
  sSup (pSet E F u)

private def qSet (E F : BanachSpace) (u : TensorProduct ℝ E F) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
    (∑ j, x j ⊗ₜ[ℝ] y j) = u ∧ (∑ j, ‖x j‖ * ‖y j‖) = r}

private def qNorm (E F : BanachSpace) (u : TensorProduct ℝ E F) : ℝ :=
  sInf (qSet E F u)

private lemma exists_tmul_sum {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (u : TensorProduct ℝ E F) :
    ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F), (∑ j, x j ⊗ₜ[ℝ] y j) = u := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add u v ihu ihv =>
      rcases ihu with ⟨n, x₁, y₁, rfl⟩
      rcases ihv with ⟨m, x₂, y₂, rfl⟩
      refine ⟨n + m, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]

private lemma dualPair_tmul {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (x : E) (y : F) : dualPair f g (x ⊗ₜ[ℝ] y) = f x * g y := rfl

private lemma dualPair_zero_left {E F : BanachSpace} (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F) : dualPair (0 : StrongDual ℝ E) g u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

private lemma dualPair_zero_right {E F : BanachSpace} (f : StrongDual ℝ E)
    (u : TensorProduct ℝ E F) : dualPair f (0 : StrongDual ℝ F) u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

private lemma dualPair_smul_left {E F : BanachSpace} (c : ℝ) (f : StrongDual ℝ E)
    (g : StrongDual ℝ F) (u : TensorProduct ℝ E F) :
    dualPair (c • f) g u = c * dualPair f g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul, mul_assoc]
  | add u v ihu ihv => simp [map_add, ihu, ihv, mul_add]

private lemma dualPair_smul_right {E F : BanachSpace} (c : ℝ) (f : StrongDual ℝ E)
    (g : StrongDual ℝ F) (u : TensorProduct ℝ E F) :
    dualPair f (c • g) u = c * dualPair f g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul, mul_left_comm]
  | add u v ihu ihv => simp [map_add, ihu, ihv, mul_add]

private lemma dualPair_map {E₁ E₂ F₁ F₂ : BanachSpace}
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (f : StrongDual ℝ E₂) (g : StrongDual ℝ F₂) (u : TensorProduct ℝ E₁ F₁) :
    dualPair f g (TensorProduct.map S.toLinearMap T.toLinearMap u) =
      dualPair (f.comp S) (g.comp T) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

private lemma abs_dualPair_le_sum {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    {n : ℕ} (x : Fin n → E) (y : Fin n → F) :
    |dualPair f g (∑ j, x j ⊗ₜ[ℝ] y j)| ≤ ‖f‖ * ‖g‖ * (∑ j, ‖x j‖ * ‖y j‖) := by
  rw [map_sum]
  calc |∑ j, dualPair f g (x j ⊗ₜ[ℝ] y j)|
      ≤ ∑ j, |dualPair f g (x j ⊗ₜ[ℝ] y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |f (x j)| * |g (y j)| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dualPair_tmul, abs_mul]
    _ ≤ ∑ j, (‖f‖ * ‖x j‖) * (‖g‖ * ‖y j‖) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul
          (by simpa [Real.norm_eq_abs] using f.le_opNorm (x j))
          (by simpa [Real.norm_eq_abs] using g.le_opNorm (y j))
          (abs_nonneg _) (by positivity)
    _ = ‖f‖ * ‖g‖ * (∑ j, ‖x j‖ * ‖y j‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

private lemma qSet_nonempty (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    (qSet E F u).Nonempty := by
  obtain ⟨n, x, y, hxy⟩ := exists_tmul_sum u
  exact ⟨∑ j, ‖x j‖ * ‖y j‖, n, x, y, hxy, rfl⟩

private lemma qSet_bddBelow (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    BddBelow (qSet E F u) :=
  ⟨0, by
    rintro _ ⟨n, x, y, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => by positivity⟩

private lemma zero_mem_pSet (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    (0 : ℝ) ∈ pSet E F u :=
  ⟨0, 0, by simp, by simp, by simp [dualPair_zero_left]⟩

private lemma pSet_nonempty (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    (pSet E F u).Nonempty :=
  ⟨0, zero_mem_pSet E F u⟩

private lemma pSet_le_qSet {E F : BanachSpace} {u : TensorProduct ℝ E F} {r s : ℝ}
    (hr : r ∈ pSet E F u) (hs : s ∈ qSet E F u) : r ≤ s := by
  rcases hr with ⟨f, g, hf, hg, rfl⟩
  rcases hs with ⟨n, x, y, rfl, rfl⟩
  have hsum_nonneg : 0 ≤ ∑ j, ‖x j‖ * ‖y j‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine (abs_dualPair_le_sum f g x y).trans ?_
  exact mul_le_of_le_one_left hsum_nonneg (mul_le_one₀ hf (norm_nonneg _) hg)

private lemma pSet_bddAbove (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    BddAbove (pSet E F u) := by
  obtain ⟨s, hs⟩ := qSet_nonempty E F u
  exact ⟨s, fun _ hr => pSet_le_qSet hr hs⟩

private lemma pNorm_le_qNorm (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    pNorm E F u ≤ qNorm E F u :=
  le_csInf (qSet_nonempty E F u) fun _ hs =>
    csSup_le (pSet_nonempty E F u) fun _ hr => pSet_le_qSet hr hs

private lemma pNorm_nonneg (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    0 ≤ pNorm E F u :=
  le_csSup (pSet_bddAbove E F u) (zero_mem_pSet E F u)

private lemma pNorm_zero (E F : BanachSpace) : pNorm E F 0 = 0 := by
  refine le_antisymm ?_ (pNorm_nonneg E F 0)
  refine csSup_le (pSet_nonempty E F 0) ?_
  rintro _ ⟨f, g, _, _, rfl⟩
  simp

private lemma pNorm_dual_le_norm (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F) :
    |dualPair f g u| ≤ ‖f‖ * ‖g‖ * pNorm E F u := by
  by_cases hf : ‖f‖ = 0
  · have hf0 : f = 0 := norm_eq_zero.mp hf
    simp [hf0, dualPair_zero_left]
  · by_cases hg : ‖g‖ = 0
    · have hg0 : g = 0 := norm_eq_zero.mp hg
      simp [hg0, dualPair_zero_right]
    · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
      let f' : StrongDual ℝ E := ‖f‖⁻¹ • f
      let g' : StrongDual ℝ F := ‖g‖⁻¹ • g
      have hf' : ‖f'‖ ≤ 1 := by
        dsimp [f']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfpos), inv_mul_cancel₀ hf]
      have hg' : ‖g'‖ ≤ 1 := by
        dsimp [g']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgpos), inv_mul_cancel₀ hg]
      have hmem : |dualPair f' g' u| ∈ pSet E F u := ⟨f', g', hf', hg', rfl⟩
      have hle : |dualPair f' g' u| ≤ pNorm E F u := le_csSup (pSet_bddAbove E F u) hmem
      have heq : |dualPair f' g' u| = (‖f‖ * ‖g‖)⁻¹ * |dualPair f g u| := by
        dsimp [f', g']
        rw [dualPair_smul_left, dualPair_smul_right, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hfpos), abs_of_pos (inv_pos.mpr hgpos), mul_inv, mul_assoc]
      rw [heq] at hle
      have hprod : 0 < ‖f‖ * ‖g‖ := mul_pos hfpos hgpos
      calc |dualPair f g u|
          = (‖f‖ * ‖g‖) * ((‖f‖ * ‖g‖)⁻¹ * |dualPair f g u|) := by
              rw [← mul_assoc, mul_inv_cancel₀ hprod.ne', one_mul]
        _ ≤ ‖f‖ * ‖g‖ * pNorm E F u := mul_le_mul_of_nonneg_left hle hprod.le

private lemma pNorm_add_le (E F : BanachSpace) (u v : TensorProduct ℝ E F) :
    pNorm E F (u + v) ≤ pNorm E F u + pNorm E F v := by
  refine csSup_le (pSet_nonempty E F (u + v)) ?_
  rintro _ ⟨f, g, hf, hg, rfl⟩
  rw [map_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_csSup (pSet_bddAbove E F u) ⟨f, g, hf, hg, rfl⟩
  · exact le_csSup (pSet_bddAbove E F v) ⟨f, g, hf, hg, rfl⟩

private lemma pNorm_smul_le (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    pNorm E F (c • u) ≤ |c| * pNorm E F u := by
  refine csSup_le (pSet_nonempty E F (c • u)) ?_
  rintro _ ⟨f, g, hf, hg, rfl⟩
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_csSup (pSet_bddAbove E F u) ⟨f, g, hf, hg, rfl⟩)
    (abs_nonneg c)

private lemma pNorm_smul (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    pNorm E F (c • u) = |c| * pNorm E F u := by
  by_cases hc : c = 0
  · simp [hc, pNorm_zero]
  · refine le_antisymm (pNorm_smul_le E F c u) ?_
    have h := pNorm_smul_le E F c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, abs_inv] at h
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc |c| * pNorm E F u
        ≤ |c| * (|c|⁻¹ * pNorm E F (c • u)) := mul_le_mul_of_nonneg_left h hcpos.le
      _ = pNorm E F (c • u) := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

private lemma pNorm_tmul_le (E F : BanachSpace) (x : E) (y : F) :
    pNorm E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖ := by
  refine csSup_le (pSet_nonempty E F (x ⊗ₜ[ℝ] y)) ?_
  rintro _ ⟨f, g, hf, hg, rfl⟩
  rw [dualPair_tmul, abs_mul]
  have hfx : |f x| ≤ ‖x‖ := by
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hgy : |g y| ≤ ‖y‖ := by
    calc |g y| = ‖g y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖y‖ := g.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  exact mul_le_mul hfx hgy (abs_nonneg _) (norm_nonneg x)

private lemma pNorm_map_le (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂) (u : TensorProduct ℝ E₁ F₁) :
    pNorm E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * pNorm E₁ F₁ u := by
  refine csSup_le (pSet_nonempty E₂ F₂ _) ?_
  rintro _ ⟨f, g, hf, hg, rfl⟩
  rw [dualPair_map]
  refine (pNorm_dual_le_norm E₁ F₁ (f.comp S) (g.comp T) u).trans ?_
  have hS : ‖f.comp S‖ ≤ ‖S‖ :=
    (ContinuousLinearMap.opNorm_comp_le f S).trans (mul_le_of_le_one_left (norm_nonneg S) hf)
  have hT : ‖g.comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le g T).trans (mul_le_of_le_one_left (norm_nonneg T) hg)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hS hT (norm_nonneg _) (norm_nonneg _))
    (pNorm_nonneg E₁ F₁ u)

private lemma basis_tmul_decomp {M F : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup F] [Module ℝ F] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ M) (w : TensorProduct ℝ M F) :
    ∃ c : ι → F, w = ∑ i, b i ⊗ₜ[ℝ] c i := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul m y =>
      refine ⟨fun i => b.repr m i • y, ?_⟩
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
  | add w₁ w₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      refine ⟨fun i => c₁ i + c₂ i, ?_⟩
      simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]

private lemma pNorm_eq_zero (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    pNorm E F u = 0 ↔ u = 0 := by
  constructor
  · intro hp
    by_contra hu
    obtain ⟨n, x, y, hxy⟩ := exists_tmul_sum u
    let M : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    have : FiniteDimensional ℝ M :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    let x' : Fin n → M := fun j => ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
    let u₀ : TensorProduct ℝ M F := ∑ j, x' j ⊗ₜ[ℝ] y j
    have hu₀ : TensorProduct.map M.subtype LinearMap.id u₀ = u := by
      dsimp [u₀, x']
      rw [map_sum]
      simpa using hxy
    let b := Module.finBasis ℝ M
    obtain ⟨c, hc⟩ := basis_tmul_decomp b u₀
    have hu_sum : u = ∑ i, (b i : E) ⊗ₜ[ℝ] c i := by
      rw [← hu₀, hc, map_sum]
      simp
    have hex : ∃ i₀, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      rw [hu_sum]
      simp [hall]
    obtain ⟨i₀, hi₀⟩ := hex
    let φ₀ : StrongDual ℝ M := (b.coord i₀).toContinuousLinearMap
    obtain ⟨F_ext, hF_ext, _⟩ := exists_extension_norm_eq M φ₀
    let C : ℝ := max 1 ‖F_ext‖
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖F_ext‖)
    let f : StrongDual ℝ E := C⁻¹ • F_ext
    have hf : ‖f‖ ≤ 1 := by
      dsimp [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCpos)]
      rw [inv_mul_le_iff₀ hCpos, mul_one]
      exact le_max_right 1 ‖F_ext‖
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (c i₀) (norm_ne_zero_iff.mpr hi₀)
    have hg : ‖g‖ ≤ 1 := hg_norm.le
    have hval : dualPair f g u = C⁻¹ * ‖c i₀‖ := by
      rw [hu_sum, map_sum]
      have hterm : ∀ i, dualPair f g ((b i : E) ⊗ₜ[ℝ] c i) =
          if i = i₀ then C⁻¹ * ‖c i₀‖ else 0 := by
        intro i
        rw [dualPair_tmul]
        have hfb : f (b i : E) = C⁻¹ * (if i = i₀ then (1 : ℝ) else 0) := by
          change C⁻¹ * F_ext (b i) = _
          rw [hF_ext (b i)]
          change C⁻¹ * b.coord i₀ (b i) = _
          by_cases h : i = i₀
          · subst h
            simp
          · simp [h, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm h)]
        rw [hfb]
        split_ifs with h
        · subst h
          simp [hg_val]
        · simp
      simp_rw [hterm]
      simp
    have hpos : 0 < C⁻¹ * ‖c i₀‖ := mul_pos (inv_pos.mpr hCpos) (norm_pos_iff.mpr hi₀)
    have hle : C⁻¹ * ‖c i₀‖ ≤ pNorm E F u := by
      refine le_csSup (pSet_bddAbove E F u) ⟨f, g, hf, hg, ?_⟩
      rw [hval, abs_of_pos hpos]
    linarith
  · rintro rfl
    exact pNorm_zero E F

private lemma pNorm_subspace_eq (E F : BanachSpace) (M : Submodule ℝ E) (N : Submodule ℝ F)
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ N]
    (v : TensorProduct ℝ M N) (u : TensorProduct ℝ E F)
    (hv : TensorProduct.map M.subtype N.subtype v = u) :
    pNorm ⟨M⟩ ⟨N⟩ v = pNorm E F u := by
  apply le_antisymm
  · refine csSup_le (pSet_nonempty ⟨M⟩ ⟨N⟩ v) ?_
    rintro _ ⟨f₀, g₀, hf₀, hg₀, rfl⟩
    obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq M f₀
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq N g₀
    have hf : ‖f‖ ≤ 1 := hf_norm.le.trans hf₀
    have hg : ‖g‖ ≤ 1 := hg_norm.le.trans hg₀
    have hfc : f.comp M.subtypeL = f₀ := by ext m; exact hf_ext m
    have hgc : g.comp N.subtypeL = g₀ := by ext n; exact hg_ext n
    have hdp : dualPair f₀ g₀ v = dualPair f g u := by
      have h1 := dualPair_map (E₁ := ⟨M⟩) (E₂ := E) (F₁ := ⟨N⟩) (F₂ := F) M.subtypeL N.subtypeL f g v
      rw [hfc, hgc] at h1
      rw [← h1, ← hv]
      rfl
    rw [hdp]
    exact le_csSup (pSet_bddAbove E F u) ⟨f, g, hf, hg, rfl⟩
  · rw [← hv]
    refine (pNorm_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL v).trans ?_
    exact mul_le_of_le_one_left (pNorm_nonneg ⟨M⟩ ⟨N⟩ v)
      (mul_le_one₀ M.norm_subtypeL_le (norm_nonneg _) N.norm_subtypeL_le)

private lemma exists_finite_lift (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u := by
  obtain ⟨n, x, y, hxy⟩ := exists_tmul_sum u
  let M : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  let N : Submodule ℝ F := Submodule.span ℝ (Set.range y)
  have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hN : FiniteDimensional ℝ N := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let x' : Fin n → M := fun j => ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
  let y' : Fin n → N := fun j => ⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨M, N, hM, hN, ∑ j, x' j ⊗ₜ[ℝ] y' j, ?_⟩
  rw [map_sum]
  simpa [x', y'] using hxy

private lemma pNorm_finitely_generated (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    pNorm E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      pNorm ⟨M⟩ ⟨N⟩ v = r} := by
  let R := {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      pNorm ⟨M⟩ ⟨N⟩ v = r}
  change pNorm E F u = sInf R
  obtain ⟨M₀, N₀, hM₀, hN₀, v₀, hv₀⟩ := exists_finite_lift E F u
  have hRne : R.Nonempty := ⟨pNorm ⟨M₀⟩ ⟨N₀⟩ v₀, M₀, N₀, hM₀, hN₀, v₀, hv₀, rfl⟩
  have hReq : ∀ r ∈ R, r = pNorm E F u := by
    rintro _ ⟨M, N, hM, hN, v, hv, rfl⟩
    exact pNorm_subspace_eq E F M N v u hv
  have hRlb : BddBelow R := ⟨pNorm E F u, fun r hr => (hReq r hr).ge⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hRne fun r hr => (hReq r hr).ge
  · exact (csInf_le hRlb ⟨M₀, N₀, hM₀, hN₀, v₀, hv₀, rfl⟩).trans
      (pNorm_subspace_eq E F M₀ N₀ v₀ u hv₀).le

private lemma qNorm_nonneg (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    0 ≤ qNorm E F u :=
  le_csInf (qSet_nonempty E F u) fun _ ⟨_, _, _, _, hr⟩ =>
    hr ▸ Finset.sum_nonneg fun _ _ => by positivity

private lemma qNorm_zero (E F : BanachSpace) : qNorm E F 0 = 0 := by
  refine le_antisymm ?_ (qNorm_nonneg E F 0)
  exact csInf_le (qSet_bddBelow E F 0) ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩

private lemma qNorm_eq_zero (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    qNorm E F u = 0 ↔ u = 0 := by
  constructor
  · intro hq
    exact (pNorm_eq_zero E F u).1
      (le_antisymm ((pNorm_le_qNorm E F u).trans_eq hq) (pNorm_nonneg E F u))
  · rintro rfl
    exact qNorm_zero E F

private lemma qNorm_add_le (E F : BanachSpace) (u v : TensorProduct ℝ E F) :
    qNorm E F (u + v) ≤ qNorm E F u + qNorm E F v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r₁, ⟨n, x₁, y₁, hu, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (qSet_nonempty E F u) (show qNorm E F u < qNorm E F u + ε / 2 by linarith)
  obtain ⟨r₂, ⟨m, x₂, y₂, hv, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (qSet_nonempty E F v) (show qNorm E F v < qNorm E F v + ε / 2 by linarith)
  have hmem : (∑ j, ‖x₁ j‖ * ‖y₁ j‖) + (∑ j, ‖x₂ j‖ * ‖y₂ j‖) ∈ qSet E F (u + v) := by
    refine ⟨n + m, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right, hu, hv]
    · rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
  have hle : qNorm E F (u + v) ≤ (∑ j, ‖x₁ j‖ * ‖y₁ j‖) + (∑ j, ‖x₂ j‖ * ‖y₂ j‖) :=
    csInf_le (qSet_bddBelow E F (u + v)) hmem
  linarith

private lemma qNorm_smul_le (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    qNorm E F (c • u) ≤ |c| * qNorm E F u := by
  by_cases hc : c = 0
  · simp [hc, qNorm_zero]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hcpos]
    refine le_csInf (qSet_nonempty E F u) ?_
    rintro _ ⟨n, x, y, rfl, rfl⟩
    rw [div_le_iff₀' hcpos]
    have hmem : |c| * (∑ j, ‖x j‖ * ‖y j‖) ∈ qSet E F (c • ∑ j, x j ⊗ₜ[ℝ] y j) := by
      refine ⟨n, fun j => c • x j, y, ?_, ?_⟩
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact csInf_le (qSet_bddBelow E F _) hmem

private lemma qNorm_smul (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    qNorm E F (c • u) = |c| * qNorm E F u := by
  by_cases hc : c = 0
  · simp [hc, qNorm_zero]
  · refine le_antisymm (qNorm_smul_le E F c u) ?_
    have h := qNorm_smul_le E F c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, abs_inv] at h
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc |c| * qNorm E F u
        ≤ |c| * (|c|⁻¹ * qNorm E F (c • u)) := mul_le_mul_of_nonneg_left h hcpos.le
      _ = qNorm E F (c • u) := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

private lemma qNorm_tmul_le (E F : BanachSpace) (x : E) (y : F) :
    qNorm E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖ :=
  csInf_le (qSet_bddBelow E F (x ⊗ₜ[ℝ] y)) ⟨1, fun _ => x, fun _ => y, by simp, by simp⟩

private lemma qNorm_dual_le_norm (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F) :
    |dualPair f g u| ≤ ‖f‖ * ‖g‖ * qNorm E F u :=
  (pNorm_dual_le_norm E F f g u).trans
    (mul_le_mul_of_nonneg_left (pNorm_le_qNorm E F u) (by positivity))

private lemma qNorm_map_le (E₁ E₂ F₁ F₂ : BanachSpace)
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂) (u : TensorProduct ℝ E₁ F₁) :
    qNorm E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * qNorm E₁ F₁ u := by
  by_cases hST : ‖S‖ * ‖T‖ = 0
  · rcases mul_eq_zero.mp hST with hS | hT
    · have hS0 : S = 0 := norm_eq_zero.mp hS
      simp [hS0, qNorm_zero]
    · have hT0 : T = 0 := norm_eq_zero.mp hT
      simp [hT0, qNorm_zero]
  · have hSTpos : 0 < ‖S‖ * ‖T‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg S) (norm_nonneg T)) (Ne.symm hST)
    rw [← div_le_iff₀' hSTpos]
    refine le_csInf (qSet_nonempty E₁ F₁ u) ?_
    rintro _ ⟨n, x, y, rfl, rfl⟩
    rw [div_le_iff₀' hSTpos]
    have hmem : (∑ j, ‖S (x j)‖ * ‖T (y j)‖) ∈
        qSet E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap (∑ j, x j ⊗ₜ[ℝ] y j)) := by
      refine ⟨n, fun j => S (x j), fun j => T (y j), ?_, rfl⟩
      rw [map_sum]
      rfl
    refine (csInf_le (qSet_bddBelow E₂ F₂ _) hmem).trans ?_
    calc ∑ j, ‖S (x j)‖ * ‖T (y j)‖
        ≤ ∑ j, (‖S‖ * ‖x j‖) * (‖T‖ * ‖y j‖) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (S.le_opNorm (x j)) (T.le_opNorm (y j)) (norm_nonneg _) (by positivity)
      _ = ‖S‖ * ‖T‖ * (∑ j, ‖x j‖ * ‖y j‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

private lemma qNorm_finitely_generated (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    qNorm E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      qNorm ⟨M⟩ ⟨N⟩ v = r} := by
  let R := {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      qNorm ⟨M⟩ ⟨N⟩ v = r}
  change qNorm E F u = sInf R
  obtain ⟨M₀, N₀, hM₀, hN₀, v₀, hv₀⟩ := exists_finite_lift E F u
  have hRne : R.Nonempty := ⟨qNorm ⟨M₀⟩ ⟨N₀⟩ v₀, M₀, N₀, hM₀, hN₀, v₀, hv₀, rfl⟩
  have hRlb : BddBelow R := ⟨0, by
    rintro _ ⟨M, N, hM, hN, v, _, rfl⟩
    exact qNorm_nonneg ⟨M⟩ ⟨N⟩ v⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hRne ?_
    rintro _ ⟨M, N, hM, hN, v, hv, rfl⟩
    rw [← hv]
    refine (qNorm_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL v).trans ?_
    exact mul_le_of_le_one_left (qNorm_nonneg ⟨M⟩ ⟨N⟩ v)
      (mul_le_one₀ M.norm_subtypeL_le (norm_nonneg _) N.norm_subtypeL_le)
  · refine le_csInf (qSet_nonempty E F u) ?_
    rintro _ ⟨n, x, y, hxy, rfl⟩
    let M : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    let N : Submodule ℝ F := Submodule.span ℝ (Set.range y)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    have hN : FiniteDimensional ℝ N := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
    let x' : Fin n → M := fun j => ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
    let y' : Fin n → N := fun j => ⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩
    let v : TensorProduct ℝ M N := ∑ j, x' j ⊗ₜ[ℝ] y' j
    have hv : TensorProduct.map M.subtype N.subtype v = u := by
      dsimp [v, x', y']
      rw [map_sum]
      simpa using hxy
    have hmem : qNorm ⟨M⟩ ⟨N⟩ v ∈ R := ⟨M, N, hM, hN, v, hv, rfl⟩
    refine (csInf_le hRlb hmem).trans ?_
    have hqmem : (∑ j, ‖x j‖ * ‖y j‖) ∈ qSet ⟨M⟩ ⟨N⟩ v := ⟨n, x', y', rfl, rfl⟩
    exact csInf_le (qSet_bddBelow ⟨M⟩ ⟨N⟩ v) hqmem

end

end

theorem OMA.solution : OMA.R_mo_162460_R1.H1 := by
  let p : OMA.S_mo_162460.TensorNorm := {
    norm := pNorm
    norm_nonneg := pNorm_nonneg
    norm_eq_zero := pNorm_eq_zero
    norm_add_le := pNorm_add_le
    norm_smul := pNorm_smul
    norm_tmul_le := pNorm_tmul_le
    dual_le_norm := pNorm_dual_le_norm
    map_le := pNorm_map_le
    finitely_generated := pNorm_finitely_generated
  }
  let q : OMA.S_mo_162460.TensorNorm := {
    norm := qNorm
    norm_nonneg := qNorm_nonneg
    norm_eq_zero := qNorm_eq_zero
    norm_add_le := qNorm_add_le
    norm_smul := qNorm_smul
    norm_tmul_le := qNorm_tmul_le
    dual_le_norm := qNorm_dual_le_norm
    map_le := qNorm_map_le
    finitely_generated := qNorm_finitely_generated
  }
  exact ⟨p, q, fun _ _ _ => rfl, fun _ _ _ => rfl, pNorm_le_qNorm⟩
