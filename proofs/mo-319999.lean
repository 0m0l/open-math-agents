import OMAStatements.S_mo_319999
import Mathlib

-- Credit: @xor2k (#53479), original Lean proof. Statement by @artnoage.
-- Source: https://mathoverflow.net/questions/319999
-- See also Rmal's answer at https://mathoverflow.net/a/518262.

namespace OMA.P_mo_319999

open OMA.S_mo_319999 Set Finset
open scoped ENNReal

/-! ### Part 1: Fourier characters on `ℓ¹(ℤ)` and constancy on idempotents -/

private noncomputable def eChar (n : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)

private lemma norm_eChar (n : ℤ) (θ : ℝ) : ‖eChar n θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma eChar_add (k m : ℤ) (θ : ℝ) : eChar (k + m) θ = eChar k θ * eChar m θ := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private noncomputable def fourierEval (θ : ℝ) (a : ℤ → ℂ) : ℂ :=
  ∑' n : ℤ, a n * eChar n θ

private lemma summable_mul_eChar {a : ℤ → ℂ} (ha : IsL1 a) (θ : ℝ) :
    Summable (fun n : ℤ => a n * eChar n θ) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_eChar, mul_one] using (show Summable (fun n => ‖a n‖) from ha)

private lemma fourierEval_add {a b : ℤ → ℂ} (ha : IsL1 a) (hb : IsL1 b) (θ : ℝ) :
    fourierEval θ (a + b) = fourierEval θ a + fourierEval θ b := by
  unfold fourierEval
  simp only [Pi.add_apply, add_mul]
  exact (summable_mul_eChar ha θ).tsum_add (summable_mul_eChar hb θ)

private lemma fourierEval_smul (c : ℂ) (a : ℤ → ℂ) (θ : ℝ) :
    fourierEval θ (c • a) = c * fourierEval θ a := by
  unfold fourierEval
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

private lemma fourierEval_conv {a b : ℤ → ℂ} (ha : IsL1 a) (hb : IsL1 b) (θ : ℝ) :
    fourierEval θ (conv a b) = fourierEval θ a * fourierEval θ b := by
  let u : ℤ × ℤ → ℂ := fun p => (a p.1 * eChar p.1 θ) * (b p.2 * eChar p.2 θ)
  have hu_norm : Summable (fun p : ℤ × ℤ => ‖u p‖) := by
    have hmul : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖) :=
      ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    convert hmul using 1
    ext p
    simp only [u, norm_mul, norm_eChar, mul_one]
  have hu : Summable u := hu_norm.of_norm
  have hprod : fourierEval θ a * fourierEval θ b = ∑' p : ℤ × ℤ, u p := by
    unfold fourierEval
    exact (summable_mul_eChar ha θ).tsum_mul_tsum (summable_mul_eChar hb θ) hu
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun ⟨n, k⟩ => by simp
      right_inv := fun ⟨k, m⟩ => by simp }
  have hreindex : (∑' p : ℤ × ℤ, u p) = ∑' p : ℤ × ℤ, u (σ p) :=
    (σ.tsum_eq u).symm
  have huσ : Summable (fun p : ℤ × ℤ => u (σ p)) := hu.comp_injective σ.injective
  rw [hprod, hreindex, huσ.tsum_prod]
  unfold fourierEval conv
  refine tsum_congr (fun n => ?_)
  rw [← tsum_mul_right]
  refine tsum_congr (fun k => ?_)
  dsimp only [u, σ]
  have he : eChar k θ * eChar (n - k) θ = eChar n θ := by
    rw [← eChar_add]; simp
  calc a k * b (n - k) * eChar n θ
      = a k * b (n - k) * (eChar k θ * eChar (n - k) θ) := by rw [he]
    _ = (a k * eChar k θ) * (b (n - k) * eChar (n - k) θ) := by ring

private lemma continuous_fourierEval {a : ℤ → ℂ} (ha : IsL1 a) :
    Continuous (fun θ : ℝ => fourierEval θ a) := by
  refine continuous_tsum (u := fun n : ℤ => ‖a n‖) (fun n => ?_) ha (fun n θ => ?_)
  · unfold eChar
    fun_prop
  · simp only [norm_mul, norm_eChar, mul_one, le_rfl]

private lemma fourierEval_idempotent_const {a : ℤ → ℂ} (ha : IsL1 a) (hid : conv a a = a) :
    (∀ θ : ℝ, fourierEval θ a = 0) ∨ (∀ θ : ℝ, fourierEval θ a = 1) := by
  have h01 : ∀ θ : ℝ, fourierEval θ a = 0 ∨ fourierEval θ a = 1 := by
    intro θ
    have hsq : fourierEval θ a * fourierEval θ a = fourierEval θ a := by
      rw [← fourierEval_conv ha ha θ, hid]
    have hfac : fourierEval θ a * (fourierEval θ a - 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hcont := continuous_fourierEval ha
  by_cases h0 : fourierEval 0 a = 0
  · left
    have hclopen : IsClopen {θ : ℝ | fourierEval θ a = 0} := by
      refine ⟨isClosed_eq hcont continuous_const, ?_⟩
      have heq : {θ : ℝ | fourierEval θ a = 0} = {θ : ℝ | fourierEval θ a ≠ 1} := by
        ext θ
        simp only [mem_ofPred_eq]
        constructor
        · intro h h1; rw [h] at h1; norm_num at h1
        · intro hne; rcases h01 θ with h | h; exact h; exact absurd h hne
      rw [heq]
      exact isOpen_ne_fun hcont continuous_const
    have huniv : {θ : ℝ | fourierEval θ a = 0} = Set.univ :=
      isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    intro θ
    exact (Set.eq_univ_iff_forall.mp huniv) θ
  · right
    have h1 : fourierEval 0 a = 1 := (h01 0).resolve_left h0
    have hclopen : IsClopen {θ : ℝ | fourierEval θ a = 1} := by
      refine ⟨isClosed_eq hcont continuous_const, ?_⟩
      have heq : {θ : ℝ | fourierEval θ a = 1} = {θ : ℝ | fourierEval θ a ≠ 0} := by
        ext θ
        simp only [mem_ofPred_eq]
        constructor
        · intro h h0'; rw [h] at h0'; norm_num at h0'
        · intro hne; rcases h01 θ with h | h; exact absurd h hne; exact h
      rw [heq]
      exact isOpen_ne_fun hcont continuous_const
    have huniv : {θ : ℝ | fourierEval θ a = 1} = Set.univ :=
      isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h1⟩)
    intro θ
    exact (Set.eq_univ_iff_forall.mp huniv) θ

/-! ### Part 2: Elementary `BV(𝕋)` closure properties and periodic indicators -/

private lemma bv_const (c : ℂ) : IsBVCircle (fun _ => c) := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [BoundedVariationOn, eVariationOn]
  simp

private lemma bv_bounded {f : ℝ → ℂ} (hf : IsBVCircle f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M := by
  have hfin : eVariationOn f (Set.Icc 0 1) ≠ ⊤ := hf.2
  refine ⟨‖f 0‖ + (eVariationOn f (Set.Icc 0 1)).toReal, by positivity, ?_⟩
  intro x hx
  have hed : edist (f x) (f 0) ≤ eVariationOn f (Set.Icc 0 1) :=
    eVariationOn.edist_le f hx (Set.left_mem_Icc.mpr zero_le_one)
  have hdist : ‖f x - f 0‖ ≤ (eVariationOn f (Set.Icc 0 1)).toReal := by
    rw [← dist_eq_norm, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
    exact ENNReal.toReal_mono hfin hed
  have htri : ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := by
    calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
  linarith

private lemma bv_add {f g : ℝ → ℂ} (hf : IsBVCircle f) (hg : IsBVCircle g) :
    IsBVCircle (f + g) := by
  refine ⟨fun x => by simp [hf.1 x, hg.1 x], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [Pi.add_apply, edist_dist, dist_eq_norm]
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc ‖f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i))‖
            = ‖(f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i))‖ := by ring_nf
          _ ≤ ‖f (u (i + 1)) - f (u i)‖ + ‖g (u (i + 1)) - g (u i)‖ := norm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f (Set.Icc 0 1) + eVariationOn g (Set.Icc 0 1) :=
        add_le_add (eVariationOn.sum_le hmono hmem) (eVariationOn.sum_le hmono hmem)

private lemma bv_smul (c : ℂ) {f : ℝ → ℂ} (hf : IsBVCircle f) : IsBVCircle (c • f) := by
  refine ⟨fun x => by simp [hf.1 x], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖c‖)) hf.2) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal ‖c‖ * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, edist_dist, dist_eq_norm, ← mul_sub, norm_mul,
          ENNReal.ofReal_mul (norm_nonneg c)]
    _ = ENNReal.ofReal ‖c‖ * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ‖c‖ * eVariationOn f (Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le

private lemma bv_mul {f g : ℝ → ℂ} (hf : IsBVCircle f) (hg : IsBVCircle g) :
    IsBVCircle (f * g) := by
  refine ⟨fun x => by simp [hf.1 x, hg.1 x], ?_⟩
  obtain ⟨Mf, hMf, hfb⟩ := bv_bounded hf
  obtain ⟨Mg, hMg, hgb⟩ := bv_bounded hg
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Mf)) hg.2,
      ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Mg)) hf.2⟩) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((f * g) (u (i + 1))) ((f * g) (u i))
      ≤ ∑ i ∈ Finset.range n,
          (ENNReal.ofReal Mf * edist (g (u (i + 1))) (g (u i)) +
           ENNReal.ofReal Mg * edist (f (u (i + 1))) (f (u i))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [Pi.mul_apply, edist_dist, dist_eq_norm,
          ← ENNReal.ofReal_mul hMf, ← ENNReal.ofReal_mul hMg,
          ← ENNReal.ofReal_add (mul_nonneg hMf (norm_nonneg _)) (mul_nonneg hMg (norm_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        have h1 : f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i) =
            f (u (i + 1)) * (g (u (i + 1)) - g (u i)) + (f (u (i + 1)) - f (u i)) * g (u i) := by ring
        rw [h1]
        have htri := norm_add_le (f (u (i + 1)) * (g (u (i + 1)) - g (u i)))
          ((f (u (i + 1)) - f (u i)) * g (u i))
        rw [norm_mul, norm_mul] at htri
        have hb1 := mul_le_mul_of_nonneg_right (hfb _ (hmem (i + 1))) (norm_nonneg (g (u (i + 1)) - g (u i)))
        have hb2 := mul_le_mul_of_nonneg_left (hgb _ (hmem i)) (norm_nonneg (f (u (i + 1)) - f (u i)))
        linarith
    _ = ENNReal.ofReal Mf * (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) +
        ENNReal.ofReal Mg * (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal Mf * eVariationOn g (Set.Icc 0 1) +
        ENNReal.ofReal Mg * eVariationOn f (Set.Icc 0 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le)
          (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le)

private lemma bv_inv {f : ℝ → ℂ} (hf : IsBVCircle f) {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ ‖f x‖) : IsBVCircle (fun x => (f x)⁻¹) := by
  refine ⟨fun x => by simp [hf.1 x], ?_⟩
  have hinv_nn : 0 ≤ (1 / ε ^ 2 : ℝ) := by positivity
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / ε ^ 2)) hf.2) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)))⁻¹ (f (u i))⁻¹
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (1 / ε ^ 2) * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hinv_nn]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ε ≤ ‖f (u (i + 1))‖ := hge _ (hmem (i + 1))
        have h2 : ε ≤ ‖f (u i)‖ := hge _ (hmem i)
        have hne1 : f (u (i + 1)) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε h1)
        have hne2 : f (u i) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε h2)
        have hsub : (f (u (i + 1)))⁻¹ - (f (u i))⁻¹ =
            -(f (u (i + 1)) - f (u i)) / (f (u (i + 1)) * f (u i)) := by
          field_simp [hne1, hne2]; ring
        rw [hsub, norm_div, norm_neg, norm_mul]
        have hden : ε ^ 2 ≤ ‖f (u (i + 1))‖ * ‖f (u i)‖ := by nlinarith
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    _ = ENNReal.ofReal (1 / ε ^ 2) * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (1 / ε ^ 2) * eVariationOn f (Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le

private noncomputable def indIco (a b : ℝ) (x : ℝ) : ℂ :=
  if a ≤ Int.fract x ∧ Int.fract x < b then 1 else 0

private lemma indIco_mul_self (a b : ℝ) : indIco a b * indIco a b = indIco a b := by
  ext x
  simp only [Pi.mul_apply, indIco]
  split_ifs <;> simp

private lemma indIco_bv {a b : ℝ} (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ 1) :
    IsBVCircle (indIco a b) := by
  refine ⟨fun x => by simp [indIco, Int.fract_add_one], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (show (3 : ℝ≥0∞) ≠ ⊤ by norm_num) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  -- At most 3 indices i < n can have indIco a b (u (i+1)) ≠ indIco a b (u i):
  -- crossing a, crossing b, or reaching 1!
  let S := (Finset.range n).filter (fun i => indIco a b (u (i + 1)) ≠ indIco a b (u i))
  let S1 := (Finset.range n).filter (fun i => u i < a ∧ a ≤ u (i + 1))
  let S2 := (Finset.range n).filter (fun i => u i < b ∧ b ≤ u (i + 1))
  let S3 := (Finset.range n).filter (fun i => u i < 1 ∧ u (i + 1) = 1)
  have hsub : S ⊆ S1 ∪ S2 ∪ S3 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hir, hne⟩
    have h0 : 0 ≤ u i := (hmem i).1
    have h1 : u (i + 1) ≤ 1 := (hmem (i + 1)).2
    have hle : u i ≤ u (i + 1) := hmono (Nat.le_succ i)
    by_cases hu1 : u (i + 1) = 1
    · by_cases hui : u i = 1
      · rw [hui, hu1] at hne; exact absurd rfl hne
      · have hlt1 : u i < 1 := lt_of_le_of_ne (hmem i).2 hui
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hlt1, hu1⟩)
    · have hlt_i1 : u (i + 1) < 1 := lt_of_le_of_ne h1 hu1
      have hlt_i : u i < 1 := lt_of_le_of_lt hle hlt_i1
      have hfi : Int.fract (u i) = u i := Int.fract_eq_self.mpr ⟨h0, hlt_i⟩
      have hfi1 : Int.fract (u (i + 1)) = u (i + 1) := Int.fract_eq_self.mpr ⟨le_trans h0 hle, hlt_i1⟩
      simp only [indIco, hfi, hfi1] at hne
      by_cases hca : u i < a ∧ a ≤ u (i + 1)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hca⟩))
      · by_cases hcb : u i < b ∧ b ≤ u (i + 1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hcb⟩))
        · exfalso
          apply hne
          have hiff : (a ≤ u (i + 1) ∧ u (i + 1) < b) ↔ (a ≤ u i ∧ u i < b) := by
            constructor
            · rintro ⟨ha1, hb1⟩
              exact ⟨by by_contra h; exact hca ⟨lt_of_not_ge h, ha1⟩, lt_of_le_of_lt hle hb1⟩
            · rintro ⟨ha0, hb0⟩
              exact ⟨le_trans ha0 hle, by by_contra h; exact hcb ⟨hb0, le_of_not_gt h⟩⟩
          simp [hiff]
  have hcard1 : S1.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S1, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have hcard2 : S2.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S2, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have hcard3 : S3.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S3, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have hcardS : S.card ≤ 3 := by
    calc S.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 3 := by omega
  calc ∑ i ∈ Finset.range n, edist (indIco a b (u (i + 1))) (indIco a b (u i))
      = ∑ i ∈ S, edist (indIco a b (u (i + 1))) (indIco a b (u i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hni => ?_)
        simp only [S, Finset.mem_filter, hi, true_and, not_not] at hni
        simp [hni]
    _ ≤ ∑ _i ∈ S, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        unfold indIco
        split_ifs <;> simp [edist_dist]
    _ = (S.card : ℝ≥0∞) := by simp
    _ ≤ 3 := by exact_mod_cast hcardS

/-! ### Part 3: Disproof of existence of surjective algebra hom `BV(𝕋) → ℓ¹(ℤ)` -/

open Filter Topology

/-- At any point a BV function has at most three cluster values. Approaching from
either side gives a fixed limit, and at the point itself there is just its value.
Using limits within the domain also covers the endpoints of an interval. -/
private lemma finite_cluster_values {g : ℝ → ℂ} {s : Set ℝ} (hg : BoundedVariationOn g s)
    (x : ℝ) : {y : ℂ | MapClusterPt y (𝓝[s] x) g}.Finite := by
  obtain ⟨l, hl⟩ := hg.exists_tendsto_left x
  obtain ⟨r, hr⟩ := hg.exists_tendsto_right x
  refine (((Set.finite_singleton (g x)).insert r).insert l).subset ?_
  intro y hy
  change MapClusterPt y (𝓝[s] x) g at hy
  have hcover : s ⊆ (s ∩ Set.Iio x) ∪ ((s ∩ Set.Ioi x) ∪ {x}) := by
    intro z hz
    rcases lt_trichotomy z x with h | h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨hz, h⟩)
  have hc := (hy.mono (nhdsWithin_mono x hcover)).clusterPt
  rw [nhdsWithin_union, nhdsWithin_union, nhdsWithin_singleton,
      Filter.map_sup, Filter.map_sup, Filter.map_pure, clusterPt_sup, clusterPt_sup] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hc with h | h | h
  · exact Or.inl (eq_of_nhds_neBot (h.mono hl).neBot)
  · exact Or.inr (Or.inl (eq_of_nhds_neBot (h.mono hr).neBot))
  · exact Or.inr (Or.inr (eq_of_nhds_neBot (h.mono (pure_le_nhds _)).neBot))

private lemma disproof_main :
    ¬ (∃ Φ : (ℝ → ℂ) → (ℤ → ℂ),
        (∀ f, IsBVCircle f → IsL1 (Φ f)) ∧
        (∀ a, IsL1 a → ∃ f, IsBVCircle f ∧ Φ f = a) ∧
        (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f + g) = Φ f + Φ g) ∧
        (∀ (c : ℂ) f, IsBVCircle f → Φ (c • f) = c • Φ f) ∧
        (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f * g) = conv (Φ f) (Φ g))) := by
  rintro ⟨Φ, hL1, hsurj, hadd, hsmul, hmul⟩
  let ψ : ℝ → (ℝ → ℂ) → ℂ := fun θ f => fourierEval θ (Φ f)
  have hψ_add : ∀ θ f g, IsBVCircle f → IsBVCircle g → ψ θ (f + g) = ψ θ f + ψ θ g := by
    intro θ f g hf hg
    simp only [ψ, hadd f g hf hg]
    exact fourierEval_add (hL1 f hf) (hL1 g hg) θ
  have hψ_smul : ∀ θ c f, IsBVCircle f → ψ θ (c • f) = c * ψ θ f := by
    intro θ c f hf
    simp only [ψ, hsmul c f hf]
    exact fourierEval_smul c (Φ f) θ
  have hψ_mul : ∀ θ f g, IsBVCircle f → IsBVCircle g → ψ θ (f * g) = ψ θ f * ψ θ g := by
    intro θ f g hf hg
    simp only [ψ, hmul f g hf hg]
    exact fourierEval_conv (hL1 f hf) (hL1 g hg) θ
  -- Obtain g ∈ BV(𝕋) mapping to δ_1 ∈ ℓ¹(ℤ)
  let δ1 : ℤ → ℂ := fun n => if n = 1 then 1 else 0
  have hδ1_L1 : IsL1 δ1 := by
    refine summable_of_ne_finset_zero (s := {1}) (fun n hn => ?_)
    simp only [Finset.mem_singleton] at hn
    simp [δ1, hn]
  obtain ⟨g, hg_bv, hΦg⟩ := hsurj δ1 hδ1_L1
  have hψg : ∀ θ : ℝ, ψ θ g = eChar 1 θ := by
    intro θ
    simp only [ψ, hΦg, fourierEval, δ1]
    rw [tsum_eq_single (1 : ℤ)]
    · simp
    · intro n hn; simp [hn]
  -- Unit element 1 ∈ BV(𝕋) maps to 1 under ψ θ
  have h1_bv : IsBVCircle (fun _ => (1 : ℂ)) := bv_const 1
  have hψ1 : ∀ θ : ℝ, ψ θ (fun _ => 1) = 1 := by
    intro θ
    have hmul1 : (fun _ => (1 : ℂ)) * g = g := by ext x; simp
    have h1 := hψ_mul θ (fun _ => 1) g h1_bv hg_bv
    rw [hmul1, hψg θ] at h1
    have hne : eChar 1 θ ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hne (by simpa using h1.symm)
  have hψ_const : ∀ θ (c : ℂ), ψ θ (fun _ => c) = c := by
    intro θ c
    have heq : (fun _ : ℝ => c) = c • (fun _ : ℝ => (1 : ℂ)) := by ext x; simp
    rw [heq, hψ_smul θ c _ h1_bv, hψ1 θ, mul_one]
  -- Any f ∈ BV(𝕋) bounded away from 0 on [0, 1] has ψ θ f ≠ 0
  have hψ_ne_zero : ∀ θ f, IsBVCircle f → ∀ ε : ℝ, 0 < ε →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ ‖f x‖) → ψ θ f ≠ 0 := by
    intro θ f hf ε hε hge h0
    have hinv_bv := bv_inv hf hε hge
    have hprod : f * (fun x => (f x)⁻¹) = (fun _ => 1) := by
      ext x
      have hx_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      have hper : ∀ (k : ℤ) (y : ℝ), f (y + k) = f y := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          have : y + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
          rw [this, hf.1, ih]
        | pred k ih =>
          intro y
          have : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [← hf.1, this, ih]
      have hfx : f x = f (Int.fract x) := by
        have hsub : x = Int.fract x + (⌊x⌋ : ℤ) := by unfold Int.fract; ring
        conv_lhs => rw [hsub]
        exact hper ⌊x⌋ (Int.fract x)
      have hne : f x ≠ 0 := by
        rw [hfx]; exact norm_pos_iff.mp (lt_of_lt_of_le hε (hge _ hx_mem))
      simp [hne]
    have hmul_eq := hψ_mul θ f (fun x => (f x)⁻¹) hf hinv_bv
    rw [hprod, hψ1 θ, h0, zero_mul] at hmul_eq
    norm_num at hmul_eq
  -- Every indIco a b is an idempotent, so ψ θ (indIco a b) is constant in θ and ∈ {0, 1}
  have hind_const : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ θ, ψ θ (indIco a b) = 0) ∨ (∀ θ, ψ θ (indIco a b) = 1) := by
    intro a b ha hab hb
    have hbv := indIco_bv ha hab hb
    have hid : conv (Φ (indIco a b)) (Φ (indIco a b)) = Φ (indIco a b) := by
      rw [← hmul _ _ hbv hbv, indIco_mul_self]
    exact fourierEval_idempotent_const (hL1 _ hbv) hid
  -- Build nested bisection sequence directly via Nat.rec:
  let step : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
    let mid := (p.1 + p.2) / 2
    if ψ 0 (indIco p.1 mid) = 1 then (p.1, mid) else (mid, p.2)
  let seq : ℕ → ℝ × ℝ := fun n => step^[n] (0, 1)
  have hseq : ∀ n : ℕ,
      0 ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ 1 ∧
      (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n ∧
      (∀ θ, ψ θ (indIco (seq n).1 (seq n).2) = 1) ∧
      (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    have hinv : ∀ n : ℕ,
        0 ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ 1 ∧
        (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n ∧
        (∀ θ, ψ θ (indIco (seq n).1 (seq n).2) = 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨le_rfl, zero_lt_one, le_rfl, by simp [seq], fun θ => ?_⟩
        have heq : indIco 0 1 = (fun _ => 1) := by
          ext x; simp [indIco, Int.fract_nonneg, Int.fract_lt_one]
        simp only [seq, Function.iterate_zero, id_eq, heq, hψ1]
      | succ n ih =>
        rcases ih with ⟨ha, hab, hb, hlen, hψab⟩
        have hstep_eq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (0, 1)
        rw [hstep_eq]
        dsimp only [step]
        set a := (seq n).1
        set b := (seq n).2
        set mid := (a + b) / 2
        have hmid : mid = (a + b) / 2 := rfl
        have ham : a < mid := by linarith
        have hmb : mid < b := by linarith
        split_ifs with hL
        · refine ⟨ha, ham, le_trans hmb.le hb, by dsimp only; rw [pow_succ]; linarith, ?_⟩
          rcases hind_const ha ham.le (le_trans hmb.le hb) with h0 | h1
          · exfalso; have := h0 0; rw [hL] at this; norm_num at this
          · exact h1
        · refine ⟨le_trans ha ham.le, hmb, hb, by dsimp only; rw [pow_succ]; linarith, ?_⟩
          have hleft0 : ∀ θ, ψ θ (indIco a mid) = 0 :=
            (hind_const ha ham.le (le_trans hmb.le hb)).resolve_right (fun h1 => hL (h1 0))
          have hsum_ind : indIco a mid + indIco mid b = indIco a b := by
            ext x; simp only [Pi.add_apply, indIco]
            by_cases h1 : a ≤ Int.fract x ∧ Int.fract x < mid
            · have h2 : ¬ (mid ≤ Int.fract x ∧ Int.fract x < b) := fun h => by linarith [h1.2, h.1]
              have h3 : a ≤ Int.fract x ∧ Int.fract x < b := ⟨h1.1, lt_trans h1.2 hmb⟩
              simp [h1, h3]
            · by_cases h2 : mid ≤ Int.fract x ∧ Int.fract x < b
              · have h3 : a ≤ Int.fract x ∧ Int.fract x < b := ⟨le_trans ham.le h2.1, h2.2⟩
                simp [h2, h3]
              · have h3 : ¬ (a ≤ Int.fract x ∧ Int.fract x < b) := by
                  rintro ⟨h3a, h3b⟩
                  by_cases hm : Int.fract x < mid
                  · exact h1 ⟨h3a, hm⟩
                  · exact h2 ⟨le_of_not_gt hm, h3b⟩
                simp [h1, h2, h3]
          intro θ
          have := hψ_add θ (indIco a mid) (indIco mid b)
            (indIco_bv ha ham.le (le_trans hmb.le hb)) (indIco_bv (le_trans ha ham.le) hmb.le hb)
          rw [hsum_ind, hψab θ, hleft0 θ, zero_add] at this
          exact this.symm
    intro n
    rcases hinv n with ⟨ha, hab, hb, hlen, hψab⟩
    have hstep_eq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n (0, 1)
    refine ⟨ha, hab, hb, hlen, hψab, ?_, ?_⟩
    · rw [hstep_eq]; dsimp only [step]; split_ifs <;> linarith
    · rw [hstep_eq]; dsimp only [step]; split_ifs <;> linarith
  -- Common limit point x0 ∈ [0, 1] with (seq n).1 ≤ x0 ≤ (seq n).2 for all n
  have ha_mono : Monotone (fun n => (seq n).1) := monotone_nat_of_le_succ (fun n => (hseq n).2.2.2.2.2.1)
  have hb_anti : Antitone (fun n => (seq n).2) := antitone_nat_of_succ_le (fun n => (hseq n).2.2.2.2.2.2)
  have hab_le : ∀ n m : ℕ, (seq n).1 ≤ (seq m).2 := fun n m => by
    calc (seq n).1 ≤ (seq (max n m)).1 := ha_mono (le_max_left n m)
      _ ≤ (seq (max n m)).2 := (hseq (max n m)).2.1.le
      _ ≤ (seq m).2 := hb_anti (le_max_right n m)
  let x0 : ℝ := ⨆ n : ℕ, (seq n).1
  have hx0_ge : ∀ n : ℕ, (seq n).1 ≤ x0 := fun n =>
    le_ciSup ⟨1, Set.forall_mem_range.mpr (fun m => le_trans (hseq m).2.1.le (hseq m).2.2.1)⟩ n
  have hx0_le : ∀ n : ℕ, x0 ≤ (seq n).2 := fun n =>
    ciSup_le (fun m => hab_le m n)
  -- Each selected half-open interval contains arbitrarily close approximations
  -- to every character value. Otherwise the function h below would be invertible.
  have hhit (n : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
      ∃ x ∈ Set.Ico (seq n).1 (seq n).2, ‖g x - eChar 1 θ‖ < ε := by
    rcases hseq n with ⟨ha, hab, hb, _, hψab, _, _⟩
    let ind := indIco (seq n).1 (seq n).2
    have hind_bv : IsBVCircle ind := indIco_bv ha hab.le hb
    let c := eChar 1 θ
    let h : ℝ → ℂ := (g + (-c) • (fun _ => 1)) * ind + ((fun _ => 1) + (-1 : ℂ) • ind)
    have hh_bv : IsBVCircle h :=
      bv_add (bv_mul (bv_add hg_bv (bv_smul (-c) h1_bv)) hind_bv)
        (bv_add h1_bv (bv_smul (-1 : ℂ) hind_bv))
    have hψh : ψ θ h = 0 := by
      simp only [h]
      rw [hψ_add θ _ _ (bv_mul (bv_add hg_bv (bv_smul (-c) h1_bv)) hind_bv)
            (bv_add h1_bv (bv_smul (-1 : ℂ) hind_bv)),
          hψ_mul θ _ _ (bv_add hg_bv (bv_smul (-c) h1_bv)) hind_bv,
          hψ_add θ _ _ hg_bv (bv_smul (-c) h1_bv),
          hψ_smul θ (-c) _ h1_bv,
          hψ_add θ _ _ h1_bv (bv_smul (-1 : ℂ) hind_bv),
          hψ_smul θ (-1 : ℂ) _ hind_bv,
          hψg θ, hψ1 θ, hψab θ]
      ring
    by_contra hall
    push Not at hall
    have hge : ∀ x ∈ Set.Icc (0 : ℝ) 1, min ε 1 ≤ ‖h x‖ := by
      intro x hx
      by_cases hin : (seq n).1 ≤ Int.fract x ∧ Int.fract x < (seq n).2
      · have hind1 : ind x = 1 := by simp only [ind, indIco, if_pos hin]
        have hhx : h x = g x - c := by simp [h, hind1]; ring
        have hgx : g x = g (Int.fract x) := by
          rcases hx.2.eq_or_lt with h1 | hlt
          · subst x
            simpa using hg_bv.1 0
          · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]
        rw [hhx, hgx]
        exact (min_le_left _ _).trans (hall _ hin)
      · have hind0 : ind x = 0 := by simp only [ind, indIco, if_neg hin]
        have hhx : h x = 1 := by simp [h, hind0]
        rw [hhx, norm_one]
        exact min_le_right _ _
    exact hψ_ne_zero θ h hh_bv _ (lt_min hε zero_lt_one) hge hψh
  -- Every character value is a cluster value at the common point of the closed
  -- intervals. Choose an interval shorter than the given neighborhood radius.
  have hfin : (Set.range (eChar 1)).Finite := by
    refine (finite_cluster_values hg_bv.2 x0).subset ?_
    rintro _ ⟨θ, rfl⟩
    change MapClusterPt (eChar 1 θ) (𝓝[Set.Icc (0 : ℝ) 1] x0) g
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.mp hU
    apply Filter.frequently_iff.mpr
    intro V hV
    obtain ⟨δ, hδ, hV'⟩ := Metric.mem_nhdsWithin_iff.mp hV
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨x, hx, hgx⟩ := hhit n θ hε
    have hd : dist x x0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [hx.1, hx.2, hx0_ge n, hx0_le n, (hseq n).2.2.2.1, hn]
    refine ⟨x, hV' ⟨hd, (hseq n).1.trans hx.1, hx.2.le.trans (hseq n).2.2.1⟩, hU' ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm]
  -- A continuous character on ℝ with finite image must be constant.
  have hc : Continuous (eChar 1) := by unfold eChar; fun_prop
  refine (isPreconnected_range hc).infinite_of_nontrivial ?_ hfin
  refine ⟨eChar 1 0, ⟨0, rfl⟩, eChar 1 (1 / 2), ⟨1 / 2, rfl⟩, ?_⟩
  have he0 : eChar 1 0 = 1 := by simp [eChar]
  have he2 : eChar 1 (1 / 2) = -1 := by
    unfold eChar
    have : ((2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [he0, he2]
  norm_num

end OMA.P_mo_319999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319999.main) :=
  OMA.P_mo_319999.disproof_main
