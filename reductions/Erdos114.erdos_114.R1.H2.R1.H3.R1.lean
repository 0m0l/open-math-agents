import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H3 (Degrees 28 through 255)

Following Teng Zhang (arXiv:2611.12830, Section 9, Proposition `prop:finite-line`), we reduce the
finite-degree inverse-line Cauchy–Crofton deficit bound `> 4/5` for `28 ≤ n ≤ 255` into four
self-contained hypotheses while proving target-line normalization, centered Newton power-sum
bounds (`j = 2, 3, 4`), Maclaurin binomial bounds, and critical-value diameter assembly outright:

- `H1`: Sampled iterated-derivative energy and ordered root-moment bounds (`lem:sampled-derivative`
  and `lem:ordered-radii`).
- `H2`: Parallel-slice Rolle zero counting, Lagrange interpolation, and `η ∂ / sin(η ∂)` recovery
  of `Q'` on `‖z‖ ≤ r`.
- `H3`: Rouché comparison against `B_a(z)` confining all critical points of `G` to `‖ζ‖ < r`.
- `H4`: Closed-form rational interpolation certificate across all 228 degrees `28 ≤ n ≤ 255`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1

open Polynomial MeasureTheory Filter Metric Finset Real
open scoped Topology ENNReal

section AffineLineNormalization

private lemma integral_comp_neg_real (f : ℝ → ℝ) :
    (∫ h : ℝ, f (-h)) = ∫ h : ℝ, f h := by
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have emb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  simpa [Measure.restrict_univ] using mp.setIntegral_preimage_emb emb f Set.univ

private lemma Ioo_split_ae_eq {P c : ℝ} (hc0 : 0 < c) (hcP : c < P) :
    (Set.Ioo 0 c ∪ Set.Ioo c P : Set ℝ) =ᵐ[volume] Set.Ioo 0 P := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have hsub : (Set.Ioo 0 c ∪ Set.Ioo c P) \ Set.Ioo 0 P = ∅ := by
      ext x
      constructor
      · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
        · exact hnot ⟨h1, by linarith⟩
        · exact hnot ⟨by linarith, h2⟩
      · rintro ⟨⟩
    simp [hsub]
  · apply measure_mono_null (t := ({c} : Set ℝ))
    · rintro x ⟨⟨hx0, hxP⟩, hnot⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hx0, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hxP⟩)
    · simp

private lemma integral_Ioo_periodic_add_unit {P : ℝ} (_hP : 0 < P) (φ : ℝ → ℝ)
    (hper : Function.Periodic φ P) {r : ℝ} (hr0 : 0 ≤ r) (hrP : r < P) :
    (∫ θ in Set.Ioo 0 P, φ (θ + r)) = ∫ θ in Set.Ioo 0 P, φ θ := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp
  · have hPr0 : 0 < P - r := by linarith
    have hPrP : P - r < P := by linarith
    have hae1 := Ioo_split_ae_eq hPr0 hPrP
    have hae2 := Ioo_split_ae_eq hrpos hrP
    have hdisj1 : Disjoint (Set.Ioo 0 (P - r)) (Set.Ioo (P - r) P) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    have hdisj2 : Disjoint (Set.Ioo 0 r) (Set.Ioo r P) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    have mp1 := measurePreserving_add_right (volume : Measure ℝ) r
    have emb1 := (MeasurableEquiv.addRight r).measurableEmbedding
    have hpre1 : (fun x : ℝ => x + r) ⁻¹' Set.Ioo r P = Set.Ioo 0 (P - r) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;>
        exact ⟨by linarith, by linarith⟩
    have hint1 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 (P - r)) ↔
        IntegrableOn φ (Set.Ioo r P) := by
      rw [← hpre1]; exact mp1.integrableOn_comp_preimage emb1
    have hset1 : (∫ θ in Set.Ioo 0 (P - r), φ (θ + r)) = ∫ y in Set.Ioo r P, φ y := by
      rw [← hpre1]; exact mp1.setIntegral_preimage_emb emb1 φ (Set.Ioo r P)
    have mp2 := measurePreserving_add_right (volume : Measure ℝ) (r - P)
    have emb2 := (MeasurableEquiv.addRight (r - P)).measurableEmbedding
    have hpre2 : (fun x : ℝ => x + (r - P)) ⁻¹' Set.Ioo 0 r = Set.Ioo (P - r) P := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;>
        exact ⟨by linarith, by linarith⟩
    have hfun2 : (fun θ : ℝ => φ (θ + r)) = (fun θ : ℝ => φ (θ + (r - P))) := by
      funext θ
      have hp := hper (θ + (r - P))
      have heq : θ + (r - P) + P = θ + r := by ring
      rw [heq] at hp
      exact hp
    have hint2 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo (P - r) P) ↔
        IntegrableOn φ (Set.Ioo 0 r) := by
      rw [hfun2, ← hpre2]; exact mp2.integrableOn_comp_preimage emb2
    have hset2 : (∫ θ in Set.Ioo (P - r) P, φ (θ + r)) = ∫ y in Set.Ioo 0 r, φ y := by
      rw [hfun2, ← hpre2]; exact mp2.setIntegral_preimage_emb emb2 φ (Set.Ioo 0 r)
    have hint_iff : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) ↔
        IntegrableOn φ (Set.Ioo 0 P) := by
      rw [← integrableOn_congr_set_ae hae1, integrableOn_union, hint1, hint2,
        ← integrableOn_congr_set_ae hae2, integrableOn_union, and_comm]
    by_cases hint : IntegrableOn φ (Set.Ioo 0 P)
    · have hint_shift : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) := hint_iff.mpr hint
      have hi12 : IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 (P - r)) ∧
          IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo (P - r) P) := by
        rwa [← integrableOn_congr_set_ae hae1, integrableOn_union] at hint_shift
      have hj12 : IntegrableOn φ (Set.Ioo 0 r) ∧ IntegrableOn φ (Set.Ioo r P) := by
        rwa [← integrableOn_congr_set_ae hae2, integrableOn_union] at hint
      rw [← setIntegral_congr_set hae1, setIntegral_union hdisj1 measurableSet_Ioo hi12.1 hi12.2,
        hset1, hset2, add_comm, ← setIntegral_union hdisj2 measurableSet_Ioo hj12.1 hj12.2,
        setIntegral_congr_set hae2]
    · have hnot_shift : ¬ IntegrableOn (fun θ => φ (θ + r)) (Set.Ioo 0 P) :=
        fun h => hint (hint_iff.mp h)
      rw [MeasureTheory.integral_undef hnot_shift, MeasureTheory.integral_undef hint]

private lemma integral_Ioo_periodic_add {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ)
    (hper : Function.Periodic φ P) (α : ℝ) :
    (∫ θ in Set.Ioo 0 P, φ (θ + α)) = ∫ θ in Set.Ioo 0 P, φ θ := by
  let m : ℤ := ⌊α / P⌋
  let r : ℝ := α - (m : ℝ) * P
  have hr0 : 0 ≤ r := by
    have h1 : (m : ℝ) ≤ α / P := Int.floor_le (α / P)
    have h2 : (m : ℝ) * P ≤ α := (le_div_iff₀ hP).mp h1
    dsimp [r]; linarith
  have hrP : r < P := by
    have h1 : α / P < (m : ℝ) + 1 := Int.lt_floor_add_one (α / P)
    have h2 : α < ((m : ℝ) + 1) * P := (div_lt_iff₀ hP).mp h1
    dsimp [r]; linarith
  have hfun : (fun θ : ℝ => φ (θ + α)) = (fun θ : ℝ => φ (θ + r)) := by
    funext θ
    have hm := hper.int_mul m (θ + r)
    have heq : θ + r + (m : ℝ) * P = θ + α := by dsimp [r]; ring
    rw [heq] at hm
    exact hm
  rw [hfun]
  exact integral_Ioo_periodic_add_unit hP φ hper hr0 hrP

private lemma ncard_neg_preimage (Q : ℝ → Prop) :
    {x : ℝ | Q (-x)}.ncard = {x : ℝ | Q x}.ncard := by
  have heq : {x : ℝ | Q (-x)} = Neg.neg '' {x : ℝ | Q x} := by
    ext x
    change Q (-x) ↔ x ∈ Neg.neg '' {y : ℝ | Q y}
    rw [Set.mem_image]
    exact ⟨fun h => ⟨-x, h, neg_neg x⟩, fun ⟨y, hy, hyx⟩ => by rwa [← hyx, neg_neg]⟩
  rw [heq, Set.ncard_image_of_injective _ neg_injective]

private lemma affine_line_slice_reduction {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X]) (hF : F.Monic)
    (hdF : F.natDegree = n) (hcF : F.coeff (n - 1) = 0)
    (hmax : ∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2)
    (w₀ : ℂ) (ψ : ℝ) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧ ‖G.eval x - G.eval y‖ = 2) ∧
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) =
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  let α : ℝ := ψ / (n : ℝ)
  let u : ℂ := Complex.exp (-(ψ : ℂ) * Complex.I)
  let v : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [show -(ψ : ℂ) * Complex.I = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-ψ)
  have hv_norm : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu_norm
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv_norm
  have hvn : u * v ^ n = 1 := by
    dsimp [u, v, α]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp0 : -(ψ : ℂ) * Complex.I + (n : ℕ) * (((ψ / (n : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
      have hnC0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      push_cast; field_simp; ring
    rw [hexp0, Complex.exp_zero]
  let G : ℂ[X] := C u * (F - C w₀).comp (C v * X)
  have hFw_deg : (F - C w₀).natDegree = n := by rw [natDegree_sub_C, hdF]
  have hFw_lc : (F - C w₀).leadingCoeff = 1 := by
    have hlt : (C w₀).degree < F.degree :=
      degree_C_le.trans_lt (by rw [degree_eq_natDegree hF.ne_zero, hdF]; exact_mod_cast hn_pos)
    rw [leadingCoeff_sub_of_degree_lt hlt, hF.leadingCoeff]
  have hCvX_deg : (C v * X).natDegree = 1 := natDegree_C_mul_X v hv0
  have hG_deg : G.natDegree = n := by
    dsimp [G]; rw [natDegree_C_mul hu0, natDegree_comp, hFw_deg, hCvX_deg, mul_one]
  have hG_monic : G.Monic := by
    change G.leadingCoeff = 1
    dsimp [G]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hCvX_deg]; exact one_ne_zero),
      hFw_lc, hFw_deg, leadingCoeff_C_mul_X, one_mul, hvn]
  have hG_center : G.coeff (n - 1) = 0 := by
    dsimp [G]
    rw [coeff_C_mul, (F - C w₀).comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
    have hsum0 : ∑ i ∈ (F - C w₀).support,
        (C ((F - C w₀).coeff i) * (C v * X) ^ i).coeff (n - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with hi
      · subst hi
        have hn1 : n - 1 ≠ 0 := by omega
        simp [coeff_sub, coeff_C, hn1, hcF]
      · ring
    rw [hsum0, mul_zero]
  have hG_eval : ∀ z : ℂ, G.eval z = u * (F.eval (v * z) - w₀) := fun z => by simp [G, eval_comp]
  have hG_deriv_root : ∀ z : ℂ, G.derivative.IsRoot z ↔ F.derivative.IsRoot (v * z) := by
    intro z
    have hder : G.derivative = C (u * v) * F.derivative.comp (C v * X) := by
      dsimp [G]
      rw [derivative_C_mul, derivative_comp, derivative_sub, derivative_C, sub_zero,
        derivative_C_mul, derivative_X, mul_one, C_mul, mul_assoc]
    simp only [IsRoot.def, hder, eval_mul, eval_C, eval_comp, eval_X, mul_eq_zero,
      mul_ne_zero hu0 hv0, false_or]
  obtain ⟨x₀, y₀, hx₀, hy₀, hdist₀⟩ := hmax
  have hG_max : ∃ x y : ℂ, G.derivative.IsRoot x ∧ G.derivative.IsRoot y ∧
      ‖G.eval x - G.eval y‖ = 2 := by
    refine ⟨v⁻¹ * x₀, v⁻¹ * y₀, ?_, ?_, ?_⟩
    · rw [hG_deriv_root, mul_inv_cancel_left₀ hv0]; exact hx₀
    · rw [hG_deriv_root, mul_inv_cancel_left₀ hv0]; exact hy₀
    · rw [hG_eval, hG_eval, mul_inv_cancel_left₀ hv0, mul_inv_cancel_left₀ hv0,
        ← mul_sub, norm_mul, hu_norm, one_mul, sub_sub_sub_cancel_right, hdist₀]
  refine ⟨G, hG_monic, hG_deg, hG_center, hG_max, ?_⟩
  congr 1
  let Φ : ℝ → ℝ := fun θ => ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))
  have hΦ_per : Function.Periodic Φ Real.pi := by
    intro θ
    dsimp only [Φ]
    have hpt : ∀ h : ℝ,
        {x : ℝ | (u * (F.eval (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}.ncard =
        {x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0}.ncard := by
      intro h
      have hexp : ∀ x : ℝ,
          Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
        intro x; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      simp_rw [hexp]
      exact ncard_neg_preimage (fun x : ℝ =>
        (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) - w₀)).im = 0)
    simp_rw [hpt]
    exact integral_comp_neg_real (fun h : ℝ => (n : ℝ) -
      (({x : ℝ | (u * (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))
  have hG_slice : ∀ θ : ℝ,
      (∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) = Φ (θ + α) := by
    intro θ
    dsimp only [Φ]
    congr 1; funext h; congr 1; congr 1; congr 1; ext x
    change (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ↔
      (u * (F.eval (Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0
    rw [hG_eval]
    have hvrot : v * (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) =
        Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      dsimp [v]; rw [← mul_assoc]; congr 1; push_cast; rw [← Complex.exp_add]; congr 1; ring
    rw [hvrot]
  simp_rw [hG_slice]
  rw [integral_Ioo_periodic_add Real.pi_pos Φ hΦ_per α]

end AffineLineNormalization

section SymmetricAndNewtonBounds

private lemma esymm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    0 ≤ ∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i :=
  Finset.sum_nonneg fun _ ht =>
    Finset.prod_nonneg fun i hi => ha i ((Finset.mem_powersetCard.mp ht).1 hi)

private lemma esymm_insert_succ_ring {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → R) {i : ι} (hi : i ∉ s) (k : ℕ) :
    (∑ t ∈ (insert i s).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hnot : i ∉ u := fun h => hi ((Finset.mem_powersetCard.mp hu1).1 h)
    rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_insert_self i t)
  rw [Finset.powersetCard_succ_insert hi, show k.succ = k + 1 from rfl,
    Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powersetCard.mp ht).1 h)
    exact Finset.prod_insert hit
  · intro t₁ ht₁ t₂ ht₂ heq
    have hit₁ : i ∉ t₁ := fun h => hi ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hit₂ : i ∉ t₂ := fun h => hi ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun u : Finset ι => u.erase i) heq
    simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h1

private lemma esymm_one_eq_sum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → R) :
    (∑ t ∈ s.powersetCard 1, ∏ l ∈ t, a l) = ∑ i ∈ s, a i := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

private lemma newton_identities_up_to_four {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    let e := fun k => ∑ t ∈ s.powersetCard k, ∏ l ∈ t, z l
    let p := fun q => ∑ i ∈ s, (z i) ^ q
    (2 * e 2 - e 1 * p 1 + p 2 = 0) ∧
    (3 * e 3 - e 2 * p 1 + e 1 * p 2 - p 3 = 0) ∧
    (4 * e 4 - e 3 * p 1 + e 2 * p 2 - e 1 * p 3 + p 4 = 0) := by
  induction s using Finset.induction_on with
  | empty =>
    have h2 : (∅ : Finset ι).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    have h3 : (∅ : Finset ι).powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    have h4 : (∅ : Finset ι).powersetCard 4 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h2, h3, h4]
  | @insert a s ha ih =>
    rcases ih with ⟨ih2, ih3, ih4⟩
    have he0 : (∑ t ∈ s.powersetCard 0, ∏ l ∈ t, z l) = 1 := by simp
    have he1 : (∑ t ∈ (insert a s).powersetCard 1, ∏ l ∈ t, z l) =
        (∑ t ∈ s.powersetCard 1, ∏ l ∈ t, z l) + z a := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, esymm_insert_succ_ring s z ha 0, he0, mul_one]
    have he2 := esymm_insert_succ_ring s z ha 1
    have he3 := esymm_insert_succ_ring s z ha 2
    have he4 := esymm_insert_succ_ring s z ha 3
    have hp1 : (∑ i ∈ insert a s, (z i) ^ 1) = (z a) ^ 1 + ∑ i ∈ s, (z i) ^ 1 := Finset.sum_insert ha
    have hp2 : (∑ i ∈ insert a s, (z i) ^ 2) = (z a) ^ 2 + ∑ i ∈ s, (z i) ^ 2 := Finset.sum_insert ha
    have hp3 : (∑ i ∈ insert a s, (z i) ^ 3) = (z a) ^ 3 + ∑ i ∈ s, (z i) ^ 3 := Finset.sum_insert ha
    have hp4 : (∑ i ∈ insert a s, (z i) ^ 4) = (z a) ^ 4 + ∑ i ∈ s, (z i) ^ 4 := Finset.sum_insert ha
    have hs1 : (∑ t ∈ s.powersetCard 1, ∏ l ∈ t, z l) = ∑ i ∈ s, (z i) ^ 1 := by
      rw [esymm_one_eq_sum]; simp
    dsimp at ih2 ih3 ih4 ⊢
    rw [he1, he2, he3, he4, hp1, hp2, hp3, hp4]
    have he2' : (∑ t ∈ s.powersetCard (1 + 1), ∏ l ∈ t, z l) =
        ∑ t ∈ s.powersetCard 2, ∏ l ∈ t, z l := rfl
    have he3' : (∑ t ∈ s.powersetCard (2 + 1), ∏ l ∈ t, z l) =
        ∑ t ∈ s.powersetCard 3, ∏ l ∈ t, z l := rfl
    have he4' : (∑ t ∈ s.powersetCard (3 + 1), ∏ l ∈ t, z l) =
        ∑ t ∈ s.powersetCard 4, ∏ l ∈ t, z l := rfl
    rw [he2', he3', he4']
    simp only [pow_one] at hs1 ih2 ih3 ih4 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ih2 + z a * hs1
    · linear_combination ih3 + z a * ih2
    · linear_combination ih4 + z a * ih3

private lemma esymm_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      (((s.card - k : ℕ) : ℝ)) * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have h1 : ∀ i ∈ s,
      (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ t ∈ s.powersetCard k, if i ∉ t then ∏ l ∈ t, a l else 0 := by
    intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext t
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
      exact ⟨fun ⟨⟨hts, hit⟩, hc⟩ => ⟨⟨hts, hc⟩, hit⟩,
             fun ⟨⟨hts, hc⟩, hit⟩ => ⟨⟨hts, hit⟩, hc⟩⟩
    · intros; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
  have hfil : s.filter (fun i => i ∉ t) = s \ t := by ext i; simp [Finset.mem_sdiff]
  have hsub : (∑ x ∈ s, if x ∉ t then ∏ l ∈ t, a l else 0) =
      ((s \ t).card : ℝ) * ∏ l ∈ t, a l := by
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
  rw [hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr hts, htc]

private lemma esymm_weighted_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, a i * ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l := by
  have h1 : ∀ i ∈ s,
      a i * (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ u ∈ s.powersetCard (k + 1), if i ∈ u then ∏ l ∈ u, a l else 0 := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => insert i t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      have hit : i ∉ t := (Finset.subset_erase.mp hts).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hi (Finset.subset_erase.mp hts).1,
        by rw [Finset.card_insert_of_notMem hit, htc]⟩, Finset.mem_insert_self i t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hit₁ : i ∉ t₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₁).1).2
      have hit₂ : i ∉ t₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₂).1).2
      have h' := congrArg (fun u : Finset ι => u.erase i) heq
      simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h'
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hu
      obtain ⟨⟨hus, huc⟩, hiu⟩ := hu
      refine ⟨u.erase i, ?_, Finset.insert_erase hiu⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i hus, by rw [Finset.card_erase_of_mem hiu, huc]; omega⟩
    · intro t ht
      have hit : i ∉ t := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht).1).2
      rw [Finset.prod_insert hit]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu
  have hsub : (∑ i ∈ s, if i ∈ u then ∏ l ∈ u, a l else 0) =
      (u.card : ℝ) * ∏ l ∈ u, a l := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hus,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsub, huc]

private lemma esymm_erase_diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    (∑ t ∈ (s.erase i).powersetCard (k + 1), ∏ l ∈ t, a l) -
      (∑ t ∈ (s.erase j).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (a j - a i) * ∑ t ∈ ((s.erase i).erase j).powersetCard k, ∏ l ∈ t, a l := by
  have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hij' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have h1 := esymm_insert_succ_ring ((s.erase i).erase j) a (Finset.notMem_erase j (s.erase i)) k
  have h2 := esymm_insert_succ_ring ((s.erase j).erase i) a (Finset.notMem_erase i (s.erase j)) k
  rw [Finset.insert_erase hji] at h1
  rw [Finset.insert_erase hij', Finset.erase_right_comm] at h2
  linear_combination h1 - h2

private lemma esymm_mean_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) (hk : k ≤ s.card) :
    (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) ≤
      (s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ s.card := by omega
    have hkR : (k : ℝ) ≤ s.card := Nat.cast_le.mpr hk'
    have hi := ih hk'
    let e : ι → ℝ := fun i => ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l
    have hp : ∀ i ∈ s, ∀ j ∈ s, (a i - a j) * (e i - e j) ≤ 0 := by
      intro i his j hjs
      by_cases hij : i = j
      · subst hij; simp
      · cases k with
        | zero => simp [e]
        | succ k' =>
          dsimp only [e]
          rw [esymm_erase_diff s a his hjs hij k']
          have hnn := esymm_nonneg ((s.erase i).erase j) a
            (fun l hl => ha l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) k'
          nlinarith [mul_nonneg (sq_nonneg (a i - a j)) hnn]
    have hsum_pair : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (e i - e j)) ≤ 0 :=
      Finset.sum_nonpos fun i his => Finset.sum_nonpos fun j hjs => hp i his j hjs
    have hexpand : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (e i - e j)) =
        2 * (s.card : ℝ) * (∑ i ∈ s, a i * e i) - 2 * (∑ i ∈ s, a i) * (∑ i ∈ s, e i) := by
      have hsub : ∀ i ∈ s, (∑ j ∈ s, (a i - a j) * (e i - e j)) =
          (s.card : ℝ) * (a i * e i) - a i * (∑ j ∈ s, e j) -
            e i * (∑ j ∈ s, a j) + (∑ j ∈ s, a j * e j) := by
        intro i _
        have hlin : ∀ j : ι, (a i - a j) * (e i - e j) =
            a i * e i - a i * e j - e i * a j + a j * e j := fun _ => by ring
        simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hcheb : (s.card : ℝ) * (∑ i ∈ s, a i * e i) ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, e i) := by
      linarith
    dsimp only [e] at hcheb
    rw [esymm_weighted_erase_sum, esymm_erase_sum] at hcheb
    have hsub_cast : (((s.card - k : ℕ) : ℝ)) = (s.card : ℝ) - k := Nat.cast_sub hk'
    rw [hsub_cast] at hcheb
    have hchoose : ((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ) =
        ((s.card : ℝ) - k) * (s.card.choose k : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      linarith
    have hstep : (s.card : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l) ≤
        ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
          ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) := by
      have hnn : 0 ≤ ((s.card : ℝ) - k) * (∑ i ∈ s, a i) :=
        mul_nonneg (by linarith) hS
      have hm := mul_le_mul_of_nonneg_left hi hnn
      linarith
    have hrhs : ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
        ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) =
        (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ (k + 1)) := by
      rw [pow_succ]
      have h1 : (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * (((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k *
            ((∑ i ∈ s, a i) / (s.card : ℝ)))) =
          (((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ)) * (∑ i ∈ s, a i) *
            ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by field_simp
      rw [h1, hchoose]; ring
    have hpos : 0 < (s.card : ℝ) * ((k : ℝ) + 1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    push_cast at hstep
    nlinarith

private lemma monic_coeff_eq_powersetCard {m : ℕ} (p : ℂ[X]) (hp : p.Monic) (_hdeg : p.natDegree = m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (j : ℕ) (hj : j ≤ m) :
    p.coeff (m - j) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i) := by
  have hfac : p = ∏ i : Fin m, (X - C (ξ i)) := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    rw [← hξ, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs
    exact hs
  rw [hfac]
  have hexp : (∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        C (∏ i ∈ t, (-ξ i)) * X ^ (m - t.card) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    have hcard : ((Finset.univ : Finset (Fin m)) \ t).card = m - t.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [← map_prod C, Finset.prod_const, hcard]
  have hrew : (∏ i : Fin m, (X - C (ξ i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X) := by
    apply Finset.prod_congr rfl
    intro i _; rw [map_neg, sub_eq_add_neg, add_comm]
  rw [hrew, hexp, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    have htle : t.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ t
    omega
  · intros; rfl

private lemma monic_coeff_root_mean_bound {m : ℕ} (hm : 0 < m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    (j : ℕ) (hj : j ≤ m) :
    ‖p.coeff (m - j)‖ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
  rw [monic_coeff_eq_powersetCard p hp hdeg ξ hξ j hj]
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  calc ‖∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i)‖
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ‖∏ i ∈ t, (-ξ i)‖ := norm_sum_le _ _
    _ = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, ‖ξ i‖ := by
        apply Finset.sum_congr rfl
        intro t _; rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => norm_neg (ξ i)
    _ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
        simpa [Fintype.card_fin] using
          esymm_mean_bound (Finset.univ : Finset (Fin m)) hs (fun i => ‖ξ i‖)
            (fun i _ => norm_nonneg _) j (by simpa [Fintype.card_fin] using hj)

private lemma centered_newton_coeff_bounds {m : ℕ} (hm : 4 ≤ m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (hc : p.coeff (m - 1) = 0)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    {P₂ P₃ P₄ : ℝ}
    (h2 : (∑ i : Fin m, ‖ξ i‖ ^ 2) ≤ P₂)
    (h3 : (∑ i : Fin m, ‖ξ i‖ ^ 3) ≤ P₃)
    (h4 : (∑ i : Fin m, ‖ξ i‖ ^ 4) ≤ P₄) :
    ‖p.coeff (m - 2)‖ ≤ P₂ / 2 ∧
    ‖p.coeff (m - 3)‖ ≤ P₃ / 3 ∧
    ‖p.coeff (m - 4)‖ ≤ (P₂ * ‖p.coeff (m - 2)‖ + P₄) / 4 := by
  let z : Fin m → ℂ := fun i => -ξ i
  have he1 : (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 1, ∏ l ∈ t, z l) = 0 := by
    rw [← monic_coeff_eq_powersetCard p hp hdeg ξ hξ 1 (by omega), hc]
  have hp1 : (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 1) = 0 := by
    simpa [esymm_one_eq_sum] using he1
  obtain ⟨hn2, hn3, hn4⟩ := newton_identities_up_to_four (Finset.univ : Finset (Fin m)) z
  dsimp at hn2 hn3 hn4
  rw [he1, hp1] at hn2 hn3 hn4
  have hc2 := monic_coeff_eq_powersetCard p hp hdeg ξ hξ 2 (by omega)
  have hc3 := monic_coeff_eq_powersetCard p hp hdeg ξ hξ 3 (by omega)
  have hc4 := monic_coeff_eq_powersetCard p hp hdeg ξ hξ 4 (by omega)
  change p.coeff (m - 2) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∏ l ∈ t, z l at hc2
  change p.coeff (m - 3) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 3, ∏ l ∈ t, z l at hc3
  change p.coeff (m - 4) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 4, ∏ l ∈ t, z l at hc4
  rw [← hc2] at hn2 hn3 hn4
  rw [← hc3] at hn3 hn4
  rw [← hc4] at hn4
  have hnorm_pq : ∀ q : ℕ, ‖∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ q‖ ≤ ∑ i : Fin m, ‖ξ i‖ ^ q := by
    intro q
    calc ‖∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ q‖
        ≤ ∑ i : Fin m, ‖(z i) ^ q‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ‖ξ i‖ ^ q := by
          apply Finset.sum_congr rfl; intro i _; rw [norm_pow, norm_neg]
  have heq2 : p.coeff (m - 2) = -(∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2) / 2 := by
    linear_combination hn2 / 2
  have heq3 : p.coeff (m - 3) = (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 3) / 3 := by
    linear_combination hn3 / 3
  have heq4 : p.coeff (m - 4) = (-p.coeff (m - 2) * (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2) -
      (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 4)) / 4 := by
    linear_combination hn4 / 4
  have hb2 : ‖p.coeff (m - 2)‖ ≤ P₂ / 2 := by
    rw [heq2, norm_div, norm_neg, Complex.norm_ofNat]
    linarith [hnorm_pq 2]
  have hb3 : ‖p.coeff (m - 3)‖ ≤ P₃ / 3 := by
    rw [heq3, norm_div, Complex.norm_ofNat]
    linarith [hnorm_pq 3]
  have hb4 : ‖p.coeff (m - 4)‖ ≤ (P₂ * ‖p.coeff (m - 2)‖ + P₄) / 4 := by
    rw [heq4, norm_div, Complex.norm_ofNat]
    have htri : ‖-p.coeff (m - 2) * (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2) -
        (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 4)‖ ≤
        ‖p.coeff (m - 2)‖ * (∑ i : Fin m, ‖ξ i‖ ^ 2) + (∑ i : Fin m, ‖ξ i‖ ^ 4) := by
      calc ‖-p.coeff (m - 2) * (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2) -
              (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 4)‖
          ≤ ‖-p.coeff (m - 2) * (∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2)‖ +
              ‖∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 4‖ := norm_sub_le _ _
        _ = ‖p.coeff (m - 2)‖ * ‖∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 2‖ +
              ‖∑ i ∈ (Finset.univ : Finset (Fin m)), (z i) ^ 4‖ := by rw [norm_mul, norm_neg]
        _ ≤ ‖p.coeff (m - 2)‖ * (∑ i : Fin m, ‖ξ i‖ ^ 2) + (∑ i : Fin m, ‖ξ i‖ ^ 4) := by
              nlinarith [norm_nonneg (p.coeff (m - 2)), hnorm_pq 2, hnorm_pq 4]
    nlinarith [norm_nonneg (p.coeff (m - 2))]
  exact ⟨hb2, hb3, hb4⟩

private lemma descFactorial_choose_comm (n k j : ℕ) :
    (n - j).descFactorial k * n.choose j = n.descFactorial k * (n - k).choose j := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := j) (m := j + k) (n := n) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := j + k) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose n j] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose (n - k) j] at h2
  apply Nat.mul_left_cancel (Nat.factorial_pos j)
  calc j.factorial * ((n - j).descFactorial k * n.choose j)
      = (n - j).descFactorial k * (j.factorial * n.choose j) := by ring
    _ = n.descFactorial (j + k) := h1
    _ = (j.factorial * (n - k).choose j) * n.descFactorial k := h2.symm
    _ = j.factorial * (n.descFactorial k * (n - k).choose j) := by ring

private lemma monicIteratedDerivative_props {n k : ℕ} (hk : k < n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0) :
    let P := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 ∧
      ∀ j ≤ n - k,
        ((n.choose j : ℂ) / ((n - k).choose j : ℂ)) * P.coeff (n - k - j) = G.coeff (n - j) := by
  intro P
  have hkle : k ≤ n := hk.le
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]; rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  refine ⟨hmonic, hdeg, hcent, ?_⟩
  intro j hj
  have hch_ne : ((n - k).choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hidx : n - k - j + k = n - j := by omega
  have hidC : ((n - j).descFactorial k : ℂ) * (n.choose j : ℂ) =
      (n.descFactorial k : ℂ) * ((n - k).choose j : ℂ) := by
    exact_mod_cast descFactorial_choose_comm n k j
  dsimp [P]
  rw [coeff_C_mul, coeff_iterate_derivative, hidx, nsmul_eq_mul]
  field_simp
  linear_combination G.coeff (n - j) * hidC

private lemma polynomial_lipschitz_zero_disk (p : ℂ[X]) {R B : ℝ}
    (hbd : ∀ w : ℂ, ‖w‖ ≤ R → ‖p.derivative.eval w‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖p.eval z - p.eval 0‖ ≤ B * ‖z‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => p.eval w) (f' := fun w => p.derivative.eval w) (s := closedBall (0 : ℂ) R)
    (x := (0 : ℂ)) (y := z)
    (fun v _ => (p.hasDerivAt v).hasDerivWithinAt)
    (fun v hv => hbd v (by simpa only [mem_closedBall, dist_zero_right] using hv))
    (convex_closedBall (0 : ℂ) R)
    (mem_closedBall_self hR0)
    (by simpa only [mem_closedBall, dist_zero_right] using hz)
  simpa only [sub_zero] using hh

private lemma weighted_binomial_tail_eq {n : ℕ} (hn : 2 ≤ n) (r w : ℝ) :
    (∑ j ∈ Icc 2 n, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j)) =
      w * ((r + w) ^ (n - 1) - r ^ (n - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbij : (∑ j ∈ Icc 2 n, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j)) =
      w * ∑ i ∈ Icc 1 (n - 1), ((n - 1).choose i : ℝ) * w ^ i * r ^ (n - 1 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j - 1 + 1 = j := by omega
      have hn1 : n - 1 + 1 = n := by omega
      have hch_nat := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
      rw [hj1, hn1] at hch_nat
      have hch : (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) = (n.choose j : ℝ) * (j : ℝ) := by
        exact_mod_cast hch_nat
      have hexp : n - 1 - (j - 1) = n - j := by omega
      have hpow : w * w ^ (j - 1) = w ^ j := by rw [← pow_succ', hj1]
      rw [hexp]
      have hdiv : ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) = ((n - 1).choose (j - 1) : ℝ) := by
        field_simp; linarith
      rw [hdiv]
      linear_combination ((n - 1).choose (j - 1) : ℝ) * r ^ (n - j) * hpow.symm
  rw [hbij]
  congr 1
  have hadd := add_pow w r (n - 1)
  have hrng : Finset.range (n - 1 + 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrng, Finset.sum_insert (by simp)] at hadd
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one] at hadd
  have hcomm : (∑ m ∈ Finset.Icc 1 (n - 1), w ^ m * r ^ (n - 1 - m) * ((n - 1).choose m : ℝ)) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ((n - 1).choose i : ℝ) * w ^ i * r ^ (n - 1 - i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hcomm] at hadd
  rw [add_comm r w, hadd]
  ring

private lemma critical_value_lt_one {n k : ℕ} (hn28 : 28 ≤ n) (hk7 : 7 ≤ k) (hkn : k + 21 ≤ n)
    (G : ℂ[X]) (hcG : G.coeff (n - 1) = 0)
    {r S V₀ : ℝ} {g : ℕ → ℝ} (hr0 : 0 < r) (hw0 : 0 ≤ S / ((n - k : ℕ) : ℝ))
    (hG_mac : ∀ j ≤ n - k, ‖G.coeff (n - j)‖ ≤ (n.choose j : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ j)
    (hG_small : ∀ j ∈ Icc (2 : ℕ) 4,
      ‖G.coeff (n - j)‖ ≤ ((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * g j)
    (hQ_deriv : ∀ z : ℂ, ‖z‖ ≤ r →
      ‖(G - ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤ V₀)
    (hY0_lt : (S / ((n - k : ℕ) : ℝ)) * ((r + S / ((n - k : ℕ) : ℝ)) ^ (n - 1) - r ^ (n - 1)) -
      (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
        ((S / ((n - k : ℕ) : ℝ)) ^ j - g j / ((n - k).choose j : ℝ)) * r ^ (n - j)) +
      r * (1 + 1 / (n : ℝ)) * V₀ < 1)
    {ζ : ℂ} (hζ : G.derivative.IsRoot ζ) (hζ_lt : ‖ζ‖ < r) :
    ‖G.eval ζ - (G - ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).eval 0‖ < 1 := by
  let T : ℂ[X] := ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)
  let Q : ℂ[X] := G - T
  let w : ℝ := S / ((n - k : ℕ) : ℝ)
  change ‖G.eval ζ - Q.eval 0‖ < 1
  change ∀ z : ℂ, ‖z‖ ≤ r → ‖Q.derivative.eval z‖ ≤ V₀ at hQ_deriv
  have hGd0 : G.derivative.eval ζ = 0 := hζ
  have hnC0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdecomp : G.eval ζ - Q.eval 0 =
      (T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ)) +
        (Q.eval ζ - Q.eval 0) - ζ * Q.derivative.eval ζ / (n : ℂ) := by
    have hsum_d : T.derivative.eval ζ + Q.derivative.eval ζ = 0 := by
      have hGTQ : G = T + Q := by simp [Q]
      rw [← eval_add, ← derivative_add, ← hGTQ, hGd0]
    have hG_eq : G.eval ζ = T.eval ζ + Q.eval ζ := by simp [Q]
    calc G.eval ζ - Q.eval 0
        = T.eval ζ + Q.eval ζ - Q.eval 0 -
            ζ * (T.derivative.eval ζ + Q.derivative.eval ζ) / (n : ℂ) := by
          rw [hG_eq, hsum_d, mul_zero, zero_div, sub_zero]
      _ = (T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ)) +
            (Q.eval ζ - Q.eval 0) - ζ * Q.derivative.eval ζ / (n : ℂ) := by ring
  have hT_diff : T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ) =
      ∑ j ∈ Icc 2 (n - k), G.coeff (n - j) * ((j : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by
    have hTe : T.eval ζ = ∑ j ∈ range (n - k + 1), G.coeff (n - j) * ζ ^ (n - j) := by
      simp [T, eval_finsetSum]
    have hTde : ζ * T.derivative.eval ζ / (n : ℂ) =
        ∑ j ∈ range (n - k + 1),
          G.coeff (n - j) * (((n - j : ℕ) : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by
      dsimp [T]
      rw [map_sum derivative, eval_finsetSum, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : 1 ≤ n - j := by rw [Finset.mem_range] at hj; omega
      rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
      have hpow : ζ * ζ ^ (n - j - 1) = ζ ^ (n - j) := by
        rw [← pow_succ', Nat.sub_add_cancel hjn]
      calc ζ * (G.coeff (n - j) * (((n - j : ℕ) : ℂ) * ζ ^ (n - j - 1))) / (n : ℂ)
          = G.coeff (n - j) * (((n - j : ℕ) : ℂ) / (n : ℂ)) * (ζ * ζ ^ (n - j - 1)) := by ring
        _ = G.coeff (n - j) * (((n - j : ℕ) : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by rw [hpow]
    rw [hTe, hTde, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ range (n - k + 1),
        G.coeff (n - j) * ζ ^ (n - j) -
          G.coeff (n - j) * (((n - j : ℕ) : ℂ) / (n : ℂ)) * ζ ^ (n - j) =
        G.coeff (n - j) * ((j : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by
      intro j hj
      have hle : j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hcast : ((n - j : ℕ) : ℂ) + (j : ℂ) = (n : ℂ) := by exact_mod_cast Nat.sub_add_cancel hle
      have h1 : 1 - ((n - j : ℕ) : ℂ) / (n : ℂ) = (j : ℂ) / (n : ℂ) := by
        field_simp; linear_combination -hcast
      calc G.coeff (n - j) * ζ ^ (n - j) -
            G.coeff (n - j) * (((n - j : ℕ) : ℂ) / (n : ℂ)) * ζ ^ (n - j)
          = G.coeff (n - j) * (1 - ((n - j : ℕ) : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by ring
        _ = G.coeff (n - j) * ((j : ℂ) / (n : ℂ)) * ζ ^ (n - j) := by rw [h1]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : range (n - k + 1) = insert 0 (insert 1 (Icc 2 (n - k))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [hcG]
  have hT_norm : ‖T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ)‖ ≤
      w * ((r + w) ^ (n - 1) - r ^ (n - 1)) -
        ∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
          (w ^ j - g j / ((n - k).choose j : ℝ)) * r ^ (n - j) := by
    rw [hT_diff]
    have hunion : Icc 2 (n - k) = Icc 2 4 ∪ Icc 5 (n - k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 2 4) (Icc 5 (n - k)) :=
      Finset.disjoint_left.mpr fun j h1a h2a => by
        rw [Finset.mem_Icc] at h1a h2a; omega
    have hs1 : ‖∑ j ∈ Icc 2 (n - k), G.coeff (n - j) * ((j : ℂ) / (n : ℂ)) * ζ ^ (n - j)‖ ≤
        ∑ j ∈ Icc 2 (n - k), ((j : ℝ) / (n : ℝ)) * ‖G.coeff (n - j)‖ * r ^ (n - j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have h1 : ‖G.coeff (n - j)‖ * ((j : ℝ) / (n : ℝ)) * ‖ζ‖ ^ (n - j) =
          ((j : ℝ) / (n : ℝ)) * ‖G.coeff (n - j)‖ * ‖ζ‖ ^ (n - j) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζ_lt.le _) (by positivity)
    have hs2 : ∑ j ∈ Icc 2 (n - k), ((j : ℝ) / (n : ℝ)) * ‖G.coeff (n - j)‖ * r ^ (n - j) ≤
        (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * g j) * r ^ (n - j)) +
          (∑ j ∈ Icc 5 (n - k), ((j : ℝ) / (n : ℝ)) * ((n.choose j : ℝ) * w ^ j) * r ^ (n - j)) := by
      rw [hunion, Finset.sum_union hdisj]
      apply add_le_add
      · refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hG_small j hj) (by positivity)) (by positivity)
      · refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hG_mac j (Finset.mem_Icc.mp hj).2) (by positivity)) (by positivity)
    have hs3 : (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * g j) * r ^ (n - j)) +
          (∑ j ∈ Icc 5 (n - k), ((j : ℝ) / (n : ℝ)) * ((n.choose j : ℝ) * w ^ j) * r ^ (n - j)) =
        (∑ j ∈ Icc 2 (n - k), ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j)) -
          ∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
            (w ^ j - g j / ((n - k).choose j : ℝ)) * r ^ (n - j) := by
      rw [hunion, Finset.sum_union hdisj]
      have h24 : (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * g j) * r ^ (n - j)) =
          (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j)) -
            ∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
              (w ^ j - g j / ((n - k).choose j : ℝ)) * r ^ (n - j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have h5 : (∑ j ∈ Icc 5 (n - k), ((j : ℝ) / (n : ℝ)) * ((n.choose j : ℝ) * w ^ j) * r ^ (n - j)) =
          ∑ j ∈ Icc 5 (n - k), ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j) := by
        apply Finset.sum_congr rfl; intro j _; ring
      linarith
    have hs4 : (∑ j ∈ Icc 2 (n - k), ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * w ^ j * r ^ (n - j)) ≤
        w * ((r + w) ^ (n - 1) - r ^ (n - 1)) := by
      rw [← weighted_binomial_tail_eq (by omega) r w]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j _ _; positivity
    linarith
  have hQ_lip : ‖Q.eval ζ - Q.eval 0‖ ≤ r * V₀ := by
    have hl := polynomial_lipschitz_zero_disk Q hQ_deriv hζ_lt.le
    have hV0_nn : 0 ≤ V₀ := (norm_nonneg _).trans (hQ_deriv 0 (by simp only [norm_zero]; exact hr0.le))
    nlinarith [norm_nonneg ζ]
  have hQd_term : ‖ζ * Q.derivative.eval ζ / (n : ℂ)‖ ≤ r * (1 / (n : ℝ)) * V₀ := by
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have hqd := hQ_deriv ζ hζ_lt.le
    have hmul : ‖ζ‖ * ‖Q.derivative.eval ζ‖ ≤ r * V₀ :=
      mul_le_mul hζ_lt.le hqd (norm_nonneg _) hr0.le
    calc ‖ζ‖ * ‖Q.derivative.eval ζ‖ / (n : ℝ)
        ≤ (r * V₀) / (n : ℝ) := div_le_div_of_nonneg_right hmul hnR_pos.le
      _ = r * (1 / (n : ℝ)) * V₀ := by ring
  rw [hdecomp]
  have htri1 := norm_sub_le ((T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ)) + (Q.eval ζ - Q.eval 0))
    (ζ * Q.derivative.eval ζ / (n : ℂ))
  have htri2 := norm_add_le (T.eval ζ - ζ * T.derivative.eval ζ / (n : ℂ)) (Q.eval ζ - Q.eval 0)
  change w * ((r + w) ^ (n - 1) - r ^ (n - 1)) -
    (∑ j ∈ Icc (2 : ℕ) 4, ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
      (w ^ j - g j / ((n - k).choose j : ℝ)) * r ^ (n - j)) +
    r * (1 + 1 / (n : ℝ)) * V₀ < 1 at hY0_lt
  linarith


end SymmetricAndNewtonBounds

/-- Sampled iterated-derivative energy and ordered root-moment bounds (`lem:sampled-derivative`
and `lem:ordered-radii` of Zhang, arXiv:2611.12830). -/
def H1 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
      ∀ A S D : ℝ, 0 < A →
        4 / 5 + A * (2 * π * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
            4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
              (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) ≤ 913 / 500 * A →
        1000 / 433 * A ≤ S → (S + A) / (((n - k : ℕ) : ℝ) - 1) ≤ D →
        ∃ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots ∧
          (∀ i : Fin (n - k), ‖ξ i‖ ≤ A) ∧
          (∑ i : Fin (n - k), ‖ξ i‖) ≤ S ∧
          (∀ q : ℕ, 2 ≤ q → (∑ i : Fin (n - k), ‖ξ i‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1))

/-- Parallel-slice Rolle zero counting, Lagrange interpolation, and `η ∂ / sin(η ∂)` recovery
of `Q'` on `‖z‖ ≤ r` (Steps 2 and 3 of Proposition `prop:finite-line`). -/
def H2 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ r s H γ A S D uB B V₀ : ℝ,
        0 < r → 0 < s → 0 < H → 0 < γ → γ < 1 → 0 ≤ uB →
        (∑ i : Fin (n - k), ‖ξ i‖) ≤ S →
        (∑ i : Fin (n - k), ‖ξ i‖ ^ 2) ≤ A ^ 2 + (S - A) * D →
        (((n - k : ℕ) : ℝ) * ((2 * (H / s) * arctan (H / s) - log (1 + (H / s) ^ 2)) /
          (π * (H / s))) + (2 * S + 4 / 5) / (π * H)) / (1 - γ) < ((n - 2 * k - 1 : ℕ) : ℝ) →
        s ^ 2 + H ^ 2 + (A ^ 2 + (S - A) * D) / ((n - k : ℕ) : ℝ) ≤ uB ^ 2 →
        uB ^ (n - k) ≤ B →
        2 * ∑ j ∈ range k,
          ((n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
            (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
              ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B +
            (n.choose j : ℝ) * (H + S / ((n - k : ℕ) : ℝ)) ^ (n - j)) *
          ((r + H) ^ j / (γ * H) +
            ∑ m ∈ range (j / 2), 6 / (4 : ℝ) ^ (m + 1) *
              ((j.factorial : ℝ) / ((j - 2 * (m + 1)).factorial : ℝ)) *
              H ^ (2 * m + 1) * (r + H) ^ (j - 2 * (m + 1))) ≤ V₀ →
        ∀ z : ℂ, ‖z‖ ≤ r →
          ‖(G - ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤ V₀

/-- Rouché comparison against `B_a(z)` confining all critical points of `G` to `‖ζ‖ < r`
(Step 4 of Proposition `prop:finite-line`). -/
def H3 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ (r a A S D V₀ Z : ℝ) (g : ℕ → ℝ),
        0 < r → 0 < a → 0 < A → A ≤ S → 0 ≤ D → a * A < r → a * D < r → 0 < Z →
        a * ((n - k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) →
        (∀ i : Fin (n - k), ‖ξ i‖ ≤ A) → (∑ i : Fin (n - k), ‖ξ i‖) ≤ S →
        (∀ q : ℕ, 2 ≤ q → (∑ i : Fin (n - k), ‖ξ i‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1)) →
        (∀ j ∈ Icc (2 : ℕ) 4,
          ‖(C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).coeff (n - k - j)‖ ≤ g j) →
        Z ≤ (1 - a * A / r) * exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) -
          ((∑ j ∈ Icc (2 : ℕ) 4, g j / r ^ j * |(((n - 1).choose j : ℝ) / ((n - k).choose j : ℝ)) - a ^ j|) +
           ((1 + S / ((n - k : ℕ) : ℝ) / r) ^ (n - 1) -
             ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * (S / ((n - k : ℕ) : ℝ) / r) ^ j) -
           ((1 + a * (S / ((n - k : ℕ) : ℝ) / r)) ^ (n - k) -
             ∑ j ∈ range 5, ((n - k).choose j : ℝ) * (a * (S / ((n - k : ℕ) : ℝ) / r)) ^ j)) →
        V₀ < (n : ℝ) * r ^ (n - 1) * Z →
        (∀ z : ℂ, ‖z‖ ≤ r →
          ‖(G - ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ ≤ V₀) →
        ∀ ζ : ℂ, G.derivative.IsRoot ζ → ‖ζ‖ < r

/-- Closed-form rational interpolation certificate for all 228 degrees `28 ≤ n ≤ 255`
(Step 5 of Proposition `prop:finite-line`). -/
def H4 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n ≤ 255 →
  ∃ (k : ℕ) (r s H γ a A S D uB B V₀ Z : ℝ) (g : ℕ → ℝ),
  let m : ℝ := ((n - k : ℕ) : ℝ); let w := S / m; let q := w / r
  let x := H / s; let p₂ := A ^ 2 + (S - A) * D; let u := r + H
  7 ≤ k ∧ k + 21 ≤ n ∧ 0 < r ∧ 0 < s ∧ 0 < H ∧ 0 < γ ∧ γ < 1 ∧ 0 < a ∧ 0 < A ∧ A ≤ S ∧ 0 ≤ D ∧
  0 ≤ uB ∧ 0 ≤ V₀ ∧ 0 < Z ∧ a * A < r ∧ a * D < r ∧ a * m ≤ ((n - 1 : ℕ) : ℝ) ∧
  4 / 5 + A * (2 * π * m * (1 / (k * sin (π / (2 * k))) - 2 / π +
    4 * (2 / π - 1 / (k * tan (π / (2 * k)))) / (2 * n - 1) * (95 / 117 : ℝ) ^ n)) ≤ 913 / 500 * A ∧
  1000 / 433 * A ≤ S ∧ (S + A) / (m - 1) ≤ D ∧
  p₂ / 2 ≤ g 2 ∧ (A ^ 3 + (S - A) * D ^ 2) / 3 ≤ g 3 ∧ (p₂ * g 2 + A ^ 4 + (S - A) * D ^ 3) / 4 ≤ g 4 ∧
  (m * ((2 * x * arctan x - log (1 + x ^ 2)) / (π * x)) + (2 * S + 4 / 5) / (π * H)) / (1 - γ) <
    ((n - 2 * k - 1 : ℕ) : ℝ) ∧
  s ^ 2 + H ^ 2 + p₂ / m ≤ uB ^ 2 ∧ uB ^ (n - k) ≤ B ∧
  2 * ∑ j ∈ range k, ((n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
    (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
      ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B +
    (n.choose j : ℝ) * (H + w) ^ (n - j)) * (u ^ j / (γ * H) +
    ∑ i ∈ range (j / 2), 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
      H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1))) ≤ V₀ ∧
  Z ≤ (1 - a * A / r) * exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) -
    ((∑ j ∈ Icc (2 : ℕ) 4, g j / r ^ j * |((n - 1).choose j : ℝ) / (n - k).choose j - a ^ j|) +
     ((1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j) -
     ((1 + a * q) ^ (n - k) - ∑ j ∈ range 5, ((n - k).choose j : ℝ) * (a * q) ^ j)) ∧
  V₀ < n * r ^ (n - 1) * Z ∧
  w * ((r + w) ^ (n - 1) - r ^ (n - 1)) -
    (∑ j ∈ Icc (2 : ℕ) 4, (j : ℝ) / n * (n.choose j : ℝ) * (w ^ j - g j / (n - k).choose j) * r ^ (n - j)) +
    r * (1 + 1 / (n : ℝ)) * V₀ < 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n h28 h255 F hF hdF hcF hmax _hle w₀ ψ
  obtain ⟨G, hG, hdG, hcG, ⟨x₁, x₂, hx₁, hx₂, hdist⟩, hslice_eq⟩ :=
    affine_line_slice_reduction (by omega : 2 ≤ n) F hF hdF hcF hmax w₀ ψ
  rw [hslice_eq]
  by_contra! hD
  obtain ⟨k, r, s, H, γ, a, A, S, D, uB, B, V₀, Z, g, hcert⟩ := h4 n h28 h255
  dsimp only at hcert
  rcases hcert with ⟨hk7, hkn, hr0, hs0, hH0, hγ0, hγ1, ha0, hA0, hAS, hD0,
    huB0, _hV0_nn, hZ0, haAr, haDr, hanm, hEA, hSA, hDA, hg2, hg3, hg4,
    hc_pos, huB_sq, huB_pow, hV0_bd, hZ_bd, hVZ, hY0_lt⟩
  obtain ⟨ξ, hξ, hξ_A, hξ_S, hξ_mom⟩ :=
    h1 n k h28 h255 hk7 hkn G hG hdG hcG hD A S D hA0 hEA hSA hDA
  have hQ_deriv := h2 n k h28 h255 hk7 hkn G hG hdG hcG hD ξ hξ r s H γ A S D uB B V₀
    hr0 hs0 hH0 hγ0 hγ1 huB0 hξ_S (by simpa using hξ_mom 2 (by omega))
    hc_pos huB_sq huB_pow hV0_bd
  have hklt : k < n := by omega
  obtain ⟨hP_mon, hP_deg, hP_cent, hratio_coeff⟩ := monicIteratedDerivative_props hklt G hG hdG hcG
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hnewt := centered_newton_coeff_bounds (by omega : 4 ≤ n - k) P hP_mon hP_deg hP_cent ξ hξ
    (by simpa using hξ_mom 2 (by omega))
    (by simpa using hξ_mom 3 (by omega))
    (by simpa using hξ_mom 4 (by omega))
  have hp2_nn : 0 ≤ A ^ 2 + (S - A) * D := by
    have hSA_nn : 0 ≤ S - A := sub_nonneg.mpr hAS
    positivity
  have hg_bd : ∀ j ∈ Icc (2 : ℕ) 4, ‖P.coeff (n - k - j)‖ ≤ g j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hj4⟩
    interval_cases j
    · exact hnewt.1.trans hg2
    · exact hnewt.2.1.trans hg3
    · have hmul : (A ^ 2 + (S - A) * D) * ‖P.coeff (n - k - 2)‖ ≤
          (A ^ 2 + (S - A) * D) * g 2 :=
        mul_le_mul_of_nonneg_left (hnewt.1.trans hg2) hp2_nn
      exact (by linarith [hnewt.2.2] :
        ‖P.coeff (n - k - 4)‖ ≤ ((A ^ 2 + (S - A) * D) * g 2 + A ^ 4 + (S - A) * D ^ 3) / 4).trans hg4
  have hcrit := h3 n k h28 h255 hk7 hkn G hG hdG hcG ξ hξ r a A S D V₀ Z g
    hr0 ha0 hA0 hAS hD0 haAr haDr hZ0 hanm hξ_A hξ_S hξ_mom hg_bd hZ_bd hVZ hQ_deriv
  have hm_pos : 0 < n - k := by omega
  have hw0 : 0 ≤ S / ((n - k : ℕ) : ℝ) :=
    div_nonneg (le_trans hA0.le hAS) (Nat.cast_nonneg _)
  have hG_mac : ∀ j ≤ n - k, ‖G.coeff (n - j)‖ ≤ (n.choose j : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ j := by
    intro j hj
    have hbP := monic_coeff_root_mean_bound hm_pos P hP_mon hP_deg ξ hξ j hj
    have hw_le : (∑ i : Fin (n - k), ‖ξ i‖) / ((n - k : ℕ) : ℝ) ≤ S / ((n - k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hξ_S (Nat.cast_nonneg _)
    have hbP' : ‖P.coeff (n - k - j)‖ ≤ ((n - k).choose j : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ j :=
      hbP.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)) hw_le j)
        (Nat.cast_nonneg _))
    have hch_pos : (0 : ℝ) < ((n - k).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    rw [← hratio_coeff j hj, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    calc ((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * ‖P.coeff (n - k - j)‖
        ≤ ((n.choose j : ℝ) / ((n - k).choose j : ℝ)) *
            (((n - k).choose j : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ j) :=
          mul_le_mul_of_nonneg_left hbP' (by positivity)
      _ = (n.choose j : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ j := by field_simp
  have hG_small : ∀ j ∈ Icc (2 : ℕ) 4,
      ‖G.coeff (n - j)‖ ≤ ((n.choose j : ℝ) / ((n - k).choose j : ℝ)) * g j := by
    intro j hj
    have hjm : j ≤ n - k := by rw [Finset.mem_Icc] at hj; omega
    rw [← hratio_coeff j hjm, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hg_bd j hj) (by positivity)
  let Q0 : ℂ := (G - ∑ j ∈ range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).eval 0
  have hv₁ : ‖G.eval x₁ - Q0‖ < 1 :=
    critical_value_lt_one h28 hk7 hkn G hcG hr0 hw0 hG_mac hG_small hQ_deriv hY0_lt hx₁ (hcrit x₁ hx₁)
  have hv₂ : ‖G.eval x₂ - Q0‖ < 1 :=
    critical_value_lt_one h28 hk7 hkn G hcG hr0 hw0 hG_mac hG_small hQ_deriv hY0_lt hx₂ (hcrit x₂ hx₂)
  have htri : ‖G.eval x₁ - G.eval x₂‖ ≤ ‖G.eval x₁ - Q0‖ + ‖G.eval x₂ - Q0‖ := by
    calc ‖G.eval x₁ - G.eval x₂‖
        = ‖(G.eval x₁ - Q0) - (G.eval x₂ - Q0)‖ := by congr 1; ring
      _ ≤ ‖G.eval x₁ - Q0‖ + ‖G.eval x₂ - Q0‖ := norm_sub_le _ _
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
