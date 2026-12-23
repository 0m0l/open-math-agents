import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Signed critical-value variance with the certified octic and nonic polynomial majorants. -/
namespace Erdos114SmallVariance
open Complex Polynomial Finset Metric
open scoped ComplexConjugate
def criticalValues (G : ℂ[X]) : Set ℂ :=
  G.eval '' {z : ℂ | G.derivative.IsRoot z}
noncomputable section

private def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

private def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

private theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree - k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

private theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree - k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

private theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

private theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

private theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩

private theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  have hd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hsub : {ζ : ℂ | p.derivative.IsRoot ζ} ⊆ (p.derivative.roots.toFinset : Set ℂ) := by
    intro ζ hζ
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hd]
    exact hζ
  exact ((p.derivative.roots.toFinset.finite_toSet).subset hsub).image p.eval

private def centeredValueVariance {m : ℕ} (v : Fin m → ℂ) : ℂ :=
  ∑ i, (v i - (∑ j, v j) / (m : ℂ)) ^ 2

private theorem real_pair_sq_le_twice_sum {m : ℕ} (x : Fin m → ℝ)
    (i j : Fin m) (y : ℝ) : (x i - x j) ^ 2 ≤ 2 * (∑ l, (x l - y) ^ 2) := by
  by_cases hij : i = j
  · subst j
    have h := sum_nonneg (s := univ) fun l _ => sq_nonneg (x l - y)
    simpa using h
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset (Fin m)))
    (fun l _ _ => sq_nonneg (x l - y))
  have hpair : (x i - y) ^ 2 + (x j - y) ^ 2 ≤ ∑ l, (x l - y) ^ 2 := by simpa [hij] using hsub
  nlinarith only [hpair, sq_nonneg (x i + x j - 2 * y)]

private theorem collinear_variance_pair_lower {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ)
    (a b : ℂ) (x : Fin m → ℝ) (hv : ∀ i, v i = a + b * (x i : ℂ)) (i j : Fin m) :
    ‖v i - v j‖ ^ 2 ≤ 2 * ‖centeredValueVariance v‖ := by
  let y := (∑ k, x k) / (m : ℝ)
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmean : (∑ k, v k) / (m : ℂ) = a + b * (y : ℂ) := by
    simp only [hv, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      y, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    field_simp
  have hV : centeredValueVariance v = b ^ 2 * ((∑ k, (x k - y) ^ 2 : ℝ) : ℂ) := by
    unfold centeredValueVariance
    rw [hmean]
    simp only [Complex.ofReal_sum, mul_sum, Complex.ofReal_pow, Complex.ofReal_sub]
    apply sum_congr rfl
    intro k _
    rw [hv]
    ring
  have hdiff : v i - v j = b * ((x i - x j : ℝ) : ℂ) := by rw [hv, hv, Complex.ofReal_sub]; ring
  rw [hdiff, hV, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => sq_nonneg (x k - y)))]
  have h := mul_le_mul_of_nonneg_left (real_pair_sq_le_twice_sum x i j y) (sq_nonneg ‖b‖)
  linarith only [h]

private theorem centeredValueVariance_eq {m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) :
    centeredValueVariance v = (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 / (m : ℂ) := by
  let y := (∑ i, v i) / (m : ℂ)
  have he (i : Fin m) : (v i - y) ^ 2 = (v i) ^ 2 - (2 * y) * v i + y ^ 2 := by ring
  change (∑ i, (v i - y) ^ 2) = _
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp only [y]
  field_simp
  ring

private theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i = ∑ j ∈ s, b j * ξ i ^ j) :
    (∑ i, v i) = (∑ j ∈ s, b j * (∑ i, ξ i ^ j)) ∧
    (∑ i, (v i) ^ 2) = ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * (∑ i, ξ i ^ (j + k)) := by
  constructor
  · simp only [hv, mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i) ^ 2 = ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * ξ i ^ (j + k) := by
      rw [hv, sq, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]

private theorem finite_affine_line_extremes (S : Set ℂ) (hS : S.Finite)
    (hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : S ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ z ∈ S,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * a + (t : ℂ) * b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair
  let c : ℂ → ℝ := fun z => (u⁻¹ * (z - w₀)).re
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hrepr (z : ℂ) (hz : z ∈ S) : w₀ + u * (c z : ℂ) = z := by
    obtain ⟨t, rfl⟩ := hline hz
    dsimp only [c]
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hu, Complex.ofReal_re]
  obtain ⟨a, ha, hmin⟩ := hS.isCompact.exists_isMinOn ⟨x, hx⟩ hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hcb : c a < c b := by
    by_contra h
    have hba : c b ≤ c a := le_of_not_gt h
    have hxa : c x = c a := le_antisymm ((hmax hx).trans hba) (hmin hx)
    have hya : c y = c a := le_antisymm ((hmax hy).trans hba) (hmin hy)
    apply hxy
    rw [← hrepr x hx, ← hrepr y hy, hxa, hya]
  refine ⟨a, ha, b, hb, fun he => (ne_of_lt hcb) (congrArg c he), ?_⟩
  intro z hz
  let t := (c z - c a) / (c b - c a)
  have hd : 0 < c b - c a := sub_pos.mpr hcb
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hmin hz)) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (hmax hz) _)⟩
  have hreal : (1 - t) * c a + t * c b = c z := by
    dsimp [t]
    field_simp
    ring
  refine ⟨t, ht, ?_⟩
  calc
    z = w₀ + u * (c z : ℂ) := (hrepr z hz).symm
    _ = w₀ + u * (((1 - t) * c a + t * c b : ℝ) : ℂ) := by rw [hreal]
    _ = (1 - (t : ℂ)) * (w₀ + u * (c a : ℂ)) +
        (t : ℂ) * (w₀ + u * (c b : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrepr a ha, hrepr b hb]

private theorem diameter_eq_of_segment_bounds (S : Set ℂ) (hS : S.Finite) (a b : ℂ)
    (ha : a ∈ S) (hb : b ∈ S)
    (hseg : ∀ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z = (1 - (t : ℂ)) * a + (t : ℂ) * b) : Metric.diam S = dist a b := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro z hz w hw
    obtain ⟨t, ht, rfl⟩ := hseg z hz
    obtain ⟨s, hs, rfl⟩ := hseg w hw
    have hdiff : (1 - (t : ℂ)) * a + (t : ℂ) * b -
        ((1 - (s : ℂ)) * a + (s : ℂ) * b) = ((t - s : ℝ) : ℂ) * (b - a) := by
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    calc
      |t - s| * ‖b - a‖ ≤ 1 * ‖b - a‖ := mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      _ = dist a b := by rw [one_mul, ← dist_eq_norm, dist_comm]
  · exact Metric.dist_le_diam_of_mem hS.isCompact.isBounded ha hb

private theorem collinear_critical_extremes (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ ζ₁ ζ₂ : ℂ, IsCriticalPoint p ζ₁ ∧ IsCriticalPoint p ζ₂ ∧
      p.eval ζ₁ ≠ p.eval ζ₂ ∧ ζ₁ ≠ ζ₂ ∧
      Metric.diam (criticalValues p) = dist (p.eval ζ₁) (p.eval ζ₂) ∧
      ∀ ζ : ℂ, IsCriticalPoint p ζ →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          p.eval ζ = (1 - (t : ℂ)) * p.eval ζ₁ + (t : ℂ) * p.eval ζ₂ := by
  have hfin := criticalValues_finite p hn
  obtain ⟨a, ha, b, hb, hneq, hseg⟩ := finite_affine_line_extremes
    (criticalValues p) hfin hpair w₀ u hu hline
  have hdiam := diameter_eq_of_segment_bounds (criticalValues p) hfin a b ha hb hseg
  obtain ⟨ζ₁, h₁, rfl⟩ := ha
  obtain ⟨ζ₂, h₂, rfl⟩ := hb
  refine ⟨ζ₁, ζ₂, h₁, h₂, hneq, fun he => hneq (congrArg p.eval he), hdiam, ?_⟩
  intro ζ hζ
  exact hseg _ ⟨ζ, hζ, rfl⟩

private theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : F.natDegree ≤ n) (z : ℂ) (hz : F.derivative.eval z = 0) :
    F.eval z - F.coeff 0 =
      ∑ j ∈ range (n - 1), (1 - ((j + 1 : ℕ) : ℂ) / (n : ℂ)) * F.coeff (j + 1) * z ^ (j + 1) := by
  let P := F - C (F.coeff 0) - C (n : ℂ)⁻¹ * X * F.derivative
  have hPn : P.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n : ℂ)⁻¹ (X : ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0 = 0 := by
    simp only [P, coeff_sub, coeff_C_zero, sub_self, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
      mul_zero]
  have hpos (j : ℕ) : P.coeff (j + 1) = (1 - ((j + 1 : ℕ) : ℂ) / (n : ℂ)) * F.coeff (j + 1) := by
    simp only [P, coeff_sub, coeff_C_succ, sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul,
      coeff_derivative, Nat.cast_succ, div_eq_mul_inv]
    ring
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n = 0 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n = a + 1 at ha
    rw [ha, hpos, ← ha, div_self hn₀, sub_self, zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p := P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ, htop, zero_mul, add_zero, show n = n - 1 + 1 by omega, sum_range_succ',
    h₀, zero_mul, add_zero] at he
  simp only [hpos] at he
  simpa only [P, eval_sub, eval_C, eval_mul, hz, mul_zero, sub_zero] using he

private def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1 - (j : ℂ) / (n : ℂ)) * F.coeff j

private theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0 < n) (hd : F.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ - F.coeff 0 = ∑ j ∈ Ico 1 n, reducedCriticalCoeff F n j * ζ ^ j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff, Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ

private theorem first_derivative_eval_zero_iff (F : ℂ[X]) {n : ℕ} (hn : 0 < n)
    (hd : F.natDegree = n) (ζ : ℂ) :
    (monicIteratedDerivative F 1).eval ζ = 0 ↔ IsCriticalPoint F ζ := by
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [monicIteratedDerivative, hd, hn₀, IsCriticalPoint]

private theorem critical_sample_coordinates (F : ℂ[X]) {n m : ℕ}
    (hn : 0 < n) (hd : F.natDegree = n) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F 1).roots)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ))) :
    ∃ x : Fin m → ℝ, ∀ i, F.eval (ξ i) - F.coeff 0 = (v₀ - F.coeff 0) + u * (x i : ℂ) := by
  have h (i : Fin m) := (first_derivative_eval_zero_iff F hn hd (ξ i)).mp
    (root_enumeration_eval_eq_zero _ ξ hξ i)
  have h' (i : Fin m) := hcol (show F.eval (ξ i) ∈ criticalValues F from ⟨_, h i, rfl⟩)
  choose x hx using h'
  exact ⟨x, fun i => by rw [← hx i]; ring⟩

private theorem critical_sample_variance_lower (F : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hF : F.Monic) (hd : F.natDegree = n) (hdiam : diam (criticalValues F) = 2)
    (v₀ u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (ξ : Fin (n - 1) → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F 1).roots) :
    2 ≤ ‖centeredValueVariance (fun i => F.eval (ξ i) - F.coeff 0)‖ := by
  classical
  let P := monicIteratedDerivative F 1
  change (List.ofFn ξ : Multiset ℂ) = P.roots at hξ
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hreached (ζ) (h : IsCriticalPoint F ζ) : ∃ i, ξ i = ζ := by
    have hz : ζ ∈ P.roots := (Polynomial.mem_roots hp.ne_zero).mpr
      ((first_derivative_eval_zero_iff F (by omega) hd ζ).mpr h)
    simpa only [← hξ, Multiset.mem_coe, List.mem_ofFn, Set.mem_range] using hz
  have hpair : ∃ w ∈ criticalValues F, ∃ y ∈ criticalValues F, w ≠ y := by
    by_contra h
    push_neg at h
    have hzero := diam_subsingleton
      (show (criticalValues F).Subsingleton from fun a ha b hb => h a ha b hb)
    linarith only [hzero, hdiam]
  obtain ⟨ζ₁, ζ₂, hζ₁, hζ₂, _, _, he, _⟩ :=
    collinear_critical_extremes F (by omega) hpair v₀ u hu hcol
  obtain ⟨i, rfl⟩ := hreached ζ₁ hζ₁
  obtain ⟨j, rfl⟩ := hreached ζ₂ hζ₂
  let v (k : Fin (n - 1)) := F.eval (ξ k) - F.coeff 0
  obtain ⟨x, hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  have hlow := collinear_variance_pair_lower (by omega : 0 < n - 1) v (v₀ - F.coeff 0) u x hx i j
  have hpdist : ‖v i - v j‖ = 2 := by
    dsimp only [v]
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← he, hdiam]
  rw [hpdist] at hlow
  change 2 ≤ ‖centeredValueVariance v‖
  linarith only [hlow]







open Finset Polynomial



/-- Descending coefficients extended by zero beyond the constant term. -/
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j ≤ m then P.coeff (m-j) else 0

private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j ≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [descendingCoeff,if_neg hj,Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : P.roots.card<j)]
    simp [descendingCoeff]

/-- Newton's recurrence before taking norms. It includes powers above
the degree and counts every complex root with its multiplicity. -/
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0<k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1≤k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0<j+1 := by omega
  have hlt : j+1<k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]

/-- For critical-point power sums the descending coefficients in Newton's
identities are the coefficients of the monic first derivative. -/
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)

theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k≤n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n≤k)]









open Finset Polynomial Metric



/-- The exact centered second power sum of the critical values from the
power sums of the critical points. The constant term cancels out. -/
def criticalVarianceFromSums (p : ℂ[X]) (n : ℕ) (S : ℕ → ℂ) : ℂ :=
  (∑ j∈Ico 1 n, ∑ k∈Ico 1 n, (reducedCriticalCoeff p n j * reducedCriticalCoeff p n k)*S (j+k)) -
  (∑ j∈Ico 1 n, reducedCriticalCoeff p n j * S j)^2 / ((n-1:ℕ):ℂ)

/-- The same complex power sums satisfy the signed Newton recurrence and
the geometric lower bound. Both statements use repeated critical points
with their algebraic multiplicities. -/
theorem exists_signed_critical_variance (p : ℂ[X]) (n : ℕ) (hn : 2≤n) (hp : p.Monic)
    (hd : p.natDegree=n) (hdiam : diam (criticalValues p)=2)
    (w u : ℂ) (hu : u≠0) (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ))) :
    ∃ S : ℕ → ℂ, (∀ k, 0<k → S k = -(k:ℂ)*criticalNewtonCoeff p n k -
      ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      2 ≤ ‖criticalVarianceFromSums p n S‖ := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ξ,hξ⟩ := hh
  let S (j : ℕ) : ℂ := ∑ i, ξ i^j
  let v (i : Fin (n-1)) := p.eval (ξ i)-p.coeff 0
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ξ i) := by
    have h := root_enumeration_eval_eq_zero P ξ hξ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  refine ⟨S,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ξ hξ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · obtain ⟨h₁,h₂⟩ := polynomial_sample_power_sums ξ v (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))
    have h := critical_sample_variance_lower p n hn hp hd hdiam w u hu hcol ξ hξ
    change 2 ≤ ‖centeredValueVariance v‖ at h
    rwa [centeredValueVariance_eq v (by omega),h₁,h₂] at h











/-- The labels in a term record its variables with repetitions. -/
def variancePolynomialValue {ι K : Type*} [Field K] [CharZero K]
    (c : ι → K) : List (ℚ × List ι) → K
  | [] => 0
  | (a,js)::terms => (a:K)*(js.map c).prod + variancePolynomialValue c terms

def variancePolynomialMajorant {ι : Type*} (C : ι → ℚ) : List (ℚ × List ι) → ℚ
  | [] => 0
  | (a,js)::terms => |a| * (js.map C).prod + variancePolynomialMajorant C terms

/-- Take absolute values after collecting equal monomials in the complex
variance polynomial. The upper bound is a finite rational calculation. -/
theorem norm_variancePolynomialValue_le {ι : Type*} (c : ι → ℂ) (C : ι → ℚ)
    (h : ∀ j, ‖c j‖ ≤ (C j:ℝ)) (terms : List (ℚ × List ι)) :
    ‖variancePolynomialValue c terms‖ ≤ (variancePolynomialMajorant C terms:ℝ) := by
  have product_bound (js : List ι) : ‖(js.map c).prod‖ ≤ ((js.map C).prod:ℚ) := by
    induction js with
    | nil => simp
    | cons j tail ih =>
      simp only [List.map_cons,List.prod_cons,norm_mul,Rat.cast_mul]
      exact mul_le_mul (h j) ih (norm_nonneg _) ((norm_nonneg _).trans (h j))
  induction terms with
  | nil => simp [variancePolynomialValue,variancePolynomialMajorant]
  | cons t terms ih =>
    obtain ⟨a,js⟩ := t
    refine (norm_add_le _ _).trans ?_
    simp only [variancePolynomialMajorant,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,
      norm_mul,Complex.norm_ratCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (product_bound js) (abs_nonneg _)) ih









open Polynomial Finset





def terms8 : List (ℚ × List (Fin 6)) :=
  [(-49/32, [0,0,5]),
   (-63/16, [0,1,4]),
   (-35/8, [0,2,3]),
   (-9/4, [1,1,3]),
   (-75/32, [1,2,2]),
   (153/64, [0,2,5,5]),
   (41/8, [0,3,4,5]),
   (225/256, [0,4,4,4]),
   (201/224, [1,1,5,5]),
   (1017/224, [1,2,4,5]),
   (65/28, [1,3,3,5]),
   (45/16, [1,3,4,4]),
   (45/16, [2,2,3,5]),
   (3345/3584, [2,2,4,4]),
   (269/112, [2,3,3,4]),
   (3/28, [3,3,3,3]),
   (-477/256, [0,4,5,5,5]),
   (-333/224, [1,3,5,5,5]),
   (-9015/3584, [1,4,4,5,5]),
   (-513/512, [2,2,5,5,5]),
   (-5067/896, [2,3,4,5,5]),
   (-10725/7168, [2,4,4,4,5]),
   (-83/112, [3,3,3,5,5]),
   (-2605/896, [3,3,4,4,5]),
   (-1125/2048, [3,4,4,4,4]),
   (405/1792, [1,5,5,5,5,5]),
   (11097/7168, [2,4,5,5,5,5]),
   (135/224, [3,3,5,5,5,5]),
   (10935/3584, [3,4,4,5,5,5]),
   (38625/57344, [4,4,4,4,5,5]),
   (-1215/7168, [3,5,5,5,5,5,5]),
   (-37341/57344, [4,4,5,5,5,5,5]),
   (3645/229376, [5,5,5,5,5,5,5,5])]

/- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion8 (p : ℂ[X]) (hc : p.coeff 7=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 8 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 8 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 8 S =
      variancePolynomialValue (fun i : Fin 6 => p.coeff (i.val+1)) terms8 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  have s11 := hs 11 (by decide)
  have s12 := hs 12 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms8,variancePolynomialValue,List.prod_cons]
  simp only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring









open Polynomial Finset





def terms9 : List (ℚ × List (Fin 7)) :=
  [(-128/81, [0,0,6]),
   (-112/27, [0,1,5]),
   (-128/27, [0,2,4]),
   (-200/81, [0,3,3]),
   (-196/81, [1,1,4]),
   (-140/27, [1,2,3]),
   (-8/9, [2,2,2]),
   (616/243, [0,2,6,6]),
   (1348/243, [0,3,5,6]),
   (2080/729, [0,4,4,6]),
   (236/81, [0,4,5,5]),
   (1435/1458, [1,1,6,6]),
   (401/81, [1,2,5,6]),
   (3758/729, [1,3,4,6]),
   (248/81, [1,3,5,5]),
   (760/243, [1,4,4,5]),
   (248/81, [2,2,4,6]),
   (19/18, [2,2,5,5]),
   (760/243, [2,3,3,6]),
   (434/81, [2,3,4,5]),
   (800/729, [2,4,4,4]),
   (800/729, [3,3,3,5]),
   (770/729, [3,3,4,4]),
   (-13328/6561, [0,4,6,6,6]),
   (-28/9, [0,5,5,6,6]),
   (-10829/6561, [1,3,6,6,6]),
   (-4081/729, [1,4,5,6,6]),
   (-502/243, [1,5,5,5,6]),
   (-784/729, [2,2,6,6,6]),
   (-1505/243, [2,3,5,6,6]),
   (-280/81, [2,4,4,6,6]),
   (-463/81, [2,4,5,5,6]),
   (-10/27, [2,5,5,5,5]),
   (-6202/2187, [3,3,4,6,6]),
   (-32/9, [3,3,5,5,6]),
   (-4210/729, [3,4,4,5,6]),
   (-532/243, [3,4,5,5,5]),
   (-4000/6561, [4,4,4,4,6]),
   (-100/81, [4,4,4,5,5]),
   (19208/59049, [0,6,6,6,6,6]),
   (27097/19683, [1,5,6,6,6,6]),
   (35672/19683, [2,4,6,6,6,6]),
   (7007/2187, [2,5,5,6,6,6]),
   (86779/118098, [3,3,6,6,6,6]),
   (122647/19683, [3,4,5,6,6,6]),
   (8050/2187, [3,5,5,5,6,6]),
   (225400/177147, [4,4,4,6,6,6]),
   (21665/4374, [4,4,5,5,6,6]),
   (1214/729, [4,5,5,5,5,6]),
   (10/243, [5,5,5,5,5,5]),
   (-134456/531441, [2,6,6,6,6,6,6]),
   (-228095/177147, [3,5,6,6,6,6,6]),
   (-422576/531441, [4,4,6,6,6,6,6]),
   (-201341/59049, [4,5,5,6,6,6,6]),
   (-24598/19683, [5,5,5,5,6,6,6]),
   (941192/4782969, [4,6,6,6,6,6,6,6]),
   (621859/1062882, [5,5,6,6,6,6,6,6]),
   (-6588344/387420489, [6,6,6,6,6,6,6,6,6])]

/- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion9 (p : ℂ[X]) (hc : p.coeff 8=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 9 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 9 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 9 S =
      variancePolynomialValue (fun i : Fin 7 => p.coeff (i.val+1)) terms9 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  have s11 := hs 11 (by decide)
  have s12 := hs 12 (by decide)
  have s13 := hs 13 (by decide)
  have s14 := hs 14 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms9,variancePolynomialValue,List.prod_cons]
  simp only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring



def caps8 : ℕ → ℚ
  | 1 => 271/500
  | 2 => 189772/1000000 | 3 => 67368/1000000 | 4 => 321133/1000000
  | 5 => 507656/1000000 | 6 => 778323/1000000
  | 8 => 1 | _ => 0

def caps9 : ℕ → ℚ
  | 1 => 4/13
  | 2 => 1185/10000 | 3 => 192/10000 | 4 => 834/10000
  | 5 => 3258/10000 | 6 => 6070/10000 | 7 => 8196/10000
  | 9 => 1 | _ => 0

set_option maxHeartbeats 6000000 in
theorem check8 : variancePolynomialMajorant (fun i : Fin 6 => caps8 (i.val+1)) terms8 < 2 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem check9 : variancePolynomialMajorant (fun i : Fin 7 => caps9 (i.val+1)) terms9 < 2 := by
  decide +kernel

theorem linear8 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 8) (hc : p.coeff 7 = 0)
    (hD : diam (criticalValues p) = 2) (w u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)))
    (hcap : ∀ j, 2 ≤ j → j ≤ 6 → ‖p.coeff j‖ ≤ (caps8 j:ℝ)) :
    (271/500:ℝ) ≤ ‖p.coeff 1‖ := by
  by_contra! hsmall
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 8 (by decide) hp hd hD w u hu hcol
  rw [expansion8 p hc S hS] at hV
  have hall (i : Fin 6) : ‖p.coeff (i.val+1)‖ ≤ (caps8 (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,caps8] using hsmall.le
    · exact hcap _ (by omega) (by omega)
  have hh := norm_variancePolynomialValue_le _ _ hall terms8
  exact (not_lt_of_ge (hV.trans hh)) (by exact_mod_cast check8)

theorem linear9 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9) (hc : p.coeff 8 = 0)
    (hD : diam (criticalValues p) = 2) (w u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)))
    (hcap : ∀ j, 2 ≤ j → j ≤ 7 → ‖p.coeff j‖ ≤ (caps9 j:ℝ)) :
    (4/13:ℝ) ≤ ‖p.coeff 1‖ := by
  by_contra! hsmall
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 9 (by decide) hp hd hD w u hu hcol
  rw [expansion9 p hc S hS] at hV
  have hall (i : Fin 7) : ‖p.coeff (i.val+1)‖ ≤ (caps9 (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,caps9] using hsmall.le
    · exact hcap _ (by omega) (by omega)
  have hh := norm_variancePolynomialValue_le _ _ hall terms9
  exact (not_lt_of_ge (hV.trans hh)) (by exact_mod_cast check9)

end
end Erdos114SmallVariance

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n hn hh F hF hd hc hD w u hu hcol hcap
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  interval_cases n
  · apply Erdos114SmallVariance.linear8 F hF hd hc hD w u hu' hcol
    intro j hj hjn
    have h := hcap j hj (by omega)
    interval_cases j <;> norm_num [Erdos114SmallVariance.caps8] at h ⊢ <;> exact h
  · apply Erdos114SmallVariance.linear9 F hF hd hc hD w u hu' hcol
    intro j hj hjn
    have h := hcap j hj (by omega)
    interval_cases j <;> norm_num [Erdos114SmallVariance.caps9] at h ⊢ <;> exact h
