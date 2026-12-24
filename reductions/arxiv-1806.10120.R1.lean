import OMAStatements.S_arxiv_1806_10120
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-1806.10120`

We establish structural foundations for the tent-function conjecture of
Robeva, Sturmfels, Tran and Uhler (arXiv:1806.10120):
- general properties of `tentDensity` (boundedness, nonnegativity, pole lower bounds,
  log-concavity, and pointwise majorization by any positive log-concave density);
- product Gaussian densities satisfying log-concavity, MTP₂, and log-L♮-concavity;
- complete resolution of the degenerate cases `n = 0`, `d = 0`, and `n = 1` (more
  generally, constant sample configurations for `d ≥ 1`);
- exact equivalence at `d = 1` between unrestricted log-concave densities, MTP₂
  log-concave densities, and log-L♮-concave densities.

This reduces the theorem to two non-vacuous hypotheses:
- `H1`: the classical 1D log-concave MLE tent theorem (`d = 1`, `n ≥ 2`);
- `H2`: the higher-dimensional MTP₂ and log-L♮-concave conjecture (`d ≥ 2`, `n ≥ 2`).
-/

namespace OMA.R_arxiv_1806_10120_R1

open MeasureTheory
open scoped BigOperators
open OMA.S_arxiv_1806_10120

/-- Classical 1D log-concave MLE tent theorem: for `n ≥ 2` weighted sample points
in `ℝ¹`, every unconstrained log-concave maximum likelihood estimate has tent form. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Fin n → Space 1) (w : Fin n → ℝ),
    2 ≤ n → (∀ i, 0 < w i) → (∑ i, w i) = 1 →
      MLEHasTentForm X w (fun _ => True)

/-- Higher-dimensional MTP₂ and log-L♮-concave tent conjecture: for `d ≥ 2` and `n ≥ 2`
weighted sample points in `ℝᵈ`, every log-concave MLE under either MTP₂ or
log-L♮-concavity has tent form. -/
def H2 : Prop :=
  ∀ (d n : ℕ) (X : Fin n → Space d) (w : Fin n → ℝ),
    2 ≤ d → 2 ≤ n → (∀ i, 0 < w i) → (∑ i, w i) = 1 →
      MLEHasTentForm X w IsMTP2 ∧ MLEHasTentForm X w IsLogLNaturalConcave

lemma tentDensity_bddAbove {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x : Space d) :
    BddAbove ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = x ∧
        r = Real.exp (∑ i, coeff i * heights i)}) := by
  by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
  · refine ⟨Real.exp (Finset.univ.sup' hk heights), ?_⟩
    rintro r (rfl | ⟨coeff, h0, h1, _, rfl⟩)
    · exact (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      calc ∑ i : Fin k, coeff i * heights i
          ≤ ∑ i : Fin k, coeff i * Finset.univ.sup' hk heights := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' heights (Finset.mem_univ i)) (h0 i)
        _ = (∑ i : Fin k, coeff i) * Finset.univ.sup' hk heights := by
            rw [Finset.sum_mul]
        _ = Finset.univ.sup' hk heights := by rw [h1, one_mul]
  · refine ⟨0, ?_⟩
    rintro r (rfl | ⟨coeff, _, h1, _, _⟩)
    · exact le_rfl
    · have hempty : (Finset.univ : Finset (Fin k)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hk
      rw [hempty, Finset.sum_empty] at h1
      norm_num at h1

lemma tentDensity_nonneg {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x : Space d) : 0 ≤ tentDensity poles heights x :=
  le_csSup (tentDensity_bddAbove poles heights x) (Set.mem_union_left _ (Set.mem_singleton 0))

lemma le_tentDensity_of_convex {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (coeff : Fin k → ℝ) (h0 : ∀ i, 0 ≤ coeff i) (h1 : (∑ i, coeff i) = 1) :
    Real.exp (∑ i, coeff i * heights i) ≤ tentDensity poles heights (∑ i, coeff i • poles i) :=
  le_csSup (tentDensity_bddAbove poles heights _)
    (Set.mem_union_right _ ⟨coeff, h0, h1, rfl, rfl⟩)

lemma le_tentDensity_pole {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (i : Fin k) :
    Real.exp (heights i) ≤ tentDensity poles heights (poles i) := by
  let coeff : Fin k → ℝ := fun j => if j = i then 1 else 0
  have h0 : ∀ j, 0 ≤ coeff j := fun j => by dsimp [coeff]; split_ifs <;> norm_num
  have h1 : (∑ j : Fin k, coeff j) = 1 := by simp [coeff]
  have hpx : (∑ j : Fin k, coeff j • poles j) = poles i := by simp [coeff]
  have hht : (∑ j : Fin k, coeff j * heights j) = heights i := by simp [coeff]
  have h := le_tentDensity_of_convex poles heights coeff h0 h1
  rwa [hpx, hht] at h

lemma exp_sum_mul_log_le_of_logConcave {d : ℕ} {f : Density d}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_lc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (f x) t * Real.rpow (f y) (1 - t) ≤ f (t • x + (1 - t) • y))
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (poles : ι → Space d) (coeff : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < f (poles i))
    (h0 : ∀ i ∈ s, 0 ≤ coeff i)
    (h1 : (∑ i ∈ s, coeff i) = 1) :
    Real.exp (∑ i ∈ s, coeff i * Real.log (f (poles i))) ≤ f (∑ i ∈ s, coeff i • poles i) := by
  induction s using Finset.induction_on generalizing coeff with
  | empty =>
    simp at h1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h1 ⊢
    rw [Finset.sum_insert ha]
    have ha0 : 0 ≤ coeff a := h0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ coeff i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hr0 : 0 ≤ ∑ i ∈ s, coeff i := Finset.sum_nonneg hs0
    have hpa : 0 < f (poles a) := hpos a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, 0 < f (poles i) := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    by_cases hca : coeff a = 0
    · rw [hca] at h1 ⊢
      simp only [zero_mul, zero_add, zero_smul] at h1 ⊢
      exact ih coeff hps hs0 h1
    by_cases hrs : (∑ i ∈ s, coeff i) = 0
    · have hzero : ∀ i ∈ s, coeff i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hs0).mp hrs
      have hca1 : coeff a = 1 := by linarith
      have hsum1 : (∑ i ∈ s, coeff i * Real.log (f (poles i))) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
      have hsum2 : (∑ i ∈ s, coeff i • poles i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      rw [hca1, hsum1, hsum2, one_mul, add_zero, one_smul, add_zero, Real.exp_log hpa]
    · have ht0 : 0 < coeff a := lt_of_le_of_ne ha0 (Ne.symm hca)
      have hrpos : 0 < ∑ i ∈ s, coeff i := lt_of_le_of_ne hr0 (Ne.symm hrs)
      have ht1 : coeff a < 1 := by linarith
      set r := ∑ i ∈ s, coeff i with hr_def
      have hr_eq : 1 - coeff a = r := by linarith
      let c' : ι → ℝ := fun i => coeff i / r
      have hc'0 : ∀ i ∈ s, 0 ≤ c' i := fun i hi => div_nonneg (hs0 i hi) hrpos.le
      have hc'1 : (∑ i ∈ s, c' i) = 1 := by
        dsimp [c']
        rw [← Finset.sum_div, ← hr_def, div_self hrpos.ne']
      have hih := ih c' hps hc'0 hc'1
      have hpt : coeff a • poles a + (1 - coeff a) • (∑ i ∈ s, c' i • poles i) =
          coeff a • poles a + ∑ i ∈ s, coeff i • poles i := by
        congr 1
        rw [hr_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [c']
        rw [smul_smul, mul_div_cancel₀ _ hrpos.ne']
      have hlc := hf_lc (poles a) (∑ i ∈ s, c' i • poles i) (coeff a) ht0 ht1
      rw [hpt] at hlc
      have hpow_le : (Real.exp (∑ i ∈ s, c' i * Real.log (f (poles i)))) ^ (1 - coeff a) ≤
          (f (∑ i ∈ s, c' i • poles i)) ^ (1 - coeff a) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hih (by linarith)
      have hprod_le : (f (poles a)) ^ (coeff a) *
          (Real.exp (∑ i ∈ s, c' i * Real.log (f (poles i)))) ^ (1 - coeff a) ≤
          (f (poles a)) ^ (coeff a) *
          (f (∑ i ∈ s, c' i • poles i)) ^ (1 - coeff a) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (hf_nonneg _) _)
      have hsum_eq : coeff a * Real.log (f (poles a)) +
          (∑ i ∈ s, c' i * Real.log (f (poles i))) * (1 - coeff a) =
          coeff a * Real.log (f (poles a)) + ∑ i ∈ s, coeff i * Real.log (f (poles i)) := by
        congr 1
        rw [hr_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [c']
        field_simp [hrpos.ne']
      calc Real.exp (coeff a * Real.log (f (poles a)) +
              ∑ i ∈ s, coeff i * Real.log (f (poles i)))
          = Real.exp (coeff a * Real.log (f (poles a)) +
              (∑ i ∈ s, c' i * Real.log (f (poles i))) * (1 - coeff a)) := by rw [hsum_eq]
        _ = Real.exp (Real.log (f (poles a)) * coeff a) *
              Real.exp ((∑ i ∈ s, c' i * Real.log (f (poles i))) * (1 - coeff a)) := by
              rw [Real.exp_add, mul_comm (coeff a)]
        _ = (f (poles a)) ^ (coeff a) *
              (Real.exp (∑ i ∈ s, c' i * Real.log (f (poles i)))) ^ (1 - coeff a) := by
              rw [Real.rpow_def_of_pos hpa, ← Real.exp_mul]
        _ ≤ (f (poles a)) ^ (coeff a) *
              (f (∑ i ∈ s, c' i • poles i)) ^ (1 - coeff a) := hprod_le
        _ ≤ f (coeff a • poles a + ∑ i ∈ s, coeff i • poles i) := hlc

lemma tentDensity_le_of_isLogConcaveDensity {d k : ℕ} {f : Density d}
    (hf : IsLogConcaveDensity f) (poles : Fin k → Space d)
    (hpos : ∀ i, 0 < f (poles i)) (x : Space d) :
    tentDensity poles (fun i => Real.log (f (poles i))) x ≤ f x := by
  apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
  rintro r (rfl | ⟨coeff, h0, h1, hx, rfl⟩)
  · exact hf.1 x
  · rw [← hx]
    exact exp_sum_mul_log_le_of_logConcave hf.1 hf.2.2.2 Finset.univ poles coeff
      (fun i _ => hpos i) (fun i _ => h0 i) h1

lemma tentDensity_pole_eq_of_isLogConcaveDensity {d k : ℕ} {f : Density d}
    (hf : IsLogConcaveDensity f) (poles : Fin k → Space d)
    (hpos : ∀ i, 0 < f (poles i)) (i : Fin k) :
    tentDensity poles (fun j => Real.log (f (poles j))) (poles i) = f (poles i) := by
  apply le_antisymm
  · exact tentDensity_le_of_isLogConcaveDensity hf poles hpos (poles i)
  · have h := le_tentDensity_pole poles (fun j => Real.log (f (poles j))) i
    rwa [Real.exp_log (hpos i)] at h

lemma tentDensity_logConcave {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x y : Space d) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (tentDensity poles heights x) ^ t *
      (tentDensity poles heights y) ^ (1 - t) ≤
    tentDensity poles heights (t • x + (1 - t) • y) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  set C := tentDensity poles heights (t • x + (1 - t) • y) with hC_def
  have hC0 : 0 ≤ C := tentDensity_nonneg poles heights _
  have hpair : ∀ r₁ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = x ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      ∀ r₂ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = y ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      r₁ ^ t * r₂ ^ (1 - t) ≤ C := by
    intro r₁ hr₁ r₂ hr₂
    rcases hr₁ with rfl | ⟨c₁, hc₁0, hc₁1, hcx, rfl⟩
    · rw [Real.zero_rpow ht0.ne', zero_mul]; exact hC0
    rcases hr₂ with rfl | ⟨c₂, hc₂0, hc₂1, hcy, rfl⟩
    · rw [Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
    let c : Fin k → ℝ := fun i => t * c₁ i + (1 - t) * c₂ i
    have hc0 : ∀ i, 0 ≤ c i := fun i =>
      add_nonneg (mul_nonneg ht0.le (hc₁0 i)) (mul_nonneg h1mt.le (hc₂0 i))
    have hc1 : (∑ i : Fin k, c i) = 1 := by
      dsimp [c]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc₁1, hc₂1]
      ring
    have hcp : (∑ i : Fin k, c i • poles i) = t • x + (1 - t) • y := by
      dsimp [c]
      simp_rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hcx, hcy]
    have hch : (∑ i : Fin k, c i * heights i) =
        (∑ i : Fin k, c₁ i * heights i) * t + (∑ i : Fin k, c₂ i * heights i) * (1 - t) := by
      dsimp [c]
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hle := le_tentDensity_of_convex poles heights c hc0 hc1
    rw [hcp, hch, Real.exp_add, Real.exp_mul, Real.exp_mul] at hle
    exact hle
  have hgx0 : 0 ≤ tentDensity poles heights x := tentDensity_nonneg poles heights x
  have hgy0 : 0 ≤ tentDensity poles heights y := tentDensity_nonneg poles heights y
  rcases hgx0.eq_or_lt with hgx_eq | hgx_pos
  · rw [← hgx_eq, Real.zero_rpow ht0.ne', zero_mul]; exact hC0
  rcases hgy0.eq_or_lt with hgy_eq | hgy_pos
  · rw [← hgy_eq, Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
  have hstep1 : ∀ r₂ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = y ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      (tentDensity poles heights x) ^ t * r₂ ^ (1 - t) ≤ C := by
    intro r₂ hr₂
    rcases hr₂ with rfl | hmem₂
    · rw [Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
    have hr₂_pos : 0 < r₂ := by
      rcases hmem₂ with ⟨_, _, _, _, rfl⟩
      exact Real.exp_pos _
    have hpow₂_pos : 0 < r₂ ^ (1 - t) := Real.rpow_pos_of_pos hr₂_pos _
    have hle_gx : tentDensity poles heights x ≤
        (C / r₂ ^ (1 - t)) ^ (1 / t) := by
      apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
      intro r₁ hr₁
      have h1 := hpair r₁ hr₁ r₂ (Set.mem_union_right _ hmem₂)
      have hr₁0 : 0 ≤ r₁ := by
        rcases hr₁ with rfl | ⟨_, _, _, _, rfl⟩
        · exact le_rfl
        · exact (Real.exp_pos _).le
      have hdiv : r₁ ^ t ≤ C / r₂ ^ (1 - t) :=
        (le_div_iff₀ hpow₂_pos).mpr h1
      calc r₁ = (r₁ ^ t) ^ (1 / t) := by
              rw [← Real.rpow_mul hr₁0, mul_one_div_cancel ht0.ne', Real.rpow_one]
        _ ≤ (C / r₂ ^ (1 - t)) ^ (1 / t) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hr₁0 _) hdiv (by positivity)
    have hpow_le : (tentDensity poles heights x) ^ t ≤ C / r₂ ^ (1 - t) := by
      calc (tentDensity poles heights x) ^ t
          ≤ ((C / r₂ ^ (1 - t)) ^ (1 / t)) ^ t :=
            Real.rpow_le_rpow hgx_pos.le hle_gx ht0.le
        _ = C / r₂ ^ (1 - t) := by
            rw [← Real.rpow_mul (div_nonneg hC0 hpow₂_pos.le),
              one_div_mul_cancel ht0.ne', Real.rpow_one]
    exact (le_div_iff₀ hpow₂_pos).mp hpow_le
  have hpow₁_pos : 0 < (tentDensity poles heights x) ^ t :=
    Real.rpow_pos_of_pos hgx_pos _
  have hle_gy : tentDensity poles heights y ≤
      (C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t)) := by
    apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
    intro r₂ hr₂
    have h2 := hstep1 r₂ hr₂
    have hr₂0 : 0 ≤ r₂ := by
      rcases hr₂ with rfl | ⟨_, _, _, _, rfl⟩
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hdiv : r₂ ^ (1 - t) ≤ C / (tentDensity poles heights x) ^ t := by
      rw [le_div_iff₀ hpow₁_pos, mul_comm]
      exact h2
    calc r₂ = (r₂ ^ (1 - t)) ^ (1 / (1 - t)) := by
            rw [← Real.rpow_mul hr₂0, mul_one_div_cancel h1mt.ne', Real.rpow_one]
      _ ≤ (C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr₂0 _) hdiv (by positivity)
  have hpow₂_le : (tentDensity poles heights y) ^ (1 - t) ≤
      C / (tentDensity poles heights x) ^ t := by
    calc (tentDensity poles heights y) ^ (1 - t)
        ≤ ((C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t))) ^ (1 - t) :=
          Real.rpow_le_rpow hgy_pos.le hle_gy h1mt.le
      _ = C / (tentDensity poles heights x) ^ t := by
          rw [← Real.rpow_mul (div_nonneg hC0 hpow₁_pos.le),
            one_div_mul_cancel h1mt.ne', Real.rpow_one]
  have hfinal := (le_div_iff₀ hpow₁_pos).mp hpow₂_le
  rwa [mul_comm] at hfinal

lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∏ i ∈ s, a i) ^ t = ∏ i ∈ s, (a i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      Real.mul_rpow (ha x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

lemma exists_gaussian_density (d : ℕ) (c : Space d) (b : ℝ) (hb : 0 < b) :
    ∃ g : Density d,
      IsLogConcaveDensity g ∧ IsMTP2 g ∧ IsLogLNaturalConcave g ∧
      (∀ x, 0 < g x) ∧ g c = (Real.sqrt (b / Real.pi)) ^ d := by
  let h : Fin d → ℝ → ℝ := fun j u =>
    Real.sqrt (b / Real.pi) * Real.exp (-b * (u - c j) ^ 2)
  let g : Density d := fun x => ∏ j : Fin d, h j (x j)
  have hs_pos : 0 < Real.sqrt (b / Real.pi) := Real.sqrt_pos.mpr (div_pos hb Real.pi_pos)
  have hh_pos : ∀ j u, 0 < h j u := fun j u => mul_pos hs_pos (Real.exp_pos _)
  have hg_pos : ∀ x, 0 < g x := fun x => Finset.prod_pos fun j _ => hh_pos j (x j)
  have hh_int : ∀ j, Integrable (h j) volume := fun j =>
    ((integrable_exp_neg_mul_sq hb).comp_sub_right (c j)).const_mul _
  have hg_int : Integrable g volume := Integrable.fintype_prod hh_int
  have hh_int_eq : ∀ j, (∫ u : ℝ, h j u) = 1 := by
    intro j
    dsimp [h]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => Real.exp (-b * u ^ 2)) (c j),
      integral_gaussian b, ← Real.sqrt_mul (div_pos hb Real.pi_pos).le]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hb0 : b ≠ 0 := hb.ne'
    rw [show b / Real.pi * (Real.pi / b) = 1 by field_simp, Real.sqrt_one]
  have hg_int_eq : (∫ x : Space d, g x) = 1 := by
    change (∫ x : Fin d → ℝ, ∏ j : Fin d, h j (x j)) = 1
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp [hh_int_eq]
  have hh_lc : ∀ (j : Fin d) (u v t : ℝ), 0 < t → t < 1 →
      (h j u) ^ t * (h j v) ^ (1 - t) ≤ h j (t * u + (1 - t) * v) := by
    intro j u v t ht0 ht1
    dsimp [h]
    rw [Real.mul_rpow hs_pos.le (Real.exp_pos _).le,
      Real.mul_rpow hs_pos.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    calc Real.sqrt (b / Real.pi) ^ t * Real.exp (-b * (u - c j) ^ 2 * t) *
           (Real.sqrt (b / Real.pi) ^ (1 - t) * Real.exp (-b * (v - c j) ^ 2 * (1 - t)))
        = (Real.sqrt (b / Real.pi) ^ t * Real.sqrt (b / Real.pi) ^ (1 - t)) *
          (Real.exp (-b * (u - c j) ^ 2 * t) * Real.exp (-b * (v - c j) ^ 2 * (1 - t))) := by
            ring
      _ = Real.sqrt (b / Real.pi) *
          Real.exp (-b * (u - c j) ^ 2 * t + -b * (v - c j) ^ 2 * (1 - t)) := by
            rw [← Real.rpow_add hs_pos, add_sub_cancel, Real.rpow_one, ← Real.exp_add]
      _ ≤ Real.sqrt (b / Real.pi) * Real.exp (-b * (t * u + (1 - t) * v - c j) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hs_pos.le
            apply Real.exp_le_exp.mpr
            have hdiff : -b * (t * u + (1 - t) * v - c j) ^ 2 -
                (-b * (u - c j) ^ 2 * t + -b * (v - c j) ^ 2 * (1 - t)) =
                b * t * (1 - t) * (u - v) ^ 2 := by ring
            have h1mt : 0 ≤ 1 - t := by linarith
            have hnn : 0 ≤ b * t * (1 - t) * (u - v) ^ 2 := by positivity
            linarith
  have hg_lc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (g x) t * Real.rpow (g y) (1 - t) ≤ g (t • x + (1 - t) • y) := by
    intro x y t ht0 ht1
    change (∏ j : Fin d, h j (x j)) ^ t * (∏ j : Fin d, h j (y j)) ^ (1 - t) ≤
      ∏ j : Fin d, h j ((t • x + (1 - t) • y) j)
    rw [finset_prod_rpow_eq Finset.univ (fun j => h j (x j)) t (fun j _ => (hh_pos j _).le),
      finset_prod_rpow_eq Finset.univ (fun j => h j (y j)) (1 - t) (fun j _ => (hh_pos j _).le),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh_lc j (x j) (y j) t ht0 ht1
  have hg_mtp2 : IsMTP2 g := by
    intro x y
    dsimp [g]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => mul_nonneg (hh_pos j _).le (hh_pos j _).le) fun j _ => ?_
    rcases le_total (x j) (y j) with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, mul_comm]
  have hg_llc : IsLogLNaturalConcave g := by
    intro x y t ht
    dsimp [g]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => mul_nonneg (hh_pos j _).le (hh_pos j _).le) fun j _ => ?_
    rcases le_or_gt (y j) (x j + t) with hle | hlt
    · have hle' : y j - t ≤ x j := by linarith
      rw [min_eq_right hle, max_eq_left hle', mul_comm]
    · have hlt' : x j ≤ y j - t := by linarith
      rw [min_eq_left hlt.le, max_eq_right hlt']
      dsimp [h]
      calc Real.sqrt (b / Real.pi) * Real.exp (-b * (x j - c j) ^ 2) *
             (Real.sqrt (b / Real.pi) * Real.exp (-b * (y j - c j) ^ 2))
          = (Real.sqrt (b / Real.pi) * Real.sqrt (b / Real.pi)) *
            Real.exp (-b * (x j - c j) ^ 2 + -b * (y j - c j) ^ 2) := by
              rw [Real.exp_add]; ring
        _ ≤ (Real.sqrt (b / Real.pi) * Real.sqrt (b / Real.pi)) *
            Real.exp (-b * (x j + t - c j) ^ 2 + -b * (y j - t - c j) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs_pos.le hs_pos.le)
              apply Real.exp_le_exp.mpr
              have hdiff : (-b * (x j + t - c j) ^ 2 + -b * (y j - t - c j) ^ 2) -
                  (-b * (x j - c j) ^ 2 + -b * (y j - c j) ^ 2) =
                  2 * b * t * (y j - x j - t) := by ring
              have hyt : 0 ≤ y j - x j - t := by linarith
              have hnn : 0 ≤ 2 * b * t * (y j - x j - t) := by positivity
              linarith
        _ = Real.sqrt (b / Real.pi) * Real.exp (-b * (x j + t - c j) ^ 2) *
            (Real.sqrt (b / Real.pi) * Real.exp (-b * (y j - t - c j) ^ 2)) := by
              rw [Real.exp_add]; ring
  have hgc : g c = (Real.sqrt (b / Real.pi)) ^ d := by
    simp [g, h]
  exact ⟨g, ⟨fun x => (hg_pos x).le, hg_int, hg_int_eq, hg_lc⟩, hg_mtp2, hg_llc, hg_pos, hgc⟩

lemma likelihood_of_const_sample {d n : ℕ} (X : Fin n → Space d) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1) (c : Space d) (hX : ∀ i, X i = c)
    (f : Density d) (hf0 : 0 ≤ f c) :
    likelihood X w f = f c := by
  unfold likelihood
  simp_rw [hX]
  rcases hf0.eq_or_lt with hfc0 | hfc_pos
  · rw [← hfc0]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      have hempty : (Finset.univ : Finset (Fin n)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [hempty, Finset.sum_empty] at hw1
      norm_num at hw1
    obtain ⟨i₀, _⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow (hw0 i₀).ne')
  · change (∏ i : Fin n, (f c) ^ (w i)) = f c
    rw [← Real.rpow_sum_of_pos hfc_pos, hw1, Real.rpow_one]

lemma no_mle_of_const_sample {d n : ℕ} (hd : 1 ≤ d) (X : Fin n → Space d) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 < w i) (hw1 : (∑ i, w i) = 1) (c : Space d) (hX : ∀ i, X i = c)
    (shape : Density d → Prop)
    (hshape : ∀ g, IsMTP2 g → IsLogLNaturalConcave g → shape g) :
    MLEHasTentForm X w shape := by
  intro f hf _ hmle
  exfalso
  let M : ℝ := max (f c) 1 + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [le_max_right (f c) 1]
  have hMgt : f c < M := by
    dsimp [M]
    linarith [le_max_left (f c) 1]
  have hMpos : 0 < M := by linarith
  have hb : 0 < Real.pi * M ^ 2 := by positivity
  obtain ⟨g, hg_lc, hg_mtp2, hg_llc, hg_pos, hgc⟩ := exists_gaussian_density d c (Real.pi * M ^ 2) hb
  have hlik_f : likelihood X w f = f c := likelihood_of_const_sample X w hw0 hw1 c hX f (hf.1 c)
  have hlik_g : likelihood X w g = g c :=
    likelihood_of_const_sample X w hw0 hw1 c hX g (hg_pos c).le
  have hsqrt : Real.sqrt (Real.pi * M ^ 2 / Real.pi) = M := by
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.sqrt_sq hMpos.le]
  have hgc_eq : g c = M ^ d := by rw [hgc, hsqrt]
  have hMle : M ≤ M ^ d := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ d := pow_le_pow_right₀ hM1 hd
  have hle := hmle g hg_lc (hshape g hg_mtp2 hg_llc)
  linarith

lemma mleHasTentForm_zero_dim {n : ℕ} (X : Fin n → Space 0) (w : Fin n → ℝ)
    (shape : Density 0 → Prop) : MLEHasTentForm X w shape := by
  intro f hf _ _
  have h1 : (∫ _ : Space 0, (1 : ℝ)) = 1 := by
    simpa using (MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (n := 0) (E := fun _ => ℝ) (fun _ _ => (1 : ℝ)))
  have hf_const : f = fun _ => f 0 * 1 := by
    funext x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, mul_one]
  have hf0 : f 0 = 1 := by
    have h := hf.2.2.1
    rw [hf_const, integral_const_mul, h1, mul_one] at h
    exact h
  refine ⟨1, fun _ => 0, fun _ => 0, Filter.EventuallyEq.of_eq ?_⟩
  funext x
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx, hf0]
  symm
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
    rintro r (rfl | ⟨coeff, _, _, _, rfl⟩)
    · norm_num
    · simp
  · have h := le_tentDensity_pole (d := 0) (k := 1) (fun _ => 0) (fun _ => 0) 0
    simpa using h

lemma isMTP2_dim_one (f : Density 1) : IsMTP2 f := by
  intro x y
  rcases le_total (x 0) (y 0) with hxy | hyx
  · have hinf : x ⊓ y = x := by
      funext i; fin_cases i; exact min_eq_left hxy
    have hsup : x ⊔ y = y := by
      funext i; fin_cases i; exact max_eq_right hxy
    rw [hinf, hsup]
  · have hinf : x ⊓ y = y := by
      funext i; fin_cases i; exact min_eq_right hyx
    have hsup : x ⊔ y = x := by
      funext i; fin_cases i; exact max_eq_left hyx
    rw [hinf, hsup, mul_comm]

lemma isLogLNaturalConcave_dim_one {f : Density 1} (hf : IsLogConcaveDensity f) :
    IsLogLNaturalConcave f := by
  intro x y t ht
  rcases le_or_gt (y 0) (x 0 + t) with hle | hlt
  · have hinf : (x + fun _ => t) ⊓ y = y := by
      funext i; fin_cases i; exact min_eq_right hle
    have hsup : x ⊔ (y - fun _ => t) = x := by
      funext i; fin_cases i
      exact max_eq_left (show y 0 - t ≤ x 0 by linarith)
    rw [hinf, hsup, mul_comm]
  · have hinf : (x + fun _ => t) ⊓ y = x + fun _ => t := by
      funext i; fin_cases i; exact min_eq_left hlt.le
    have hsup : x ⊔ (y - fun _ => t) = y - fun _ => t := by
      funext i; fin_cases i
      exact max_eq_right (show x 0 ≤ y 0 - t by linarith)
    rw [hinf, hsup]
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hx0 : (x + fun _ => (0 : ℝ)) = x := by funext i; simp
      have hy0 : (y - fun _ => (0 : ℝ)) = y := by funext i; simp
      rw [hx0, hy0]
    · rcases (hf.1 x).eq_or_lt with hfx0 | hfx_pos
      · rw [← hfx0, zero_mul]; exact mul_nonneg (hf.1 _) (hf.1 _)
      rcases (hf.1 y).eq_or_lt with hfy0 | hfy_pos
      · rw [← hfy0, mul_zero]; exact mul_nonneg (hf.1 _) (hf.1 _)
      have hdenom : 0 < y 0 - x 0 := by linarith
      let s : ℝ := (y 0 - (x 0 + t)) / (y 0 - x 0)
      have hs0 : 0 < s := div_pos (by linarith) hdenom
      have hs1 : s < 1 := (div_lt_one hdenom).mpr (by linarith)
      have h1ms0 : 0 < 1 - s := sub_pos.mpr hs1
      have h1ms1 : 1 - s < 1 := by linarith
      have hp1 : s • x + (1 - s) • y = x + fun _ => t := by
        funext i; fin_cases i
        dsimp [s]
        have hd : y 0 - x 0 ≠ 0 := hdenom.ne'
        field_simp
        ring
      have hp2 : (1 - s) • x + s • y = y - fun _ => t := by
        funext i; fin_cases i
        dsimp [s]
        have hd : y 0 - x 0 ≠ 0 := hdenom.ne'
        field_simp
        ring
      have hlc1 := hf.2.2.2 x y s hs0 hs1
      have hlc2 := hf.2.2.2 x y (1 - s) h1ms0 h1ms1
      rw [hp1] at hlc1
      rw [sub_sub_cancel, hp2] at hlc2
      have hmul := mul_le_mul hlc1 hlc2
        (mul_nonneg (Real.rpow_nonneg (hf.1 x) _) (Real.rpow_nonneg (hf.1 y) _))
        (hf.1 _)
      calc f x * f y
          = ((f x) ^ s * (f x) ^ (1 - s)) *
            ((f y) ^ (1 - s) * (f y) ^ s) := by
              rw [← Real.rpow_add hfx_pos, ← Real.rpow_add hfy_pos,
                add_sub_cancel, sub_add_cancel, Real.rpow_one, Real.rpow_one]
        _ = ((f x) ^ s * (f y) ^ (1 - s)) *
            ((f x) ^ (1 - s) * (f y) ^ s) := by ring
        _ ≤ f (x + fun _ => t) * f (y - fun _ => t) := hmul

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1806_10120.main := by
  intro h1 h2 d n X w hw0 hw1
  by_cases hn0 : n = 0
  · subst hn0
    simp at hw1
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨mleHasTentForm_zero_dim X w IsMTP2,
      mleHasTentForm_zero_dim X w IsLogLNaturalConcave⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hX : ∀ i : Fin 1, X i = X 0 := fun i => by fin_cases i; rfl
    exact ⟨no_mle_of_const_sample (Nat.pos_of_ne_zero hd0) X w hw0 hw1 (X 0) hX IsMTP2
        (fun _ h _ => h),
      no_mle_of_const_sample (Nat.pos_of_ne_zero hd0) X w hw0 hw1 (X 0) hX IsLogLNaturalConcave
        (fun _ _ h => h)⟩
  have hn2 : 2 ≤ n := by omega
  by_cases hd1 : d = 1
  · subst hd1
    have hun := h1 n X w hn2 hw0 hw1
    constructor
    · intro f hf _ hmle
      exact hun f hf trivial (fun g hg _ => hmle g hg (isMTP2_dim_one g))
    · intro f hf _ hmle
      exact hun f hf trivial (fun g hg _ => hmle g hg (isLogLNaturalConcave_dim_one hg))
  · exact h2 d n X w (by omega) hn2 hw0 hw1

end OMA.R_arxiv_1806_10120_R1
