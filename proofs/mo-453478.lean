import OMAStatements.S_mo_453478
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open OMA.S_mo_453478
open scoped BigOperators ENNReal
open scoped BigOperators ENNReal NNReal

private lemma wt {n} (S T : Cut n) (e : Edge n) : weight S T e ≤ 2 := by
  unfold weight
  split <;> split <;> decide

private lemma cardE (n : ℕ) : Fintype.card (Edge n) ≤ (n+1)^2 := by
  simpa [Fintype.card_prod, pow_two] using Fintype.card_subtype_le (fun e : Fin (n+1) × Fin (n+1) => e.1 ≤ e.2)

private lemma cutMG {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Edge n → Ω → ℝ} {m : ℝ} (hi : iIndepFun X μ) (hme : ∀ e, Measurable (X e)) (hb : ∀ e, ∀ᵐ ω ∂μ, X e ω ∈ Set.Icc (0:ℝ) 1) (he : ∀ e, ∫ ω, X e ω ∂μ = m) (S T : Cut n) : HasSubgaussianMGF (centeredCut X m S T) (Fintype.card (Edge n)) μ := by
  let w (e : Edge n) : ℝ := weight S T e
  have hind := hi.comp (fun e x => w e * (x-m)) (fun e => by fun_prop)
  have hg (e : Edge n) : HasSubgaussianMGF (fun ω => w e * (X e ω - m)) 1 μ := by
    have hme' : Measurable (fun ω => w e * X e ω) := measurable_const.mul (hme e)
    have hbound : ∀ᵐ ω ∂μ, w e * X e ω ∈ Set.Icc (0:ℝ) 2 := by
      filter_upwards [hb e] with ω h
      have hw : 0 ≤ w e := Nat.cast_nonneg _
      have hw' : w e ≤ 2 := by dsimp [w]; exact_mod_cast wt S T e
      exact ⟨mul_nonneg hw h.1, (mul_le_mul_of_nonneg_left h.2 hw).trans (by simpa using hw')⟩
    have h := hasSubgaussianMGF_of_mem_Icc hme'.aemeasurable hbound
    simpa [integral_const_mul, he, mul_sub] using h
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind (fun e _ => hg e)
  unfold centeredCut
  simpa [w, Function.comp_def] using h

private lemma cutTail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {f : Ω → ℝ} (h : HasSubgaussianMGF f (Fintype.card (Edge n)) μ) {q : ℝ} (hq : 0 < q) : μ {ω | q * ((n:ℝ)+1)^2 ≤ |f ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(q^2/2)*((n:ℝ)+1)^2)) := by
  let N := (n:ℝ)+1
  let a := q*N^2
  have ha : 0 ≤ a := by dsimp [a,N]; positivity
  have b : Real.exp (-a^2 / (2*(Fintype.card (Edge n):ℝ))) ≤ Real.exp (-(q^2/2)*N^2) := by
    apply Real.exp_le_exp.mpr
    haveI : Nonempty (Edge n) := ⟨⟨(0,0),le_rfl⟩⟩
    apply (div_le_iff₀ (by positivity)).mpr
    have hc : (Fintype.card (Edge n):ℝ) ≤ N^2 := by dsimp [N]; exact_mod_cast cardE n
    dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (sq_nonneg q) (sq_nonneg N))]
  have hb (g : Ω → ℝ) (hg : HasSubgaussianMGF g (Fintype.card (Edge n)) μ) : μ {ω | a ≤ g ω} ≤ ENNReal.ofReal (Real.exp (-(q^2/2)*N^2)) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal ((hg.measure_ge_le ha).trans b)
  calc
    _ ≤ μ ({ω | a ≤ f ω} ∪ {ω | a ≤ (-f) ω}) := measure_mono (by intro ω hω; change a ≤ |f ω| at hω; simpa [abs_eq_max_neg, le_max_iff] using hω)
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := (add_le_add (hb f h) (hb (-f) h.neg)).trans (by rw [two_mul, ENNReal.ofReal_add] <;> positivity)

theorem OMA.solution : type_of% @OMA.S_mo_453478.main := by
  intro Ω _ μ _ X m hm hi hme hb he
  have step (q : ℝ) (hq : 0 < q) := fun n S T => cutTail (cutMG (hi n) (hme n) (hb n) (he n) S T) hq
  classical
  have fixed (q : ℝ) (hq : 0 < q) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ S T : Cut n, |centeredCut (X n) m S T ω| < q*((n:ℝ)+1)^2 := by
    let B (n : ℕ) : Set Ω := ⋃ p : Cut n × Cut n, {ω | q*((n:ℝ)+1)^2 ≤ |centeredCut (X n) m p.1 p.2 ω|}
    let u (n : ℕ) : ℝ := (4:ℝ)^(n+1) * (2 * Real.exp (-(q^2/2)*((n:ℝ)+1)^2))
    have hu (n : ℕ) : μ (B n) ≤ ENNReal.ofReal (u n) := by
      refine (measure_iUnion_fintype_le μ _).trans ((Finset.sum_le_sum (fun p _ => step q hq n p.1 p.2)).trans ?_)
      simp [u, Fintype.card_prod, Fintype.card_fun, Cut, ← mul_pow, ENNReal.ofReal_mul]
      <;> norm_num
    have hs : Summable u := by
      apply Summable.of_norm_bounded_eventually ((summable_geometric_of_norm_lt_one (x := Real.exp (-1)) (by simp)))
      obtain ⟨K, hK⟩ := exists_nat_gt ((Real.log 4 + Real.log 2 + 1)/(q^2/2))
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop K] with n hn
      have hN : (0:ℝ) ≤ n := by positivity
      have h1 : (Real.log 4 + Real.log 2 + 1) ≤ (q^2/2)*((n:ℝ)+1) := by
        have := (div_lt_iff₀ (by positivity : 0 < q^2/2)).mp hK
        have hkn : (K:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hkn)]
      have hfour : (4:ℝ)^(n+1) = Real.exp ((n+1:ℕ) * Real.log 4) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have htwo (x : ℝ) : 2 * Real.exp x = Real.exp (Real.log 2 + x) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      dsimp [u]; rw [abs_of_nonneg (by positivity), hfour, htwo, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0:ℝ) ≤ n+1), mul_nonneg hN (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    have hbc := ae_eventually_notMem (μ := μ) (s := B) (ne_top_of_le_ne_top (hs.tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum hu))
    filter_upwards [hbc] with ω hω
    filter_upwards [hω] with n hn S T
    exact lt_of_not_ge (fun h => hn (Set.mem_iUnion.mpr ⟨(S,T),h⟩))
  have hall := ae_all_iff.mpr (fun q : {q : ℚ // 0 < q} => fixed (q:ℚ) (by exact_mod_cast q.property))
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  have h := hω ⟨q, by exact_mod_cast hq⟩
  filter_upwards [h] with n hn S T
  exact (hn S T).trans_le (mul_le_mul_of_nonneg_right hq'.le (sq_nonneg _))
