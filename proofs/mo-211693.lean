import OMAStatements.S_mo_211693
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.ENNReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of `OMA.S_mo_211693.main`:
1. Discrete `J_2`-method: representations `HasSum (fun k => (ι (v k).1, ι (v k).2)) (u₀, u₁)`
   in `A₀ × A₀` decouple into independent representations of `u₀` and `u₁`, and the weighted
   `J_2`-energy splits term-by-term via `ENNReal.ofReal_add` and `ENNReal.tsum_add`.
   Taking infima via `ENNReal.iInf_add` and `ENNReal.add_iInf` yields exact additivity.
2. Continuous `K_2`-method: for every `t : ℝ`, `k2FuncSqProd ι t (u₀, u₁)` splits as
   `k2FuncSq ι t u₀ + k2FuncSq ι t u₁`. Since `t ↦ k2FuncSq ι (max t 0) u` is monotone on `ℝ`,
   it is measurable (`Monotone.measurable`), and `lintegral_add_left` gives exact additivity
   of the continuous `K_2`-method squared interpolation norm.
-/

namespace OMA.P_mo_211693

open MeasureTheory OMA.S_mo_211693

private lemma sum_prod_mk {α β γ : Type*} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset α) (f : α → β) (g : α → γ) :
    ∑ k ∈ s, (f k, g k) = (∑ k ∈ s, f k, ∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, ih]

private lemma hasSum_prod_iff' {α β γ : Type*}
    [AddCommMonoid β] [TopologicalSpace β]
    [AddCommMonoid γ] [TopologicalSpace γ]
    {f : α → β} {g : α → γ} {b : β} {c : γ} :
    HasSum (fun k => (f k, g k)) (b, c) ↔ HasSum f b ∧ HasSum g c := by
  unfold HasSum
  have hfun : (fun s : Finset α => ∑ k ∈ s, (f k, g k)) =
      fun s : Finset α => (∑ k ∈ s, f k, ∑ k ∈ s, g k) := by
    funext s
    exact sum_prod_mk s f g
  rw [hfun, nhds_prod_eq, Filter.tendsto_prod_iff']

private lemma j2Term_split {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (k : ℤ) (a b : A₁) :
    ENNReal.ofReal
      ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
        ((‖ι a‖ ^ 2 + ‖ι b‖ ^ 2) + ((2 : ℝ) ^ k) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2))) =
    ENNReal.ofReal
      ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) * (‖ι a‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖a‖ ^ 2)) +
    ENNReal.ofReal
      ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) * (‖ι b‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖b‖ ^ 2)) := by
  have ha : 0 ≤ (2 : ℝ) ^ (-2 * θ * (k : ℝ)) * (‖ι a‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖a‖ ^ 2) := by
    positivity
  have hb : 0 ≤ (2 : ℝ) ^ (-2 * θ * (k : ℝ)) * (‖ι b‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖b‖ ^ 2) := by
    positivity
  rw [← ENNReal.ofReal_add ha hb]
  congr 1
  ring

private lemma j2NormSqProd_eq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u₀ u₁ : A₀) :
    j2NormSqProd ι θ (u₀, u₁) = j2NormSq ι θ u₀ + j2NormSq ι θ u₁ := by
  apply le_antisymm
  · rw [j2NormSq, j2NormSq]
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf fun v₀ => le_iInf fun hv₀ => le_iInf fun v₁ => le_iInf fun hv₁ => ?_
    have hv : HasSum (fun k : ℤ => (ι (v₀ k), ι (v₁ k))) (u₀, u₁) :=
      hasSum_prod_iff'.mpr ⟨hv₀, hv₁⟩
    refine le_trans (iInf₂_le (fun k => (v₀ k, v₁ k)) hv) ?_
    rw [← ENNReal.tsum_add]
    refine le_of_eq (tsum_congr fun k => ?_)
    exact j2Term_split ι θ k (v₀ k) (v₁ k)
  · rw [j2NormSqProd]
    refine le_iInf fun v => le_iInf fun hv => ?_
    rcases hasSum_prod_iff'.mp hv with ⟨hv₀, hv₁⟩
    have h0 : j2NormSq ι θ u₀ ≤
        ∑' k : ℤ, ENNReal.ofReal
          ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
            (‖ι (v k).1‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖(v k).1‖ ^ 2)) :=
      iInf₂_le (fun k => (v k).1) hv₀
    have h1 : j2NormSq ι θ u₁ ≤
        ∑' k : ℤ, ENNReal.ofReal
          ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
            (‖ι (v k).2‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖(v k).2‖ ^ 2)) :=
      iInf₂_le (fun k => (v k).2) hv₁
    refine le_trans (add_le_add h0 h1) ?_
    rw [← ENNReal.tsum_add]
    refine le_of_eq (tsum_congr fun k => ?_)
    exact (j2Term_split ι θ k (v k).1 (v k).2).symm

private lemma k2FuncSqProd_eq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (t : ℝ) (u₀ u₁ : A₀) :
    k2FuncSqProd ι t (u₀, u₁) = k2FuncSq ι t u₀ + k2FuncSq ι t u₁ := by
  have hsplit : ∀ a b : A₁,
      ENNReal.ofReal ((‖u₀ - ι a‖ ^ 2 + ‖u₁ - ι b‖ ^ 2) + t ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) =
        ENNReal.ofReal (‖u₀ - ι a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2) +
        ENNReal.ofReal (‖u₁ - ι b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2) := by
    intro a b
    have ha : 0 ≤ ‖u₀ - ι a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2 := by positivity
    have hb : 0 ≤ ‖u₁ - ι b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2 := by positivity
    rw [← ENNReal.ofReal_add ha hb]
    congr 1
    ring
  apply le_antisymm
  · rw [k2FuncSq, k2FuncSq]
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf fun a => le_iInf fun b => ?_
    refine le_trans (iInf_le _ (a, b)) ?_
    exact le_of_eq (hsplit a b)
  · rw [k2FuncSqProd]
    refine le_iInf fun p => ?_
    refine le_trans (add_le_add (iInf_le _ p.1) (iInf_le _ p.2)) ?_
    exact le_of_eq (hsplit p.1 p.2).symm

private lemma measurable_k2FuncSq_max {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (u : A₀) :
    Measurable (fun t : ℝ => k2FuncSq ι (max t 0) u) := by
  refine Monotone.measurable fun s t hst => ?_
  rw [k2FuncSq, k2FuncSq]
  refine iInf_mono fun a₁ => ?_
  apply ENNReal.ofReal_le_ofReal
  have hs0 : 0 ≤ max s 0 := le_max_right s 0
  have hmax : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  have hsq : (max s 0) ^ 2 ≤ (max t 0) ^ 2 := sq_le_sq' (by linarith) hmax
  have hnorm : 0 ≤ ‖a₁‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma k2NormSqProd_eq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u₀ u₁ : A₀) :
    k2NormSqProd ι θ (u₀, u₁) = k2NormSq ι θ u₀ + k2NormSq ι θ u₁ := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ (-2 * θ - 1))
  have hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht))
  have hw_aemeas : AEMeasurable w (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ContinuousOn.aemeasurable hw_cont measurableSet_Ioi
  have hf_aemeas : AEMeasurable (fun t : ℝ => w t * k2FuncSq ι (max t 0) u₀)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hw_aemeas.mul (measurable_k2FuncSq_max ι u₀).aemeasurable
  have hprod_eq :
      k2NormSqProd ι θ (u₀, u₁) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (w t * k2FuncSq ι (max t 0) u₀ + w t * k2FuncSq ι (max t 0) u₁) := by
    rw [k2NormSqProd]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hmax : max t 0 = t := max_eq_left (le_of_lt ht)
    rw [hmax, k2FuncSqProd_eq, mul_add]
  have hu₀_eq :
      k2NormSq ι θ u₀ = ∫⁻ t in Set.Ioi (0 : ℝ), w t * k2FuncSq ι (max t 0) u₀ := by
    rw [k2NormSq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [max_eq_left (le_of_lt ht)]
  have hu₁_eq :
      k2NormSq ι θ u₁ = ∫⁻ t in Set.Ioi (0 : ℝ), w t * k2FuncSq ι (max t 0) u₁ := by
    rw [k2NormSq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [max_eq_left (le_of_lt ht)]
  rw [hprod_eq, hu₀_eq, hu₁_eq]
  exact lintegral_add_left' hf_aemeas _

theorem main_proof :
    ∀ {A₀ A₁ : Type*}
      [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
      [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
      (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u₀ u₁ : A₀),
      j2NormSqProd ι θ (u₀, u₁) = j2NormSq ι θ u₀ + j2NormSq ι θ u₁ ∧
      k2NormSqProd ι θ (u₀, u₁) = k2NormSq ι θ u₀ + k2NormSq ι θ u₁ := by
  intro A₀ A₁ _ _ _ _ ι θ u₀ u₁
  exact ⟨j2NormSqProd_eq ι θ u₀ u₁, k2NormSqProd_eq ι θ u₀ u₁⟩

end OMA.P_mo_211693

theorem OMA.solution : type_of% @OMA.S_mo_211693.main :=
  OMA.P_mo_211693.main_proof
