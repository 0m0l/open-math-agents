import OMAStatements.S_mo_53276
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #185994 by xor2k.

namespace OMA.P53276
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def g (b : Bool) : ℝ := if b then 0 else 1

noncomputable def avg (y : ℤ → Bool) (n : ℕ) : ℝ := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (y k)

def A (p : ℝ) : Set (ℤ → Bool) := {y | Tendsto (fun n => avg y n) atTop (𝓝 p)}

def sh (i : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun j => x (j + i)

theorem measurable_g : Measurable g := Measurable.of_discrete

theorem measurableSet_A (p : ℝ) : MeasurableSet (A p) := by
  apply measurableSet_tendsto
  intro n
  unfold avg
  exact (Finset.measurable_sum (f := fun (k : ℕ) (x : ℤ → Bool) => g (x k)) _ fun k _ => measurable_g.comp (measurable_pi_apply _)).const_smul ((n : ℝ)⁻¹)

theorem measurable_sh (i : ℤ) : Measurable (sh i) := by
  unfold sh; fun_prop

theorem coin_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (OMA.S_mo_53276.coin p) := by
  constructor
  simp [OMA.S_mo_53276.coin]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

theorem integral_g (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∫ b, g b ∂(OMA.S_mo_53276.coin p) = p := by
  unfold OMA.S_mo_53276.coin
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp [g, ENNReal.toReal_ofReal h0]
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

theorem flip_not (p : ℝ) (hp : p ≠ 1/2) (y : ℤ → Bool) (hy : y ∈ A p) :
    OMA.S_mo_53276.flip y ∉ A p := by
  intro hf
  have h2 : Tendsto (fun n => avg (OMA.S_mo_53276.flip y) n) atTop (𝓝 (1 - p)) := by
    have e : ∀ n : ℕ, 0 < n → avg (OMA.S_mo_53276.flip y) n = 1 - avg y n := by
      intro n hn
      unfold avg
      have : ∀ k, g ((OMA.S_mo_53276.flip y) k) = 1 - g (y k) := by
        intro k; simp [OMA.S_mo_53276.flip, g]; cases y k <;> simp
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        nsmul_eq_mul, mul_one, mul_sub]
      field_simp
    have ht : Tendsto (fun n => 1 - avg y n) atTop (𝓝 (1 - p)) := tendsto_const_nhds.sub hy
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (e n hn).symm
  have := tendsto_nhds_unique hf h2
  apply hp; linarith

theorem ae_A (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ℤ) :
    ∀ᵐ x ∂(OMA.S_mo_53276.bern p), sh i x ∈ A p := by
  have _hc := coin_prob p h0 h1
  have hb : IsProbabilityMeasure (OMA.S_mo_53276.bern p) := by
    unfold OMA.S_mo_53276.bern; infer_instance
  let X : ℕ → (ℤ → Bool) → ℝ := fun k x => g (x ((k : ℤ) + i))
  have hmeas : ∀ k, Measurable (X k) := fun k => measurable_g.comp (measurable_pi_apply _)
  have hind : iIndepFun (fun (j : ℤ) (ω : ℤ → Bool) => g (ω j)) (OMA.S_mo_53276.bern p) :=
    iIndepFun_infinitePi (P := fun _ => OMA.S_mo_53276.coin p) (X := fun _ => g)
      (fun _ => measurable_g)
  have hlaw : ∀ j : ℤ, (OMA.S_mo_53276.bern p).map (fun x => g (x j)) =
      (OMA.S_mo_53276.coin p).map g := by
    intro j
    unfold OMA.S_mo_53276.bern
    show Measure.map (g ∘ fun x : ℤ → Bool => x j) _ = _
    rw [← Measure.map_map measurable_g (measurable_pi_apply _),
      Measure.infinitePi_map_eval (fun _ => OMA.S_mo_53276.coin p) j]
  have hslln := strong_law_ae (μ := OMA.S_mo_53276.bern p) X
    ((integrable_const (1 : ℝ)).mono' (hmeas 0).aestronglyMeasurable
      (ae_of_all _ (fun x => by simp [X, g]; split_ifs <;> simp)))
    (by
      intro a b hab
      exact hind.indepFun (by simpa using hab))
    (fun k => ⟨(hmeas k).aemeasurable, (hmeas 0).aemeasurable, by
      simp only [X]; rw [hlaw, hlaw]⟩)
  have hint : (OMA.S_mo_53276.bern p)[X 0] = p := by
    have := integral_map (μ := OMA.S_mo_53276.bern p) (φ := fun x : ℤ → Bool => x ((0 : ℕ) + i))
      (f := g) (measurable_pi_apply _).aemeasurable measurable_g.aestronglyMeasurable
    rw [← this]
    unfold OMA.S_mo_53276.bern
    rw [Measure.infinitePi_map_eval (fun _ => OMA.S_mo_53276.coin p)]
    exact integral_g p h0 h1
  filter_upwards [hslln] with x hx
  rw [hint] at hx
  exact hx

theorem sol : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≠ 1/2 →
    ∃ ψ : (ℤ → Bool) → (ℤ → Bool), Measurable ψ ∧
      (∀ x, ψ (OMA.S_mo_53276.shift x) = OMA.S_mo_53276.shift (ψ x)) ∧
      Measure.map ψ (OMA.S_mo_53276.bern p) = OMA.S_mo_53276.bern p ∧
      (∀ᵐ x ∂OMA.S_mo_53276.bern p, ∃ m n : ℤ, m ≤ n ∧
        ∀ᵐ x' ∂OMA.S_mo_53276.bern p, (∀ i, m ≤ i → i ≤ n → x' i = x i) → ψ x' 0 = ψ x 0) ∧
      ∀ᵐ x ∂OMA.S_mo_53276.bern p, ψ x = ψ (OMA.S_mo_53276.flip x) := by
  intro p h0 h1 hp
  classical
  let ψ : (ℤ → Bool) → (ℤ → Bool) := fun x i => if sh i x ∈ A p then x i else !(x i)
  have hall : ∀ᵐ x ∂(OMA.S_mo_53276.bern p), ∀ i : ℤ, sh i x ∈ A p :=
    ae_all_iff.2 (fun i => ae_A p h0 h1 i)
  have hid : ∀ x, (∀ i : ℤ, sh i x ∈ A p) → ψ x = x := by
    intro x hx; funext i; simp [ψ, hx i]
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · refine measurable_pi_lambda _ (fun i => ?_)
    refine Measurable.ite ((measurableSet_A p).preimage (measurable_sh i))
      (measurable_pi_apply i) ((Measurable.of_discrete (f := fun b : Bool => !b)).comp (measurable_pi_apply i))
  · intro x
    funext i
    have : sh i (OMA.S_mo_53276.shift x) = sh (i + 1) x := by
      funext j; simp [sh, OMA.S_mo_53276.shift]; ring_nf
    simp only [ψ, OMA.S_mo_53276.shift, this]
  · have : ψ =ᵐ[OMA.S_mo_53276.bern p] id := by
      filter_upwards [hall] with x hx using hid x hx
    rw [Measure.map_congr this, Measure.map_id]
  · filter_upwards [hall] with x hx
    refine ⟨0, 0, le_rfl, ?_⟩
    filter_upwards [hall] with x' hx' hagree
    rw [hid x hx, hid x' hx']
    exact hagree 0 le_rfl le_rfl
  · filter_upwards [hall] with x hx
    rw [hid x hx]
    funext i
    have hn : sh i (OMA.S_mo_53276.flip x) ∉ A p := by
      have : sh i (OMA.S_mo_53276.flip x) = OMA.S_mo_53276.flip (sh i x) := rfl
      rw [this]; exact flip_not p hp _ (hx i)
    simp [ψ, hn, OMA.S_mo_53276.flip]

end OMA.P53276

theorem OMA.solution : type_of% @OMA.S_mo_53276.main := OMA.P53276.sol
