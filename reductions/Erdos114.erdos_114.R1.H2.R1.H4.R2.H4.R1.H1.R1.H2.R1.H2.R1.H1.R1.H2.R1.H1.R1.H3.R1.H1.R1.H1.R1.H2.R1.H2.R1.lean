import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Split the unit-root sampled contour bound at the disk-limit and bias estimates. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def H1 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        ∀ K : ℝ, (∀ T : ℝ, 2 ≤ T → B q k ψ T ≤ K) →
        E m ξ ≤ ENNReal.ofReal ((D m q k ψ).toReal + K) ∧ 0 ≤ (D m q k ψ).toReal + K

def H2 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ k : ℕ, 2 ≤ k → k ≤ 7 →
      let sample : Array ℚ := #[0, 0, 77905672144937/20000000000000, 147336590181147/100000000000000, 36353574926109/50000000000000, 2547306245041/6250000000000, 24489300576637/100000000000000, 15250895800219/100000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000]
      ∀ q : ℂ[X], q.Monic → q.natDegree=12-k → q.coeff (12-k-1)=0 →
      ∀ ξ : Fin (12-k) → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots →
        (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ, ∀ T : ℝ, 2 ≤ T →
        B q k ψ T ≤ ((sample[k]?.getD 0:ℚ):ℝ) - (((gain[k]?.getD 0:ℚ):ℝ)-1)*(E (12-k) ξ).toReal

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hb he
  dsimp only [OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2]
  intro k hk hkn q hq hd hc ξ hξ hunit ψ
  let sample : Array ℚ := #[0, 0, 77905672144937/20000000000000, 147336590181147/100000000000000, 36353574926109/50000000000000, 2547306245041/6250000000000, 24489300576637/100000000000000, 15250895800219/100000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000]
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let A := ((gain[k]?.getD 0 : ℚ):ℝ)
  let B := ((sample[k]?.getD 0 : ℚ):ℝ)
  have hA : 0 ≤ A := by dsimp only [A, gain]; interval_cases k <;> norm_num
  have hB : 0 ≤ B := by dsimp only [B, sample]; interval_cases k <;> norm_num
  let U := E (12-k) ξ
  let V := D (12-k) q k ψ
  let K := B - (A-1)*U.toReal
  obtain ⟨hU,hnon⟩ := hb (12-k) k (by omega) (by omega) q hq hd hc ξ hξ hunit ψ K
    (he k hk hkn q hq hd hc ξ hξ hunit ψ)
  change U ≤ ENNReal.ofReal (V.toReal+K) at hU
  change 0 ≤ V.toReal+K at hnon
  have hfin : U ≠ ⊤ := ne_of_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hnon] at hu
  have hr : A * U.toReal ≤ V.toReal+B := by dsimp only [K] at hu; linarith
  change ENNReal.ofReal A * U ≤ V + ENNReal.ofReal B
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hA]
  calc _ ≤ ENNReal.ofReal (V.toReal+B) := ENNReal.ofReal_le_ofReal hr
       _ = ENNReal.ofReal V.toReal + ENNReal.ofReal B := ENNReal.ofReal_add ENNReal.toReal_nonneg hB
       _ ≤ _ := add_le_add_left ENNReal.ofReal_toReal_le _
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
