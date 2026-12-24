import OMAStatements.S_arxiv_1903_10072
import Mathlib

/-!
Credit: @bigdegenenergy

The opposing control is frozen at the constant action one, so the auxiliary state solves
an autonomous scalar equation.  H1 says that a small payoff forces the state to be almost a
function of the auxiliary state, along whole paths (strong Markov property and synchronous
coupling of two states over the same auxiliary state).  H2 says that no autonomous scalar
diffusion can carry the state in that way with the sign rule (topology of the line, one-way
crossing at zeros of the diffusion coefficient, and the constant sign of the covariation of
the scale function with the driver).
-/

namespace OMA.R_arxiv_1903_10072_R1

open MeasureTheory ProbabilityTheory
open scoped NNReal
open OMA.S_arxiv_1903_10072 (Time Action integrateTime SolvesItô exitTime payoff)

/-- Small payoff against the constant control: the state is nearly a function of the
auxiliary state along the whole path, away from the boundary. -/
def H1 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
    IsBrownianReal W P →
    ∀ δ : ℝ, 0 < δ → ∃ ε : ENNReal, 0 < ε ∧ ε < ⊤ ∧
      ∀ (p f g : ℝ → ℝ), Measurable p → (∀ y, p y = -1 ∨ p y = 1) →
        (∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧
          ∀ y, |f y| ≤ K ∧ |g y| ≤ K) →
        ∀ X Y : Time → Ω → ℝ,
          SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω))
            (fun t ω => g (Y t ω)) 0 →
          SolvesItô P (Filtration.natural W hW) W X (fun t ω => p (Y t ω))
            (fun _ _ => 0) 0 →
          payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) ≤ ε →
          ∃ h : ℝ → ℝ,
            P {ω | ∃ t : Time, (t : ENNReal) < exitTime X ω ∧ |X t ω| ≤ 1 - δ ∧
              δ < |X t ω - h (Y t ω)|} ≤ ENNReal.ofReal δ

/-- An autonomous scalar diffusion cannot carry the state, up to a small error, when the
state is driven by the sign rule read from that diffusion. -/
def H2 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
   (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
   IsBrownianReal W P → ∃ δ : ℝ, 0 < δ ∧
   ∀ (p f g : ℝ → ℝ), Measurable p → (∀ y, p y = -1 ∨ p y = 1) →
    (∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧
    ∀ y, |f y| ≤ K ∧ |g y| ≤ K) →
    ∀ X Y : Time → Ω → ℝ,
    SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω))
     (fun t ω => g (Y t ω)) 0 →
    SolvesItô P (Filtration.natural W hW) W X (fun t ω => p (Y t ω))
     (fun _ _ => 0) 0 →
    ∀ h : ℝ → ℝ,
     P {ω | ∃ t : Time, (t : ENNReal) < exitTime X ω ∧ |X t ω| ≤ 1 - δ ∧
     δ < |X t ω - h (Y t ω)|} ≤ ENNReal.ofReal δ →
     ¬ (∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
      if ENNReal.ofReal t < exitTime X ω ∧ δ < |X t.toNNReal ω| ∧
      p (Y t.toNNReal ω) * X t.toNNReal ω < 0 then 1 else 0) ∂P
     ≤ ENNReal.ofReal δ)

open MeasureTheory

private theorem abs_lt_one_of_lt_exit {Ω : Type} (X : Time → Ω → ℝ) (ω : Ω) (t : ℝ)
    (h : ENNReal.ofReal t < exitTime X ω) : |X t.toNNReal ω| < 1 := by
  by_contra hc
  have hle : exitTime X ω ≤ ENNReal.ofReal t :=
    sInf_le ⟨t.toNNReal, rfl, not_lt.mp hc⟩
  exact absurd h (not_lt.mpr hle)

/-- On the wrong sign set the running payoff is the distance to the origin. -/
private theorem payoff_lower {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Time → Ω → ℝ) (p : ℝ → ℝ) (hp : ∀ y, p y = -1 ∨ p y = 1)
    (δ : ℝ) :
    ENNReal.ofReal δ * (∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
        if ENNReal.ofReal t < exitTime X ω ∧ δ < |X t.toNNReal ω| ∧
          p (Y t.toNNReal ω) * X t.toNNReal ω < 0 then 1 else 0) ∂P)
      ≤ payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) := by
  classical
  unfold payoff
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  dsimp only
  by_cases hbad : ENNReal.ofReal t < exitTime X ω ∧ δ < |X t.toNNReal ω| ∧
      p (Y t.toNNReal ω) * X t.toNNReal ω < 0
  · rw [if_pos hbad, if_pos hbad.1, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 := abs_lt_one_of_lt_exit X ω t hbad.1
    obtain ⟨-, h2, h3⟩ := hbad
    obtain ⟨h4, h5⟩ := abs_lt.mp h1
    rcases hp (Y t.toNNReal ω) with h | h
    · rw [h] at h3 ⊢
      have hx : 0 < X t.toNNReal ω := by linarith
      rw [abs_of_pos hx] at h2
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [h] at h3 ⊢
      have hx : X t.toNNReal ω < 0 := by linarith
      rw [abs_of_neg hx] at h2
      rw [abs_of_nonneg (by linarith)]
      linarith
  · rw [if_neg hbad, mul_zero]
    exact zero_le

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1903_10072.main := by
  intro h1 h2 Ω m P _ W hW hB
  obtain ⟨δ, hδ, hno⟩ := h2 P W hW hB
  obtain ⟨ε, hε, hεt, hyes⟩ := h1 P W hW hB δ hδ
  refine ⟨min ε (ENNReal.ofReal δ * ENNReal.ofReal δ),
    lt_min hε (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (ENNReal.ofReal_pos.mpr hδ).ne'),
    lt_of_le_of_lt (min_le_left _ _) hεt, ?_⟩
  intro choose σ b hc hK hall
  obtain ⟨K, hK⟩ := hK
  let a : Action := ⟨1, Or.inr rfl⟩
  obtain ⟨X, Y, hY, hX, hpay⟩ := hall (fun _ _ => a) (isProgressive_const _ a)
  let p : ℝ → ℝ := fun y => (choose (a, y)).val
  have hpm : Measurable p :=
    measurable_subtype_coe.comp (hc.comp (measurable_const.prodMk measurable_id))
  have hp : ∀ y, p y = -1 ∨ p y = 1 := fun y => (choose (a, y)).property
  have hK' : ∃ K : NNReal, LipschitzWith K (σ a) ∧ LipschitzWith K (b a) ∧
      ∀ y, |σ a y| ≤ K ∧ |b a y| ≤ K := ⟨K, hK a⟩
  have hpay' : payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) ≤
      min ε (ENNReal.ofReal δ * ENNReal.ofReal δ) := hpay
  obtain ⟨h, hh⟩ := hyes p (σ a) (b a) hpm hp hK' X Y hY hX (hpay'.trans (min_le_left _ _))
  refine hno p (σ a) (b a) hpm hp hK' X Y hY hX h hh ?_
  have hlow := (payoff_lower P X Y p hp δ).trans (hpay'.trans (min_le_right _ _))
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hδ).ne'
    ENNReal.ofReal_ne_top).mp hlow

end OMA.R_arxiv_1903_10072_R1
