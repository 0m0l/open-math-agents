import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℂ[X]) (c : ℝ), 0 < c →
    p.Monic → p.natDegree = n →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ ≤ c) →
    let s : ℝ := c ^ (-(1/(n:ℝ)))
    ∃ g H : ℂ → ℂ,
      g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) s) ∧
      (∀ t ∈ ball (0:ℂ) s, (p.scaleRoots t).eval (g t) = 1) ∧
      H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0:ℂ) s) ∧
      (∀ t ∈ ball (0:ℂ) s, H t ^ 2 = g t - t * deriv g t) ∧
      (∀ ρ : ℝ, c < ρ → ∀ θ : ℝ,
        ((p - C ((ρ:ℂ)*Complex.exp (Complex.I*(θ:ℂ)))).roots.map
          (fun z => (‖p.derivative.eval z‖)⁻¹)).sum =
          (ρ ^ (1/(n:ℝ)-1) / (n:ℝ)) * ∑ ν : Fin n,
          ‖H (((ρ ^ (-(1/(n:ℝ)))):ℝ) * Complex.exp
            (-Complex.I * (((θ+2*Real.pi*(ν.val:ℝ))/(n:ℝ)):ℝ)))‖^2)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ),
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n) →
    (∀ j : ℕ, DifferentiableOn ℂ (fun β => (F β).coeff j) (ball (0:ℂ) 1)) →
    (∀ β ∈ ball (0:ℂ) 1,
      let s := (1/(1-‖β‖)) ^ (-(1/(n:ℝ)))
      g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball 0 s) ∧
      (∀ t ∈ ball 0 s, ((F β).scaleRoots t).eval (g β t) = 1) ∧
      H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧ AnalyticOnNhd ℂ (H β) (ball 0 s) ∧
      (∀ t ∈ ball 0 s, H β t ^ 2 = g β t - t * deriv (g β) t)) →
    ∃ h : ℕ → ℂ → ℂ,
      (∀ j : ℕ, DifferentiableOn ℂ (h (j+2)) (ball (0:ℂ) (2/5))) ∧
      (∀ β ∈ closedBall (0:ℂ) (1/3), ∀ ρ : ℝ, 3/2 < ρ →
        Summable (fun j : ℕ => ‖h (j+2) β‖ * ρ^(-((j+2:ℕ):ℝ)/(n:ℝ)))) ∧
      (∀ β ∈ closedBall (0:ℂ) (1/3), ∀ ρ : ℝ, 3/2 < ρ → ∀ θ : ℝ,
        H β ((ρ^(-(1/(n:ℝ))):ℝ)*Complex.exp (-Complex.I*(θ:ℂ))) =
          1 + ∑' j : ℕ, h (j+2) β * ((ρ^(-((j+2:ℕ):ℝ)/(n:ℝ)):ℝ):ℂ) *
            Complex.exp (-Complex.I*((((j+2:ℕ):ℝ)*θ:ℝ):ℂ)))


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn F hm ha hc
  classical
  let c : ℂ → ℝ := fun β => 1/(1-‖β‖)
  let s : ℂ → ℝ := fun β => c β ^ (-(1/(n:ℝ)))
  have hpos (β : ℂ) (hb : β ∈ ball (0:ℂ) 1) : 0 < c β := by
    apply one_div_pos.mpr
    have hh : ‖β‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hb
    linarith
  have hex (β : ℂ) : ∃ g H : ℂ → ℂ, β ∈ ball (0:ℂ) 1 →
      g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball 0 (s β)) ∧
      (∀ t ∈ ball 0 (s β), ((F β).scaleRoots t).eval (g t) = 1) ∧
      H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball 0 (s β)) ∧
      (∀ t ∈ ball 0 (s β), H t ^ 2 = g t - t * deriv g t) ∧
      (∀ ρ : ℝ, c β < ρ → ∀ θ : ℝ,
        ((F β - C ((ρ:ℂ)*Complex.exp (Complex.I*(θ:ℂ)))).roots.map
          (fun z => (‖(F β).derivative.eval z‖)⁻¹)).sum =
          (ρ ^ (1/(n:ℝ)-1) / (n:ℝ)) * ∑ ν : Fin n,
          ‖H (((ρ ^ (-(1/(n:ℝ)))):ℝ) * Complex.exp
            (-Complex.I * (((θ+2*Real.pi*(ν.val:ℝ))/(n:ℝ)):ℝ)))‖^2) := by
    by_cases hb : β ∈ ball (0:ℂ) 1
    · obtain ⟨g,H,hh⟩ := h1 n hn (F β) (c β) (hpos β hb) (hm β hb).1 (hm β hb).2 (hc β hb)
      exact ⟨g,H,fun _ => hh⟩
    · exact ⟨fun _ => 1,fun _ => 1,fun h => (hb h).elim⟩
  choose g H hd using hex
  obtain ⟨h,ha',hs,hval⟩ := h2 n hn F g H hm ha (fun β hb =>
    ⟨(hd β hb).1,(hd β hb).2.1,(hd β hb).2.2.1,(hd β hb).2.2.2.1,
      (hd β hb).2.2.2.2.1,(hd β hb).2.2.2.2.2.1,(hd β hb).2.2.2.2.2.2.1⟩)
  have hsub : closedBall (0:ℂ) (1/3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  refine ⟨h,fun β hb => hm β (hsub hb),ha',?_,?_⟩
  · intro β hb ρ hρ
    simpa only [neg_div] using hs β hb ρ hρ
  · intro β hb ρ hρ θ
    have hcb : c β ≤ 3/2 := by
      have hh : ‖β‖ ≤ 1/3 := by simpa only [mem_closedBall,dist_zero_right] using hb
      dsimp only [c]
      exact (div_le_iff₀ (by linarith : 0<1-‖β‖)).mpr (by linarith)
    dsimp only
    rw [(hd β (hsub hb)).2.2.2.2.2.2.2 ρ (hcb.trans_lt hρ) θ]
    congr 1
    apply Finset.sum_congr rfl
    intro ν hν
    rw [hval β hb ρ hρ ((θ+2*Real.pi*(ν.val:ℝ))/(n:ℝ))]
    congr 2
    congr 1
    apply tsum_congr
    intro j
    rw [neg_div]
    rw [show ((j+2:ℕ):ℝ) * ((θ+2*Real.pi*(ν.val:ℝ))/(n:ℝ)) =
      ((j+2:ℕ):ℝ)*(θ+2*Real.pi*(ν.val:ℝ))/(n:ℝ) by ring]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
